import Mathlib

/-! Conditional arithmetic closure and exact receiver-interface elimination.
These are semantic lemmas for the sparse finite-exception diagram solver,
not a verification of its Python representation or complexity. -/
namespace SantaCompetition.CausalFamilies

variable {V X : Type*}

def step (legal : V → V → V → Prop) (D R : Set V) : Set V :=
  R ∪ {c | c ∈ D ∧ ∃ a ∈ R, ∃ b ∈ R, legal a b c}

def liftStep (legal : V → V → V → Prop) (D A : V → Set X) (c : V) : Set X :=
  A c ∪ {x | x ∈ D c ∧ ∃ a, x ∈ A a ∧ ∃ b, x ∈ A b ∧ legal a b c}

def point (A : V → Set X) (x : X) : Set V := {v | x ∈ A v}

/-- A shared family step commutes with evaluation at EVERY root world. -/
theorem point_step (legal : V → V → V → Prop) (D A : V → Set X) (x : X) :
    point (liftStep legal D A) x = step legal (point D x) (point A x) := by
  ext c
  rfl

def iterate (legal : V → V → V → Prop) (D R : Set V) : ℕ → Set V
  | 0 => R
  | n+1 => step legal D (iterate legal D R n)

def family (legal : V → V → V → Prop) (D A : V → Set X) : ℕ → V → Set X
  | 0 => A
  | n+1 => liftStep legal D (family legal D A n)

theorem point_family (legal : V → V → V → Prop) (D A : V → Set X) (x : X) (n : ℕ) :
    point (family legal D A n) x = iterate legal (point D x) (point A x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [family, point_step, ih, iterate]

theorem step_extensive (legal : V → V → V → Prop) (D R : Set V) :
    R ⊆ step legal D R := fun _ h => Or.inl h

theorem iterate_mono (legal : V → V → V → Prop) (D R : Set V) {m n : ℕ}
    (h : m ≤ n) : iterate legal D R m ⊆ iterate legal D R n := by
  induction n with
  | zero => have he : m = 0 := by omega
            subst m
            exact fun _ hv => hv
  | succ n ih =>
    by_cases hm : m = n+1
    · subst m; exact fun _ hv => hv
    · have hn : m ≤ n := by omega
      exact Set.Subset.trans (ih hn) (step_extensive legal D _)

/-- Rooted finite derivations; circular admitted relations alone give no proof. -/
inductive Derive (legal : V → V → V → Prop) (D R : Set V) : V → Prop
  | start {v} : v ∈ R → Derive legal D R v
  | write {a b c} : Derive legal D R a → Derive legal D R b →
      c ∈ D → legal a b c → Derive legal D R c

theorem iterate_sound (legal : V → V → V → Prop) (D R : Set V) (n : ℕ) :
    ∀ v ∈ iterate legal D R n, Derive legal D R v := by
  induction n with
  | zero => exact fun v h => Derive.start h
  | succ n ih =>
    intro v h
    change v ∈ step legal D (iterate legal D R n) at h
    rcases h with h | ⟨hd,a,ha,b,hb,hl⟩
    · exact ih v h
    · exact Derive.write (ih a ha) (ih b hb) hd hl

theorem derive_complete (legal : V → V → V → Prop) (D R : Set V) {v : V}
    (h : Derive legal D R v) : ∃ n, v ∈ iterate legal D R n := by
  induction h with
  | start hv => exact ⟨0,hv⟩
  | write ha hb hc hl ia ib =>
    obtain ⟨m,hm⟩ := ia
    obtain ⟨n,hn⟩ := ib
    refine ⟨max m n + 1, ?_⟩
    apply Or.inr
    exact ⟨hc,_,iterate_mono legal D R (Nat.le_max_left m n) hm,
      _,iterate_mono legal D R (Nat.le_max_right m n) hn,hl⟩

theorem family_rooted_iff (legal : V → V → V → Prop) (D A : V → Set X)
    (x : X) (v : V) : (∃ n, x ∈ family legal D A n v) ↔
      Derive legal (point D x) (point A x) v := by
  constructor
  · rintro ⟨n,h⟩
    have hp : v ∈ point (family legal D A n) x := h
    rw [point_family] at hp
    exact iterate_sound legal _ _ n v hp
  · intro h
    obtain ⟨n,hn⟩ := derive_complete legal _ _ h
    have hp : v ∈ point (family legal D A n) x := by
      rw [point_family]; exact hn
    exact ⟨n,hp⟩

/-- Old-old operand pairs cannot yield a fresh value once their previous
step is included. The condition is precisely what semi-naive replay uses. -/
theorem delta_step (legal : V → V → V → Prop) (D Q R : Set V)
    (h : step legal D Q ⊆ R) :
    step legal D R = R ∪ {c | c ∈ D ∧ ∃ a ∈ R, ∃ b ∈ R,
      legal a b c ∧ (a ∉ Q ∨ b ∉ Q)} := by
  classical
  ext c
  constructor
  · intro hc
    rcases hc with hc | ⟨hd,a,ha,b,hb,hl⟩
    · exact Or.inl hc
    · by_cases h1 : a ∈ Q
      · by_cases h2 : b ∈ Q
        · exact Or.inl (h (Or.inr ⟨hd,a,h1,b,h2,hl⟩))
        · exact Or.inr ⟨hd,a,ha,b,hb,hl,Or.inr h2⟩
      · exact Or.inr ⟨hd,a,ha,b,hb,hl,Or.inl h1⟩
  · intro hc
    rcases hc with hc | ⟨hd,a,ha,b,hb,hl,_⟩
    · exact Or.inl hc
    · exact Or.inr ⟨hd,a,ha,b,hb,hl⟩

section Receiver
variable {P S C : Type*}

/-- Any sufficient deterministic prefix code refines equality of actual
receiver rows. Thus distinct residual rows require distinct codes. -/
theorem residual_necessary (f : P → S → Prop) (code : P → C) (decode : C → S → Prop)
    (h : ∀ p s, f p s ↔ decode (code p) s) {p q : P} (he : code p = code q) :
    ∀ s, f p s ↔ f q s := by
  intro s
  rw [h p s, h q s, he]

/-- Conversely the receiver row itself is a sufficient code. -/
theorem residual_sufficient (f : P → S → Prop) {p q : P}
    (h : ∀ s, f p s ↔ f q s) : f p = f q := by
  funext s
  exact propext (h s)

/-- A difference between receiver rows supplies an actual separating suffix. -/
theorem actual_separator (f : P → S → Prop) {p q : P} (h : f p ≠ f q) :
    ∃ s, ¬ (f p s ↔ f q s) := by
  classical
  by_contra hn
  apply h
  apply residual_sufficient
  intro s
  by_contra hs
  exact hn ⟨s,hs⟩
end Receiver

section Forget
variable {A B S : Type*}

/-- Last-use elimination: the factor not reading the forgotten root
is preserved exactly, with the existential witness available for lifting. -/
theorem bucket_forget (F : A → S → Prop) (G : S → Prop) (s : S) :
    (∃ a, F a s ∧ G s) ↔ (∃ a, F a s) ∧ G s := by
  constructor
  · rintro ⟨a,hf,hg⟩; exact ⟨⟨a,hf⟩,hg⟩
  · rintro ⟨⟨a,hf⟩,hg⟩; exact ⟨a,hf,hg⟩

/-- Exact gluing on a shared receiver interface; the two interior
coordinates are independent conditioned on the SAME interface value. -/
theorem separator_glue (F : A → S → Prop) (G : B → S → Prop) (s : S) :
    (∃ a b, F a s ∧ G b s) ↔ (∃ a, F a s) ∧ (∃ b, G b s) := by
  constructor
  · rintro ⟨a,b,hf,hg⟩; exact ⟨⟨a,hf⟩,⟨b,hg⟩⟩
  · rintro ⟨⟨a,hf⟩,⟨b,hg⟩⟩; exact ⟨a,b,hf,hg⟩
end Forget

/-- Every separating region must admit a genuine first write. -/
def crosses (legal : V → V → V → Prop) (D R : Set V) : Prop :=
  ∃ a ∈ R, ∃ b ∈ R, ∃ c ∈ D, c ∉ R ∧ legal a b c

theorem closed_region_contains (legal : V → V → V → Prop) (D B R : Set V)
    (hB : B ⊆ R) (hc : ¬ crosses legal D R) {v : V}
    (hv : Derive legal D B v) : v ∈ R := by
  classical
  induction hv with
  | start h => exact hB h
  | write ha hb hd hl ia ib =>
    by_contra hn
    exact hc ⟨_,ia,_,ib,_,hd,hn,hl⟩

/-- No full conditional closure is necessary in the specification:
all receiver-separating crossing factors characterize rooted attainment. -/
theorem receiver_cut_iff (legal : V → V → V → Prop) (D B E : Set V) :
    (∀ v ∈ E, Derive legal D B v) ↔
      ∀ R : Set V, B ⊆ R → ¬ (E ⊆ R) → crosses legal D R := by
  classical
  constructor
  · intro h R hB hmiss
    by_contra hn
    exact hmiss (fun v hv => closed_region_contains legal D B R hB hn (h v hv))
  · intro h v hv
    let R : Set V := {x | Derive legal D B x}
    have hB : B ⊆ R := fun _ hx => Derive.start hx
    by_contra hn
    have hm : ¬ (E ⊆ R) := fun he => hn (he hv)
    obtain ⟨a,ha,b,hb,c,hd,hc,hl⟩ := h R hB hm
    exact hc (Derive.write ha hb hd hl)

#print axioms closed_region_contains
#print axioms receiver_cut_iff

#print axioms point_family
#print axioms family_rooted_iff
#print axioms delta_step
#print axioms residual_necessary
#print axioms actual_separator
#print axioms bucket_forget
#print axioms separator_glue
end SantaCompetition.CausalFamilies
