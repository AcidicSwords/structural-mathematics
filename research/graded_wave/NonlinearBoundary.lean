import Mathlib
import Mathlib.Computability.TMComputable

/-! Exact Boolean projection and its shared linear interface. The executable
list projection is a complete reference, not a polynomial-time solver.
Sparse bitmask implementation and machine-time bounds are separate. -/

namespace SpectralCertificates.NonlinearBoundary

section Projection
variable {X R : Type*} [CommRing R] [IsDomain R]

def vanishes (S : Set (X → R)) (x : X) : Prop := ∀ f ∈ S, f x = 0

theorem product_zero_iff (A B : Set (X → R)) (x : X) :
    (∀ f ∈ A, ∀ g ∈ B, f x * g x = 0) ↔ vanishes A x ∨ vanishes B x := by
  classical
  constructor
  · intro h
    by_cases ha : vanishes A x
    · exact Or.inl ha
    · right
      intro g hg
      by_contra hgz
      apply ha
      intro f hf
      exact (mul_eq_zero.mp (h f hf g hg)).resolve_right hgz
  · rintro (ha | hb) f hf g hg
    · rw [ha f hf, zero_mul]
    · rw [hb g hg, mul_zero]

/-- The submodule of functions vanishing at the receiver. -/
def zeroAt (x : X) : Submodule R (X → R) where
  carrier := {f | f x = 0}
  zero_mem' := rfl
  add_mem' := by
    intro f g hf hg
    change f x = 0 at hf
    change g x = 0 at hg
    change f x + g x = 0
    rw [hf, hg, add_zero]
  smul_mem' := by
    intro c f hf
    change f x = 0 at hf
    change c * f x = 0
    rw [hf, mul_zero]

/-- Linear span is used only for the zero receiver, not as an attained set. -/
theorem span_zero_iff (S : Set (X → R)) (x : X) :
    vanishes (↑(Submodule.span R S) : Set (X → R)) x ↔ vanishes S x := by
  constructor
  · intro h f hf
    exact h f (Submodule.subset_span hf)
  · intro h f hf
    have hle : Submodule.span R S ≤ zeroAt (R := R) x := by
      apply Submodule.span_le.mpr
      intro g hg
      change g x = 0
      exact h g hg
    exact hle hf

theorem sup_zero_iff (U A : Submodule R (X → R)) (x : X) :
    vanishes (↑(U ⊔ A) : Set (X → R)) x ↔
      vanishes (↑U : Set (X → R)) x ∧ vanishes (↑A : Set (X → R)) x := by
  constructor
  · intro h
    exact ⟨fun f hf => h f ((show U ≤ U ⊔ A from le_sup_left) hf),
      fun f hf => h f ((show A ≤ U ⊔ A from le_sup_right) hf)⟩
  · intro h f hf
    have hU : U ≤ zeroAt (R := R) x := fun g hg => h.1 g hg
    have hA : A ≤ zeroAt (R := R) x := fun g hg => h.2 g hg
    exact (sup_le hU hA) hf

/-- Common equations are retained before acquiring the nonlinear product. -/
theorem shared_projection (V W U A B : Set (X → R)) (x : X)
    (hV : vanishes V x ↔ vanishes U x ∧ vanishes A x)
    (hW : vanishes W x ↔ vanishes U x ∧ vanishes B x) :
    (vanishes V x ∨ vanishes W x) ↔
      vanishes U x ∧ (∀ f ∈ A, ∀ g ∈ B, f x * g x = 0) := by
  rw [hV, hW, product_zero_iff]
  tauto

theorem shared_submodule_projection (U A B : Submodule R (X → R)) (x : X) :
    (vanishes (↑(U ⊔ A) : Set (X → R)) x ∨
      vanishes (↑(U ⊔ B) : Set (X → R)) x) ↔
    vanishes (↑U : Set (X → R)) x ∧
      (∀ f ∈ (↑A : Set (X → R)), ∀ g ∈ (↑B : Set (X → R)), f x * g x = 0) :=
  shared_projection _ _ _ _ _ x (sup_zero_iff U A x) (sup_zero_iff U B x)

/-- Actual two-branch existential projection, including empty systems. -/
def project (F : Set (List Bool → R)) : Set (List Bool → R) :=
  {h | ∃ f ∈ F, ∃ g ∈ F, h = fun w => f (false :: w) * g (true :: w)}

theorem project_correct (F : Set (List Bool → R)) (xs : List Bool) :
    vanishes (project F) xs ↔ ∃ b : Bool, vanishes F (b :: xs) := by
  classical
  constructor
  · intro h
    by_cases h0 : vanishes F (false :: xs)
    · exact ⟨false, h0⟩
    · refine ⟨true, ?_⟩
      intro g hg
      by_contra h1
      apply h0
      intro f hf
      have hp := h (fun w => f (false :: w) * g (true :: w)) ⟨f, hf, g, hg, rfl⟩
      exact (mul_eq_zero.mp hp).resolve_right h1
  · rintro ⟨b, hb⟩ p ⟨f, hf, g, hg, rfl⟩
    cases b
    · simp [hb f hf]
    · simp [hb g hg]

def projectN : ℕ → Set (List Bool → R) → Set (List Bool → R)
  | 0, F => F
  | n+1, F => projectN n (project F)

theorem projectN_correct (n : ℕ) (F : Set (List Bool → R)) (xs : List Bool) :
    vanishes (projectN n F) xs ↔
      ∃ pre : List Bool, pre.length = n ∧ vanishes F (pre ++ xs) := by
  induction n generalizing F with
  | zero =>
    constructor
    · intro h
      exact ⟨[], rfl, h⟩
    · rintro ⟨p, hp, h⟩
      cases p with
      | nil => exact h
      | cons a p => simp at hp
  | succ n ih =>
    change vanishes (projectN n (project F)) xs ↔ _
    rw [ih]
    constructor
    · rintro ⟨pre, hpre, h⟩
      obtain ⟨b, hb⟩ := (project_correct F (pre ++ xs)).mp h
      exact ⟨b :: pre, by simp [hpre], hb⟩
    · rintro ⟨pre, hpre, h⟩
      cases pre with
      | nil => simp at hpre
      | cons b pre =>
        exact ⟨pre, by simpa using hpre, (project_correct F (pre ++ xs)).mpr ⟨b, h⟩⟩

end Projection

section Executable

def listSet {R : Type*} (F : List (List Bool → R)) : Set (List Bool → R) := {f | f ∈ F}

def listProject {R : Type*} [Mul R] (F : List (List Bool → R)) : List (List Bool → R) :=
  F.flatMap fun f => F.map fun g => fun w => f (false :: w) * g (true :: w)

def listProjectN {R : Type*} [Mul R] : ℕ → List (List Bool → R) → List (List Bool → R)
  | 0, F => F
  | n+1, F => listProjectN n (listProject F)

theorem listProject_set {R : Type*} [CommRing R] [IsDomain R]
    (F : List (List Bool → R)) : listSet (listProject F) = project (listSet F) := by
  ext f
  simp [listSet, listProject, project, eq_comm]

theorem listProjectN_set {R : Type*} [CommRing R] [IsDomain R]
    (n : ℕ) (F : List (List Bool → R)) :
    listSet (listProjectN n F) = projectN n (listSet F) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    change listSet (listProjectN n (listProject F)) = projectN n (project (listSet F))
    rw [ih, listProject_set]

def decideProjection (n : ℕ) (F : List (List Bool → ZMod 2)) : Bool :=
  (listProjectN n F).all (fun f => decide (f [] = 0))

theorem decideProjection_correct (n : ℕ) (F : List (List Bool → ZMod 2)) :
    decideProjection n F = true ↔
      ∃ w : List Bool, w.length = n ∧ ∀ f ∈ F, f w = 0 := by
  have h := projectN_correct n (listSet F) []
  rw [← listProjectN_set] at h
  simpa [decideProjection, listSet, vanishes] using h

/-- Boolean interpolation, in the actual two-element field. -/
theorem interpolate (a b t : ZMod 2) :
    (if t = 0 then a else b) = a + t * (a + b) := by
  fin_cases a <;> fin_cases b <;> fin_cases t <;> decide

theorem bit_eq_of_add_eq_zero (a b : ZMod 2) : a + b = 0 → a = b := by
  intro h
  have hb : ∀ t : ZMod 2, t + t = 0 := by
    intro t
    fin_cases t <;> decide
  calc
    a = a + 0 := (add_zero a).symm
    _ = a + (b + b) := by rw [hb b]
    _ = (a + b) + b := (add_assoc a b b).symm
    _ = b := by rw [h, zero_add]

/-- An acquired functional pivot gives a unique lift. The premise is
    membership of the pivot among source consequences, not an oracle. -/
theorem functional_projection {Y : Type*} (F : Set (ZMod 2 × Y → ZMod 2))
    (h : Y → ZMod 2) (y : Y)
    (hp : ∀ b, vanishes F (b,y) → b + h y = 0) :
    (∃ b, vanishes F (b,y)) ↔ vanishes F (h y,y) := by
  constructor
  · rintro ⟨b, hb⟩
    have he := bit_eq_of_add_eq_zero b (h y) (hp b hb)
    simpa [he] using hb
  · intro hh
    exact ⟨h y, hh⟩

abbrev Literal := ℕ × Bool
abbrev CNF := List (List Literal)

def litTrue (w : List Bool) (l : Literal) : Bool :=
  (w[l.1]?.getD false) == l.2

def satisfies (F : CNF) (w : List Bool) : Prop :=
  ∀ c ∈ F, c.any (litTrue w) = true

def clauseFailure (c : List Literal) (w : List Bool) : ZMod 2 :=
  if c.any (litTrue w) = true then 0 else 1

def decideCNF (n : ℕ) (F : CNF) : Bool :=
  decideProjection n (F.map clauseFailure)

theorem decideCNF_correct (n : ℕ) (F : CNF) :
    decideCNF n F = true ↔ ∃ w : List Bool, w.length = n ∧ satisfies F w := by
  unfold decideCNF
  rw [decideProjection_correct]
  constructor
  · rintro ⟨w, hw, h⟩
    refine ⟨w, hw, ?_⟩
    intro c hc
    have he := h (clauseFailure c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
    by_cases ht : c.any (litTrue w) = true
    · exact ht
    · simp [clauseFailure, ht] at he
  · rintro ⟨w, hw, h⟩
    refine ⟨w, hw, ?_⟩
    intro f hf
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
    simp [clauseFailure, h c hc]

/-- Recursive multiplication of two coefficient DAG nodes at a common
Boolean variable. This is the exact ring law used by the ZDD backend. -/
theorem idempotent_product {S : Type*} [CommSemiring S]
    (x a b c d : S) (hx : x*x = x) :
    (a+x*b)*(c+x*d) = a*c+x*(a*d+b*c+b*d) := by
  calc
    (a+x*b)*(c+x*d) = a*c+x*(a*d+b*c)+(x*x)*(b*d) := by ring
    _ = a*c+x*(a*d+b*c+b*d) := by rw [hx]; ring

theorem shared_failure (u a b : ZMod 2) :
    (u+(1+u)*a)*(u+(1+u)*b) = u+(1+u)*a*b := by
  fin_cases u <;> fin_cases a <;> fin_cases b <;> decide

end Executable

/-! The actual complexity target. Finite stack alphabets and a fixed machine
are explicit, not a nonuniform circuit or arbitrary semantic decoder. The
machine encoding and Cook-Levin transfer are not asserted proved here. -/
namespace ComplexityTarget

abbrev Bits := List Bool
abbrev Language := Bits → Prop

def bitEncoding : Computability.FinEncoding Bits where
  Γ := Bool
  encode := id
  decode := some
  decode_encode _ := rfl
  ΓFin := inferInstance

def polyMap (f : Bits → Bits) : Prop :=
  ∃ M : Turing.TM2ComputableInPolyTime bitEncoding bitEncoding f,
    ∀ k : M.tm.K, Finite (M.tm.Γ k)

def polyDecider (f : Bits → Bool) : Prop :=
  ∃ M : Turing.TM2ComputableInPolyTime bitEncoding Computability.finEncodingBoolBool f,
    ∀ k : M.tm.K, Finite (M.tm.Γ k)

def ClassP : Set Language :=
  {L | ∃ f : Bits → Bool, polyDecider f ∧ ∀ w, L w ↔ f w = true}

def pair (x w : Bits) : Bits := List.replicate x.length true ++ [false] ++ x ++ w

def ClassNP : Set Language :=
  {L | ∃ v : Bits → Bool, polyDecider v ∧ ∃ p : Polynomial ℕ,
    ∀ x, L x ↔ ∃ w : Bits, w.length ≤ p.eval x.length ∧ v (pair x w) = true}

def P_eq_NP : Prop := ClassP = ClassNP
def P_ne_NP : Prop := ClassP ≠ ClassNP

def countCode (n : ℕ) : Bits := List.replicate n true ++ [false]
def literalCode (l : Literal) : Bits := l.2 :: countCode l.1
def clauseCode (c : List Literal) : Bits := countCode c.length ++ c.flatMap literalCode
def formulaCode (F : CNF) : Bits := countCode F.length ++ F.flatMap clauseCode

def validIndices (n : ℕ) (F : CNF) : Prop := ∀ c ∈ F, ∀ l ∈ c, l.1 < n

/-- A unary-index encoding with explicit variable count. Renumbering variables
makes this polynomially equivalent to the usual 3-SAT encoding; that
bit-level reduction has not yet been kernel-verified here. -/
def ThreeSAT : Language := fun w => ∃ (n : ℕ) (F : CNF),
  w = countCode n ++ formulaCode F ∧ validIndices n F ∧
  (∀ c ∈ F, c.length ≤ 3) ∧ ∃ a : Bits, a.length = n ∧ satisfies F a

def ReducesTo (L K : Language) : Prop :=
  ∃ r : Bits → Bits, polyMap r ∧ ∀ w, L w ↔ K (r w)

/-- Exact statement of the bridge: no Cook-Levin or machine-composition
    obligation is disguised as a proved fact. -/
theorem threeSAT_transfer
    (hPN : ClassP ⊆ ClassNP)
    (hComplete : ∀ L ∈ ClassNP, ReducesTo L ThreeSAT)
    (hComp : ∀ (r : Bits → Bits) (f : Bits → Bool),
      polyMap r → polyDecider f → polyDecider (fun w => f (r w)))
    (hSat : ThreeSAT ∈ ClassP) : P_eq_NP := by
  apply Set.Subset.antisymm hPN
  intro L hL
  obtain ⟨r, hr, hcorrect⟩ := hComplete L hL
  obtain ⟨f, hf, hspec⟩ := hSat
  exact ⟨fun w => f (r w), hComp r f hr hf,
    fun w => (hcorrect w).trans (hspec (r w))⟩

end ComplexityTarget

#print axioms product_zero_iff
#print axioms span_zero_iff
#print axioms sup_zero_iff
#print axioms shared_projection
#print axioms shared_submodule_projection
#print axioms project_correct
#print axioms projectN_correct
#print axioms decideProjection_correct
#print axioms interpolate
#print axioms idempotent_product
#print axioms shared_failure
#print axioms functional_projection
#print axioms decideCNF_correct
#print axioms ComplexityTarget.threeSAT_transfer

end SpectralCertificates.NonlinearBoundary
