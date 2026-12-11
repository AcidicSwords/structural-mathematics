import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic

/-!
Exact obstruction to directly implementing Boolean fanout by ordinary finite matching
gadgets.  `Matchable E S` means that the finite set `S` can be partitioned into
disjoint pairs related by the undirected edge relation `E`.

No exchange axiom is assumed: nested boundary exchange is derived from the
edge-pairing constructors.  This is an existence theorem, not a counting theorem.
-/

namespace MatchingFanout

open scoped symmDiff

universe u

variable {V : Type u} [DecidableEq V]

inductive Matchable (E : V → V → Prop) : Finset V → Prop
  | empty : Matchable E ∅
  | pair {a b : V} {S : Finset V} :
      a ≠ b → a ∉ S → b ∉ S → E a b → Matchable E S →
      Matchable E (insert a (insert b S))

variable {E : V → V → Prop}

private theorem toggle_pair_present {S : Finset V} {a b : V}
    (ha : a ∈ S) (hb : b ∈ S) : S ∆ {a, b} = (S.erase a).erase b := by
  ext z
  by_cases hza : z = a
  · subst z; simp [Finset.mem_symmDiff, ha]
  by_cases hzb : z = b
  · subst z; simp [Finset.mem_symmDiff, hb]
  simp [Finset.mem_symmDiff, hza, hzb]

private theorem toggle_pair_absent {S : Finset V} {a b : V}
    (ha : a ∉ S) (hb : b ∉ S) : S ∆ {a, b} = insert a (insert b S) := by
  ext z
  by_cases hza : z = a
  · subst z; simp [Finset.mem_symmDiff, ha]
  by_cases hzb : z = b
  · subst z; simp [Finset.mem_symmDiff, hb]
  simp [Finset.mem_symmDiff, hza, hzb]

theorem Matchable.partner (symm : ∀ {a b}, E a b → E b a)
    {S : Finset V} (h : Matchable E S) {a : V} (ha : a ∈ S) :
    ∃ b ∈ S, a ≠ b ∧ E a b ∧ Matchable E ((S.erase a).erase b) := by
  induction h with
  | empty => simp at ha
  | @pair x y S hxy hx hy hE hS ih =>
      by_cases hax : a = x
      · subst a
        refine ⟨y, by simp, hxy, hE, ?_⟩
        simpa [Finset.erase_insert, hxy, hx, hy] using hS
      by_cases hay : a = y
      · subst a
        refine ⟨x, by simp, Ne.symm hxy, symm hE, ?_⟩
        simpa [Finset.erase_insert, Finset.erase_insert_of_ne, hxy, Ne.symm hxy, hx, hy] using hS
      have haS : a ∈ S := by simpa [hax, hay] using ha
      obtain ⟨b, hbS, hab, habE, hrest⟩ := ih haS
      have hbx : b ≠ x := by aesop
      have hby : b ≠ y := by aesop
      refine ⟨b, by simp [hbS], hab, habE, ?_⟩
      have hpair : Matchable E (insert x (insert y ((S.erase a).erase b))) :=
        Matchable.pair hxy (by simp [hx]) (by simp [hy]) hE hrest
      simpa [Finset.erase_insert, Finset.erase_insert_of_ne, hax, hay, hbx, hby,
        Ne.symm hax, Ne.symm hay, Ne.symm hbx, Ne.symm hby] using hpair

/-! This is the nested case of symmetric exchange for matching boundary states.
The proof recursively follows the alternating path from the specified boundary
vertex, removing two vertices at each step. -/

set_option maxHeartbeats 1000000 in
theorem Matchable.nested_boundary_exchange (symm : ∀ {a b}, E a b → E b a)
    {S T : Finset V} (hT : T ⊆ S) (hA : Matchable E S)
    (hB : Matchable E (S \ T)) {a : V} (ha : a ∈ T) :
    ∃ b ∈ T, a ≠ b ∧ Matchable E ((S.erase a).erase b) := by
  induction S using Finset.strongInductionOn generalizing T a with
  | _ S ih =>
      obtain ⟨u, huS, hau, hauE, hA'⟩ := hA.partner symm (hT ha)
      by_cases huT : u ∈ T
      · exact ⟨u, huT, hau, hA'⟩
      have huB : u ∈ S \ T := by simp [huS, huT]
      obtain ⟨v, hvB, huv, huvE, hB'⟩ := hB.partner symm huB
      have hvS : v ∈ S := (Finset.mem_sdiff.mp hvB).1
      have hvT : v ∉ T := (Finset.mem_sdiff.mp hvB).2
      have hva : v ≠ a := by aesop
      let S' := (S.erase a).erase u
      let T' := insert v (T.erase a)
      have hsmall : S' ⊂ S := by
        constructor
        · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
        · intro h
          have := h (hT ha)
          simp [S'] at this
      have hT' : T' ⊆ S' := by
        intro z hz
        simp only [T', Finset.mem_insert, Finset.mem_erase] at hz
        simp only [S', Finset.mem_erase]
        rcases hz with rfl | ⟨hza, hzT⟩
        · exact ⟨Ne.symm huv, hva, hvS⟩
        · exact ⟨by aesop, hza, hT hzT⟩
      have hremaining : S' \ T' = ((S \ T).erase u).erase v := by
        ext z
        simp only [S', T', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        aesop
      have hB'' : Matchable E (S' \ T') := by rw [hremaining]; exact hB'
      obtain ⟨b, hbT', hvb, hC⟩ := ih S' hsmall hT' hA' hB'' (a := v) (by simp [T'])
      have hbT : b ∈ T := by
        simp only [T', Finset.mem_insert, Finset.mem_erase] at hbT'
        aesop
      have hab : a ≠ b := by
        simp only [T', Finset.mem_insert, Finset.mem_erase] at hbT'
        aesop
      have hub : u ≠ b := by aesop
      have hput : Matchable E (insert u (insert v ((S'.erase v).erase b))) :=
        Matchable.pair huv (by simp [S']) (by simp) huvE hC
      refine ⟨b, hbT, hab, ?_⟩
      have hfinish : insert u (insert v ((S'.erase v).erase b)) = (S.erase a).erase b := by
        ext z
        by_cases hzu : z = u
        · subst z
          simp [S', huS, Ne.symm hau, hub]
        by_cases hzv : z = v
        · subst z
          simp [S', hvS, hva, hvb]
        simp [S', hzu, hzv]
      rw [hfinish] at hput
      exact hput

/-- Any even-or-odd boundary of more than two ports with feasible empty and full
deletion also has a feasible strict intermediate deletion of exactly two ports. -/
theorem Matchable.two_port_deletion (symm : ∀ {a b}, E a b → E b a)
    {S T : Finset V} (hT : T ⊆ S) (hA : Matchable E S)
    (hB : Matchable E (S \ T)) (hcard : 2 < T.card) :
    ∃ D ⊆ T, D.card = 2 ∧ Matchable E (S \ D) := by
  have hnonempty : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hnonempty
  obtain ⟨b, hb, hab, hm⟩ := hA.nested_boundary_exchange symm hT hB ha
  refine ⟨{a, b}, ?_, by simp [hab], ?_⟩
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have heq : S \ {a, b} = (S.erase a).erase b := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_erase]
    tauto
  rwa [heq]

/-- Exact Boolean equality means that precisely the empty and full terminal
deletions are feasible.  Every internal vertex remains required. -/
def EqualityBoundary (E : V → V → Prop) (S T : Finset V) : Prop :=
  ∀ D ⊆ T, Matchable E (S \ D) ↔ D = ∅ ∨ D = T

theorem no_equality_boundary_of_two_lt_card
    (symm : ∀ {a b}, E a b → E b a) {S T : Finset V}
    (hT : T ⊆ S) (hcard : 2 < T.card) : ¬ EqualityBoundary E S T := by
  intro h
  have hA : Matchable E S := by
    simpa using (h ∅ (by simp)).mpr (Or.inl rfl)
  have hB : Matchable E (S \ T) := (h T (by rfl)).mpr (Or.inr rfl)
  obtain ⟨D, hD, hDcard, hM⟩ := hA.two_port_deletion symm hT hB hcard
  rcases (h D hD).mp hM with hempty | hfull
  · subst D
    simp at hDcard
  · subst D
    omega

/-- Four-port equality is parity-consistent but still cannot be represented by
an ordinary matching-existence gadget, regardless of its number of vertices. -/
theorem no_four_port_equality_boundary
    (symm : ∀ {a b}, E a b → E b a) {S T : Finset V}
    (hT : T ⊆ S) (hcard : T.card = 4) : ¬ EqualityBoundary E S T :=
  no_equality_boundary_of_two_lt_card symm hT (by omega)

/-! Full symmetric exchange.  The stronger conclusion updates both matchings.
Each recursive step removes two vertices from the first matching support. -/

set_option maxHeartbeats 2000000 in
private theorem Matchable.symmetric_exchange_left
    (symm : ∀ {a b}, E a b → E b a)
    {A B : Finset V} (hA : Matchable E A) (hB : Matchable E B)
    {a : V} (haA : a ∈ A) (haB : a ∉ B) :
    ∃ b ∈ A ∆ B, a ≠ b ∧ Matchable E (A ∆ {a, b}) ∧
      Matchable E (B ∆ {a, b}) := by
  induction A using Finset.strongInductionOn generalizing B a with
  | _ A ih =>
      obtain ⟨u, huA, hau, hauE, hA'⟩ := hA.partner symm haA
      by_cases huB : u ∈ B
      · obtain ⟨v, hvB, huv, huvE, hB'⟩ := hB.partner symm huB
        have hva : v ≠ a := by aesop
        by_cases hvA : v ∈ A
        · let A' := (A.erase a).erase u
          let B' := (B.erase u).erase v
          have hsmall : A' ⊂ A := by
            constructor
            · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
            · intro h
              have := h haA
              simp [A'] at this
          have hvA' : v ∈ A' := by simp [A', hva, Ne.symm huv, hvA]
          have hvB' : v ∉ B' := by simp [B']
          obtain ⟨b, hb, hvb, hC, hD⟩ := ih A' hsmall hA' hB' hvA' hvB'
          have hba : b ≠ a := by
            intro h
            subst b
            simp [A', Finset.mem_symmDiff, haB] at hb
          have hbu : b ≠ u := by
            intro h
            subst b
            simp [A', Finset.mem_symmDiff] at hb
          have hbOld : b ∈ A ∆ B := by
            simpa [A', B', Finset.mem_symmDiff, hba, hbu, Ne.symm hvb] using hb
          have huC : u ∉ A' ∆ {v, b} := by
            simp [A', Finset.mem_symmDiff, huv, Ne.symm hbu]
          have hvC : v ∉ A' ∆ {v, b} := by
            simp [Finset.mem_symmDiff, hvA']
          have haD : a ∉ B' ∆ {v, b} := by
            simp [B', Finset.mem_symmDiff, haB, Ne.symm hva, Ne.symm hba]
          have huD : u ∉ B' ∆ {v, b} := by
            simp [B', Finset.mem_symmDiff, huv, Ne.symm hbu]
          have hCput : Matchable E (insert u (insert v (A' ∆ {v, b}))) :=
            Matchable.pair huv huC hvC huvE hC
          have hDput : Matchable E (insert a (insert u (B' ∆ {v, b}))) :=
            Matchable.pair hau haD huD hauE hD
          have hCeq : insert u (insert v (A' ∆ {v, b})) = A ∆ {a, b} := by
            ext z
            by_cases hza : z = a
            · subst z
              simp [A', Finset.mem_symmDiff, haA, hau, Ne.symm hva, Ne.symm hba]
            by_cases hzu : z = u
            · subst z
              simp [A', Finset.mem_symmDiff, huA, Ne.symm hau, Ne.symm hbu]
            by_cases hzv : z = v
            · subst z
              simp [A', Finset.mem_symmDiff, hvA, hva, hvb]
            simp [A', Finset.mem_symmDiff, hza, hzu, hzv]
          have hDeq : insert a (insert u (B' ∆ {v, b})) = B ∆ {a, b} := by
            ext z
            by_cases hza : z = a
            · subst z
              simp [B', Finset.mem_symmDiff, haB]
            by_cases hzu : z = u
            · subst z
              simp [B', Finset.mem_symmDiff, huB, Ne.symm hau, Ne.symm hbu]
            by_cases hzv : z = v
            · subst z
              simp [B', Finset.mem_symmDiff, hvB, hva, Ne.symm huv, hvb]
            simp [B', Finset.mem_symmDiff, hza, hzu, hzv]
          rw [hCeq] at hCput
          rw [hDeq] at hDput
          exact ⟨b, hbOld, Ne.symm hba, hCput, hDput⟩
        · have huA' : u ∉ (A.erase a).erase u := by simp
          have hvA' : v ∉ (A.erase a).erase u := by simp [hvA]
          have haB' : a ∉ (B.erase u).erase v := by simp [haB]
          have huB' : u ∉ (B.erase u).erase v := by simp
          have hC : Matchable E (insert u (insert v ((A.erase a).erase u))) :=
            Matchable.pair huv huA' hvA' huvE hA'
          have hD : Matchable E (insert a (insert u ((B.erase u).erase v))) :=
            Matchable.pair hau haB' huB' hauE hB'
          have hCeq : insert u (insert v ((A.erase a).erase u)) = A ∆ {a, v} := by
            ext z
            by_cases hza : z = a
            · subst z
              simp [Finset.mem_symmDiff, haA, hau, Ne.symm hva]
            by_cases hzu : z = u
            · subst z
              simp [Finset.mem_symmDiff, huA, Ne.symm hau, huv]
            by_cases hzv : z = v
            · subst z
              simp [Finset.mem_symmDiff, hvA]
            simp [Finset.mem_symmDiff, hza, hzu, hzv]
          have hDeq : insert a (insert u ((B.erase u).erase v)) = B ∆ {a, v} := by
            ext z
            by_cases hza : z = a
            · subst z
              simp [Finset.mem_symmDiff, haB]
            by_cases hzu : z = u
            · subst z
              simp [Finset.mem_symmDiff, huB, Ne.symm hau, huv]
            by_cases hzv : z = v
            · subst z
              simp [Finset.mem_symmDiff, hvB, hva, Ne.symm huv]
            simp [Finset.mem_symmDiff, hza, hzu, hzv]
          rw [hCeq] at hC
          rw [hDeq] at hD
          exact ⟨v, Finset.mem_symmDiff.mpr (Or.inr ⟨hvB, hvA⟩),
            Ne.symm hva, hC, hD⟩
      · refine ⟨u, Finset.mem_symmDiff.mpr (Or.inl ⟨huA, huB⟩), hau, ?_, ?_⟩
        · rwa [toggle_pair_present haA huA]
        · rw [toggle_pair_absent haB huB]
          exact Matchable.pair hau haB huB hauE hB

/-- Feasible supports of ordinary finite graph matchings satisfy simultaneous
symmetric exchange.  Both witnesses are constructed by alternating-path flips. -/
theorem Matchable.symmetric_exchange
    (symm : ∀ {a b}, E a b → E b a)
    {A B : Finset V} (hA : Matchable E A) (hB : Matchable E B)
    {a : V} (ha : a ∈ A ∆ B) :
    ∃ b ∈ A ∆ B, a ≠ b ∧ Matchable E (A ∆ {a, b}) ∧
      Matchable E (B ∆ {a, b}) := by
  rcases Finset.mem_symmDiff.mp ha with ⟨haA, haB⟩ | ⟨haB, haA⟩
  · exact hA.symmetric_exchange_left symm hB haA haB
  · obtain ⟨b, hb, hab, hB', hA'⟩ := hB.symmetric_exchange_left symm hA haB haA
    exact ⟨b, by simpa [symmDiff_comm] using hb, hab, hA', hB'⟩

private theorem complement_difference {S D₁ D₂ : Finset V}
    (h₁ : D₁ ⊆ S) (h₂ : D₂ ⊆ S) :
    (S \ D₁) ∆ (S \ D₂) = D₁ ∆ D₂ := by
  ext z
  by_cases hz : z ∈ S
  · simp only [Finset.mem_symmDiff, Finset.mem_sdiff, hz, true_and]
    tauto
  · have hz₁ : z ∉ D₁ := fun h ↦ hz (h₁ h)
    have hz₂ : z ∉ D₂ := fun h ↦ hz (h₂ h)
    simp [Finset.mem_symmDiff, hz, hz₁, hz₂]

private theorem complement_toggle {S D P : Finset V} (hP : P ⊆ S) :
    (S \ D) ∆ P = S \ (D ∆ P) := by
  ext z
  by_cases hz : z ∈ S
  · simp only [Finset.mem_symmDiff, Finset.mem_sdiff, hz, true_and]
    tauto
  · have hzP : z ∉ P := fun h ↦ hz (hP h)
    simp [Finset.mem_symmDiff, hz, hzP]

/-- Direct boundary-deletion semantics obey symmetric exchange for every pair
of feasible boundary states, even if neither is a subset of the other. -/
theorem boundary_symmetric_exchange
    (symm : ∀ {a b}, E a b → E b a)
    {S D₁ D₂ : Finset V} (h₁ : D₁ ⊆ S) (h₂ : D₂ ⊆ S)
    (hM₁ : Matchable E (S \ D₁)) (hM₂ : Matchable E (S \ D₂))
    {a : V} (ha : a ∈ D₁ ∆ D₂) :
    ∃ b ∈ D₁ ∆ D₂, a ≠ b ∧
      Matchable E (S \ (D₁ ∆ {a, b})) ∧
      Matchable E (S \ (D₂ ∆ {a, b})) := by
  have hdiff := complement_difference h₁ h₂
  have ha' : a ∈ (S \ D₁) ∆ (S \ D₂) := by rwa [hdiff]
  obtain ⟨b, hb, hab, hN₁, hN₂⟩ := hM₁.symmetric_exchange symm hM₂ ha'
  have hb' : b ∈ D₁ ∆ D₂ := by rwa [hdiff] at hb
  have hsub : D₁ ∆ D₂ ⊆ S := (Finset.symmDiff_subset_union).trans (Finset.union_subset h₁ h₂)
  have hpair : ({a, b} : Finset V) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hsub ha
    · exact hsub hb'
  rw [complement_toggle hpair] at hN₁ hN₂
  exact ⟨b, hb', hab, hN₁, hN₂⟩

/-- Equality after independently complementing any subset `P` of the boundary
bits has exactly the two antipodal states `P` and `T \ P`. -/
def AntipodalBoundary (E : V → V → Prop) (S T P : Finset V) : Prop :=
  ∀ D ⊆ T, Matchable E (S \ D) ↔ D = P ∨ D = T \ P

theorem no_antipodal_boundary_of_two_lt_card
    (symm : ∀ {a b}, E a b → E b a) {S T P : Finset V}
    (hT : T ⊆ S) (hP : P ⊆ T) (hcard : 2 < T.card) :
    ¬ AntipodalBoundary E S T P := by
  intro h
  have hP' : P ⊆ S := hP.trans hT
  have hC : T \ P ⊆ T := Finset.sdiff_subset
  have hM₁ : Matchable E (S \ P) := (h P hP).mpr (Or.inl rfl)
  have hM₂ : Matchable E (S \ (T \ P)) := (h (T \ P) hC).mpr (Or.inr rfl)
  have hdiff : P ∆ (T \ P) = T := by
    ext z
    by_cases hzP : z ∈ P
    · simp [hzP, hP hzP]
    · simp [hzP]
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  obtain ⟨b, hb, hab, hN, _⟩ := boundary_symmetric_exchange symm hP'
    (hC.trans hT) hM₁ hM₂ (a := a) (by rwa [hdiff])
  have hbT : b ∈ T := by rwa [hdiff] at hb
  have hpair : ({a, b} : Finset V) ⊆ T := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hnew : P ∆ {a, b} ⊆ T :=
    Finset.symmDiff_subset_union.trans (Finset.union_subset hP hpair)
  rcases (h (P ∆ {a, b}) hnew).mp hN with heq | heq
  · have hmem := Finset.ext_iff.mp heq a
    simp only [Finset.mem_symmDiff, Finset.mem_insert, true_or, not_true_eq_false,
      and_false, true_and, false_or] at hmem
    tauto
  · have hnotsubset : ¬ T ⊆ ({a, b} : Finset V) := by
      intro hsub
      have hle := Finset.card_le_card hsub
      have hpaircard : ({a, b} : Finset V).card = 2 := by simp [hab]
      omega
    obtain ⟨c, hcT, hcPair⟩ := Finset.not_subset.mp hnotsubset
    have hmem := Finset.ext_iff.mp heq c
    simp only [Finset.mem_symmDiff, hcPair, not_false_eq_true, and_true,
      false_and, or_false, Finset.mem_sdiff, hcT, true_and] at hmem
    tauto

end MatchingFanout
