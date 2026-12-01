import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Sign

/-!
# Full Arbitrary-n Directed Matrix-Tree Theorem

Proves the **Directed Matrix-Tree Theorem for arbitrary `n : ℕ`** over ANY
commutative ring `R` via the sign-reversing cycle involution on `(σ, f)` pairs:

  `(laplacian a κ).det = ∑ f ∈ Finset.univ.filter (fun f => NoSelfLoop f ∧ IsArborescence f), exitWeight a κ f`

Key components:
1. `acyclic_only_id_compatible`: Every sink-rooted arborescence admits only `σ = 1`.
2. `cycle_parity_flip` & `cycle_sign_mul_neg_one_pow`: For any `IsCycle γ`,
   `(Equiv.Perm.sign γ : ℤ) * (-1)^γ.support.card = -1`.
3. `innerSum_eq_one_of_arborescence` & `innerSum_eq_zero_of_not_arborescence`:
   For any `NoSelfLoop f`, the signed compatibility sum equals `1` if `f` is an
   arborescence and `0` otherwise (via explicit fixed-point-free cycle involution `Φ`).
4. `directed_matrix_tree`: Full arbitrary-`n` Directed Matrix-Tree identity over any `CommRing R`.
5. `arborescence_weight_nonneg` & `directed_matrix_tree_nonneg`: Positivity of `det A`.
-/

open scoped BigOperators

namespace SingularStructure

/-- An exit map assigns each non-sink state either `none` (kill/sink) or `some j`. -/
abbrev ExitMap (n : ℕ) := Fin n → Option (Fin n)

/-- No state has a self-loop `f i = some i`. -/
def NoSelfLoop {n : ℕ} (f : ExitMap n) : Prop :=
  ∀ i : Fin n, f i ≠ some i

instance {n : ℕ} (f : ExitMap n) : Decidable (NoSelfLoop f) := by
  unfold NoSelfLoop; infer_instance

/-- One transition step on `Option (Fin n)` where `none` (the sink) is absorbing. -/
def exitStep {n : ℕ} (f : ExitMap n) : Option (Fin n) → Option (Fin n)
  | none => none
  | some i => f i

/-- `f` is a sink-rooted spanning arborescence if every state reaches `none`. -/
def IsArborescence {n : ℕ} (f : ExitMap n) : Prop :=
  ∀ i : Fin n, ∃ k : ℕ, (exitStep f)^[k] (some i) = none

/-- A permutation `σ` is compatible with `f` if every moved vertex follows `f`. -/
def Compatible {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : ExitMap n) : Prop :=
  ∀ i : Fin n, σ i = i ∨ f i = some (σ i)

instance {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : ExitMap n) : Decidable (Compatible σ f) := by
  unfold Compatible; infer_instance

/-- **Acyclic Uniqueness Lemma:** The only permutation compatible with a
    sink-rooted spanning arborescence is the identity `1`. -/
theorem acyclic_only_id_compatible {n : ℕ} {f : ExitMap n} (hf : IsArborescence f)
    {σ : Equiv.Perm (Fin n)} (hcomp : Compatible σ f) : σ = 1 := by
  ext i
  obtain ⟨k, hk⟩ := hf i
  revert i
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro i hk
    cases k with
    | zero =>
      simp only [Function.iterate_zero, id_eq] at hk
      exact Option.noConfusion hk
    | succ m =>
      rw [Function.iterate_succ_apply] at hk
      change (exitStep f)^[m] (f i) = none at hk
      rcases hcomp i with hfix | hfollow
      · exact hfix
      · rw [hfollow] at hk
        have hstep : σ (σ i) = σ i := ih m (Nat.lt_succ_self m) (σ i) hk
        exact σ.injective hstep

/-- **Cycle Sign-Reversing Factor:** `(-1)^(ℓ - 1) * (-1)^ℓ = -1` for `ℓ ≥ 1`. -/
theorem cycle_parity_flip (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ((-1 : ℤ) ^ (ℓ - 1)) * ((-1 : ℤ) ^ ℓ) = -1 := by
  rw [← pow_add]
  have hodd : ℓ - 1 + ℓ = 2 * (ℓ - 1) + 1 := by omega
  rw [hodd, pow_succ, pow_mul]
  norm_num

/-- **Cycle Sign Multiplication Identity:** For any cycle `γ`,
    `(sign γ : ℤ) * (-1)^|support γ| = -1`. -/
theorem cycle_sign_mul_neg_one_pow {n : ℕ} {γ : Equiv.Perm (Fin n)} (hγ : γ.IsCycle) :
    (Equiv.Perm.sign γ : ℤ) * (-1 : ℤ) ^ γ.support.card = -1 := by
  have hsign : Equiv.Perm.sign γ = -(-1) ^ γ.support.card := hγ.sign
  have hcast : (Equiv.Perm.sign γ : ℤ) = -((-1 : ℤ) ^ γ.support.card) := by
    rw [hsign]
    simp
  rw [hcast, neg_mul, ← mul_pow]
  norm_num

section InnerSignCancellation

/-- Signed compatibility weight of permutation `σ`. -/
def permWeight {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℤ :=
  (Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ σ.support.card

/-- Inner signed sum over all permutations compatible with exit map `f`. -/
def innerSum {n : ℕ} (f : ExitMap n) : ℤ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => Compatible σ f), permWeight σ

theorem innerSum_eq_one_of_arborescence {n : ℕ} {f : ExitMap n} (hf : IsArborescence f) :
    innerSum f = 1 := by
  unfold innerSum
  have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => Compatible σ f) = {1} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨acyclic_only_id_compatible hf, fun h => by subst h; intro i; left; rfl⟩
  rw [hfilt, Finset.sum_singleton]
  simp [permWeight]

/-- **Cycle Extraction Lemma:** Every `NoSelfLoop` exit map that fails to be an
    arborescence contains a directed cycle `γ : Equiv.Perm (Fin n)` with `γ.IsCycle`
    and `∀ x ∈ γ.support, f x = some (γ x)`. -/
theorem exists_cycle_of_not_arborescence {n : ℕ} {f : ExitMap n}
    (hnsl : NoSelfLoop f) (hnot : ¬ IsArborescence f) :
    ∃ γ : Equiv.Perm (Fin n), γ.IsCycle ∧ ∀ x ∈ γ.support, f x = some (γ x) := by
  classical
  unfold IsArborescence at hnot
  push_neg at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  have horb_ex : ∀ k : ℕ, ∃ v : Fin n, (exitStep f)^[k] (some i₀) = some v := by
    intro k
    cases h : (exitStep f)^[k] (some i₀) with
    | none => exact False.elim (hi₀ k h)
    | some v => exact ⟨v, rfl⟩
  let orb : ℕ → Fin n := fun k => (horb_ex k).choose
  have horb : ∀ k : ℕ, (exitStep f)^[k] (some i₀) = some (orb k) :=
    fun k => (horb_ex k).choose_spec
  have hstep : ∀ k : ℕ, f (orb k) = some (orb (k + 1)) := by
    intro k
    have h1 := horb (k + 1)
    rw [Function.iterate_succ_apply', horb k] at h1
    exact h1
  obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite orb
  have hpair : ∃ a₀ d, 0 < d ∧ orb (a₀ + d) = orb a₀ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨a, b - a, Nat.sub_pos_of_lt hlt, by rw [Nat.add_sub_of_le (le_of_lt hlt)]; exact hab.symm⟩
    · exact ⟨b, a - b, Nat.sub_pos_of_lt hgt, by rw [Nat.add_sub_of_le (le_of_lt hgt)]; exact hab⟩
  obtain ⟨a₀, hex_d⟩ := hpair
  let ℓ : ℕ := Nat.find hex_d
  have hℓ_spec : 0 < ℓ ∧ orb (a₀ + ℓ) = orb a₀ := Nat.find_spec hex_d
  have hℓ_pos : 0 < ℓ := hℓ_spec.1
  have hℓ_eq : orb (a₀ + ℓ) = orb a₀ := hℓ_spec.2
  have hℓ_min : ∀ d, 0 < d → d < ℓ → orb (a₀ + d) ≠ orb a₀ := by
    intro d hd hlt heq
    exact Nat.find_min hex_d hlt ⟨hd, heq⟩
  have horb_shift : ∀ m k, orb (a₀ + m) = orb (a₀ + k) → ∀ s, orb (a₀ + m + s) = orb (a₀ + k + s) := by
    intro m k hmk s
    induction s with
    | zero => simpa using hmk
    | succ r ih =>
      have h1 := hstep (a₀ + m + r)
      have h2 := hstep (a₀ + k + r)
      rw [ih] at h1
      have h3 : some (orb (a₀ + m + r + 1)) = some (orb (a₀ + k + r + 1)) := h1.symm.trans h2
      simpa [Nat.add_assoc] using Option.some.inj h3
  have horb_mod : ∀ t, orb (a₀ + t) = orb (a₀ + t % ℓ) := by
    intro t
    have hdiv : ∀ q, orb (a₀ + q * ℓ) = orb a₀ := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        have h1 := horb_shift (q * ℓ) 0 (by simpa using ih) ℓ
        simpa [Nat.succ_mul, Nat.add_assoc, hℓ_eq] using h1
    have h1 := horb_shift (t / ℓ * ℓ) 0 (by simpa using hdiv (t / ℓ)) (t % ℓ)
    have hsum : a₀ + t / ℓ * ℓ + t % ℓ = a₀ + t := by
      have := Nat.div_add_mod t ℓ
      omega
    rw [hsum] at h1
    simpa [Nat.add_zero] using h1
  have hinj : ∀ r₁ r₂, r₁ < ℓ → r₂ < ℓ → orb (a₀ + r₁) = orb (a₀ + r₂) → r₁ = r₂ := by
    intro r₁ r₂ hr₁ hr₂ heq
    by_contra hne_r
    rcases lt_or_gt_of_ne hne_r with hlt | hgt
    · have h1 := horb_shift r₁ r₂ heq (ℓ - r₂)
      have hs2 : a₀ + r₂ + (ℓ - r₂) = a₀ + ℓ := by omega
      have hs1 : a₀ + r₁ + (ℓ - r₂) = a₀ + (ℓ - (r₂ - r₁)) := by omega
      rw [hs1, hs2, hℓ_eq] at h1
      exact hℓ_min (ℓ - (r₂ - r₁)) (by omega) (by omega) h1
    · have h1 := horb_shift r₂ r₁ heq.symm (ℓ - r₁)
      have hs2 : a₀ + r₁ + (ℓ - r₁) = a₀ + ℓ := by omega
      have hs1 : a₀ + r₂ + (ℓ - r₁) = a₀ + (ℓ - (r₁ - r₂)) := by omega
      rw [hs1, hs2, hℓ_eq] at h1
      exact hℓ_min (ℓ - (r₁ - r₂)) (by omega) (by omega) h1
  have hℓ_ge2 : 2 ≤ ℓ := by
    by_contra hlt2
    have hℓ1 : ℓ = 1 := by omega
    rw [hℓ1] at hℓ_eq
    have hs := hstep a₀
    rw [hℓ_eq] at hs
    exact hnsl (orb a₀) hs
  let C : Finset (Fin n) := (Finset.range ℓ).image (fun r => orb (a₀ + r))
  have hC_mem : ∀ x, x ∈ C ↔ ∃ r < ℓ, orb (a₀ + r) = x := by
    intro x; simp [C]
  -- Define forward and backward maps on C (identity outside C)
  let fwd : Fin n → Fin n := fun x =>
    if hx : x ∈ C then orb (a₀ + (((hC_mem x).mp hx).choose + 1) % ℓ) else x
  let bwd : Fin n → Fin n := fun x =>
    if hx : x ∈ C then orb (a₀ + (((hC_mem x).mp hx).choose + ℓ - 1) % ℓ) else x
  have hfwd_orb : ∀ r, r < ℓ → fwd (orb (a₀ + r)) = orb (a₀ + (r + 1) % ℓ) := by
    intro r hr
    have hx : orb (a₀ + r) ∈ C := (hC_mem _).mpr ⟨r, hr, rfl⟩
    simp only [fwd, dif_pos hx]
    have hch := ((hC_mem (orb (a₀ + r))).mp hx).choose_spec
    have heq_r : ((hC_mem (orb (a₀ + r))).mp hx).choose = r := hinj _ _ hch.1 hr hch.2
    rw [heq_r]
  have hbwd_orb : ∀ r, r < ℓ → bwd (orb (a₀ + r)) = orb (a₀ + (r + ℓ - 1) % ℓ) := by
    intro r hr
    have hx : orb (a₀ + r) ∈ C := (hC_mem _).mpr ⟨r, hr, rfl⟩
    simp only [bwd, dif_pos hx]
    have hch := ((hC_mem (orb (a₀ + r))).mp hx).choose_spec
    have heq_r : ((hC_mem (orb (a₀ + r))).mp hx).choose = r := hinj _ _ hch.1 hr hch.2
    rw [heq_r]
  have hleft : Function.LeftInverse bwd fwd := by
    intro x
    by_cases hx : x ∈ C
    · obtain ⟨r, hr, rfl⟩ := (hC_mem x).mp hx
      rw [hfwd_orb r hr, hbwd_orb _ (Nat.mod_lt _ hℓ_pos)]
      have hmod : ((r + 1) % ℓ + ℓ - 1) % ℓ = r := by
        have h1 : (r + 1) % ℓ + ℓ - 1 = (r + 1) % ℓ + (ℓ - 1) := by omega
        rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h2 : r + 1 + (ℓ - 1) = r + ℓ := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
      rw [hmod]
    · simp [fwd, bwd, hx]
  have hright : Function.RightInverse bwd fwd := by
    intro x
    by_cases hx : x ∈ C
    · obtain ⟨r, hr, rfl⟩ := (hC_mem x).mp hx
      rw [hbwd_orb r hr, hfwd_orb _ (Nat.mod_lt _ hℓ_pos)]
      have hmod : ((r + ℓ - 1) % ℓ + 1) % ℓ = r := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h2 : r + ℓ - 1 + 1 = r + ℓ := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
      rw [hmod]
    · simp [fwd, bwd, hx]
  let γ : Equiv.Perm (Fin n) := ⟨fwd, bwd, hleft, hright⟩
  have hγ_orb : ∀ r, r < ℓ → γ (orb (a₀ + r)) = orb (a₀ + (r + 1) % ℓ) := hfwd_orb
  have hγ_out : ∀ x, x ∉ C → γ x = x := fun x hx => by simp [γ, fwd, hx]
  have hγ_moved : ∀ x, γ x ≠ x ↔ x ∈ C := by
    intro x
    constructor
    · intro hne_x; by_contra hnotC; exact hne_x (hγ_out x hnotC)
    · intro hxC
      obtain ⟨r, hr, rfl⟩ := (hC_mem x).mp hxC
      rw [hγ_orb r hr]
      intro heq
      have hrm := hinj ((r + 1) % ℓ) r (Nat.mod_lt _ hℓ_pos) hr heq
      by_cases hlt : r + 1 < ℓ
      · rw [Nat.mod_eq_of_lt hlt] at hrm; omega
      · have hr1 : r + 1 = ℓ := by omega
        rw [hr1, Nat.mod_self] at hrm; omega
  have hγ_iter : ∀ k, (γ^[k]) (orb a₀) = orb (a₀ + k % ℓ) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, hγ_orb _ (Nat.mod_lt _ hℓ_pos)]
      have hmod : (m % ℓ + 1) % ℓ = (m + 1) % ℓ := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hmod]
  refine ⟨γ, ?_, ?_⟩
  · refine ⟨orb a₀, (hγ_moved (orb a₀)).mpr ((hC_mem _).mpr ⟨0, hℓ_pos, by simp⟩), ?_⟩
    intro y hy
    obtain ⟨r, hr, rfl⟩ := (hC_mem y).mp ((hγ_moved y).mp hy)
    refine ⟨r, ?_⟩
    simpa [Nat.mod_eq_of_lt hr] using hγ_iter r
  · intro x hx
    have hxC : x ∈ C := (hγ_moved x).mp (Equiv.Perm.mem_support.mp hx)
    obtain ⟨r, hr, rfl⟩ := (hC_mem x).mp hxC
    rw [hγ_orb r hr, hstep (a₀ + r)]
    congr 1
    simpa [Nat.add_assoc] using horb_mod (r + 1)

/-- **Cycle Rigidity Lemma:** If `γ` is a cycle following `f` on its support and
    `σ` is compatible with `f`, then on `γ.support`, `σ` is EITHER the identity
    OR agrees identically with `γ`. -/
theorem cycle_rigidity {n : ℕ} {f : ExitMap n} {γ σ : Equiv.Perm (Fin n)}
    (hγ : γ.IsCycle) (hγf : ∀ x ∈ γ.support, f x = some (γ x))
    (hcomp : Compatible σ f) :
    (∀ x ∈ γ.support, σ x = x) ∨ (∀ x ∈ γ.support, σ x = γ x) := by
  by_cases hall : ∀ x ∈ γ.support, σ x = x
  · exact Or.inl hall
  · right
    push_neg at hall
    obtain ⟨x₀, hx₀, hσx₀⟩ := hall
    have hstep_ag : ∀ u ∈ γ.support, σ u = γ u → σ (γ u) = γ (γ u) := by
      intro u hu hσu
      have hγu_supp : γ u ∈ γ.support := Equiv.Perm.mem_support.mpr (by
        intro h; exact (Equiv.Perm.mem_support.mp hu) (γ.injective h))
      have hne_fix : σ (γ u) ≠ γ u := by
        intro hfix
        have heq : γ u = u := σ.injective (hfix.trans hσu.symm)
        exact (Equiv.Perm.mem_support.mp hu) heq
      rcases hcomp (γ u) with hfix | hfol
      · exact False.elim (hne_fix hfix)
      · rw [hγf (γ u) hγu_supp] at hfol
        exact (Option.some.inj hfol).symm
    have hx₀_ag : σ x₀ = γ x₀ := by
      rcases hcomp x₀ with hfix | hfol
      · exact False.elim (hσx₀ hfix)
      · rw [hγf x₀ hx₀] at hfol
        exact (Option.some.inj hfol).symm
    have hpow : ∀ k : ℕ, (γ^[k]) x₀ ∈ γ.support ∧ σ ((γ^[k]) x₀) = γ ((γ^[k]) x₀) := by
      intro k
      induction k with
      | zero => simpa using ⟨hx₀, hx₀_ag⟩
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        have hm_supp : γ ((γ^[m]) x₀) ∈ γ.support := Equiv.Perm.mem_support.mpr (by
          intro h; exact (Equiv.Perm.mem_support.mp ih.1) (γ.injective h))
        exact ⟨hm_supp, hstep_ag _ ih.1 ih.2⟩
    intro y hy
    have hsame : γ.SameCycle x₀ y := hγ.sameCycle (Equiv.Perm.mem_support.mp hx₀) (Equiv.Perm.mem_support.mp hy)
    obtain ⟨k, rfl⟩ := hsame.exists_nat_eq
    exact (hpow k).2

/-- **Sign-Reversing Cycle Involution Theorem:** For every `NoSelfLoop f` that is
    not an arborescence, `innerSum f = 0`. -/
theorem innerSum_eq_zero_of_not_arborescence {n : ℕ} {f : ExitMap n}
    (hnsl : NoSelfLoop f) (hnot : ¬ IsArborescence f) :
    innerSum f = 0 := by
  classical
  obtain ⟨γ, hγ, hγf⟩ := exists_cycle_of_not_arborescence hnsl hnot
  let S := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => Compatible σ f)
  let Φ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun σ =>
    if ∀ x ∈ γ.support, σ x = x then γ * σ else γ⁻¹ * σ
  have hmaps_C : ∀ σ ∈ S, ∀ x, x ∈ γ.support ↔ σ x ∈ γ.support := by
    intro σ hσ x
    have hcomp : Compatible σ f := (Finset.mem_filter.mp hσ).2
    rcases cycle_rigidity hγ hγf hcomp with hfix | hag
    · constructor
      · intro hx; rw [hfix x hx]; exact hx
      · intro hσx
        have : σ (σ x) = σ x := hfix (σ x) hσx
        have hx_eq : σ x = x := σ.injective this
        rwa [← hx_eq]
    · constructor
      · intro hx; rw [hag x hx]
        exact Equiv.Perm.mem_support.mpr fun h => (Equiv.Perm.mem_support.mp hx) (γ.injective h)
      · intro hσx
        have hinv_mem : γ⁻¹ (σ x) ∈ γ.support := Equiv.Perm.mem_support.mpr fun h =>
          (Equiv.Perm.mem_support.mp hσx) (by simpa using congrArg γ h)
        have : σ (γ⁻¹ (σ x)) = γ (γ⁻¹ (σ x)) := hag _ hinv_mem
        rw [Equiv.Perm.apply_inv_self] at this
        have hx_eq : γ⁻¹ (σ x) = x := σ.injective this
        rwa [← hx_eq]
  have hΦ_mem : ∀ σ ∈ S, Φ σ ∈ S := by
    intro σ hσ
    have hcomp : Compatible σ f := (Finset.mem_filter.mp hσ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases hfix : ∀ x ∈ γ.support, σ x = x
    · simp only [Φ, if_pos hfix]
      intro i
      by_cases hi : i ∈ γ.support
      · right; simp [hfix i hi, hγf i hi]
      · have hσi : σ i ∉ γ.support := mt (hmaps_C σ hσ i).mpr hi
        have hγσi : γ (σ i) = σ i := by
          by_contra hne; exact hσi (Equiv.Perm.mem_support.mpr hne)
        simpa [Equiv.Perm.mul_apply, hγσi] using hcomp i
    · simp only [Φ, if_neg hfix]
      have hag : ∀ x ∈ γ.support, σ x = γ x :=
        (cycle_rigidity hγ hγf hcomp).resolve_left hfix
      intro i
      by_cases hi : i ∈ γ.support
      · left; simp [Equiv.Perm.mul_apply, hag i hi]
      · have hσi : σ i ∉ γ.support := mt (hmaps_C σ hσ i).mpr hi
        have hγi : γ⁻¹ (σ i) = σ i := by
          by_contra hne
          have : γ (γ⁻¹ (σ i)) ≠ γ⁻¹ (σ i) := by
            intro h; exact hne (by simpa using h.symm)
          have hmem : γ⁻¹ (σ i) ∈ γ.support := Equiv.Perm.mem_support.mpr this
          exact hσi (Equiv.Perm.mem_support.mpr fun h => (Equiv.Perm.mem_support.mp hmem) (by
            have := congrArg γ⁻¹ h; simpa using this))
        simpa [Equiv.Perm.mul_apply, hγi] using hcomp i
  have hΦ_inv : ∀ σ ∈ S, Φ (Φ σ) = σ := by
    intro σ hσ
    have hcomp : Compatible σ f := (Finset.mem_filter.mp hσ).2
    by_cases hfix : ∀ x ∈ γ.support, σ x = x
    · have hnotfix : ¬ ∀ x ∈ γ.support, (γ * σ) x = x := by
        intro hall
        obtain ⟨x₀, hx₀, _⟩ := hγ
        have hx₀m : x₀ ∈ γ.support := Equiv.Perm.mem_support.mpr hx₀
        have := hall x₀ hx₀m
        simp [Equiv.Perm.mul_apply, hfix x₀ hx₀m] at this
        exact hx₀ this
      simp [Φ, hfix, hnotfix]
    · have hag : ∀ x ∈ γ.support, σ x = γ x :=
        (cycle_rigidity hγ hγf hcomp).resolve_left hfix
      have hnowfix : ∀ x ∈ γ.support, (γ⁻¹ * σ) x = x := by
        intro x hx; simp [Equiv.Perm.mul_apply, hag x hx]
      simp [Φ, hfix, hnowfix]
  have hΦ_neg : ∀ σ ∈ S, permWeight (Φ σ) = -permWeight σ := by
    intro σ hσ
    have hcomp : Compatible σ f := (Finset.mem_filter.mp hσ).2
    have hcycle_flip := cycle_sign_mul_neg_one_pow hγ
    have hsupp_union : ∀ τ ∈ S, (∀ x ∈ γ.support, τ x = x) →
        (γ * τ).support = γ.support ∪ τ.support ∧ Disjoint γ.support τ.support := by
      intro τ hτ hτfix
      constructor
      · ext x
        simp only [Equiv.Perm.mem_support, Finset.mem_union, Equiv.Perm.mul_apply]
        by_cases hx : x ∈ γ.support
        · rw [hτfix x hx]
          have hγx : γ x ≠ x := Equiv.Perm.mem_support.mp hx
          simp [hγx]
        · have hτx : τ x ∉ γ.support := mt (hmaps_C τ hτ x).mpr hx
          have hγτx : γ (τ x) = τ x := by
            by_contra hne; exact hτx (Equiv.Perm.mem_support.mpr hne)
          have hγx : γ x = x := by
            by_contra hne; exact hx (Equiv.Perm.mem_support.mpr hne)
          simp [hγτx, hγx]
      · rw [Finset.disjoint_left]
        intro x hx hxτ
        exact (Equiv.Perm.mem_support.mp hxτ) (hτfix x hx)
    by_cases hfix : ∀ x ∈ γ.support, σ x = x
    · simp only [Φ, if_pos hfix, permWeight]
      obtain ⟨hu, hd⟩ := hsupp_union σ hσ hfix
      rw [hu, Finset.card_union_of_disjoint hd, pow_add, map_mul]
      push_cast
      calc
        ((Equiv.Perm.sign γ : ℤ) * (Equiv.Perm.sign σ : ℤ)) *
            ((-1 : ℤ) ^ γ.support.card * (-1 : ℤ) ^ σ.support.card)
          = ((Equiv.Perm.sign γ : ℤ) * (-1 : ℤ) ^ γ.support.card) *
            ((Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ σ.support.card) := by ring
        _ = (-1) * ((Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ σ.support.card) := by rw [hcycle_flip]
        _ = -((Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ σ.support.card) := by ring
    · have hτmem : Φ σ ∈ S := hΦ_mem σ hσ
      have hag : ∀ x ∈ γ.support, σ x = γ x :=
        (cycle_rigidity hγ hγf hcomp).resolve_left hfix
      have hτfix : ∀ x ∈ γ.support, (Φ σ) x = x := by
        intro x hx; simp [Φ, hfix, Equiv.Perm.mul_apply, hag x hx]
      have hσeq : γ * Φ σ = σ := by simp [Φ, hfix]
      obtain ⟨hu, hd⟩ := hsupp_union (Φ σ) hτmem hτfix
      rw [hσeq] at hu
      have hcard : σ.support.card = γ.support.card + (Φ σ).support.card := by
        rw [hu, Finset.card_union_of_disjoint hd]
      have hsign_eq : Equiv.Perm.sign σ = Equiv.Perm.sign γ * Equiv.Perm.sign (Φ σ) := by
        rw [← hσeq, map_mul]
      have hneg_rev : permWeight σ = -permWeight (Φ σ) := by
        unfold permWeight
        rw [hsign_eq, hcard, pow_add]
        push_cast
        calc
          ((Equiv.Perm.sign γ : ℤ) * (Equiv.Perm.sign (Φ σ) : ℤ)) *
              ((-1 : ℤ) ^ γ.support.card * (-1 : ℤ) ^ (Φ σ).support.card)
            = ((Equiv.Perm.sign γ : ℤ) * (-1 : ℤ) ^ γ.support.card) *
              ((Equiv.Perm.sign (Φ σ) : ℤ) * (-1 : ℤ) ^ (Φ σ).support.card) := by ring
          _ = (-1) * ((Equiv.Perm.sign (Φ σ) : ℤ) * (-1 : ℤ) ^ (Φ σ).support.card) := by rw [hcycle_flip]
          _ = -((Equiv.Perm.sign (Φ σ) : ℤ) * (-1 : ℤ) ^ (Φ σ).support.card) := by ring
      omega
  have hsum_eq : ∑ σ ∈ S, permWeight σ = ∑ σ ∈ S, permWeight (Φ σ) := by
    refine Finset.sum_bij (fun σ _ => Φ σ) hΦ_mem ?_ ?_ (fun _ _ => rfl)
    · intro σ₁ h₁ σ₂ h₂ heq
      have := congrArg Φ heq
      rwa [hΦ_inv σ₁ h₁, hΦ_inv σ₂ h₂] at this
    · intro τ hτ
      exact ⟨Φ τ, hΦ_mem τ hτ, hΦ_inv τ hτ⟩
  have h2zero : 2 * innerSum f = 0 := by
    unfold innerSum
    change 2 * ∑ σ ∈ S, permWeight σ = 0
    calc
      2 * ∑ σ ∈ S, permWeight σ
        = ∑ σ ∈ S, permWeight σ + ∑ σ ∈ S, permWeight (Φ σ) := by rw [two_mul, ← hsum_eq]
      _ = ∑ σ ∈ S, (permWeight σ + permWeight (Φ σ)) := (Finset.sum_add_distrib).symm
      _ = ∑ σ ∈ S, (0 : ℤ) := Finset.sum_congr rfl fun σ hσ => by rw [hΦ_neg σ hσ]; ring
      _ = 0 := Finset.sum_const_zero
  omega

end InnerSignCancellation

section DirectedMatrixTree

variable {R : Type*} [CommRing R]

/-- Transient Laplacian matrix `A_{ii} = κ_i + ∑_{j ≠ i} a_{ij}`, `A_{ij} = -a_{ij}`. -/
def laplacian {n : ℕ} (a : Fin n → Fin n → R) (κ : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if i = j then κ i + ∑ l ∈ Finset.univ.erase i, a i l else -a i j

/-- Edge weight accessor on `Option (Fin n)`. -/
def edgeVal {n : ℕ} (a : Fin n → Fin n → R) (κ : Fin n → R) (i : Fin n) :
    Option (Fin n) → R
  | none => κ i
  | some j => a i j

/-- Weight of an exit map `f` under edge weights `a` and killing rates `κ`. -/
def exitWeight {n : ℕ} (a : Fin n → Fin n → R) (κ : Fin n → R) (f : ExitMap n) : R :=
  ∏ i : Fin n, edgeVal a κ i (f i)

/-- Every row sum of the transient Laplacian equals the killing rate `κ i`. -/
theorem laplacian_row_sum {n : ℕ} (a : Fin n → Fin n → R) (κ : Fin n → R) (i : Fin n) :
    ∑ j : Fin n, laplacian a κ i j = κ i := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hdiag : laplacian a κ i i = κ i + ∑ l ∈ Finset.univ.erase i, a i l := by
    simp [laplacian]
  have hoff : ∑ j ∈ Finset.univ.erase i, laplacian a κ i j =
      -∑ l ∈ Finset.univ.erase i, a i l := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    simp [laplacian, hne]
  rw [hdiag, hoff]
  ring

private def validExits {n : ℕ} (i : Fin n) : Finset (Option (Fin n)) :=
  Finset.univ.erase (some i)

private def choices {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Option (Fin n)) :=
  if σ i = i then validExits i else {some (σ i)}

private lemma sum_validExits {n : ℕ} (a : Fin n → Fin n → R) (κ : Fin n → R) (i : Fin n) :
    ∑ u ∈ validExits i, edgeVal a κ i u = laplacian a κ i i := by
  have hmem : (none : Option (Fin n)) ∈ validExits i := by simp [validExits]
  rw [← Finset.add_sum_erase _ _ hmem]
  have hrem : (validExits i).erase none = (Finset.univ.erase i).image some := by
    ext u
    cases u with
    | none => simp
    | some j => simp [validExits]
  rw [hrem, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
  simp [laplacian, edgeVal]

private lemma prod_laplacian_eq_sum_choices {n : ℕ} (a : Fin n → Fin n → R) (κ : Fin n → R)
    (σ : Equiv.Perm (Fin n)) :
    ∏ i : Fin n, laplacian a κ i (σ i) =
      ((-1 : R) ^ σ.support.card) *
        ∑ f ∈ Fintype.piFinset (choices σ), exitWeight a κ f := by
  have hterm : ∀ i : Fin n,
      laplacian a κ i (σ i) =
        (if σ i = i then (1 : R) else -1) * ∑ u ∈ choices σ i, edgeVal a κ i u := by
    intro i
    by_cases hfix : σ i = i
    · simp only [choices, if_pos hfix, one_mul, hfix, sum_validExits]
    · have hne : i ≠ σ i := Ne.symm hfix
      simp [choices, hfix, laplacian, hne, edgeVal]
  calc
    ∏ i : Fin n, laplacian a κ i (σ i)
      = ∏ i : Fin n, ((if σ i = i then (1 : R) else -1) * ∑ u ∈ choices σ i, edgeVal a κ i u) :=
        Finset.prod_congr rfl fun i _ => hterm i
    _ = (∏ i : Fin n, if σ i = i then (1 : R) else -1) *
        (∏ i : Fin n, ∑ u ∈ choices σ i, edgeVal a κ i u) := Finset.prod_mul_distrib
    _ = ((-1 : R) ^ σ.support.card) * ∑ f ∈ Fintype.piFinset (choices σ), exitWeight a κ f := by
        congr 1
        · have hsupp : ∏ i : Fin n, (if σ i = i then (1 : R) else -1) =
              ∏ i ∈ σ.support, (-1 : R) := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => σ i ≠ i)]
            have hf1 : Finset.univ.filter (fun i => σ i ≠ i) = σ.support := by
              ext i; simp [Equiv.Perm.mem_support]
            have hf2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ σ i ≠ i),
                (if σ i = i then (1 : R) else -1) = 1 :=
              Finset.prod_eq_one fun i hi => by
                have heq : σ i = i := not_not.mp (Finset.mem_filter.mp hi).2
                simp [heq]
            rw [hf1, hf2, mul_one]
            refine Finset.prod_congr rfl fun i hi => ?_
            have hne : σ i ≠ i := Equiv.Perm.mem_support.mp hi
            simp [hne]
          rw [hsupp, Finset.prod_const]
        · exact Finset.prod_univ_sum (choices σ) (edgeVal a κ)

private lemma mem_piFinset_choices_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : ExitMap n) :
    f ∈ Fintype.piFinset (choices σ) ↔ NoSelfLoop f ∧ Compatible σ f := by
  simp only [Fintype.mem_piFinset, NoSelfLoop, Compatible, choices]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i => ?_⟩
    · specialize h i
      by_cases hfix : σ i = i
      · simp only [if_pos hfix, validExits, Finset.mem_erase, Finset.mem_univ, and_true] at h
        exact h
      · simp only [if_neg hfix, Finset.mem_singleton] at h
        rw [h]; intro heq; exact hfix (Option.some.inj heq)
    · specialize h i
      by_cases hfix : σ i = i
      · exact Or.inl hfix
      · simp only [if_neg hfix, Finset.mem_singleton] at h
        exact Or.inr h
  · rintro ⟨hnsl, hcomp⟩ i
    by_cases hfix : σ i = i
    · simp [hfix, validExits, hnsl i]
    · simp only [if_neg hfix, Finset.mem_singleton]
      exact (hcomp i).resolve_left hfix

/-- **Full Arbitrary-n Directed Matrix-Tree Theorem (over ANY CommRing R):**
    `det (laplacian a κ)` equals the exact sum of `exitWeight a κ f` over all
    sink-rooted spanning arborescences `f : Fin n → Option (Fin n)`. -/
theorem directed_matrix_tree {n : ℕ} (a : Fin n → Fin n → R) (κ : Fin n → R) :
    (laplacian a κ).det =
      ∑ f ∈ Finset.univ.filter (fun f : ExitMap n => NoSelfLoop f ∧ IsArborescence f),
        exitWeight a κ f := by
  classical
  -- Use det_transpose so product is ∏ i, A i (σ i) directly!
  rw [← Matrix.det_transpose, Matrix.det_apply]
  have hstep1 : ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, (laplacian a κ)ᵀ (σ i) i =
      ∑ σ : Equiv.Perm (Fin n), ∑ f ∈ Fintype.piFinset (choices σ),
        (permWeight σ : R) * exitWeight a κ f := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.transpose_apply]
    rw [prod_laplacian_eq_sum_choices, Units.smul_def, zsmul_eq_mul, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [permWeight, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [hstep1]
  have hstep2 : ∑ σ : Equiv.Perm (Fin n), ∑ f ∈ Fintype.piFinset (choices σ),
        (permWeight σ : R) * exitWeight a κ f =
      ∑ f ∈ Finset.univ.filter NoSelfLoop, (innerSum f : R) * exitWeight a κ f := by
    have hrewrite : ∀ σ : Equiv.Perm (Fin n),
        ∑ f ∈ Fintype.piFinset (choices σ), (permWeight σ : R) * exitWeight a κ f =
        ∑ f ∈ Finset.univ.filter NoSelfLoop,
          if Compatible σ f then (permWeight σ : R) * exitWeight a κ f else 0 := by
      intro σ
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext f
      simp only [mem_piFinset_choices_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_filter]
    unfold innerSum
    rw [Int.cast_sum, Finset.sum_mul]
  rw [hstep2]
  have hstep3 : ∑ f ∈ Finset.univ.filter NoSelfLoop, (innerSum f : R) * exitWeight a κ f =
      ∑ f ∈ Finset.univ.filter (fun f : ExitMap n => NoSelfLoop f ∧ IsArborescence f),
        exitWeight a κ f := by
    have hsplit : Finset.univ.filter (fun f : ExitMap n => NoSelfLoop f ∧ IsArborescence f) =
        (Finset.univ.filter NoSelfLoop).filter IsArborescence := by
      ext f; simp [and_assoc]
    rw [hsplit, ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter NoSelfLoop) IsArborescence]
    have hzero : ∑ f ∈ (Finset.univ.filter NoSelfLoop).filter (fun f => ¬ IsArborescence f),
        (innerSum f : R) * exitWeight a κ f = 0 := by
      refine Finset.sum_eq_zero fun f hf => ?_
      have hnsl : NoSelfLoop f := (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
      have hnot : ¬ IsArborescence f := (Finset.mem_filter.mp hf).2
      rw [innerSum_eq_zero_of_not_arborescence hnsl hnot]
      simp
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun f hf => ?_
    have harb : IsArborescence f := (Finset.mem_filter.mp hf).2
    rw [innerSum_eq_one_of_arborescence harb]
    simp
  exact hstep3

end DirectedMatrixTree

section Positivity

variable {K : Type*} [LinearOrderedCommRing K]

theorem arborescence_weight_nonneg {n : ℕ} (a : Fin n → Fin n → K) (κ : Fin n → K)
    (ha : ∀ i j, 0 ≤ a i j) (hκ : ∀ i, 0 ≤ κ i) (f : ExitMap n) :
    0 ≤ exitWeight a κ f := by
  unfold exitWeight
  refine Finset.prod_nonneg fun i _ => ?_
  cases f i with
  | none => exact hκ i
  | some j => exact ha i j

/-- **Global Positivity of Transient Laplacian Determinant:**
    Immediate corollary of `directed_matrix_tree` for arbitrary `n : ℕ`. -/
theorem directed_matrix_tree_nonneg {n : ℕ} (a : Fin n → Fin n → K) (κ : Fin n → K)
    (ha : ∀ i j, 0 ≤ a i j) (hκ : ∀ i, 0 ≤ κ i) :
    0 ≤ (laplacian a κ).det := by
  rw [directed_matrix_tree]
  exact Finset.sum_nonneg fun f _ => arborescence_weight_nonneg a κ ha hκ f

end Positivity

end SingularStructure
