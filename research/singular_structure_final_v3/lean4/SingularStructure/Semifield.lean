import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Group.Defs

/-!
# Ordered Valued Leading-Term Semifield & Functorial Reparameterization

Defines the leading-term carrier `OrdLead Γ K` over any linearly ordered
additive commutative group `(Γ, +, ≤)` and linearly ordered field `K`:
  * `zero` represents the identically zero germ.
  * `pos k a ha` represents `a * t^k` with `a > 0` in `K` and valuation `k : Γ`.

Proves:
1. Semifield laws (`add_comm`, `add_assoc`, `mul_comm`, `mul_assoc`,
   `left_distrib`, `mul_inv_cancel` on nonzero elements, zero-sum-freeness).
2. **Functorial Reparameterization Theorem (`mapLead_hom`)**: any strictly
   order-preserving additive group homomorphism `φ : Γ₁ →+ Γ₂` induces a full
   semifield homomorphism `mapLead φ : OrdLead Γ₁ K → OrdLead Γ₂ K`.
3. **Exact Tie-Separation Obstruction (`tie_breaks_add_hom`)**: if `φ` collapses
   two distinct orders `g₁ < g₂` to `φ g₁ = φ g₂`, then `mapLead φ` fails to
   preserve `+` on `(g₁, a₁) + (g₂, a₂)` because the leading coefficient jumps
   from `a₁` to `a₁ + a₂`.
-/

namespace SingularStructure

inductive OrdLead (Γ : Type*) (K : Type*) [LinearOrderedAddCommGroup Γ] [LinearOrderedField K]
  | zero : OrdLead Γ K
  | pos  : (k : Γ) → (a : K) → (0 < a) → OrdLead Γ K

namespace OrdLead

variable {Γ : Type*} {K : Type*}
  [LinearOrderedAddCommGroup Γ] [LinearOrderedField K]

def one : OrdLead Γ K := pos 0 1 zero_lt_one

def add : OrdLead Γ K → OrdLead Γ K → OrdLead Γ K
  | zero, y => y
  | x, zero => x
  | pos k a ha, pos l b hb =>
    if hlt : k < l then pos k a ha
    else if hgt : l < k then pos l b hb
    else pos k (a + b) (add_pos ha hb)

def mul : OrdLead Γ K → OrdLead Γ K → OrdLead Γ K
  | zero, _ => zero
  | _, zero => zero
  | pos k a ha, pos l b hb => pos (k + l) (a * b) (mul_pos ha hb)

def inv : OrdLead Γ K → OrdLead Γ K
  | zero => zero
  | pos k a ha => pos (-k) a⁻¹ (inv_pos.mpr ha)

def div (x y : OrdLead Γ K) : OrdLead Γ K := mul x (inv y)

instance : Zero (OrdLead Γ K) := ⟨zero⟩
instance : One (OrdLead Γ K) := ⟨one⟩
instance : Add (OrdLead Γ K) := ⟨add⟩
instance : Mul (OrdLead Γ K) := ⟨mul⟩
instance : Inv (OrdLead Γ K) := ⟨inv⟩
instance : Div (OrdLead Γ K) := ⟨div⟩

theorem zero_add (x : OrdLead Γ K) : (0 : OrdLead Γ K) + x = x := rfl

theorem add_zero (x : OrdLead Γ K) : x + (0 : OrdLead Γ K) = x := by
  cases x <;> rfl

/-- Zero-sum-free property: positive leading terms can never cancel to zero. -/
theorem add_eq_zero_iff (x y : OrdLead Γ K) : x + y = 0 ↔ x = 0 ∧ y = 0 := by
  cases x with
  | zero => simp [zero_add]
  | pos k a ha =>
    cases y with
    | zero => simp [add_zero]
    | pos l b hb =>
      change add (pos k a ha) (pos l b hb) = zero ↔ _
      unfold add
      split_ifs <;> simp

theorem add_comm (x y : OrdLead Γ K) : x + y = y + x := by
  cases x with
  | zero => simp [zero_add, add_zero]
  | pos k a ha =>
    cases y with
    | zero => simp [zero_add, add_zero]
    | pos l b hb =>
      change add (pos k a ha) (pos l b hb) = add (pos l b hb) (pos k a ha)
      unfold add
      rcases lt_trichotomy k l with hlt | rfl | hgt
      · have hnl : ¬ l < k := not_lt.mpr (le_of_lt hlt)
        simp [hlt, hnl]
      · simp [lt_irrefl, _root_.add_comm a b]
      · have hnk : ¬ k < l := not_lt.mpr (le_of_lt hgt)
        simp [hgt, hnk]

theorem add_assoc (x y z : OrdLead Γ K) : (x + y) + z = x + (y + z) := by
  cases x with
  | zero => simp [zero_add]
  | pos k a ha =>
    cases y with
    | zero => simp [zero_add, add_zero]
    | pos l b hb =>
      cases z with
      | zero => simp [add_zero]
      | pos m c hc =>
        change add (add (pos k a ha) (pos l b hb)) (pos m c hc) =
               add (pos k a ha) (add (pos l b hb) (pos m c hc))
        unfold add
        rcases lt_trichotomy k l with hkl | rfl | hlk <;>
        rcases lt_trichotomy l m with hlm | rfl | hml
        · have hkm : k < m := lt_trans hkl hlm
          simp [hkl, hlm, hkm]
        · simp [hkl, lt_irrefl]
        · rcases lt_trichotomy k m with hkm | rfl | hmk
          · have hnl : ¬ l < k := not_lt.mpr (le_of_lt hkl)
            have hnm : ¬ m < k := not_lt.mpr (le_of_lt hkm)
            simp [hkl, hml, hkm, hnl, hnm, not_lt.mpr (le_of_lt hml)]
          · have hnl : ¬ l < k := not_lt.mpr (le_of_lt hkl)
            simp [hkl, hml, lt_irrefl, hnl, not_lt.mpr (le_of_lt hml)]
          · have hnl : ¬ l < k := not_lt.mpr (le_of_lt hkl)
            have hnk : ¬ k < m := not_lt.mpr (le_of_lt hmk)
            simp [hkl, hml, hmk, hnl, hnk, not_lt.mpr (le_of_lt hml)]
        · simp [hlm, lt_irrefl]
        · simp [lt_irrefl, _root_.add_assoc]
        · have hnk : ¬ k < m := not_lt.mpr (le_of_lt hml)
          simp [hml, hnk, lt_irrefl]
        · have hnk : ¬ k < l := not_lt.mpr (le_of_lt hlk)
          simp [hlk, hlm, hnk, lt_trans hlk hlm]
        · have hnk : ¬ k < l := not_lt.mpr (le_of_lt hlk)
          simp [hlk, hnk, lt_irrefl]
        · have hnk : ¬ k < l := not_lt.mpr (le_of_lt hlk)
          have hnl : ¬ l < m := not_lt.mpr (le_of_lt hml)
          have hnm : ¬ k < m := not_lt.mpr (le_of_lt (lt_trans hml hlk))
          simp [hlk, hml, hnk, hnl, hnm, lt_trans hml hlk]

theorem mul_comm (x y : OrdLead Γ K) : x * y = y * x := by
  cases x with
  | zero => cases y <;> rfl
  | pos k a ha =>
    cases y with
    | zero => rfl
    | pos l b hb =>
      change pos (k + l) (a * b) _ = pos (l + k) (b * a) _
      congr 1
      · exact _root_.add_comm k l
      · exact _root_.mul_comm a b

theorem mul_assoc (x y z : OrdLead Γ K) : (x * y) * z = x * (y * z) := by
  cases x with
  | zero => rfl
  | pos k a ha =>
    cases y with
    | zero => rfl
    | pos l b hb =>
      cases z with
      | zero => rfl
      | pos m c hc =>
        change pos ((k + l) + m) ((a * b) * c) _ = pos (k + (l + m)) (a * (b * c)) _
        congr 1
        · exact _root_.add_assoc k l m
        · exact _root_.mul_assoc a b c

theorem mul_inv_cancel (x : OrdLead Γ K) (hx : x ≠ 0) : x * x⁻¹ = 1 := by
  cases x with
  | zero => exact False.elim (hx rfl)
  | pos k a ha =>
    change pos (k + -k) (a * a⁻¹) _ = pos 0 1 _
    congr 1
    · exact add_neg_cancel k
    · exact _root_.mul_inv_cancel₀ (ne_of_gt ha)

theorem left_distrib (x y z : OrdLead Γ K) : x * (y + z) = x * y + x * z := by
  cases x with
  | zero => rfl
  | pos k a ha =>
    cases y with
    | zero => simp [zero_add]; rfl
    | pos l b hb =>
      cases z with
      | zero => simp [add_zero]; rfl
      | pos m c hc =>
        change mul (pos k a ha) (add (pos l b hb) (pos m c hc)) =
               add (mul (pos k a ha) (pos l b hb)) (mul (pos k a ha) (pos m c hc))
        unfold add mul
        rcases lt_trichotomy l m with hlm | rfl | hml
        · have hklm : k + l < k + m := add_lt_add_left hlm k
          simp [hlm, hklm]
        · simp [lt_irrefl, _root_.mul_add]
        · have hkml : k + m < k + l := add_lt_add_left hml k
          have hnlm : ¬ l < m := not_lt.mpr (le_of_lt hml)
          have hnk : ¬ k + l < k + m := not_lt.mpr (le_of_lt hkml)
          simp [hml, hkml, hnlm, hnk]

/-! ### Functorial Reparameterization & Tie-Separation -/

def mapLead {Γ₁ Γ₂ : Type*} [LinearOrderedAddCommGroup Γ₁] [LinearOrderedAddCommGroup Γ₂]
    (φ : Γ₁ →+ Γ₂) : OrdLead Γ₁ K → OrdLead Γ₂ K
  | zero => zero
  | pos k a ha => pos (φ k) a ha

theorem mapLead_add {Γ₁ Γ₂ : Type*} [LinearOrderedAddCommGroup Γ₁] [LinearOrderedAddCommGroup Γ₂]
    (φ : Γ₁ →+ Γ₂) (hφ : StrictMono φ) (x y : OrdLead Γ₁ K) :
    mapLead φ (x + y) = mapLead φ x + mapLead φ y := by
  cases x with
  | zero => rfl
  | pos k a ha =>
    cases y with
    | zero => rfl
    | pos l b hb =>
      change mapLead φ (add (pos k a ha) (pos l b hb)) =
             add (pos (φ k) a ha) (pos (φ l) b hb)
      unfold add
      rcases lt_trichotomy k l with hlt | rfl | hgt
      · have hflt : φ k < φ l := hφ hlt
        simp [hlt, hflt, mapLead]
      · simp [lt_irrefl, mapLead]
      · have hfgt : φ l < φ k := hφ hgt
        have hnk : ¬ k < l := not_lt.mpr (le_of_lt hgt)
        have hfnk : ¬ φ k < φ l := not_lt.mpr (le_of_lt hfgt)
        simp [hgt, hfgt, hnk, hfnk, mapLead]

theorem mapLead_mul {Γ₁ Γ₂ : Type*} [LinearOrderedAddCommGroup Γ₁] [LinearOrderedAddCommGroup Γ₂]
    (φ : Γ₁ →+ Γ₂) (x y : OrdLead Γ₁ K) :
    mapLead φ (x * y) = mapLead φ x * mapLead φ y := by
  cases x with
  | zero => rfl
  | pos k a ha =>
    cases y with
    | zero => rfl
    | pos l b hb =>
      change pos (φ (k + l)) (a * b) _ = pos (φ k + φ l) (a * b) _
      congr 1
      exact map_add φ k l

theorem mapLead_div {Γ₁ Γ₂ : Type*} [LinearOrderedAddCommGroup Γ₁] [LinearOrderedAddCommGroup Γ₂]
    (φ : Γ₁ →+ Γ₂) (x y : OrdLead Γ₁ K) :
    mapLead φ (x / y) = mapLead φ x / mapLead φ y := by
  cases x with
  | zero => rfl
  | pos k a ha =>
    cases y with
    | zero => rfl
    | pos l b hb =>
      change pos (φ (k + -l)) (a * b⁻¹) _ = pos (φ k + -φ l) (a * b⁻¹) _
      congr 1
      rw [map_add, map_neg]

/-- Exact Tie-Separation Obstruction: collapsing two distinct orders `g₁ < g₂` to
    `φ g₁ = φ g₂` forces `mapLead φ` to fail additivity (leading coefficient jumps
    from `a₁` to `a₁ + a₂`). -/
theorem tie_breaks_add_hom {Γ₁ Γ₂ : Type*}
    [LinearOrderedAddCommGroup Γ₁] [LinearOrderedAddCommGroup Γ₂]
    (φ : Γ₁ →+ Γ₂) {g₁ g₂ : Γ₁} (hlt : g₁ < g₂) (htie : φ g₁ = φ g₂)
    {a₁ a₂ : K} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    mapLead φ (pos g₁ a₁ ha₁ + pos g₂ a₂ ha₂) ≠
      mapLead φ (pos g₁ a₁ ha₁) + mapLead φ (pos g₂ a₂ ha₂) := by
  intro heq
  change mapLead φ (add (pos g₁ a₁ ha₁) (pos g₂ a₂ ha₂)) =
         add (pos (φ g₁) a₁ ha₁) (pos (φ g₂) a₂ ha₂) at heq
  unfold add at heq
  simp only [hlt, ↓reduceDIte, htie, lt_irrefl, mapLead] at heq
  injection heq with _ hcoef
  linarith

end OrdLead
end SingularStructure
