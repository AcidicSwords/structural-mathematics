import Std

/-! Common-filter cancellation and adaptive query obstruction. The monic
source and Bézout certificates are inputs, not constructed by this file. -/
namespace SpectralCertificates.RegularFilter

structure Laws (R : Type) [Mul R] [Add R] where
  assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  comm : ∀ a b : R, a * b = b * a
  distL : ∀ a b c : R, a * (b + c) = a * b + a * c
  distR : ∀ a b c : R, (a + b) * c = a * c + b * c

variable {R : Type} [Mul R] [Add R]

inductive Generated (seed : R → Prop) : R → Prop where
  | ofSeed {a} : seed a → Generated seed a
  | plus {a b} : Generated seed a → Generated seed b → Generated seed (a + b)
  | scale (t : R) {a} : Generated seed a → Generated seed (t * a)

def Multiple (d a : R) : Prop := ∃ k : R, a = d * k

theorem generated_probe (L : Laws R) (seed : R → Prop) (x μ : R)
    (hs : ∀ a, seed a → Multiple μ (a * x))
    {b : R} (hb : Generated seed b) : Multiple μ (b * x) := by
  induction hb with
  | ofSeed ha => exact hs _ ha
  | @plus a b _ _ ia ib =>
    obtain ⟨u, hu⟩ := ia
    obtain ⟨v, hv⟩ := ib
    exact ⟨u + v, by rw [L.distR, hu, hv, L.distL]⟩
  | @scale t a _ ih =>
    obtain ⟨u, hu⟩ := ih
    exact ⟨t * u, by rw [L.assoc, hu, ← L.assoc t μ, L.comm t μ, L.assoc]⟩

/-- Only the common factor needs to be cancellable. -/
theorem regular_family_annihilator (L : Laws R) (filter : R → Prop)
    (μ g ν x : R) (hm : μ = g * ν)
    (hc : ∀ u v : R, g * u = g * v → u = v)
    (hd : ∀ a, filter a → Multiple g a)
    (hb : Generated (fun a => a = μ ∨ filter a) g) :
    (∀ a, filter a → Multiple μ (a * x)) ↔ Multiple ν x := by
  constructor
  · intro h
    have hs : ∀ a, a = μ ∨ filter a → Multiple μ (a * x) := by
      intro a ha
      cases ha with
      | inl he => exact ⟨x, by rw [he]⟩
      | inr hf => exact h a hf
    obtain ⟨u, hu⟩ := generated_probe L _ x μ hs hb
    refine ⟨u, hc _ _ ?_⟩
    rw [hu, hm, L.assoc]
  · intro h a ha
    obtain ⟨u, hu⟩ := h
    obtain ⟨v, hv⟩ := hd a ha
    refine ⟨v * u, ?_⟩
    rw [hv, hu, hm, L.assoc g v, ← L.assoc v ν, L.comm v ν,
        L.assoc ν v, L.assoc g ν]

/-- Transfer cancellation to a source detecting precisely multiples of μ. -/
theorem observed_family_annihilator (L : Laws R) (filter silent : R → Prop)
    (μ g ν x : R) (source : ∀ b, silent b ↔ Multiple μ b)
    (hm : μ = g * ν) (hc : ∀ u v : R, g * u = g * v → u = v)
    (hd : ∀ a, filter a → Multiple g a)
    (hb : Generated (fun a => a = μ ∨ filter a) g) :
    (∀ a, filter a → silent (a * x)) ↔ Multiple ν x := by
  rw [← regular_family_annihilator L filter μ g ν x hm hc hd hb]
  constructor
  · intro h a ha
    exact (source _).mp (h a ha)
  · intro h a ha
    exact (source _).mpr (h a ha)

end SpectralCertificates.RegularFilter

namespace SpectralCertificates.OracleAcquisition

inductive Search (W : Type) where
  | stop (verdict : Bool)
  | ask (x : W) (yes no : Search W)

variable {W : Type}

def Search.run (f : W → Bool) : Search W → Bool
  | .stop b => b
  | .ask x yes no => if f x then yes.run f else no.run f

def Search.emptyPath : Search W → List W
  | .stop _ => []
  | .ask x _ no => x :: no.emptyPath

def spike [DecidableEq W] (w : W) (z : W) : Bool := decide (z = w)

/-- Inserting an unqueried witness does not change the adaptive run. -/
theorem missed_witness [DecidableEq W] (s : Search W) (w : W)
    (h : w ∉ s.emptyPath) : s.run (spike w) = s.run (fun _ => false) := by
  induction s with
  | stop _ => rfl
  | ask x yes no _ ih =>
    have hx : x ≠ w := by
      intro e
      apply h
      simp [Search.emptyPath, e]
    have hn : w ∉ no.emptyPath := by
      intro e
      apply h
      simp [Search.emptyPath, e]
    simp only [Search.run, spike, hx, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ih hn

/-- Exact deterministic decision covers all witnesses on the empty run.
This is not a lower bound for explicit circuit inputs. -/
theorem exact_search_covers [DecidableEq W] (s : Search W)
    (correct : ∀ f : W → Bool, s.run f = true ↔ ∃ w : W, f w = true)
    (w : W) : w ∈ s.emptyPath := by
  apply Classical.byContradiction
  intro hm
  have hy : s.run (spike w) = true := (correct _).mpr ⟨w, by simp [spike]⟩
  rw [missed_witness s w hm] at hy
  obtain ⟨x, hx⟩ := (correct _).mp hy
  contradiction

end SpectralCertificates.OracleAcquisition
