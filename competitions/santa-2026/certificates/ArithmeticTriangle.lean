import Mathlib

namespace SantaCompetition.ArithmeticTriangle

structure FracMap where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Carries (f : FracMap) (x y : ℤ) : Prop :=
  y * (f.c * x + f.d) = f.a * x + f.b

def afterMap (g f : FracMap) : FracMap :=
  ⟨g.a * f.a + g.b * f.c, g.a * f.b + g.b * f.d,
   g.c * f.a + g.d * f.c, g.c * f.b + g.d * f.d⟩

def arithmeticMaps (t : ℤ) : List FracMap :=
  [⟨-1,t,0,1⟩, ⟨1,-t,0,1⟩, ⟨1,t,0,1⟩,
   ⟨0,t,1,0⟩, ⟨1,0,0,t⟩, ⟨t,0,0,1⟩]

/-- On positive integers each cross-multiplied division equation includes exact divisibility. -/
def EdgeLabel (t x y : ℤ) : Prop :=
  x+y=t ∨ x-y=t ∨ y-x=t ∨ x*y=t ∨ x=t*y ∨ y=t*x

theorem label_has_map {t x y : ℤ} (edge : EdgeLabel t x y) :
    ∃ f ∈ arithmeticMaps t, Carries f x y := by
  rcases edge with h|h|h|h|h|h
  · refine ⟨⟨-1,t,0,1⟩, by simp [arithmeticMaps], ?_⟩
    unfold Carries
    dsimp
    nlinarith
  · refine ⟨⟨1,-t,0,1⟩, by simp [arithmeticMaps], ?_⟩
    unfold Carries
    dsimp
    nlinarith
  · refine ⟨⟨1,t,0,1⟩, by simp [arithmeticMaps], ?_⟩
    unfold Carries
    dsimp
    nlinarith
  · refine ⟨⟨0,t,1,0⟩, by simp [arithmeticMaps], ?_⟩
    unfold Carries
    dsimp
    nlinarith
  · refine ⟨⟨1,0,0,t⟩, by simp [arithmeticMaps], ?_⟩
    unfold Carries
    dsimp
    nlinarith
  · refine ⟨⟨t,0,0,1⟩, by simp [arithmeticMaps], ?_⟩
    unfold Carries
    dsimp
    nlinarith

theorem carries_after {f g : FracMap} {x y z : ℤ}
    (h : Carries f x y) (k : Carries g y z) : Carries (afterMap g f) x z := by
  unfold Carries at *
  dsimp [afterMap]
  linear_combination (f.c * x + f.d) * k + (g.a - z * g.c) * h

theorem fixed_polynomial {f : FracMap} {x : ℤ} (h : Carries f x x) :
    f.c*x^2+(f.d-f.a)*x-f.b=0 := by
  unfold Carries at h
  linear_combination h

theorem triangle_polynomial {t u v x y z : ℤ}
    (hx : EdgeLabel t x y) (hy : EdgeLabel u y z) (hz : EdgeLabel v z x) :
    ∃ f ∈ arithmeticMaps t, ∃ g ∈ arithmeticMaps u, ∃ h ∈ arithmeticMaps v,
      let m := afterMap h (afterMap g f)
      m.c*x^2+(m.d-m.a)*x-m.b=0 := by
  obtain ⟨f, hf, a⟩ := label_has_map hx
  obtain ⟨g, hg, b⟩ := label_has_map hy
  obtain ⟨h, hh, c⟩ := label_has_map hz
  exact ⟨f,hf,g,hg,h,hh,fixed_polynomial (carries_after (carries_after a b) c)⟩

end SantaCompetition.ArithmeticTriangle
