import SpectralCertificates.FiveRowProbes

/-! The fibre over the polynomial X of the five-coordinate response. -/
namespace SpectralCertificates.QuinticResponse
open Polynomial SpectralCertificates.FiveRowProbes
open scoped Polynomial
variable {F : Type*} [Field F]

def quintic (z : F) : F := z^5 - 6*z^4 + 3*z^3 + 4*z^2 - 4*z + 1

private noncomputable def combination (a b c d e f g : F) : F[X] :=
  C a+C b*X+C c*X^2+C d*X^3+C e*X^4+C f*X^5+C g*X^6

private theorem coefficients {a b c d e f g : F} (h : combination a b c d e f g = X) :
    a=0 ∧ b=1 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 ∧ g=0 := by
  have hc (k : ℕ) := congrArg (fun S : F[X] => S.coeff k) h
  exact ⟨by simpa [combination,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C,coeff_X] using hc 0,
    by simpa [combination,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C,coeff_X] using hc 1,
    by simpa [combination,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C,coeff_X] using hc 2,
    by simpa [combination,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C,coeff_X] using hc 3,
    by simpa [combination,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C,coeff_X] using hc 4,
    by simpa [combination,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C,coeff_X] using hc 5,
    by simpa [combination,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C,coeff_X] using hc 6⟩

private def chart (x y z : F) : Fin 10 → F :=
  ![2-x-y,x+y-2,-z,x-z-2,x-1,x,0,y,z,1]

private theorem chart_of_response {w : Fin 10 → F} (h : response w = X) :
    w = chart (w 5) (w 7) (w 8) := by
  change combination (w 6) (-w 6+w 9) (-w 4+w 5-2*w 6-w 9)
    (w 0+w 4+w 6+w 7-w 9) (-w 0+w 2-w 3+w 4-w 5-w 7+w 9)
    (-w 2-w 6-w 8) (w 0+w 1) = X at h
  obtain ⟨a,b,c,d,e,f,g⟩ := coefficients h
  have j : w 9=1 := by linear_combination b+a
  have E : w 4=w 5-1 := by linear_combination -c-2*a-j
  have A : w 0=2-w 5-w 7 := by linear_combination d-E-a+j
  have B : w 1=w 5+w 7-2 := by linear_combination g-A
  have Cc : w 2= -w 8 := by linear_combination -f-a
  have D : w 3=w 5-w 8-2 := by linear_combination -e-A+Cc+E+j
  funext i
  fin_cases i <;> simp [chart,A,B,Cc,D,E,a,j]

private theorem response_chart (x y z : F) : response (chart x y z) = X := by
  change combination _ _ _ _ _ _ _ = X
  have two : C (2 : F) = (2 : F[X]) := by exact map_ofNat _ 2
  simp [combination,chart,map_sub,map_add,map_neg,two]
  ring

private theorem root_of_chart {x y z : F} (h : Plucker (chart x y z)) : quintic z = 0 := by
  obtain ⟨_,_,q₂,q₃,q₄⟩ := h
  simp [chart] at q₂ q₃ q₄
  have hy : y*(z-1)^2 = z*(3*z-2) := by
    linear_combination -(z-1)^2*q₂ + (1+(z+3)*(z-1)-x*(z-1))*q₄
  unfold quintic
  linear_combination (z-1)^3*q₃ + ((z-1)^2+y*(z-1)^2)*q₄ + (1+(z+1)*(z-1))*hy

private theorem chart_of_root {z : F} (hz : quintic z = 0) :
    Plucker (chart (-1/(z-1)) (z*(3*z-2)/(z-1)^2) z) := by
  have d : z-1 ≠ 0 := by
    intro e
    have z1 := sub_eq_zero.mp e
    subst z
    norm_num [quintic] at hz
  unfold quintic at hz
  unfold Plucker
  refine ⟨?_,?_,?_,?_,?_⟩ <;> simp [chart] <;> field_simp [d] <;>
    first | linear_combination (z-1)^6*hz | linear_combination hz | ring

/-- The prescribed output X is attainable precisely when the given field contains
    a root of the quintic. Both witnesses use the same final chart coordinate. -/
theorem response_X_iff_quintic :
    (∃ w : Fin 10 → F, Plucker w ∧ response w = X) ↔ (∃ z : F, quintic z = 0) := by
  constructor
  · rintro ⟨w,hw,hr⟩
    exact ⟨w 8,root_of_chart ((chart_of_response hr) ▸ hw)⟩
  · rintro ⟨z,hz⟩
    exact ⟨_,chart_of_root hz,response_chart ..⟩

private theorem chart_pair {x y z : F} (h : Plucker (chart x y z)) :
    ∃ a b : Fin 5 → F, pair a b = chart x y z := by
  obtain ⟨_,_,q₂,q₃,q₄⟩ := h
  simp [chart] at q₂ q₃ q₄
  refine ⟨![x-z-2,0,z,1,0], ![z,-x,-y,0,1], ?_⟩
  funext i
  fin_cases i <;> simp [pair,chart] <;>
    first | linear_combination -q₂ | linear_combination -q₃ | linear_combination -q₄

/-- Constant input vectors produce X over exactly the fields containing a quintic root. -/
theorem pair_response_X_iff_quintic :
    (∃ a b : Fin 5 → F, response (pair a b) = X) ↔ (∃ z : F, quintic z = 0) := by
  constructor
  · rintro ⟨a,b,h⟩
    exact response_X_iff_quintic.mp ⟨pair a b,pair_plucker a b,h⟩
  · rintro ⟨z,hz⟩
    obtain ⟨a,b,hab⟩ := chart_pair (chart_of_root hz)
    exact ⟨a,b,by rw [hab,response_chart]⟩

end SpectralCertificates.QuinticResponse
