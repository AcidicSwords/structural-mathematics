import Mathlib

/-! Dual polynomial detectors on five constant coordinates in all characteristics. -/
namespace SpectralCertificates.FiveRowProbes
noncomputable section
open Polynomial Matrix
open scoped Polynomial
variable {F : Type*} [Field F]

def det3 {R : Type*} [CommRing R] (a b c d e f g h i : R) : R :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

/-- Complementary three-minors with the orientation of the ordered basis. -/
def triple (x y z : Fin 5 → F) : Fin 10 → F :=
  ![det3 (x 2) (y 2) (z 2) (x 3) (y 3) (z 3) (x 4) (y 4) (z 4),
    -det3 (x 1) (y 1) (z 1) (x 3) (y 3) (z 3) (x 4) (y 4) (z 4),
    det3 (x 1) (y 1) (z 1) (x 2) (y 2) (z 2) (x 4) (y 4) (z 4),
    -det3 (x 1) (y 1) (z 1) (x 2) (y 2) (z 2) (x 3) (y 3) (z 3),
    det3 (x 0) (y 0) (z 0) (x 3) (y 3) (z 3) (x 4) (y 4) (z 4),
    -det3 (x 0) (y 0) (z 0) (x 2) (y 2) (z 2) (x 4) (y 4) (z 4),
    det3 (x 0) (y 0) (z 0) (x 2) (y 2) (z 2) (x 3) (y 3) (z 3),
    det3 (x 0) (y 0) (z 0) (x 1) (y 1) (z 1) (x 4) (y 4) (z 4),
    -det3 (x 0) (y 0) (z 0) (x 1) (y 1) (z 1) (x 3) (y 3) (z 3),
    det3 (x 0) (y 0) (z 0) (x 1) (y 1) (z 1) (x 2) (y 2) (z 2)]

def pair (x y : Fin 5 → F) : Fin 10 → F :=
  ![x 0*y 1-x 1*y 0,
    x 0*y 2-x 2*y 0,
    x 0*y 3-x 3*y 0,
    x 0*y 4-x 4*y 0,
    x 1*y 2-x 2*y 1,
    x 1*y 3-x 3*y 1,
    x 1*y 4-x 4*y 1,
    x 2*y 3-x 3*y 2,
    x 2*y 4-x 4*y 2,
    x 3*y 4-x 4*y 3]

def Plucker (w : Fin 10 → F) : Prop :=
  w 0*w 7-w 1*w 5+w 2*w 4=0 ∧ w 0*w 8-w 1*w 6+w 3*w 4=0 ∧
  w 0*w 9-w 2*w 6+w 3*w 5=0 ∧ w 1*w 9-w 2*w 8+w 3*w 7=0 ∧
  w 4*w 9-w 5*w 8+w 6*w 7=0

theorem triple_plucker (x y z : Fin 5 → F) : Plucker (triple x y z) := by
  unfold Plucker
  repeat' constructor <;> simp [triple,det3] <;> ring

theorem pair_plucker (x y : Fin 5 → F) : Plucker (pair x y) := by
  unfold Plucker
  repeat' constructor <;> simp [pair] <;> ring

private def poly (a b c d e f g : F) : F[X] :=
  C a+C b*X+C c*X^2+C d*X^3+C e*X^4+C f*X^5+C g*X^6

private theorem poly_zero {a b c d e f g : F} (h : poly a b c d e f g=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 ∧ g=0 := by
  have hc (k : ℕ) := congrArg (fun S : F[X] => S.coeff k) h
  exact ⟨by simpa [poly,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using hc 0,
    by simpa [poly,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using hc 1,
    by simpa [poly,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using hc 2,
    by simpa [poly,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using hc 3,
    by simpa [poly,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using hc 4,
    by simpa [poly,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using hc 5,
    by simpa [poly,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C] using hc 6⟩

def response (w : Fin 10 → F) : F[X] :=
  poly (w 6) (-w 6+w 9) (-w 4+w 5-2*w 6-w 9)
    (w 0+w 4+w 6+w 7-w 9) (-w 0+w 2-w 3+w 4-w 5-w 7+w 9)
    (-w 2-w 6-w 8) (w 0+w 1)

theorem response_separates {w : Fin 10 → F} (p : Plucker w) (h : response w=0) : w=0 := by
  obtain ⟨a,b,c,d,e,f,g⟩ := poly_zero h
  obtain ⟨p0,_,p2,p3,p4⟩ := p
  have j : w 9=0 := by linear_combination b+a
  have E : w 4=w 5 := by linear_combination -c-2*a-j
  have A : w 0= -w 5-w 7 := by linear_combination d-E-a+j
  have B : w 1=w 5+w 7 := by linear_combination g-A
  have Cc : w 2= -w 8 := by linear_combination -f-a
  have D : w 3=w 5-w 8 := by linear_combination -e-A+Cc+E+j
  simp only [A,B,Cc,D,E,a,j] at p0 p2 p3 p4
  have x2 : w 5^2=0 := by linear_combination p2-p4
  have x : w 5=0 := by simpa using x2
  rw [x] at p0 p3
  have y2 : w 7^2=0 := by linear_combination -p0
  have y : w 7=0 := by simpa using y2
  rw [y] at p3
  have z2 : w 8^2=0 := by linear_combination p3
  have z : w 8=0 := by simpa using z2
  funext i
  fin_cases i <;> simp [A,B,Cc,D,E,a,j,x,y,z]

def top (x : Fin 5 → F) : F[X] := -C (x 0)+X*C (x 1)-C (x 2)+(X^2-1)*C (x 3)
def middle (x : Fin 5 → F) : F[X] := -C (x 0)+X^2*C (x 1)-X^2*C (x 2)-X*C (x 3)
def bottom (x : Fin 5 → F) : F[X] := -X*C (x 0)+C (x 2)+X^2*C (x 4)

set_option maxHeartbeats 4000000 in
theorem seed_three (x y z : Fin 5 → F)
    (h : det3 (top x) (top y) (top z) (middle x) (middle y) (middle z)
      (bottom x) (bottom y) (bottom z)=0) : triple x y z=0 := by
  apply response_separates (triple_plucker ..)
  rw [← h]
  have two : C (2 : F) = (2 : F[X]) := by exact map_ofNat _ 2
  simp [two,response,poly,triple,det3,top,middle,bottom]
  ring

def dualTop (x : Fin 5 → F) : F[X] :=
  (-X^3+X-1)*C (x 1)-X^3*C (x 2)+(X^2-X)*C (x 3)+X*C (x 4)
def dualBottom (x : Fin 5 → F) : F[X] :=
  X^3*C (x 0)+(X^2+X)*C (x 1)+X^2*C (x 2)+(X^2-1)*C (x 4)

theorem seed_two (x y : Fin 5 → F)
    (h : dualTop x*dualBottom y-dualTop y*dualBottom x=0) : pair x y=0 := by
  apply response_separates (pair_plucker ..)
  rw [← h]
  have two : C (2 : F) = (2 : F[X]) := by exact map_ofNat _ 2
  simp [two,response,poly,pair,dualTop,dualBottom]
  ring

end
end SpectralCertificates.FiveRowProbes
