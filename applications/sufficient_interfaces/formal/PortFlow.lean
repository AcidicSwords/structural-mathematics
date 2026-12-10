import Std

/-! A scaled integer telescope and four actual finite Bellman tables.
The probability and infinite variational principles are written proofs. -/
namespace PortFlow

def total (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total w n + w n

theorem telescope (energy reverse phi : Nat → Nat)
    (h : ∀ i, energy i + phi i = reverse i + phi (i+1)) (n : Nat) :
    total energy n + phi 0 = total reverse n + phi n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have g := h n
    simp only [total]
    omega

theorem floor_and_slack (energy reverse phi : Nat → Nat)
    (h : ∀ i, energy i + phi i = reverse i + phi (i+1)) (n floor slack : Nat)
    (terminal : phi n = phi 0 + floor + slack) :
    total energy n = floor + total reverse n + slack := by
  have g := telescope energy reverse phi h n
  omega

def strip : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => if x % 2 = 1 then x else strip k (x/2)

def value (B y D : Nat) (v : List Nat) (x : Nat) :=
  if x ≤ B then v[x/2]?.getD (D+1) else if y = 0 ∨ x = y then D else 0

def tab (B y D : Nat) (v : List Nat) : Bool :=
  let g := value B y D v
  (v.length == B/2 + 1) && (g 1 == 0) &&
  (List.range (B/2)).all fun i =>
    let x := 2*i+3
    let u := strip 8 (3*x+1)
    let t := strip 8 (3*x-1)
    (u%2 == 1) && (t%2 == 1) && (2*g x == g u + g t)

def p37 := [0,128,256,512,728,768,944,1478,1536,1632,1731,2188,2128,2496,2752,3462,3432,2840,2624]
def r37 := [0,4,8,16,32,24,48,30,48,88,9,36,48,4,160,18,24,24,8]
def p55 := [0,690,1380,2760,3497,4140,4234,7092,8280,7088,8660,10044,12326,14366,11416,17320,19900,11808,17564,24400,27352,18692,22832,24596,27474,22236,19382,32368]
def r55 := [0,258,516,1032,2039,1548,3046,1961,3096,5576,800,2374,3146,658,10120,1600,1752,1652,716,5060,800,18692,1548,826,358,2788,258,400]

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem check37 : tab 37 0 4736 p37 = true ∧ tab 37 43 296 r37 = true := by decide
theorem check55 : tab 55 0 37384 p55 = true ∧ tab 55 65 37384 r55 = true := by decide

theorem source_ratios :
    2 * (value 37 43 296 r37 3) * 4736 = (value 37 0 4736 p37 3) * 296 ∧
    115 * (value 55 65 37384 r55 3) = 43 * (value 55 0 37384 p55 3) ∧
    (value 55 65 37384 r55 43) = (value 55 0 37384 p55 43) ∧
    2 * (value 55 0 37384 p55 43) = 37384 := by decide

/-- A successful unit coupling would have to send the entire first share
to one terminal port. All masses are scaled by the same positive integer. -/
theorem hall_failure (mass first final : Nat) (pos : 0 < mass)
    (h : 2 * first = mass) (t : 115 * final = 43 * mass) :
    ¬ first ≤ final := by omega

theorem mandatory_loss (mass first final lost : Nat)
    (h : 2 * first = mass) (t : 115 * final = 43 * (mass - lost))
    (bound : lost ≤ mass) (cover : first ≤ final + lost) :
    29 * mass ≤ 144 * lost := by omega

end PortFlow
