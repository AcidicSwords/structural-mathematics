import Std

namespace WilsonRows

/-- At an interior spatial edge use units of 3^(-t)/78.
A missing neighbor contributes zero. -/
theorem spatial {same prev post up down : Nat} (unit : Nat)
    (s : same ≤ 78*unit) (p : prev ≤ 234*unit) (n : post ≤ 26*unit)
    (u : up ≤ 45*unit) (d : down ≤ 135*unit) :
    12*same + prev + post + 2*up + 2*down + 4*unit ≤ 20*(78*unit) := by
  omega

theorem temporal {same left right : Nat} (unit : Nat)
    (t : same ≤ 45*unit) (l : left ≤ 78*unit) (r : right ≤ 26*unit) :
    6*same + 6*left + 6*right + 6*unit ≤ 20*(45*unit) := by
  omega

theorem maximum_excess (e m a b : Nat) (h : b ≤ 18*e)
    (update : 20*m*a + 20*e ≤ 20*m*e + b) :
    20*m*a + 2*e ≤ 20*m*e := by omega

end WilsonRows
