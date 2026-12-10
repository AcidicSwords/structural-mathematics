import Circuit
import CounterProof
namespace Joint.Exec
variable {I J : Type} [DecidableEq J] {is : List I}

def decideNet (is : List I) (c : Net I J) (out : J) :=
  solve (wireList c is) (netPin c out)

theorem net_correct (c : Net I J) (out : J) (cov : Covers is) (nd : is.Nodup) :
    let r := decideNet is c out
    HasCount (netAccept c out) r.count ∧
      (r.count = 0 ↔ ¬ ∃ x, netAccept c out x) ∧
      (0 < r.count ↔ netAccept c out (netRead c r.point)) ∧
      (0 < r.count → netRun c (netRead c r.point) = r.point) ∧
      r.leaves + r.pivots ≤ 2 ^ (is.length + gateCount c) := by
  let r := decideNet is c out
  have step : Correct (Sol (wireList c is) (netPin c out)) r (wireList c is).length :=
    run_correct true (wire_covers c cov) (wire_nodup c nd)
      (pin_quadratic c out) (Nat.le_refl _)
  obtain ⟨h,_,p,b⟩ := step
  have count := (circuit_count_iff c out cov).mpr h
  rw [wire_length] at b
  exact ⟨count,hasCount_zero count,⟨fun hp => (net_sol_accept c out cov (p hp)).1,
    fun ha => (hasCount_positive count).mpr ⟨_,ha⟩⟩,
    fun hp => (net_sol_accept c out cov (p hp)).2,b⟩

def nand2 : Net Bool (Option (Option Bool)) :=
  notGate (andGate .inputs false true) none

theorem nand_accepts (x : Vec Bool) :
    netAccept nand2 none x ↔ ¬(x false = true ∧ x true = true) := by
  change ((x false && x true) ^^ true) = true ↔ _
  cases x false <;> cases x true <;> decide

theorem nand_three : (decideNet [false,true] nand2 none).count = 3 := by decide

theorem nand_witness :
    let x := netRead nand2 (decideNet [false,true] nand2 none).point
    ¬ (x false = true ∧ x true = true) := by
  have prop := net_correct nand2 none (is:=[false,true])
    (by intro i; cases i <;> simp) (by simp)
  exact (nand_accepts _).mp (prop.2.2.1.mp (by rw [nand_three]; decide))
end Joint.Exec
