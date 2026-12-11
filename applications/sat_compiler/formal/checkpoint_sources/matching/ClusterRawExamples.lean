import ClusterReader
import ClusterExamples

namespace CompatibilityPush.ClusterMatching.Examples

open PvsNP.CNF UniversalPush

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

deriving instance DecidableEq for Outcome

/-- This is a checked concrete supplied certificate, not a matching search. -/
def k2RawSupply (parsed : Parsed 6) : Certificate 6 parsed.blocks.length :=
  .matching (Vector.ofFn (fun i => if i.val = 0 then 0 else 4))

def k2Values : Vector Bool 6 := Vector.ofFn (fun v => decide (v.val = 0 ∨ v.val = 4))

theorem k2_raw_matching_returns_witness :
    readRawCertificate ColoringStall.source k2RawSupply = .witness k2Values := by decide

def k4RawSupply (parsed : Parsed 12) : Certificate 12 parsed.blocks.length :=
  .hallCut Finset.univ

theorem k4_raw_hall_returns_unsat :
    readRawCertificate ColoringStall.k4Source k4RawSupply = .unsatisfiable := by decide

theorem k2_raw_source_witness : Sat k2Values.get ColoringStall.source := by
  have hs := readRawCertificate_sound ColoringStall.source k2RawSupply
  rw [k2_raw_matching_returns_witness] at hs
  exact hs

theorem k4_raw_source_unsat : ¬ Satisfiable ColoringStall.k4Source := by
  have hs := readRawCertificate_sound ColoringStall.k4Source k4RawSupply
  rw [k4_raw_hall_returns_unsat] at hs
  exact hs

end CompatibilityPush.ClusterMatching.Examples
