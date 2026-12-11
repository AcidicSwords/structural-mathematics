import GuardSource
open PvsNP.CNF CompatibilityPush.ClusterMatching CompatibilityPush.ConditionedMatching
open ResourcePush.GuardSource ResourcePush.GuardSource.Controls

-- Deliberately false: exterior atom identity can change during reconstruction.
example :
    (∃ w, Sat w (source blocks edges) ∧ Pins deleted ∅ w ∧ w 1 = true) ↔
    (∃ w, Sat w (source blocks edges) ∧ Pins deleted {0} w ∧ w 1 = true) := by
  unfold Pins
  decide
