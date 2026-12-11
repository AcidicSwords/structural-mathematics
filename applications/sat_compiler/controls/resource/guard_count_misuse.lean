import GuardSource
open ResourcePush.GuardSource ResourcePush.GuardSource.Controls

-- Deliberately false on an owned, loopless source with a checked clique exterior.
example :
    guards blocks edges deleted ∅ ∅ label = guards blocks edges deleted ∅ {0} label →
      pinnedCount ∅ = pinnedCount {0} := by decide
