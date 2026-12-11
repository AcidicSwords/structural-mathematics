import UnifiedCompiler
import ClusterReader
import ClusterExamples

/-!
The new source reader and matching certificate checker extend the preceding
source-acquired compiler. Literal goals are included in the protected source.
The certificate supplier is explicit: the accompanying executable acquires
certificates by augmenting paths; that production algorithm is not silently
identified with this verified reader or given a free cost.
-/

namespace CompatibilityPush.ExtensionCompiler

open PvsNP.CNF PreservationPush
open ClusterMatching

variable {n : Nat}

def protectedSource (F : Formula (Fin n)) (goals : List (Literal (Fin n))) :
    Formula (Fin n) := F ++ goals.map (fun l => [l])

theorem protected_models (F : Formula (Fin n)) (goals : List (Literal (Fin n)))
    (w : Fin n → Bool) :
    Sat w (protectedSource F goals) ↔ Sat w F ∧ ∀ l ∈ goals, l.Sat w := by
  rw [protectedSource, sat_append]
  constructor
  · rintro ⟨hf, hg⟩
    refine ⟨hf, ?_⟩
    intro l hl
    have h := hg [l] (List.mem_map.mpr ⟨l, hl, rfl⟩)
    rcases h with ⟨q, hq, hsat⟩
    have heq : q = l := by simpa using hq
    simpa [heq] using hsat
  · rintro ⟨hf, hg⟩
    refine ⟨hf, ?_⟩
    intro c hc
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc
    exact ⟨l, by simp, hg l hl⟩

def fromCluster : Outcome n → AcquiredExtension.Result (Fin n)
  | .unsupported => .unsupported
  | .unsatisfiable => .unsat
  | .witness values => .witness values.get

def solveWithCertificates (F : Formula (Fin n)) (goals : List (Literal (Fin n)))
    (supply : (parsed : Parsed n) → Certificate n parsed.blocks.length) :
    AcquiredExtension.Result (Fin n) :=
  match UniversalPush.UnifiedCompiler.solve F goals with
  | .unsupported => fromCluster (readRawCertificate (protectedSource F goals) supply)
  | .unsat => .unsat
  | .witness w => .witness w

theorem fallback_witness_sound (F : Formula (Fin n)) (goals : List (Literal (Fin n)))
    (supply : (parsed : Parsed n) → Certificate n parsed.blocks.length)
    (w : Fin n → Bool)
    (h : fromCluster (readRawCertificate (protectedSource F goals) supply) = .witness w) :
    Sat w F ∧ ∀ l ∈ goals, l.Sat w := by
  have hs := readRawCertificate_sound (protectedSource F goals) supply
  cases ho : readRawCertificate (protectedSource F goals) supply with
  | unsupported => simp [ho, fromCluster] at h
  | unsatisfiable => simp [ho, fromCluster] at h
  | witness values =>
      simp only [ho, fromCluster, AcquiredExtension.Result.witness.injEq] at h
      subst w
      rw [ho] at hs
      exact (protected_models F goals values.get).mp hs

theorem fallback_unsat_sound (F : Formula (Fin n)) (goals : List (Literal (Fin n)))
    (supply : (parsed : Parsed n) → Certificate n parsed.blocks.length)
    (h : fromCluster (readRawCertificate (protectedSource F goals) supply) = .unsat) :
    ¬ ∃ w, Sat w F ∧ ∀ l ∈ goals, l.Sat w := by
  have hs := readRawCertificate_sound (protectedSource F goals) supply
  cases ho : readRawCertificate (protectedSource F goals) supply with
  | unsupported => simp [ho, fromCluster] at h
  | witness values => simp [ho, fromCluster] at h
  | unsatisfiable =>
      rw [ho] at hs
      rintro ⟨w, hw⟩
      exact hs ⟨w, (protected_models F goals w).mpr hw⟩

theorem solve_witness_sound (F : Formula (Fin n)) (goals : List (Literal (Fin n)))
    (supply : (parsed : Parsed n) → Certificate n parsed.blocks.length)
    (w : Fin n → Bool) (h : solveWithCertificates F goals supply = .witness w) :
    Sat w F ∧ ∀ l ∈ goals, l.Sat w := by
  cases hs : UniversalPush.UnifiedCompiler.solve F goals with
  | unsupported =>
      exact fallback_witness_sound F goals supply w (by
        simpa only [solveWithCertificates, hs] using h)
  | unsat => simp [solveWithCertificates, hs] at h
  | witness v =>
      have heq : v = w := by simpa [solveWithCertificates, hs] using h
      subst w
      exact UniversalPush.UnifiedCompiler.solve_witness_sound F goals v hs

theorem solve_unsat_sound (F : Formula (Fin n)) (goals : List (Literal (Fin n)))
    (supply : (parsed : Parsed n) → Certificate n parsed.blocks.length)
    (h : solveWithCertificates F goals supply = .unsat) :
    ¬ ∃ w, Sat w F ∧ ∀ l ∈ goals, l.Sat w := by
  cases hs : UniversalPush.UnifiedCompiler.solve F goals with
  | unsupported =>
      exact fallback_unsat_sound F goals supply (by
        simpa only [solveWithCertificates, hs] using h)
  | unsat => exact UniversalPush.UnifiedCompiler.solve_unsat_sound F goals hs
  | witness v => simp [solveWithCertificates, hs] at h

theorem supported_old_answer_preserved (F : Formula (Fin n))
    (goals : List (Literal (Fin n)))
    (supply : (parsed : Parsed n) → Certificate n parsed.blocks.length)
    (h : UniversalPush.UnifiedCompiler.solve F goals ≠ .unsupported) :
    solveWithCertificates F goals supply = UniversalPush.UnifiedCompiler.solve F goals := by
  unfold solveWithCertificates
  cases hs : UniversalPush.UnifiedCompiler.solve F goals <;> simp_all

theorem unsupported_of_tag {V : Type} (r : AcquiredExtension.Result V)
    (h : UniversalPush.UnifiedCompiler.isUnsupported r = true) : r = .unsupported := by
  cases r <;> simp_all [UniversalPush.UnifiedCompiler.isUnsupported]

def k2Supply (parsed : Parsed 6) : Certificate 6 parsed.blocks.length :=
  .matching (Vector.ofFn (fun i => if i.val = 0 then 0 else 4))

def k4Supply (parsed : Parsed 12) : Certificate 12 parsed.blocks.length :=
  .hallCut Finset.univ

def isWitness {V : Type} : AcquiredExtension.Result V → Bool
  | .witness _ => true
  | _ => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem former_sat_fixed_point_now_decided :
    isWitness (solveWithCertificates UniversalPush.ColoringStall.source [] k2Supply) = true := by
  have ho := unsupported_of_tag _ UniversalPush.UnifiedCompiler.sat_fixed_source_unsupported
  rw [solveWithCertificates, ho]
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem former_unsat_fixed_point_now_decided :
    solveWithCertificates UniversalPush.ColoringStall.k4Source [] k4Supply = .unsat := by
  have ho := unsupported_of_tag _ UniversalPush.UnifiedCompiler.unsat_fixed_source_unsupported
  rw [solveWithCertificates, ho]
  rfl

end CompatibilityPush.ExtensionCompiler
