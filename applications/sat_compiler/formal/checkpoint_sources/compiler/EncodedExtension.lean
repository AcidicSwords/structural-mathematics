import ExtensionCompiler
import EncodedCompiler

/-! Actual encoded-CNFSAT interface for the extended, sound partial compiler.
Certificate production remains explicit. Unsupported is never read as UNSAT. -/

namespace CompatibilityPush.EncodedExtension

open PvsNP PreservationPush GlobalPush ClusterMatching

abbrev Provider := (n : Nat) → (parsed : Parsed n) → Certificate n parsed.blocks.length

def solveFormula (F : CNF.Formula Nat) (supply : Provider) : AcquiredExtension.Result Nat :=
  match ExtensionCompiler.solveWithCertificates (QuadraticCircuit.boundedFormula F) []
      (supply _) with
  | .unsupported => .unsupported
  | .unsat => .unsat
  | .witness w => .witness (w ∘ QuadraticCircuit.capIndex
      (UniversalPush.EncodedCompiler.codeLength F))

theorem solveFormula_witness (F : CNF.Formula Nat) (supply : Provider) (w : Nat → Bool)
    (h : solveFormula F supply = .witness w) : CNF.Sat w F := by
  cases hs : ExtensionCompiler.solveWithCertificates (QuadraticCircuit.boundedFormula F) []
      (supply _) with
  | unsupported => simp [solveFormula, hs] at h
  | unsat => simp [solveFormula, hs] at h
  | witness v =>
      simp only [solveFormula, hs, AcquiredExtension.Result.witness.injEq] at h
      subst w
      have hm := (ExtensionCompiler.solve_witness_sound _ [] (supply _) v hs).1
      exact (CNF.sat_mapAtoms v (QuadraticCircuit.capIndex
        (UniversalPush.EncodedCompiler.codeLength F)) F).mp hm

theorem solveFormula_unsat (F : CNF.Formula Nat) (supply : Provider)
    (h : solveFormula F supply = .unsat) : ¬ CNF.Satisfiable F := by
  cases hs : ExtensionCompiler.solveWithCertificates (QuadraticCircuit.boundedFormula F) []
      (supply _) with
  | unsupported => simp [solveFormula, hs] at h
  | witness v => simp [solveFormula, hs] at h
  | unsat =>
      have hn := ExtensionCompiler.solve_unsat_sound
        (QuadraticCircuit.boundedFormula F) [] (supply _) hs
      intro hf
      obtain ⟨v, hv⟩ := (QuadraticCircuit.boundedFormula_satisfiable_iff F).mpr hf
      exact hn ⟨v, hv, by simp⟩

def solveWord (word : List Bool) (supply : Provider) : AcquiredExtension.Result Nat :=
  match CNFCode.decode word with
  | none => .unsat
  | some F => solveFormula F supply

theorem solveWord_encode (F : CNF.Formula Nat) (supply : Provider) :
    solveWord (CNFCode.encode F) supply = solveFormula F supply := by
  simp only [solveWord, CNFCode.decode_encode]

theorem solveWord_invalid (word : List Bool) (supply : Provider)
    (h : CNFCode.decode word = none) : solveWord word supply = .unsat := by
  simp only [solveWord, h]

theorem solveWord_witness (word : List Bool) (supply : Provider) (w : Nat → Bool)
    (h : solveWord word supply = .witness w) :
    ∃ F, CNFCode.decode word = some F ∧ CNF.Sat w F := by
  cases hd : CNFCode.decode word with
  | none => simp [solveWord, hd] at h
  | some F =>
      have hs : solveFormula F supply = .witness w := by
        simpa only [solveWord, hd] using h
      exact ⟨F, rfl, solveFormula_witness F supply w hs⟩

theorem solveWord_accepts_CNFSAT (word : List Bool) (supply : Provider) (w : Nat → Bool)
    (h : solveWord word supply = .witness w) : word ∈ CNFSAT := by
  obtain ⟨F, hd, hw⟩ := solveWord_witness word supply w h
  exact ⟨F, hd, w, hw⟩

theorem solveWord_unsat (word : List Bool) (supply : Provider)
    (h : solveWord word supply = .unsat) : word ∉ CNFSAT := by
  cases hd : CNFCode.decode word with
  | none => exact UniversalPush.EncodedCompiler.invalid_not_CNFSAT word hd
  | some F =>
      have hs : solveFormula F supply = .unsat := by simpa only [solveWord, hd] using h
      rintro ⟨G, hg, hsat⟩
      rw [hd] at hg
      have he : F = G := Option.some.inj hg
      subst G
      exact solveFormula_unsat F supply hs hsat

end CompatibilityPush.EncodedExtension
