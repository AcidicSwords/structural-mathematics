import SpectralCertificates.CompilerCodes

namespace SpectralCertificates.ExecutorCoordinates

open CompilerCertificate Matrix
open scoped Matrix

/-- Embed a compact digit tuple at the front of the Smith row, pad by zero, and use the
submitted integral left chart to obtain a canonical full state at the requested precision. -/
noncomputable def compactRepresentative (s : Source) (c : Certificate) (d : Fin c.rank → Nat) :
    Fin s.dimension → ZMod s.modulus :=
  (fun i : Fin s.dimension =>
    if h : i.val < c.rank then (d ⟨i.val,h⟩ : ZMod s.modulus) else 0) ᵥ*
      (interpret (Entry.fraction s.modulus) s c).U

/-- The published bounds describe attained states. The explicit section reconstructs its digits,
and its whole observational class consists exactly of the states represented by those digits. -/
theorem compact_representative_correct (s : Source) (c : Certificate) (h : Accepted s c)
    (d : Fin c.rank → Nat) (hd : ∀ i, d i < s.prime^(s.precision-exponent c i)) :
    let M := interpret (Entry.fraction s.modulus) s c
    let r := compactRepresentative s c d
    Represents s c ((r ᵥ* M.P) ᵥ* M.V) d ∧
      ∀ x, Represents s c ((x ᵥ* M.P) ᵥ* M.V) d ↔ sourceObservations s x = sourceObservations s r := by
  let M := interpret (Entry.fraction s.modulus) s c
  let r := compactRepresentative s c d
  have eq := h.2.2.2.2.2.2
  rw [interpret_residue_eq s c h.2.2.2.1] at eq
  obtain ⟨_, _, _, _, _, hv, _, smith⟩ := eq
  change M.U * M.P * M.V = _ at smith
  change M.V * M.Vi = 1 at hv
  let pad (i : Fin s.dimension) : ZMod s.modulus :=
    if hi : i.val < c.rank then d ⟨i.val,hi⟩ else 0
  have rep : Represents s c ((r ᵥ* M.P) ᵥ* M.V) d := by
    intro i
    refine ⟨hd i, ?_⟩
    change (((pad ᵥ* M.U) ᵥ* M.P) ᵥ* M.V) i = _
    rw [Matrix.vecMul_vecMul pad, Matrix.vecMul_vecMul pad, smith]
    simp only [vecMul, dotProduct, CompilerCertificate.diagonal]
    rw [Finset.sum_eq_single (i.castLE h.2.2.1)]
    · simp [pad]
    · intro j _ hj
      simp [show j.val ≠ i.val from fun hv' => hj (Fin.ext hv')]
    · simp
  refine ⟨rep, ?_⟩
  intro x
  have ker : sourceObservations s x = sourceObservations s r ↔ x ᵥ* M.P = r ᵥ* M.P := by
    rw [funext_iff]
    exact (accepted_canonical s c h).2.1 x r
  rw [ker]
  constructor
  · intro hx
    have same : (x ᵥ* M.P) ᵥ* M.V = (r ᵥ* M.P) ᵥ* M.V :=
      funext fun i => (hx i).2.trans (rep i).2.symm
    have unrotate := congrArg (fun z => z ᵥ* M.Vi) same
    simpa only [Matrix.vecMul_vecMul _ M.V, hv, Matrix.vecMul_one] using unrotate
  · intro hx
    rw [hx]
    exact rep

/-- A successful ground replay identifies the entire protected future of the original state
and of its chronological successor from their two published compact codes. -/
theorem replayed_code_observations (s : Source) (c : Certificate) (q : Query) (k : Codes)
    (hc : Accepted s c) (hq : QueryAccepted s c q) (hk : CodesOK s c q k) :
    let M := interpret (Entry.fraction s.modulus) s c
    let x := (matrix (Entry.fraction s.modulus) (d := 1) (r := s.dimension) [q.state]).row 0
    match q.word.mapM (castIndex s.actions.length) with
    | none => False
    | some w =>
      sourceObservations s x =
        sourceObservations s (compactRepresentative s c (fun i => k.initialCode.getD i.val 0)) ∧
      sourceObservations s (x ᵥ* product M.A w) =
        sourceObservations s (compactRepresentative s c (fun i => k.finalCode.getD i.val 0)) := by
  let M := interpret (Entry.fraction s.modulus) s c
  have agrees (x : Fin s.dimension → ZMod s.modulus) (d : Fin c.rank → Nat)
      (hr : Represents s c ((x ᵥ* M.P) ᵥ* M.V) d) :
      sourceObservations s x = sourceObservations s (compactRepresentative s c d) :=
    ((compact_representative_correct s c hc d (fun i => (hr i).1)).2 x).mp hr
  have exactCodes := codes_sound s c q k hc hq hk
  cases hw : q.word.mapM (castIndex s.actions.length) with
  | none => simp only [CodesConclusion, hw] at exactCodes
  | some w =>
    simp only [CodesConclusion, hw] at exactCodes
    exact ⟨agrees _ _ exactCodes.1.1.2, agrees _ _ exactCodes.2.1.2⟩

end SpectralCertificates.ExecutorCoordinates
