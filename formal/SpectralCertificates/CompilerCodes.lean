import SpectralCertificates.CompilerCertificate

/-! Check the reported Smith digits of the actual initial and final state of a chronological query. -/

namespace SpectralCertificates.CompilerCertificate

open Matrix
open scoped Matrix

structure Codes where
  initialCode : List Nat
  finalCode : List Nat
  deriving Lean.ToExpr

private def digits (c : Certificate) (values : List Nat) (i : Fin c.rank) : Nat :=
  values.getD i.val 0

/-- A digit lies in the attained coordinate interval and reconstructs the rotated image entry. -/
def Represents (s : Source) (c : Certificate) (z : Fin c.rank → ZMod s.modulus)
    (d : Fin c.rank → Nat) : Prop := ∀ i,
  d i < s.prime ^ (s.precision - exponent c i) ∧ z i = (d i : ZMod s.modulus) * scales _ s c i

instance (s c z d) : Decidable (Represents s c z d) := by unfold Represents; infer_instance

private def codeAt (s : Source) (c : Certificate) (z : Fin c.rank → ZMod s.modulus)
    (ds : List Nat) : Prop := ds.length = c.rank ∧ Represents s c z (digits c ds)

private instance (s c z ds) : Decidable (codeAt s c z ds) := by unfold codeAt; infer_instance

/-- A submitted list gives every coordinate of the unique bounded representation. -/
def ExactCode (s : Source) (c : Certificate) (z : Fin c.rank → ZMod s.modulus)
    (ds : List Nat) : Prop :=
  codeAt s c z ds ∧ ∀ other, Represents s c z other → other = digits c ds

private theorem single_unique (p n e a b : Nat) (hp : 0 < p) (ha : a < p ^ (n-e))
    (hb : b < p ^ (n-e)) (h : (a : ZMod (p^n)) * (p : ZMod (p^n)) ^ e = b * (p : ZMod (p^n)) ^ e) :
    a = b := by
  by_cases he : e ≤ n
  · have bound (v : Nat) (hv : v < p ^ (n-e)) : v * p^e < p^n := by
      calc v * p^e < p^(n-e) * p^e := Nat.mul_lt_mul_of_pos_right hv (pow_pos hp _)
        _ = p^n := by rw [← pow_add, Nat.sub_add_cancel he]
    have eq := (ZMod.natCast_eq_natCast_iff' (a*p^e) (b*p^e) (p^n)).1 (by simpa using h)
    rw [Nat.mod_eq_of_lt (bound a ha), Nat.mod_eq_of_lt (bound b hb)] at eq
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp e) eq
  · have zero : n-e=0 := Nat.sub_eq_zero_of_le (by omega)
    simp [zero] at ha hb
    omega

theorem compact_unique (s : Source) (c : Certificate) (z : Fin c.rank → ZMod s.modulus)
    (v w : Fin c.rank → Nat) (hp : 0 < s.prime) (hv : Represents s c z v) (hw : Represents s c z w) :
    v = w := by
  funext i
  exact single_unique _ _ _ _ _ hp (hv i).1 (hw i).1 ((hv i).2.symm.trans (hw i).2)

private theorem exact_of_codeAt (s : Source) (c : Certificate) (z : Fin c.rank → ZMod s.modulus)
    (ds : List Nat) (hp : 0 < s.prime) (h : codeAt s c z ds) : ExactCode s c z ds :=
  ⟨h, fun v hv => compact_unique s c z v _ hp hv h.2⟩

private def inputRow (s : Source) (q : Query) (conv : Entry → ZMod s.modulus) :=
  (matrix conv (d := 1) (r := s.dimension) [q.state]).row 0

/-- The checker can use the retained small matrices for the final code. -/
def CodesOK (s : Source) (c : Certificate) (q : Query) (codes : Codes) : Prop :=
  let M := interpret (Entry.residue s.modulus) s c
  let image := inputRow s q (Entry.residue s.modulus) ᵥ* M.P
  match q.word.mapM (castIndex s.actions.length) with
  | none => False
  | some w => codeAt s c (image ᵥ* M.V) codes.initialCode ∧
      codeAt s c ((image ᵥ* product M.T w) ᵥ* M.V) codes.finalCode

instance (s c q codes) : Decidable (CodesOK s c q codes) := by unfold CodesOK; split <;> infer_instance

/-- Both codes uniquely identify the rotated coordinates of the parsed initial state and
its actual full-source successor, with the canonical rational residue at this precision. -/
def CodesConclusion (s : Source) (c : Certificate) (q : Query) (codes : Codes) : Prop :=
  let M := interpret (Entry.fraction s.modulus) s c
  let x := inputRow s q (Entry.fraction s.modulus)
  match q.word.mapM (castIndex s.actions.length) with
  | none => False
  | some w => ExactCode s c ((x ᵥ* M.P) ᵥ* M.V) codes.initialCode ∧
      ExactCode s c (((x ᵥ* product M.A w) ᵥ* M.P) ᵥ* M.V) codes.finalCode

theorem codes_sound (s : Source) (c : Certificate) (q : Query) (codes : Codes)
    (accepted : Accepted s c) (queryProof : QueryAccepted s c q) (h : CodesOK s c q codes) :
    CodesConclusion s c q codes := by
  let M := interpret (Entry.residue s.modulus) s c
  have xeq : inputRow s q (Entry.residue s.modulus) = inputRow s q (Entry.fraction s.modulus) := by
    exact congrArg (fun m : Matrix (Fin 1) (Fin s.dimension) (ZMod s.modulus) => m.row 0)
      (matrix_residue_eq s.prime s.precision 1 s.dimension [q.state] queryProof.1 queryProof.2.1)
  unfold CodesConclusion
  rw [← interpret_residue_eq s c accepted.2.2.2.1, ← xeq]
  cases hw : q.word.mapM (castIndex s.actions.length) with
  | none => simp [CodesOK, hw] at h
  | some w =>
    have checked := h
    simp only [CodesOK, hw] at checked
    have words : product M.A w * M.P = M.P * product M.T w := by
      simpa only [Matrix.mul_one] using
        future_outputs M.A M.P M.P M.T 1 (Matrix.mul_one M.P) accepted.2.2.2.2.2.2.2.1 w
    constructor
    · exact exact_of_codeAt _ _ _ _ accepted.2.1.pos checked.1
    · change ExactCode s c (((inputRow s q (Entry.residue s.modulus) ᵥ* product M.A w) ᵥ* M.P) ᵥ* M.V) _
      rw [Matrix.vecMul_vecMul _ (product M.A w) M.P, words, ← Matrix.vecMul_vecMul _ M.P]
      exact exact_of_codeAt _ _ _ _ accepted.2.1.pos checked.2

end SpectralCertificates.CompilerCertificate
