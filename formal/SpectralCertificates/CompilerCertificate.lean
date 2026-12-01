import SpectralCertificates.CompilerAlphabet

/-! Algebraic replay for a row-state operator/observation certificate. -/

namespace SpectralCertificates.CompilerCertificate

open Matrix
open scoped Matrix

section ExactModel

variable {R : Type*} [CommRing R] {d r m : Nat} {Action : Type*}

/-- Chronological product in the source's row convention. -/
def product (A : Action → Matrix (Fin d) (Fin d) R) : List Action → Matrix (Fin d) (Fin d) R
  | [] => 1
  | a :: w => A a * product A w

/-- Seed inclusion and checked one-letter coordinates transport all word outputs. -/
theorem future_outputs (A : Action → Matrix (Fin d) (Fin d) R)
    (B : Matrix (Fin d) (Fin m) R) (P : Matrix (Fin d) (Fin r) R)
    (T : Action → Matrix (Fin r) (Fin r) R) (C : Matrix (Fin r) (Fin m) R)
    (hB : P * C = B) (hStep : ∀ a, A a * P = P * T a) (w : List Action) :
    product A w * B = P * (product T w * C) := by
  induction w with
  | nil => simpa [product] using hB.symm
  | cons a w ih =>
    simp only [product, Matrix.mul_assoc]
    rw [ih, ← Matrix.mul_assoc (A a), hStep a, Matrix.mul_assoc]

/-- An acquired column is replayed on the chronological word and output column
stored in its tag. The two directions characterize the exact protected quotient. -/
theorem future_iff_coordinates (A : Action → Matrix (Fin d) (Fin d) R)
    (B : Matrix (Fin d) (Fin m) R) (P : Matrix (Fin d) (Fin r) R)
    (T : Action → Matrix (Fin r) (Fin r) R) (C : Matrix (Fin r) (Fin m) R)
    (hB : P * C = B) (hStep : ∀ a, A a * P = P * T a)
    (hTag : ∀ j, ∃ (w : List Action) (c : Fin m), P.col j = (product A w * B).col c)
    (x y : Fin d → R) :
    (∀ w, x ᵥ* (product A w * B) = y ᵥ* (product A w * B)) ↔ x ᵥ* P = y ᵥ* P := by
  constructor
  · intro h
    funext j
    obtain ⟨w, c, tag⟩ := hTag j
    change x ⬝ᵥ P.col j = y ⬝ᵥ P.col j
    rw [tag]
    exact congrFun (h w) c
  · intro h w
    rw [future_outputs _ _ _ _ _ hB hStep, ← Matrix.vecMul_vecMul x P,
      ← Matrix.vecMul_vecMul y P, h]

def diagonal (s : Fin r → R) : Matrix (Fin d) (Fin r) R :=
  fun i j => if i.val = j.val then s j else 0

private theorem vec_diagonal (h : r ≤ d) (s : Fin r → R) (x : Fin d → R) (j : Fin r) :
    (x ᵥ* diagonal s) j = x (j.castLE h) * s j := by
  simp only [vecMul, dotProduct, diagonal]
  rw [Finset.sum_eq_single (j.castLE h)]
  · simp
  · intro i _ hij
    simp [show i.val ≠ j.val from fun he => hij (Fin.ext he)]
  · simp

/-- The actual source image consists of the Smith-coordinate divisibility
classes. The expression holds even for a zero ring or zero-dimensional source. -/
theorem smith_carrier (h : r ≤ d) (P : Matrix (Fin d) (Fin r) R)
    (U Ui : Matrix (Fin d) (Fin d) R) (V Vi : Matrix (Fin r) (Fin r) R)
    (s : Fin r → R) (hU : Ui * U = 1) (hV : V * Vi = 1)
    (smith : U * P * V = diagonal s) (z : Fin r → R) :
    (∃ x, x ᵥ* P = z) ↔ ∀ j, s j ∣ (z ᵥ* V) j := by
  have pv : P * V = Ui * diagonal s := by
    rw [← smith, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  constructor
  · rintro ⟨x, rfl⟩ j
    refine ⟨(x ᵥ* Ui) (j.castLE h), ?_⟩
    rw [Matrix.vecMul_vecMul, pv, ← Matrix.vecMul_vecMul, vec_diagonal h, mul_comm]
  · intro hz
    choose t ht using hz
    let y (i : Fin d) := if hi : i.val < r then t ⟨i.val, hi⟩ else 0
    have pre : y ᵥ* diagonal s = z ᵥ* V := by
      ext j
      rw [vec_diagonal h, ht j]
      simp [y, mul_comm]
    refine ⟨y ᵥ* U, ?_⟩
    have transported : ((y ᵥ* U) ᵥ* P) ᵥ* V = z ᵥ* V := by
      simpa only [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, smith] using pre
    have result := congrArg (fun v => v ᵥ* Vi) transported
    simpa only [Matrix.vecMul_vecMul, Matrix.mul_assoc, hV, Matrix.mul_one, Matrix.vecMul_one] using result

end ExactModel

/-- Declared dimensions travel with each actual matrix, including empty arrays. -/
def declaredMatrices (s : Source) (c : Certificate) : List (Nat × Nat × RawMatrix) :=
  let d := s.dimension
  let r := c.rank
  let m := s.outputs
  [(d,m,s.output), (d,r,c.basis), (r,m,c.reducedOutput), (d,d,c.smith.left),
    (d,d,c.smith.leftInverse), (r,r,c.smith.right), (r,r,c.smith.rightInverse)] ++
    s.actions.map (fun M => (d,d,M)) ++ c.reducedActions.map (fun M => (r,r,M))

/-- Shape, integral coefficients, ordered Smith exponents and actual tag indices
are checked before any zero defaults can affect a rectangular array lookup. -/
def wellFormed (s : Source) (c : Certificate) : Bool :=
  c.reducedActions.length == s.actions.length && c.tags.length == c.rank &&
    c.tags.all (fun t => decide (t.output < s.outputs) && t.word.all (fun i => decide (i < s.actions.length))) &&
    c.smith.exponents.length == c.rank && decide (c.smith.exponents.Pairwise (· ≤ ·)) &&
    (declaredMatrices s c).all (fun (h,w,M) => entriesOK s.prime h w M && inversesOK s.modulus M)

@[ext] structure Model (R : Type*) (d m r a : Nat) where
  A : Fin a → Matrix (Fin d) (Fin d) R
  B : Matrix (Fin d) (Fin m) R
  P : Matrix (Fin d) (Fin r) R
  T : Fin a → Matrix (Fin r) (Fin r) R
  C : Matrix (Fin r) (Fin m) R
  U : Matrix (Fin d) (Fin d) R
  Ui : Matrix (Fin d) (Fin d) R
  V : Matrix (Fin r) (Fin r) R
  Vi : Matrix (Fin r) (Fin r) R

def interpret {R : Type*} (conv : Entry → R) (s : Source) (c : Certificate) :
    Model R s.dimension s.outputs c.rank s.actions.length where
  A i := matrix conv (s.actions.get i)
  B := matrix conv s.output
  P := matrix conv c.basis
  T i := matrix conv (c.reducedActions[i.val]?.getD [])
  C := matrix conv c.reducedOutput
  U := matrix conv c.smith.left
  Ui := matrix conv c.smith.leftInverse
  V := matrix conv c.smith.right
  Vi := matrix conv c.smith.rightInverse

/-- The complete finite interpretation agrees with conventional modular fractions
on the source, reduced actions, tags' basis, and both integral Smith charts. -/
theorem interpret_residue_eq (s : Source) (c : Certificate) (h : wellFormed s c = true) :
    interpret (Entry.residue s.modulus) s c = interpret (Entry.fraction s.modulus) s c := by
  simp only [wellFormed, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  have checked {d r : Nat} {g : RawMatrix} (hg : (d,r,g) ∈ declaredMatrices s c) :
      matrix (d := d) (r := r) (Entry.residue s.modulus) g = matrix (Entry.fraction s.modulus) g :=
    matrix_residue_eq _ _ _ _ _ (h.2 _ hg).1 (h.2 _ hg).2
  apply Model.ext
  · funext i
    apply checked
    simp [declaredMatrices]
  · apply checked; simp [declaredMatrices]
  · apply checked; simp [declaredMatrices]
  · funext i
    have len : c.reducedActions.length = s.actions.length := h.1.1.1.1.1
    have hi : i.val < c.reducedActions.length := len.symm ▸ i.isLt
    dsimp [interpret]
    rw [List.getElem?_eq_getElem hi]
    apply checked
    simp [declaredMatrices]
  all_goals (apply checked; simp [declaredMatrices])

def castIndex (bound i : Nat) : Option (Fin bound) :=
  if h : i < bound then some ⟨i,h⟩ else none

section MatrixChecks
variable {R : Type*} [CommRing R] [DecidableEq R] {d m r a : Nat}

def Model.tagOK (M : Model R d m r a) (j : Fin r) (tag : Tag) : Prop :=
  match tag.word.mapM (castIndex a), castIndex m tag.output with
  | some w, some i => M.P.col j = (product M.A w * M.B).col i
  | _, _ => False

instance (M : Model R d m r a) (j : Fin r) (tag : Tag) : Decidable (M.tagOK j tag) := by
  unfold Model.tagOK
  split <;> infer_instance

omit [DecidableEq R] in
private theorem tag_value (M : Model R d m r a) (j : Fin r) (tag : Tag) (h : M.tagOK j tag) :
    ∃ w i, M.P.col j = (product M.A w * M.B).col i := by
  unfold Model.tagOK at h
  split at h
  · exact ⟨_, _, h⟩
  · contradiction

/-- Both change-of-basis matrices and their integral inverses are checked. -/
abbrev Model.Equations (M : Model R d m r a) (s : Fin r → R) (tags : Fin r → Tag) : Prop :=
  M.P * M.C = M.B ∧ (∀ i, M.A i * M.P = M.P * M.T i) ∧
  (∀ j, M.tagOK j (tags j)) ∧ M.U * M.Ui = 1 ∧ M.Ui * M.U = 1 ∧
  M.V * M.Vi = 1 ∧ M.Vi * M.V = 1 ∧ M.U * M.P * M.V = diagonal s

end MatrixChecks

private def tags (c : Certificate) (i : Fin c.rank) : Tag := c.tags[i.val]?.getD default
def exponent (c : Certificate) (i : Fin c.rank) : Nat := c.smith.exponents[i.val]?.getD 0
def scales (R : Type*) [CommRing R] (s : Source) (c : Certificate) (i : Fin c.rank) : R :=
  (s.prime : R) ^ exponent c i

def OptionalOK (s : Source) (c : Certificate) : Prop :=
  match s.uncertainty, c.alphabet with
  | none, none => True
  | some u, some a => AlphabetOK s.prime u a ∧ inversesOK s.modulus u.nominal = true ∧
      a.generators.all (inversesOK s.modulus) = true
  | _, _ => False

instance (s c) : Decidable (OptionalOK s c) := by unfold OptionalOK; split <;> infer_instance

def OptionalConclusion (s : Source) (c : Certificate) : Prop :=
  match s.uncertainty, c.alphabet with
  | none, none => True
  | some u, some a => AlphabetConclusion s.prime u a
  | _, _ => False

/-- Decision on parsed source and certificate data, including exact rational identities
and the finite reduction used by the executor. -/
abbrev Accepted (s : Source) (c : Certificate) : Prop :=
  c.source = s ∧ s.prime.Prime ∧ c.rank ≤ s.dimension ∧ wellFormed s c = true ∧
  OptionalOK s c ∧
  (interpret Entry.rational s c).Equations (scales ℚ s c) (tags c) ∧
  (interpret (Entry.residue s.modulus) s c).Equations (scales (ZMod s.modulus) s c) (tags c)

/-- The actual reduced executor, exact observational equivalence and attainable
Smith-coordinate carrier for a specified arithmetic interpretation. -/
def Conclusion (R : Type*) [CommRing R] (s : Source) (c : Certificate) (conv : Entry → R) : Prop :=
  let M := interpret conv s c
  (∀ w, product M.A w * M.B = M.P * (product M.T w * M.C)) ∧
  (∀ x y, (∀ w, x ᵥ* (product M.A w * M.B) = y ᵥ* (product M.A w * M.B)) ↔
    x ᵥ* M.P = y ᵥ* M.P) ∧
  (∀ z, (∃ x, x ᵥ* M.P = z) ↔ ∀ j, scales R s c j ∣ (z ᵥ* M.V) j)

private theorem from_equations {R : Type*} [CommRing R] [DecidableEq R] (conv : Entry → R)
    (s : Source) (c : Certificate) (hr : c.rank ≤ s.dimension)
    (eq : (interpret conv s c).Equations (scales R s c) (tags c)) : Conclusion R s c conv := by
  obtain ⟨hB, hStep, hTags, _, hU, hV, _, smith⟩ := eq
  refine ⟨future_outputs _ _ _ _ _ hB hStep, ?_, ?_⟩
  · exact future_iff_coordinates _ _ _ _ _ hB hStep (fun j => tag_value _ _ _ (hTags j))
  · exact smith_carrier hr _ _ _ _ _ _ hU hV smith

/-- Soundness refers to exactly the matrices and chronological tags in the parsed
certificate and the source supplied independently by the caller. -/
theorem accepted_sound (s : Source) (c : Certificate) (h : Accepted s c) :
    Conclusion ℚ s c Entry.rational ∧
    Conclusion (ZMod s.modulus) s c (Entry.residue s.modulus) := by
  obtain ⟨_, _, hr, _, _, hRat, hRes⟩ := h
  exact ⟨from_equations _ s c hr hRat, from_equations _ s c hr hRes⟩

/-- Canonical finite modular fractions have exactly the checked observation contract. -/
theorem accepted_canonical (s : Source) (c : Certificate) (h : Accepted s c) :
    Conclusion (ZMod s.modulus) s c (Entry.fraction s.modulus) := by
  have hc := (accepted_sound s c h).2
  unfold Conclusion at hc ⊢
  rw [← interpret_residue_eq s c h.2.2.2.1]
  exact hc

theorem accepted_uncertainty (s : Source) (c : Certificate) (h : Accepted s c) :
    OptionalConclusion s c := by
  have ho := h.2.2.2.2.1
  cases hu : s.uncertainty <;> cases ha : c.alphabet <;>
    simp only [OptionalOK, OptionalConclusion, hu, ha] at ho ⊢
  all_goals first | exact ho | exact alphabet_sound _ _ _ ho.1

/-- A prime-power cyclic coordinate has exactly the number of multiples left
after the Smith exponent consumes the corresponding precision. -/
theorem multiple_count {p : Nat} (hp : 0 < p) (n e : Nat) :
    Nat.card {z : ZMod (p ^ n) // (p : ZMod (p ^ n)) ^ e ∣ z} = p ^ (n - e) := by
  let a : ZMod (p ^ n) := p ^ e
  let f : {z : ZMod (p^n) // a ∣ z} ≃ AddSubgroup.zmultiples a :=
    Equiv.subtypeEquivRight fun z => by
      rw [AddSubgroup.mem_zmultiples_iff]
      constructor
      · rintro ⟨t, rfl⟩
        obtain ⟨k, rfl⟩ := ZMod.intCast_surjective t
        exact ⟨k, by simp [zsmul_eq_mul, mul_comm]⟩
      · rintro ⟨k, rfl⟩
        refine ⟨(k : ZMod (p^n)), ?_⟩
        simp [zsmul_eq_mul, mul_comm]
  change Nat.card {z : ZMod (p^n) // a ∣ z} = _
  rw [Nat.card_congr f, Nat.card_zmultiples]
  change addOrderOf ((p : ZMod (p ^ n)) ^ e) = _
  rw [← Nat.cast_pow, ZMod.addOrderOf_coe _ (pow_ne_zero _ hp.ne')]
  rcases le_total e n with h | h
  · rw [Nat.gcd_eq_right (pow_dvd_pow _ h)]
    apply Nat.div_eq_of_eq_mul_right (pow_pos hp _)
    rw [← pow_add]
    congr 1
    omega
  · rw [Nat.gcd_eq_left (pow_dvd_pow _ h), Nat.div_self (pow_pos hp _), Nat.sub_eq_zero_of_le h, pow_zero]

private def carrierEquiv {R : Type*} [CommRing R] {d r : Nat} (P : Matrix (Fin d) (Fin r) R)
    (V Vi : Matrix (Fin r) (Fin r) R) (s : Fin r → R) (hv : V * Vi = 1) (hi : Vi * V = 1)
    (h : ∀ z, (∃ x, x ᵥ* P = z) ↔ ∀ j, s j ∣ (z ᵥ* V) j) :
    {z // ∃ x, x ᵥ* P = z} ≃ ((j : Fin r) → {t : R // s j ∣ t}) where
  toFun z j := ⟨(z.val ᵥ* V) j, (h z.val).mp z.property j⟩
  invFun y := ⟨(fun j => (y j).val) ᵥ* Vi, (h _).mpr (by
    rw [Matrix.vecMul_vecMul, hi, Matrix.vecMul_one]
    exact fun j => (y j).property)⟩
  left_inv z := Subtype.ext (by simp [Matrix.vecMul_vecMul, hv])
  right_inv y := funext fun j => Subtype.ext (by simp [Matrix.vecMul_vecMul, hi])

/-- Exact finite cardinality for the independently parsed source at its requested precision. -/
theorem accepted_count (s : Source) (c : Certificate) (h : Accepted s c) :
    let M := interpret (Entry.residue s.modulus) s c
    Nat.card {z // ∃ x, x ᵥ* M.P = z} = s.prime ^ ∑ i, (s.precision - exponent c i) := by
  have carrier := (accepted_sound s c h).2.2.2
  obtain ⟨_, hp, _, _, _, _, _, _, _, _, _, hv, hi, _⟩ := h
  let M := interpret (Entry.residue s.modulus) s c
  let e := carrierEquiv M.P M.V M.Vi (scales _ s c) hv hi carrier
  change Nat.card {z // ∃ x, x ᵥ* M.P = z} = _
  rw [Nat.card_congr e, Nat.card_pi]
  simpa [scales, multiple_count hp.pos] using
    Finset.prod_pow_eq_pow_sum Finset.univ (fun i => s.precision - exponent c i) s.prime

/-- All chronological observations of an original finite-precision state. Only
the caller's independent source enters this equivalence relation. -/
noncomputable def sourceObservations (s : Source) (x : Fin s.dimension → ZMod s.modulus)
    (w : List (Fin s.actions.length)) : Fin s.outputs → ZMod s.modulus :=
  let A (i : Fin s.actions.length) := matrix (d := s.dimension) (r := s.dimension)
    (Entry.fraction s.modulus) (s.actions.get i)
  x ᵥ* (product A w * matrix (Entry.fraction s.modulus) s.output)

/-- The Smith exponents count all-word observational equivalence classes of the
original source at its requested precision. -/
theorem accepted_observation_classes (s : Source) (c : Certificate) (h : Accepted s c) :
    Nat.card (Quotient (Setoid.ker (sourceObservations s))) =
      s.prime ^ ∑ i, (s.precision - exponent c i) := by
  let M := interpret (Entry.fraction s.modulus) s c
  let code := fun (x : Fin s.dimension → ZMod s.modulus) => x ᵥ* M.P
  have ker : Setoid.ker (sourceObservations s) = Setoid.ker code := by
    ext x y
    change (sourceObservations s x = sourceObservations s y) ↔ x ᵥ* M.P = y ᵥ* M.P
    rw [funext_iff]
    exact (accepted_canonical s c h).2.1 x y
  rw [ker, Nat.card_congr (Setoid.quotientKerEquivRange code)]
  change Nat.card {z // ∃ x, x ᵥ* (interpret (Entry.fraction s.modulus) s c).P = z} = _
  rw [← interpret_residue_eq s c h.2.2.2.1]
  exact accepted_count s c h

structure Query where
  state : List Entry
  word : List Nat
  output : List Nat
  deriving Lean.ToExpr

private def Query.x (s : Source) (q : Query) (i : Fin s.dimension) : ZMod s.modulus :=
  (q.state[i.val]?.getD ⟨0,1⟩).residue s.modulus

private def Query.y (s : Source) (q : Query) (i : Fin s.outputs) : ZMod s.modulus :=
  q.output[i.val]?.getD 0

def reducedAnswer (s : Source) (c : Certificate) (q : Query) : Prop :=
  let M := interpret (Entry.residue s.modulus) s c
  match q.word.mapM (castIndex s.actions.length) with
  | none => False
  | some w => (q.x s ᵥ* M.P) ᵥ* (product M.T w * M.C) = q.y s

instance (s c q) : Decidable (reducedAnswer s c q) := by
  unfold reducedAnswer
  split <;> infer_instance

abbrev QueryAccepted (s : Source) (c : Certificate) (q : Query) : Prop :=
  entriesOK s.prime 1 s.dimension [q.state] = true ∧ inversesOK s.modulus [q.state] = true ∧
  q.output.length = s.outputs ∧ (∀ n ∈ q.output, n < s.modulus) ∧ reducedAnswer s c q

/-- State values, chronological query word and submitted output all come from
the parsed query. The checked reduced result equals the full source's answer. -/
def QueryConclusion (s : Source) (c : Certificate) (q : Query) : Prop :=
  let M := interpret (Entry.fraction s.modulus) s c
  let x := (matrix (Entry.fraction s.modulus) (d := 1) (r := s.dimension) [q.state]).row 0
  match q.word.mapM (castIndex s.actions.length) with
  | none => False
  | some w => x ᵥ* (product M.A w * M.B) = q.y s

theorem query_sound (s : Source) (c : Certificate) (q : Query)
    (h : Accepted s c) (hq : QueryAccepted s c q) : QueryConclusion s c q := by
  obtain ⟨shape, inverses, _, _, computed⟩ := hq
  have words := (accepted_sound s c h).2.1
  have state := matrix_residue_eq s.prime s.precision 1 s.dimension [q.state] shape inverses
  have x : (matrix (Entry.fraction s.modulus) (d := 1) (r := s.dimension) [q.state]).row 0 = q.x s :=
    congrArg (fun M : Matrix (Fin 1) (Fin s.dimension) (ZMod s.modulus) => M.row 0) state.symm
  unfold QueryConclusion
  rw [← interpret_residue_eq s c h.2.2.2.1, x]
  unfold reducedAnswer at computed
  split at computed
  · rename_i no
    simp_all
  · rename_i w hw
    simp only [hw]
    rw [words w, ← Matrix.vecMul_vecMul]
    exact computed

def QueryOK (s : Source) (c : Certificate) : Option Query → Prop
  | none => True
  | some q => QueryAccepted s c q

instance (s c q) : Decidable (QueryOK s c q) := by cases q <;> unfold QueryOK <;> infer_instance

def QueryClaim (s : Source) (c : Certificate) : Option Query → Prop
  | none => True
  | some q => QueryConclusion s c q

theorem optional_query_sound (s c q) (h : Accepted s c) (hq : QueryOK s c q) : QueryClaim s c q := by
  cases q with
  | none => trivial
  | some v => exact query_sound s c v h hq

end SpectralCertificates.CompilerCertificate
