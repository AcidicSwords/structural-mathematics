import SpectralCertificates.OccurrenceFlow
import SpectralCertificates.KroneckerIdentity
import Mathlib.Data.Nat.Size

/-! IG.09: signed rational circuits, shared positive outputs, and the guarded identity test. -/

namespace SpectralCertificates.SignedCircuit

open MvPolynomial
open scoped NNRat

abbrev Exponent (d : ℕ) := Fin d →₀ ℕ
abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℚ

/-- Rational monomial leaves include constants and individual variables. All references are earlier indices. -/
inductive Gate (d n : ℕ) where
  | leaf (coefficient : ℚ) (exponent : Exponent d)
  | add (left right : Fin n)
  | sub (left right : Fin n)
  | mul (left right : Fin n)

inductive Circuit (d : ℕ) : ℕ → Type where
  | empty : Circuit d 0
  | append {n : ℕ} (earlier : Circuit d n) (last : Gate d n) : Circuit d (n+1)

noncomputable def Gate.eval {d n : ℕ} (g : Gate d n) (v : Fin n → Poly d) : Poly d :=
  match g with
  | .leaf c a => monomial a c
  | .add i j => v i + v j
  | .sub i j => v i - v j
  | .mul i j => v i * v j

noncomputable def poly {d : ℕ} : {n : ℕ} → Circuit d n → Fin n → Poly d
  | _, .empty => Fin.elim0
  | _, .append c g => Fin.lastCases (g.eval (poly c)) (poly c)

def Gate.bound {d n : ℕ} (g : Gate d n) (v : Fin n → ℕ) : ℕ :=
  match g with
  | .leaf _ a => a.sum fun _ k => k
  | .add i j | .sub i j => max (v i) (v j)
  | .mul i j => v i + v j

def degree {d : ℕ} : {n : ℕ} → Circuit d n → Fin n → ℕ
  | _, .empty => Fin.elim0
  | _, .append c g => Fin.lastCases (g.bound (degree c)) (degree c)

def Gate.leafSize {d n : ℕ} : Gate d n → ℕ
  | .leaf _ a => a.sum fun _ k => k
  | _ => 0

def largestLeaf {d : ℕ} : {n : ℕ} → Circuit d n → ℕ
  | _, .empty => 0
  | _, .append c g => max (largestLeaf c) g.leafSize

/-- Both output roots live in one stored positive DAG. References, including repeats, are shared. -/
structure Bundle (d : ℕ) (I : Type*) where
  nodes : ℕ
  dag : OccurrenceFlow.Circuit d nodes
  port : I → Fin nodes

variable {d n : ℕ} {I K : Type*}

private def relabel (b : Bundle d I) (f : K → I) : Bundle d K :=
  ⟨b.nodes,b.dag,b.port ∘ f⟩

private def shift {m : ℕ} : OccurrenceFlow.Gate d m → OccurrenceFlow.Gate d (m+1)
  | .leaf c h a => .leaf c h a
  | .sum i j => .sum i.castSucc j.castSucc
  | .product i j => .product i.castSucc j.castSucc

private def two (b : Bundle d I) (p q : OccurrenceFlow.Gate d b.nodes) : Bundle d (I ⊕ Bool) where
  nodes := b.nodes+2
  dag := (b.dag.append p).append (shift q)
  port := Sum.elim (fun i => (b.port i).castSucc.castSucc)
    (fun pos => if pos then (Fin.last b.nodes).castSucc else Fin.last (b.nodes+1))

/-- Paired leaves use the same positive monomial offset, even for a zero source coefficient. -/
def raisedCoefficient (q : ℚ) : ℚ≥0 := ⟨max q 0 + 1,by positivity⟩
private theorem raised_ne (q : ℚ) : raisedCoefficient q ≠ 0 := by
  intro eq
  have h := congrArg (fun x : ℚ≥0 => (x : ℚ)) eq
  change max q 0 + 1 = 0 at h
  linarith [le_max_right q 0]

private def plus (b : Bundle d I) (i j : I) : OccurrenceFlow.Gate d b.nodes := .sum (b.port i) (b.port j)
private def times (b : Bundle d I) (i j : I) : OccurrenceFlow.Gate d b.nodes := .product (b.port i) (b.port j)

private def emit (b : Bundle d (Fin n × Bool)) : Gate d n → Bundle d ((Fin n × Bool) ⊕ Bool)
  | .leaf q a => two b (.leaf (raisedCoefficient q) (raised_ne q) a)
                       (.leaf (raisedCoefficient (-q)) (raised_ne (-q)) a)
  | .add i j => two b (plus b (i,true) (j,true)) (plus b (i,false) (j,false))
  | .sub i j => two b (plus b (i,true) (j,false)) (plus b (i,false) (j,true))
  | .mul i j =>
    let u := two b (times b (i,true) (j,true)) (times b (i,false) (j,false))
    let v := two u (times u (.inl (i,true)) (.inl (j,false))) (times u (.inl (i,false)) (.inl (j,true)))
    let w := two v (plus v (.inl (.inr true)) (.inl (.inr false))) (plus v (.inr true) (.inr false))
    relabel w (Sum.elim (fun k => .inl (.inl (.inl k))) Sum.inr)

private def newPort (p : Fin (n+1) × Bool) : (Fin n × Bool) ⊕ Bool :=
  Fin.lastCases (.inr p.2) (fun i => .inl (i,p.2)) p.1

/-- Compile each topological node once, keeping both of its output port numbers. -/
def compile {d : ℕ} : {n : ℕ} → Circuit d n → Bundle d (Fin n × Bool)
  | _, .empty => ⟨0,.empty,fun p => p.1.elim0⟩
  | _, .append c g => relabel (emit (compile c) g) newPort

noncomputable def read (b : Bundle d I) (i : I) : Poly d :=
  MvPolynomial.map NNRat.coeHom (OccurrenceFlow.polynomials b.dag (b.port i))

private noncomputable def gateRead (b : Bundle d I) (g : OccurrenceFlow.Gate d b.nodes) : Poly d :=
  MvPolynomial.map NNRat.coeHom (g.eval (OccurrenceFlow.polynomials b.dag))

private theorem eval_leaf (a : ℚ≥0) (h : a ≠ 0) (e : Exponent d) (v : Fin n → OccurrenceFlow.Poly d) :
    (OccurrenceFlow.Gate.leaf a h e).eval v = monomial e a := rfl
private theorem eval_sum (i j : Fin n) (v : Fin n → OccurrenceFlow.Poly d) :
    (OccurrenceFlow.Gate.sum i j).eval v = v i + v j := rfl
private theorem eval_product (i j : Fin n) (v : Fin n → OccurrenceFlow.Poly d) :
    (OccurrenceFlow.Gate.product i j).eval v = v i * v j := rfl

private theorem read_relabel (b : Bundle d I) (f : K → I) (i : K) : read (relabel b f) i = read b (f i) := rfl

private theorem read_old (b : Bundle d I) (p q : OccurrenceFlow.Gate d b.nodes) (i : I) :
    read (two b p q) (.inl i) = read b i := by
  simp [read,two,OccurrenceFlow.polynomials]

private theorem read_positive (b : Bundle d I) (p q : OccurrenceFlow.Gate d b.nodes) :
    read (two b p q) (.inr true) = gateRead b p := by
  simp [read,two,gateRead,OccurrenceFlow.polynomials]

private theorem read_negative (b : Bundle d I) (p q : OccurrenceFlow.Gate d b.nodes) :
    read (two b p q) (.inr false) = gateRead b q := by
  cases q <;> simp [read,two,gateRead,shift,OccurrenceFlow.polynomials,eval_leaf,eval_sum,eval_product]

private theorem read_plus (b : Bundle d I) (u v : I) : gateRead b (plus b u v) = read b u + read b v := by
  simp [gateRead,plus,eval_sum,read]
private theorem read_times (b : Bundle d I) (u v : I) : gateRead b (times b u v) = read b u * read b v := by
  simp [gateRead,times,eval_product,read]

private theorem emit_old (b : Bundle d (Fin n × Bool)) (g : Gate d n) (k : Fin n × Bool) :
    read (emit b g) (.inl k) = read b k := by
  cases g <;> simp only [emit,read_relabel,Sum.elim_inl,read_old]

private theorem emit_pair (b : Bundle d (Fin n × Bool)) (g : Gate d n) :
    read (emit b g) (.inr true) - read (emit b g) (.inr false) =
      g.eval (fun i => read b (i,true) - read b (i,false)) := by
  cases g with
  | leaf q a =>
    simp only [emit,read_positive,read_negative,gateRead,eval_leaf,Gate.eval,
      MvPolynomial.map_monomial,← map_sub]
    congr 1
    change (max q 0 + 1) - (max (-q) 0 + 1) = q
    by_cases h : 0 ≤ q
    · rw [max_eq_left h,max_eq_right (by linarith)]; ring
    · rw [max_eq_right (le_of_not_ge h),max_eq_left (by linarith)]; ring
  | add i j => simp only [emit,read_positive,read_negative,read_plus,Gate.eval]; ring
  | sub i j => simp only [emit,read_positive,read_negative,read_plus,Gate.eval]; ring
  | mul i j =>
    simp only [emit,read_relabel,Sum.elim_inr,read_positive,read_negative,read_plus,read_times,read_old,Gate.eval]
    ring

/-- Each stored signed gate is the difference of the two actual roots wired to that gate. -/
theorem compile_correct (c : Circuit d n) (i : Fin n) :
    read (compile c) (i,true) - read (compile c) (i,false) = poly c i := by
  induction c with
  | empty => exact i.elim0
  | append c g ih =>
    induction i using Fin.lastCases with
    | cast i => simpa only [compile,read_relabel,newPort,Fin.lastCases_castSucc,emit_old,poly] using ih i
    | last =>
      simp only [compile,read_relabel,newPort,Fin.lastCases_last,poly,emit_pair]
      exact congrArg g.eval (funext ih)

/-- A product emits four products and two sums. Every other gate emits two nodes. -/
theorem compile_size (c : Circuit d n) : (compile c).nodes ≤ 6*n := by
  induction c with
  | empty => rfl
  | append c g ih =>
    cases g <;> simp only [compile,relabel,emit,two] <;> omega

/-- The locally propagated syntactic bound controls true total degree despite cancellation. -/
theorem totalDegree_le (c : Circuit d n) (i : Fin n) : (poly c i).totalDegree ≤ degree c i := by
  induction c with
  | empty => exact i.elim0
  | append c g ih =>
    induction i using Fin.lastCases with
    | cast i => simpa only [poly,degree,Fin.lastCases_castSucc] using ih i
    | last =>
      simp only [poly,degree,Fin.lastCases_last]
      cases g with
      | leaf q a => exact MvPolynomial.totalDegree_monomial_le a q
      | add i j => exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max (ih i) (ih j))
      | sub i j => exact (MvPolynomial.totalDegree_sub _ _).trans (max_le_max (ih i) (ih j))
      | mul i j => exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (ih i) (ih j))

def inputBound (c : Circuit d n) : ℕ := 2^n * max 1 (largestLeaf c)

theorem degree_le_inputBound (c : Circuit d n) : ∀ i, degree c i ≤ inputBound c := by
  induction c with
  | empty => intro i; exact i.elim0
  | @append k c g ih =>
    let L := max 1 (largestLeaf (c.append g))
    have hi (i : Fin k) : degree c i ≤ 2^k * L :=
      (ih i).trans (Nat.mul_le_mul_left _ (max_le_max_left _ (le_max_left _ _)))
    have amplify : L ≤ 2^k * L := Nat.le_mul_of_pos_left L (by positivity)
    have leaf : g.leafSize ≤ L := (le_max_right _ _).trans (le_max_right _ _)
    have double : 2^(k+1)*L = 2^k*L+2^k*L := by ring
    intro i
    change degree (c.append g) i ≤ 2^(k+1)*L
    rw [double]
    induction i using Fin.lastCases with
    | cast i => simpa only [degree,Fin.lastCases_castSucc] using (hi i).trans (Nat.le_add_right _ _)
    | last =>
      simp only [degree,Fin.lastCases_last]
      cases g with
      | leaf q a => exact (leaf.trans amplify).trans (Nat.le_add_right _ _)
      | add i j => exact (max_le (hi i) (hi j)).trans (Nat.le_add_right _ _)
      | sub i j => exact (max_le (hi i) (hi j)).trans (Nat.le_add_right _ _)
      | mul i j => exact add_le_add (hi i) (hi j)

/-- Every exponent coordinate in the original signed output fits in the certified Kronecker box. -/
theorem support_bound (c : Circuit d n) (i : Fin n) : KroneckerIdentity.Bounded (inputBound c) (poly c i) := by
  intro a ha j
  exact (MvPolynomial.monomial_le_degreeOf j ha).trans ((MvPolynomial.degreeOf_le_totalDegree _ _).trans
    ((totalDegree_le c i).trans (degree_le_inputBound c i)))

private def exponentOne (k : ℕ) : Exponent 1 where
  support := if k=0 then ∅ else {0}
  toFun := fun _ => k
  mem_support_toFun i := by rw [Subsingleton.elim i 0]; by_cases h : k=0 <;> simp [h]

private theorem exponentOne_eq (k : ℕ) : exponentOne k = Finsupp.single 0 k := by
  apply Finsupp.ext
  intro i
  rw [Subsingleton.elim i 0]
  simp [exponentOne]

private def univariateGate (B : ℕ) : Gate d n → Gate 1 n
  | .leaf q a => .leaf q (exponentOne (KroneckerIdentity.encodeDigits B a))
  | .add i j => .add i j
  | .sub i j => .sub i j
  | .mul i j => .mul i j

/-- Kronecker substitution changes the binary exponent of each leaf and leaves the DAG topology intact. -/
def substituteCircuit (B : ℕ) : {n : ℕ} → Circuit d n → Circuit 1 n
  | _, .empty => .empty
  | _, .append c g => (substituteCircuit B c).append (univariateGate B g)

noncomputable def univariate : Poly 1 →+* Polynomial ℚ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)

private theorem univariate_monomial (k : ℕ) (q : ℚ) :
    univariate (MvPolynomial.monomial (Finsupp.single 0 k) q) = Polynomial.monomial k q := by
  simp [univariate,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_single_index,
    Polynomial.C_mul_X_pow_eq_monomial]

theorem substitute_correct (B : ℕ) (c : Circuit d n) (i : Fin n) :
    univariate (poly (substituteCircuit B c) i) = KroneckerIdentity.substitute B (poly c i) := by
  induction c with
  | empty => exact i.elim0
  | append c g ih =>
    induction i using Fin.lastCases with
    | cast i => simpa only [substituteCircuit,poly,Fin.lastCases_castSucc] using ih i
    | last =>
      cases g <;> simp [substituteCircuit,poly,univariateGate,Gate.eval,exponentOne_eq,univariate_monomial,
        KroneckerIdentity.substitute_monomial,ih]

/-- Two nodes append the positive sentinel and add it to the selected original output. -/
def guardedCircuit (c : Circuit d n) (i : Fin n) : Circuit 1 (n+2) :=
  let B := KroneckerIdentity.base (inputBound c)
  ((substituteCircuit B c).append (.leaf 1 (exponentOne (B^d)))).append
    (.add (Fin.last n) i.castSucc)

theorem guarded_correct (c : Circuit d n) (i : Fin n) :
    univariate (poly (guardedCircuit c i) (Fin.last (n+1))) =
      KroneckerIdentity.guarded (inputBound c) (poly c i) := by
  simp [guardedCircuit,poly,Gate.eval,exponentOne_eq,univariate_monomial,substitute_correct,
    KroneckerIdentity.guarded,Polynomial.X_pow_eq_monomial]

private theorem positive_at_one {m : ℕ} (c : OccurrenceFlow.Circuit 1 m) (i : Fin m) :
    0 < Polynomial.eval 1 (univariate (MvPolynomial.map NNRat.coeHom (OccurrenceFlow.polynomials c i))) := by
  induction c with
  | empty => exact i.elim0
  | append c g ih =>
    induction i using Fin.lastCases with
    | cast i => simpa only [OccurrenceFlow.polynomials,Fin.lastCases_castSucc] using ih i
    | last =>
      simp only [OccurrenceFlow.polynomials,Fin.lastCases_last]
      cases g with
      | leaf q h a =>
        have single : a = Finsupp.single 0 (a 0) := by
          apply Finsupp.ext
          intro i
          rw [Subsingleton.elim i 0]; simp
        rw [single]
        simpa [eval_leaf,MvPolynomial.map_monomial,univariate_monomial,Polynomial.eval_monomial]
          using (show 0 < (q : ℚ) by exact_mod_cast pos_iff_ne_zero.mpr h)
      | sum i j => simpa [eval_sum] using add_pos (ih i) (ih j)
      | product i j => simpa [eval_product] using mul_pos (ih i) (ih j)

/-- A univariate difference of two nonzero positive DAG roots, presented to the order query. -/
def reduction (c : Circuit d n) (i : Fin n) : Bundle 1 Bool :=
  relabel (compile (guardedCircuit c i)) (fun pos => (Fin.last (n+1),pos))

theorem reduction_order_test (c : Circuit d n) (i : Fin n) :
    let b := reduction c i
    let P := univariate (read b true)
    let N := univariate (read b false)
    let M := KroneckerIdentity.base (inputBound c) ^ d
    b.nodes ≤ 6*(n+2) ∧ P ≠ 0 ∧ N ≠ 0 ∧ (P-N).coeff M = 1 ∧ P-N ≠ 0 ∧
      ((P-N).rootMultiplicity 0 = M ↔ poly c i = 0) ∧ ((P-N).rootMultiplicity 0 < M ↔ poly c i ≠ 0) := by
  dsimp only
  have nonzero (pos : Bool) : univariate (read (reduction c i) pos) ≠ 0 := by
    intro h
    have strictly := positive_at_one (reduction c i).dag ((reduction c i).port pos)
    change 0 < Polynomial.eval 1 (univariate (read (reduction c i) pos)) at strictly
    simp [h] at strictly
  have actual : univariate (read (reduction c i) true) - univariate (read (reduction c i) false) =
      KroneckerIdentity.guarded (inputBound c) (poly c i) := by
    rw [← map_sub]
    exact (congrArg univariate (compile_correct (guardedCircuit c i) (Fin.last (n+1)))).trans
      (guarded_correct c i)
  rw [actual]
  exact ⟨compile_size (guardedCircuit c i),nonzero true,nonzero false,
    KroneckerIdentity.guarded_order_test _ (support_bound c i)⟩

/-- Given an exact order procedure for promised-nonzero differences of positive DAGs, one query
decides identity of an arbitrary signed rational circuit at the submitted root. -/
def identityTest (order : Bundle 1 Bool → ℕ) (c : Circuit d n) (i : Fin n) : Bool :=
  decide (order (reduction c i) = KroneckerIdentity.base (inputBound c)^d)

theorem identityTest_correct (order : Bundle 1 Bool → ℕ) (correct : ∀ b : Bundle 1 Bool,
    let P := univariate (read b true)
    let N := univariate (read b false)
    P ≠ 0 → N ≠ 0 → P-N ≠ 0 → order b = (P-N).rootMultiplicity 0)
    (c : Circuit d n) (i : Fin n) : identityTest order c i = true ↔ poly c i = 0 := by
  obtain ⟨_,hp,hn,_,hd,zero,_⟩ := reduction_order_test c i
  simpa only [identityTest,decide_eq_true_eq,correct _ hp hn hd] using zero

private theorem digit_le_sum (a : Exponent d) (i : Fin d) : a i ≤ a.sum fun _ k => k := by
  rw [Finsupp.sum_fintype _ _ (by simp)]
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)

private theorem substituted_leaves_lt (B : ℕ) (hB : 1 < B) (c : Circuit d n) (h : largestLeaf c < B) :
    largestLeaf (substituteCircuit B c) < B^d := by
  induction c with
  | empty => exact pow_pos (by omega) _
  | append c g ih =>
    change max _ _ < _ at h
    change max _ _ < _
    apply max_lt
    · exact ih ((le_max_left _ _).trans_lt h)
    · have fresh := (le_max_right _ _).trans_lt h
      cases g with
      | leaf q a =>
        simpa [Gate.leafSize,univariateGate,exponentOne_eq,Finsupp.sum_single_index] using
          KroneckerIdentity.encode_lt hB (v:=a) (fun i => (digit_le_sum a i).trans_lt fresh)
      | add _ _ | sub _ _ | mul _ _ => exact pow_pos (by omega) _

private def Gate.digitWidth : Gate d n → ℕ
  | .leaf _ a => Finset.univ.sup fun i => (a i).size
  | _ => 0

/-- The maximum binary width of an individual exponent coordinate on any original leaf. -/
def digitWidth {d : ℕ} : {n : ℕ} → Circuit d n → ℕ
  | _, .empty => 0
  | _, .append c g => max (digitWidth c) g.digitWidth

private theorem leafTotal_bits (c : Circuit d n) : largestLeaf c < 2^(digitWidth c + d.size) := by
  induction c with
  | empty => exact pow_pos (by decide) _
  | append c g ih =>
    have monotone (w : ℕ) (hw : w ≤ digitWidth (c.append g)) :
        2^(w + d.size) ≤ 2^(digitWidth (c.append g) + d.size) :=
      Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hw _)
    apply max_lt
    · exact ih.trans_le (monotone _ (le_max_left _ _))
    · apply lt_of_lt_of_le _ (monotone g.digitWidth (le_max_right _ _))
      cases g with
      | leaf q a =>
        let w := (Gate.leaf (n:=0) q a).digitWidth
        change (a.sum fun _ k => k) < 2^(w+d.size)
        rw [Finsupp.sum_fintype _ _ (by simp),pow_add]
        calc
          (∑ i, a i) ≤ ∑ _ : Fin d, 2^w := Finset.sum_le_sum (fun i _ => (Nat.size_le.mp
            (Finset.le_sup (f:=fun j => (a j).size) (Finset.mem_univ i))).le)
          _ = 2^w*d := by simp [mul_comm]
          _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self d) (by positivity)
      | add _ _ | sub _ _ | mul _ _ => exact pow_pos (by decide) _

/-- Both the guard and every translated leaf have binary width polynomial in the number of
nodes, variables and largest input coordinate width. The univariate signed graph has n+2 nodes. -/
theorem reduction_bit_bounds (c : Circuit d n) :
    let D := inputBound c
    let B := KroneckerIdentity.base D
    let width := n + digitWidth c + d.size + 1
    D.size ≤ width ∧ B.size ≤ width+1 ∧ largestLeaf (substituteCircuit B c) < B^d ∧
      (B^d).size ≤ width*d+1 := by
  dsimp only
  let width := n + digitWidth c + d.size + 1
  have H := leafTotal_bits c
  have twoPos : 0 < 2^(digitWidth c+d.size) := by positivity
  have cap : max 1 (largestLeaf c) < 2^(digitWidth c+d.size+1) := by
    rw [pow_succ]; omega
  have Dlt : inputBound c < 2^width := by
    change 2^n * max 1 (largestLeaf c) < _
    have arrange : width = n + (digitWidth c+d.size+1) := by dsimp [width]; omega
    rw [arrange,pow_add]
    exact Nat.mul_lt_mul_of_pos_left cap (by positivity)
  have Dpos : 0 < inputBound c := Nat.mul_pos (pow_pos (by decide) _) ((by decide : 0 < 1).trans_le (le_max_left _ _))
  have Bsmall : KroneckerIdentity.base (inputBound c) ≤ 2^width := by
    unfold KroneckerIdentity.base; omega
  have leafBelow : largestLeaf c < KroneckerIdentity.base (inputBound c) := by
    have bound : max 1 (largestLeaf c) ≤ inputBound c := Nat.le_mul_of_pos_left _ (by positivity)
    exact (Nat.lt_succ_of_le ((le_max_right _ _).trans bound)).trans_le (le_max_right _ _)
  have Bbig : 1 < KroneckerIdentity.base (inputBound c) := (by decide : 1<2).trans_le (le_max_left _ _)
  refine ⟨Nat.size_le.mpr Dlt,(Nat.size_le_size Bsmall).trans_eq Nat.size_pow,
    substituted_leaves_lt _ Bbig c leafBelow,?_⟩
  have power : KroneckerIdentity.base (inputBound c)^d ≤ 2^(width*d) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Bsmall _
  exact (Nat.size_le_size power).trans_eq Nat.size_pow

/-- Normalizing an emitted positive rational literal never enlarges the input denominator;
its numerator needs at most one extra bit beyond the larger of the original fields. -/
theorem positive_leaf_bits (q : ℚ) :
    let c : ℚ := raisedCoefficient q
    c.den ≤ q.den ∧ c.num.natAbs.size ≤ max q.num.natAbs.size q.den.size + 1 := by
  dsimp only
  have shift : q+1 = Rat.normalize (q.num + q.den) q.den q.den_ne_zero := by
    simp [Rat.add_def,Rat.num_one,Rat.den_one]
  obtain ⟨g,hg,hn,hd⟩ := Rat.normalize_num_den' (q.num+q.den) q.den q.den_ne_zero
  rw [← shift] at hn hd
  have den : (q+1).den ≤ q.den := by
    simpa only [← hd] using Nat.le_mul_of_pos_right (q+1).den (Nat.pos_of_ne_zero hg)
  have num : (q+1).num.natAbs ≤ q.num.natAbs+q.den := by
    calc
      _ ≤ (q+1).num.natAbs*g := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hg)
      _ = (q.num+q.den).natAbs := by simpa only [Int.natAbs_mul,Int.natAbs_ofNat] using
        (congrArg Int.natAbs hn).symm
      _ ≤ _ := by simpa using Int.natAbs_add_le q.num (q.den:ℤ)
  let w := max q.num.natAbs.size q.den.size
  have estimate : (q.num.natAbs+q.den).size ≤ w+1 := by
    apply Nat.size_le.mpr
    have h₁ : q.num.natAbs < 2^w := Nat.size_le.mp (le_max_left _ _)
    have h₂ : q.den < 2^w := Nat.size_le.mp (le_max_right _ _)
    rw [pow_succ]; omega
  by_cases h : 0 ≤ q
  · change (max q 0+1).den ≤ _ ∧ (max q 0+1).num.natAbs.size ≤ _
    rw [max_eq_left h]
    exact ⟨den,(Nat.size_le_size num).trans estimate⟩
  · change (max q 0+1).den ≤ _ ∧ (max q 0+1).num.natAbs.size ≤ _
    rw [max_eq_right (le_of_not_ge h),zero_add,Rat.num_one,Rat.den_one]
    exact ⟨q.den_pos,by simp [Nat.size_one]⟩


end SpectralCertificates.SignedCircuit
