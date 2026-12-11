import ModularReadout

/-!
# A satisfiability-preserving source padding defeats any fixed modulus

The construction adjoins a disjoint threshold CNF with exactly q models.
It multiplies the exact translated partition by q while preserving nonzero
for q>0.  Thus even all SAT instances embed into the residue-zero family.
No claim is made about source-dependent moduli or general SAT algorithms.
-/

namespace ResolutionNext.ModularPadding

open SignedTensorAssembly SignedCNFTensorNetwork
open ResolutionNext.ExactCountSpectrum ResolutionNext.ModularReadout
open scoped BigOperators

set_option linter.unusedSimpArgs false

def renameLiteral {n m : Nat} (r : Fin n → Fin m) (l : Literal n) : Literal m :=
  ⟨r l.var, l.negated⟩

def rename {n m : Nat} (r : Fin n → Fin m) (f : CNF n) : CNF m :=
  f.map (List.map (renameLiteral r))

theorem rename_eval {n m : Nat} (r : Fin n → Fin m) (f : CNF n) (a : Assignment m) :
    evalCNF a (rename r f) = evalCNF (a ∘ r) f := by
  simp only [rename, evalCNF, List.all_map, Function.comp_def]
  congr 1
  funext c
  simp [evalClause, evalLiteral, renameLiteral, Function.comp_def]
  rfl

def join {n m : Nat} (f : CNF n) (g : CNF m) : CNF (n + m) :=
  rename (Fin.castAdd m) f ++ rename (Fin.natAdd n) g

theorem join_eval {n m : Nat} (f : CNF n) (g : CNF m)
    (a : Assignment n) (b : Assignment m) :
    evalCNF (Fin.append a b) (join f g) = (evalCNF a f && evalCNF b g) := by
  change List.all (rename (Fin.castAdd m) f ++ rename (Fin.natAdd n) g)
    (evalClause (Fin.append a b)) = _
  rw [List.all_append]
  change (evalCNF (Fin.append a b) (rename (Fin.castAdd m) f) &&
    evalCNF (Fin.append a b) (rename (Fin.natAdd n) g)) = _
  rw [rename_eval, rename_eval]
  simp [Function.comp_def]

def splitEquiv (n m : Nat) : (Assignment n × Assignment m) ≃ Assignment (n + m) where
  toFun p := Fin.append p.1 p.2
  invFun a := (fun i => a (Fin.castAdd m i), fun i => a (Fin.natAdd n i))
  left_inv p := by cases p; simp
  right_inv a := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

theorem join_count {n m : Nat} (f : CNF n) (g : CNF m) :
    modelCount (join f g) = modelCount f * modelCount g := by
  rw [modelCount_sum, ← (splitEquiv n m).sum_comp]
  rw [Fintype.sum_prod_type, modelCount_sum, modelCount_sum, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  change (if evalCNF (Fin.append a b) (join f g) then 1 else 0) = _
  rw [join_eval]
  cases evalCNF a f <;> cases evalCNF b g <;> rfl

theorem join_length {n m : Nat} (f : CNF n) (g : CNF m) :
    (join f g).length = f.length + g.length := by
  simp [join, rename]

theorem join_occurrences {n m : Nat} (f : CNF n) (g : CNF m) :
    literalOccurrences (join f g) = literalOccurrences f + literalOccurrences g := by
  simp [join, rename, literalOccurrences, List.map_map, Function.comp_def]

def pad {n : Nat} (f : CNF n) (k q : Nat) : CNF (n + k) := join f (threshold k q)

theorem pad_count {n : Nat} (f : CNF n) (k q : Nat) (hq : q ≤ 2 ^ k) :
    modelCount (pad f k q) = modelCount f * q := by
  rw [pad, join_count, threshold_count k q hq]

theorem pad_network {n : Nat} (f : CNF n) (k q : Nat) (hq : q ≤ 2 ^ k) :
    fullCNFNetwork (pad f k q) = fullCNFNetwork f * (q : ℚ) := by
  rw [fullCNFNetwork_eq_modelCount, fullCNFNetwork_eq_modelCount, pad_count f k q hq]
  simp

/-- Every source embeds in the same residue-zero family while preserving its
answer. The source is retained directly, without computing its answer. -/
theorem pad_preserves_nonzero {n : Nat} (f : CNF n) (k q : Nat)
    (hq : 0 < q) (hk : q ≤ 2 ^ k) :
    fullCNFNetwork (pad f k q) ≠ 0 ↔ fullCNFNetwork f ≠ 0 := by
  rw [pad_network f k q hk]
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  simp [hq']

theorem pad_residue_zero {n : Nat} (f : CNF n) (k q : Nat) (hk : q ≤ 2 ^ k) :
    modelCount (pad f k q) % q = 0 := by
  rw [pad_count f k q hk]
  simp

theorem pad_clause_bound {n : Nat} (f : CNF n) (k q : Nat) :
    (pad f k q).length ≤ f.length + k + 1 := by
  rw [pad, join_length]
  have := threshold_clause_bound k q
  omega

theorem pad_literal_bound {n : Nat} (f : CNF n) (k q : Nat) :
    literalOccurrences (pad f k q) ≤ literalOccurrences f + k * (k + 1) := by
  rw [pad, join_occurrences]
  exact Nat.add_le_add_left (threshold_literal_bound k q) _

/-- Canonical choice: the number of extra variables is the binary bit length
of q, so the source-size overhead is explicit, not an external size promise. -/
def binaryPad {n : Nat} (f : CNF n) (q : Nat) : CNF (n + q.size) :=
  pad f q.size q

theorem binaryPad_count {n : Nat} (f : CNF n) (q : Nat) :
    modelCount (binaryPad f q) = modelCount f * q :=
  pad_count f q.size q (Nat.le_of_lt (Nat.lt_size_self q))

theorem binaryPad_correct {n : Nat} (f : CNF n) (q : Nat) (hq : 0 < q) :
    (∃ a : Assignment (n + q.size), evalCNF a (binaryPad f q) = true) ↔
      ∃ a : Assignment n, evalCNF a f = true := by
  rw [← fullCNFNetwork_nonzero_iff, ← fullCNFNetwork_nonzero_iff]
  exact pad_preserves_nonzero f q.size q hq (Nat.le_of_lt (Nat.lt_size_self q))

theorem binaryPad_zero_residue {n : Nat} (f : CNF n) (q : Nat) :
    modelCount (binaryPad f q) % q = 0 := by
  rw [binaryPad_count]
  simp

theorem binaryPad_size {n : Nat} (f : CNF n) (q : Nat) :
    (binaryPad f q).length ≤ f.length + q.size + 1 ∧
    literalOccurrences (binaryPad f q) ≤ literalOccurrences f + q.size * (q.size + 1) :=
  ⟨pad_clause_bound f q.size q, pad_literal_bound f q.size q⟩

end ResolutionNext.ModularPadding

#print axioms ResolutionNext.ModularPadding.pad_network
#print axioms ResolutionNext.ModularPadding.pad_preserves_nonzero
#print axioms ResolutionNext.ModularPadding.pad_literal_bound
