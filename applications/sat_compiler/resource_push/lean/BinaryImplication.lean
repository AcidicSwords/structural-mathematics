import SATFormal

/-!
# Canonical finite implication witnesses

The ranking is acquired from the actual finite closure relation: predecessor
cardinality is the primary key, and the minimum literal index in the strongly
connected component is the secondary key.  No externally supplied topological
ordering or existence of a satisfying assignment is a premise.
-/

namespace ResourcePush.BinaryImplication

variable {m : Nat}

def predecessors (R : Fin m → Fin m → Prop) [DecidableRel R] (a : Fin m) :
    Finset (Fin m) := Finset.univ.filter (fun u => R u a)

def component (R : Fin m → Fin m → Prop) [DecidableRel R] (a : Fin m) :
    Finset (Fin m) := Finset.univ.filter (fun u => R u a ∧ R a u)

theorem mem_predecessors (R : Fin m → Fin m → Prop) [DecidableRel R]
    (a u : Fin m) : u ∈ predecessors R a ↔ R u a := by
  simp [predecessors]

theorem mem_component (R : Fin m → Fin m → Prop) [DecidableRel R]
    (a u : Fin m) : u ∈ component R a ↔ R u a ∧ R a u := by
  simp [component]

theorem component_nonempty (R : Fin m → Fin m → Prop) [DecidableRel R]
    (reflexive : ∀ a, R a a) (a : Fin m) : (component R a).Nonempty :=
  ⟨a, (mem_component R a a).mpr ⟨reflexive a, reflexive a⟩⟩

def representative (R : Fin m → Fin m → Prop) [DecidableRel R]
    (reflexive : ∀ a, R a a) (a : Fin m) : Fin m :=
  (component R a).min' (component_nonempty R reflexive a)

theorem representative_mem (R : Fin m → Fin m → Prop) [DecidableRel R]
    (reflexive : ∀ a, R a a) (a : Fin m) :
    R (representative R reflexive a) a ∧ R a (representative R reflexive a) :=
  (mem_component R a _).mp (Finset.min'_mem _ _)

theorem component_eq_of_mutual (R : Fin m → Fin m → Prop) [DecidableRel R]
    (transitive : ∀ a b c, R a b → R b c → R a c)
    {a b : Fin m} (hab : R a b) (hba : R b a) : component R a = component R b := by
  ext u
  simp only [mem_component]
  constructor
  · rintro ⟨hua, hau⟩
    exact ⟨transitive u a b hua hab, transitive b a u hba hau⟩
  · rintro ⟨hub, hbu⟩
    exact ⟨transitive u b a hub hba, transitive a b u hab hbu⟩

theorem representative_eq_of_mutual (R : Fin m → Fin m → Prop) [DecidableRel R]
    (reflexive : ∀ a, R a a)
    (transitive : ∀ a b c, R a b → R b c → R a c)
    {a b : Fin m} (hab : R a b) (hba : R b a) :
    representative R reflexive a = representative R reflexive b := by
  unfold representative
  congr 1
  exact component_eq_of_mutual R transitive hab hba

theorem mutual_of_representative_eq (R : Fin m → Fin m → Prop) [DecidableRel R]
    (reflexive : ∀ a, R a a)
    (transitive : ∀ a b c, R a b → R b c → R a c)
    {a b : Fin m} (h : representative R reflexive a = representative R reflexive b) :
    R a b ∧ R b a := by
  have ha := representative_mem R reflexive a
  have hb := representative_mem R reflexive b
  rw [h] at ha
  exact ⟨transitive _ _ _ ha.2 hb.1, transitive _ _ _ hb.2 ha.1⟩

theorem predecessors_subset (R : Fin m → Fin m → Prop) [DecidableRel R]
    (transitive : ∀ a b c, R a b → R b c → R a c)
    {a b : Fin m} (hab : R a b) : predecessors R a ⊆ predecessors R b := by
  intro u hu
  exact (mem_predecessors R b u).mpr
    (transitive u a b ((mem_predecessors R a u).mp hu) hab)

theorem reverse_of_predecessor_card_eq (R : Fin m → Fin m → Prop) [DecidableRel R]
    (reflexive : ∀ a, R a a)
    (transitive : ∀ a b c, R a b → R b c → R a c)
    {a b : Fin m} (hab : R a b)
    (hcard : (predecessors R a).card = (predecessors R b).card) : R b a := by
  have hset : predecessors R a = predecessors R b :=
    Finset.eq_of_subset_of_card_le (predecessors_subset R transitive hab) hcard.ge
  apply (mem_predecessors R a b).mp
  rw [hset]
  exact (mem_predecessors R b b).mpr (reflexive b)

def rank (R : Fin m → Fin m → Prop) [DecidableRel R]
    (reflexive : ∀ a, R a a) (a : Fin m) : Nat :=
  (predecessors R a).card * m + (representative R reflexive a).val

theorem rank_mono (R : Fin m → Fin m → Prop) [DecidableRel R]
    (reflexive : ∀ a, R a a)
    (transitive : ∀ a b c, R a b → R b c → R a c)
    {a b : Fin m} (hab : R a b) : rank R reflexive a ≤ rank R reflexive b := by
  have hcard : (predecessors R a).card ≤ (predecessors R b).card :=
    Finset.card_le_card (predecessors_subset R transitive hab)
  by_cases heq : (predecessors R a).card = (predecessors R b).card
  · have hrep := representative_eq_of_mutual R reflexive transitive hab
      (reverse_of_predecessor_card_eq R reflexive transitive hab heq)
    simp [rank, heq, hrep]
  · have hlt : (predecessors R a).card < (predecessors R b).card :=
      lt_of_le_of_ne hcard heq
    apply Nat.le_of_lt
    calc
      rank R reflexive a < (predecessors R a).card * m + m :=
        Nat.add_lt_add_left (representative R reflexive a).isLt _
      _ = ((predecessors R a).card + 1) * m := by rw [Nat.add_mul]; simp
      _ ≤ (predecessors R b).card * m :=
        Nat.mul_le_mul_right m (Nat.succ_le_of_lt hlt)
      _ ≤ rank R reflexive b := Nat.le_add_right _ _

theorem rank_mod (R : Fin m → Fin m → Prop) [DecidableRel R]
    (reflexive : ∀ a, R a a) (a : Fin m) :
    rank R reflexive a % m = (representative R reflexive a).val := by
  simp [rank, Nat.add_mod, Nat.mod_eq_of_lt (representative R reflexive a).isLt]

theorem mutual_of_rank_eq (R : Fin m → Fin m → Prop) [DecidableRel R]
    (reflexive : ∀ a, R a a)
    (transitive : ∀ a b c, R a b → R b c → R a c)
    {a b : Fin m} (h : rank R reflexive a = rank R reflexive b) : R a b ∧ R b a := by
  apply mutual_of_representative_eq R reflexive transitive
  apply Fin.ext
  have hmod := congrArg (fun x => x % m) h
  simpa only [rank_mod] using hmod

theorem rank_bound (R : Fin m → Fin m → Prop) [DecidableRel R]
    (reflexive : ∀ a, R a a) (a : Fin m) : rank R reflexive a < (m + 1) * m := by
  have hcard : (predecessors R a).card ≤ m := by
    exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Finset.card_fin m)
  calc
    rank R reflexive a < (predecessors R a).card * m + m :=
      Nat.add_lt_add_left (representative R reflexive a).isLt _
    _ = ((predecessors R a).card + 1) * m := by rw [Nat.add_mul]; simp
    _ ≤ (m + 1) * m := Nat.mul_le_mul_right m (Nat.add_le_add_right hcard 1)

def NoContradiction (R : Fin m → Fin m → Prop) (opposite : Fin m → Fin m) : Prop :=
  ∀ a, ¬ (R a (opposite a) ∧ R (opposite a) a)

instance (R : Fin m → Fin m → Prop) [DecidableRel R] (opposite : Fin m → Fin m) :
    Decidable (NoContradiction R opposite) :=
  inferInstanceAs (Decidable (∀ a, ¬ (R a (opposite a) ∧ R (opposite a) a)))

def Chosen (R : Fin m → Fin m → Prop) [DecidableRel R]
    (reflexive : ∀ a, R a a) (opposite : Fin m → Fin m) (a : Fin m) : Prop :=
  rank R reflexive (opposite a) < rank R reflexive a

instance (R : Fin m → Fin m → Prop) [DecidableRel R]
    (reflexive : ∀ a, R a a) (opposite : Fin m → Fin m) (a : Fin m) :
    Decidable (Chosen R reflexive opposite a) :=
  inferInstanceAs (Decidable (rank R reflexive (opposite a) < rank R reflexive a))

theorem chosen_closed (R : Fin m → Fin m → Prop) [DecidableRel R]
    (reflexive : ∀ a, R a a)
    (transitive : ∀ a b c, R a b → R b c → R a c)
    (opposite : Fin m → Fin m)
    (reverse : ∀ a b, R a b → R (opposite b) (opposite a))
    {a b : Fin m} (hab : R a b) :
    Chosen R reflexive opposite a → Chosen R reflexive opposite b := by
  intro h
  exact lt_of_le_of_lt (rank_mono R reflexive transitive (reverse a b hab))
    (lt_of_lt_of_le h (rank_mono R reflexive transitive hab))

theorem chosen_opposite (R : Fin m → Fin m → Prop) [DecidableRel R]
    (reflexive : ∀ a, R a a)
    (transitive : ∀ a b c, R a b → R b c → R a c)
    (opposite : Fin m → Fin m) (involution : Function.Involutive opposite)
    (consistent : NoContradiction R opposite) (a : Fin m) :
    Chosen R reflexive opposite (opposite a) ↔ ¬ Chosen R reflexive opposite a := by
  have hne : rank R reflexive a ≠ rank R reflexive (opposite a) := by
    intro h
    exact consistent a (mutual_of_rank_eq R reflexive transitive h)
  simp only [Chosen, involution a]
  omega

def canonicalTruth (R : Fin m → Fin m → Prop) [DecidableRel R]
    (reflexive : ∀ a, R a a) (opposite : Fin m → Fin m) (a : Fin m) : Bool :=
  decide (Chosen R reflexive opposite a)

theorem canonicalTruth_opposite (R : Fin m → Fin m → Prop) [DecidableRel R]
    (reflexive : ∀ a, R a a)
    (transitive : ∀ a b c, R a b → R b c → R a c)
    (opposite : Fin m → Fin m) (involution : Function.Involutive opposite)
    (consistent : NoContradiction R opposite) (a : Fin m) :
    canonicalTruth R reflexive opposite (opposite a) =
      !(canonicalTruth R reflexive opposite a) := by
  simp only [canonicalTruth, chosen_opposite R reflexive transitive opposite involution consistent]
  simp

theorem canonicalTruth_closed (R : Fin m → Fin m → Prop) [DecidableRel R]
    (reflexive : ∀ a, R a a)
    (transitive : ∀ a b c, R a b → R b c → R a c)
    (opposite : Fin m → Fin m)
    (reverse : ∀ a b, R a b → R (opposite b) (opposite a))
    {a b : Fin m} (hab : R a b) :
    canonicalTruth R reflexive opposite a = true →
      canonicalTruth R reflexive opposite b = true := by
  simp only [canonicalTruth, decide_eq_true_eq]
  exact chosen_closed R reflexive transitive opposite reverse hab

theorem noContradiction_iff_truth (R : Fin m → Fin m → Prop) [DecidableRel R]
    (reflexive : ∀ a, R a a)
    (transitive : ∀ a b c, R a b → R b c → R a c)
    (opposite : Fin m → Fin m) (involution : Function.Involutive opposite)
    (reverse : ∀ a b, R a b → R (opposite b) (opposite a)) :
    NoContradiction R opposite ↔ ∃ truth : Fin m → Bool,
      (∀ a, truth (opposite a) = !(truth a)) ∧
      (∀ a b, R a b → truth a = true → truth b = true) := by
  constructor
  · intro consistent
    exact ⟨canonicalTruth R reflexive opposite,
      canonicalTruth_opposite R reflexive transitive opposite involution consistent,
      fun _ _ h => canonicalTruth_closed R reflexive transitive opposite reverse h⟩
  · rintro ⟨truth, hneg, hclosed⟩ a ⟨ha, hb⟩
    cases h : truth a
    · have hn : truth (opposite a) = true := by simpa [h] using hneg a
      have hx := hclosed (opposite a) a hb hn
      simp [h] at hx
    · have hn := hclosed a (opposite a) ha h
      have hx := hneg a
      simp [h, hn] at hx

open PvsNP.CNF

variable {n : Nat}

/-- Positive literals use indices [0,n); negative literals use [n,2n). -/
def literalCode : Literal (Fin n) → Fin (2 * n)
  | .pos v => ⟨v.val, by omega⟩
  | .neg v => ⟨n + v.val, by omega⟩

def decodeLiteral (a : Fin (2 * n)) : Literal (Fin n) :=
  if h : a.val < n then .pos ⟨a.val, h⟩ else .neg ⟨a.val - n, by omega⟩

theorem decode_literalCode (l : Literal (Fin n)) : decodeLiteral (literalCode l) = l := by
  cases l with
  | pos v => simp [decodeLiteral, literalCode, v.isLt]
  | neg v => simp [decodeLiteral, literalCode, show ¬ n + v.val < n by omega]

theorem literalCode_decode (a : Fin (2 * n)) : literalCode (decodeLiteral a) = a := by
  unfold decodeLiteral
  split_ifs with h
  · rfl
  · apply Fin.ext
    simp only [literalCode]
    omega

def literalOpposite (a : Fin (2 * n)) : Fin (2 * n) :=
  literalCode (decodeLiteral a).complement

theorem literalOpposite_code (l : Literal (Fin n)) :
    literalOpposite (literalCode l) = literalCode l.complement := by
  simp [literalOpposite, decode_literalCode]

theorem complement_involution (l : Literal (Fin n)) : l.complement.complement = l := by
  cases l <;> rfl

theorem literalOpposite_involution : Function.Involutive (@literalOpposite n) := by
  intro a
  simp [literalOpposite, decode_literalCode, complement_involution, literalCode_decode]

def literalValue (assignment : Fin n → Bool) : Literal (Fin n) → Bool
  | .pos v => assignment v
  | .neg v => !(assignment v)

theorem literalValue_true (assignment : Fin n → Bool) (l : Literal (Fin n)) :
    literalValue assignment l = true ↔ l.Sat assignment := by
  cases l <;> simp [literalValue, Literal.Sat]

theorem literalValue_complement (assignment : Fin n → Bool) (l : Literal (Fin n)) :
    literalValue assignment l.complement = !(literalValue assignment l) := by
  cases l <;> simp [literalValue, Literal.complement]

def truthFromAssignment (assignment : Fin n → Bool) (a : Fin (2 * n)) : Bool :=
  literalValue assignment (decodeLiteral a)

theorem truthFromAssignment_opposite (assignment : Fin n → Bool) (a : Fin (2 * n)) :
    truthFromAssignment assignment (literalOpposite a) =
      !(truthFromAssignment assignment a) := by
  simp [truthFromAssignment, literalOpposite, decode_literalCode, literalValue_complement]

def assignmentFromTruth (truth : Fin (2 * n) → Bool) (v : Fin n) : Bool :=
  truth (literalCode (.pos v))

theorem truth_literal_iff (truth : Fin (2 * n) → Bool)
    (opposites : ∀ a, truth (literalOpposite a) = !(truth a))
    (l : Literal (Fin n)) :
    truth (literalCode l) = true ↔ l.Sat (assignmentFromTruth truth) := by
  cases l with
  | pos v => rfl
  | neg v =>
    have h := opposites (literalCode (.pos v))
    rw [literalOpposite_code] at h
    change truth (literalCode (.neg v)) = !(truth (literalCode (.pos v))) at h
    change truth (literalCode (.neg v)) = true ↔ truth (literalCode (.pos v)) = false
    rw [h]
    cases truth (literalCode (.pos v)) <;> decide

/-- Actual implication edges are materialized from source clauses.  A unit is
the implication from its complement to itself.  Longer clauses yield no edges
and are rejected separately by the binary acquisition condition. -/
def clauseEdges : Clause (Fin n) → List (Fin (2 * n) × Fin (2 * n))
  | [l] => [(literalCode l.complement, literalCode l)]
  | [l, k] => [(literalCode l.complement, literalCode k),
      (literalCode k.complement, literalCode l)]
  | _ => []

def sourceEdges (F : Formula (Fin n)) : List (Fin (2 * n) × Fin (2 * n)) :=
  F.flatMap clauseEdges

def Edge (F : Formula (Fin n)) (a b : Fin (2 * n)) : Prop := (a, b) ∈ sourceEdges F

instance (F : Formula (Fin n)) : DecidableRel (Edge F) :=
  fun a b => inferInstanceAs (Decidable ((a, b) ∈ sourceEdges F))

def Binary (F : Formula (Fin n)) : Prop := ∀ c ∈ F, c.length ≤ 2

def binaryCheck (F : Formula (Fin n)) : Bool := F.all (fun c => decide (c.length ≤ 2))

theorem binaryCheck_spec (F : Formula (Fin n)) : binaryCheck F = true ↔ Binary F := by
  simp [binaryCheck, Binary, List.all_eq_true]

theorem unit_edge (F : Formula (Fin n)) (l : Literal (Fin n)) (h : [l] ∈ F) :
    Edge F (literalCode l.complement) (literalCode l) :=
  List.mem_flatMap.mpr ⟨[l], h, by simp [clauseEdges]⟩

theorem binary_edge_left (F : Formula (Fin n)) (l k : Literal (Fin n))
    (h : [l, k] ∈ F) : Edge F (literalCode l.complement) (literalCode k) :=
  List.mem_flatMap.mpr ⟨[l, k], h, by simp [clauseEdges]⟩

theorem binary_edge_right (F : Formula (Fin n)) (l k : Literal (Fin n))
    (h : [l, k] ∈ F) : Edge F (literalCode k.complement) (literalCode l) :=
  List.mem_flatMap.mpr ⟨[l, k], h, by simp [clauseEdges]⟩

theorem edge_reverse (F : Formula (Fin n)) {a b : Fin (2 * n)} (h : Edge F a b) :
    Edge F (literalOpposite b) (literalOpposite a) := by
  obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp h
  refine List.mem_flatMap.mpr ⟨c, hc, ?_⟩
  rcases c with _ | ⟨l, c⟩
  · simp [clauseEdges] at he
  rcases c with _ | ⟨k, c⟩
  · simp only [clauseEdges, List.mem_singleton, Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl⟩
    simp [clauseEdges, literalOpposite_code, complement_involution]
  rcases c with _ | ⟨t, c⟩
  · simp only [clauseEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [clauseEdges, literalOpposite_code, complement_involution]
  · simp [clauseEdges] at he

theorem edge_truth (F : Formula (Fin n)) (assignment : Fin n → Bool)
    (sat : Sat assignment F) {a b : Fin (2 * n)} (h : Edge F a b) :
    (decodeLiteral a).Sat assignment → (decodeLiteral b).Sat assignment := by
  obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp h
  have hs := sat c hc
  rcases c with _ | ⟨l, c⟩
  · simp [clauseEdges] at he
  rcases c with _ | ⟨k, c⟩
  · simp only [clauseEdges, List.mem_singleton, Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl⟩
    intro _
    simpa [decode_literalCode] using (Clause.sat_singleton assignment l).mp hs
  rcases c with _ | ⟨t, c⟩
  · simp only [clauseEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
    have hs' : l.Sat assignment ∨ k.Sat assignment := by simpa using hs
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [decode_literalCode, Literal.sat_complement] using hs'.resolve_left
    · simpa [decode_literalCode, Literal.sat_complement] using hs'.resolve_right
  · simp [clauseEdges] at he

theorem path_reverse (F : Formula (Fin n)) {a b : Fin (2 * n)}
    (h : Relation.ReflTransGen (Edge F) a b) :
    Relation.ReflTransGen (Edge F) (literalOpposite b) (literalOpposite a) := by
  induction h with
  | refl => exact .refl
  | tail _ edge ih => exact ih.head (edge_reverse F edge)

theorem path_truth (F : Formula (Fin n)) (assignment : Fin n → Bool)
    (sat : Sat assignment F) {a b : Fin (2 * n)}
    (h : Relation.ReflTransGen (Edge F) a b) :
    (decodeLiteral a).Sat assignment → (decodeLiteral b).Sat assignment := by
  induction h with
  | refl => exact id
  | tail _ edge ih => exact fun ha => edge_truth F assignment sat edge (ih ha)

/-- A finite table is certified from the actual source graph.  The path field
rules out added oracle edges; reflexivity/transitivity/edge inclusion force all
actual reachability to be present.  Thus this is exactly source reachability. -/
structure ClosureCertificate (F : Formula (Fin n)) (R : Fin (2 * n) → Fin (2 * n) → Prop)
    : Prop where
  reflexive : ∀ a, R a a
  transitive : ∀ a b c, R a b → R b c → R a c
  contains : ∀ a b, Edge F a b → R a b
  sound : ∀ a b, R a b → Relation.ReflTransGen (Edge F) a b

theorem ClosureCertificate.complete {F : Formula (Fin n)}
    {R : Fin (2 * n) → Fin (2 * n) → Prop} (certificate : ClosureCertificate F R)
    {a b : Fin (2 * n)} (path : Relation.ReflTransGen (Edge F) a b) : R a b := by
  induction path with
  | refl => exact certificate.reflexive _
  | tail _ edge ih => exact certificate.transitive _ _ _ ih (certificate.contains _ _ edge)

theorem ClosureCertificate.exact {F : Formula (Fin n)}
    {R : Fin (2 * n) → Fin (2 * n) → Prop} (certificate : ClosureCertificate F R)
    (a b : Fin (2 * n)) : R a b ↔ Relation.ReflTransGen (Edge F) a b :=
  ⟨certificate.sound a b, certificate.complete⟩

theorem ClosureCertificate.reverse {F : Formula (Fin n)}
    {R : Fin (2 * n) → Fin (2 * n) → Prop} (certificate : ClosureCertificate F R)
    (a b : Fin (2 * n)) (h : R a b) : R (literalOpposite b) (literalOpposite a) :=
  certificate.complete (path_reverse F (certificate.sound a b h))

theorem satisfies_of_closedTruth (F : Formula (Fin n))
    (binary : Binary F) (noempty : [] ∉ F) (truth : Fin (2 * n) → Bool)
    (opposites : ∀ a, truth (literalOpposite a) = !(truth a))
    (closed : ∀ a b, Edge F a b → truth a = true → truth b = true) :
    Sat (assignmentFromTruth truth) F := by
  intro c hc
  have hlen := binary c hc
  rcases c with _ | ⟨l, c⟩
  · exact False.elim (noempty hc)
  rcases c with _ | ⟨k, c⟩
  · apply (Clause.sat_singleton _ _).mpr
    by_contra hl
    have hcopp := (Literal.sat_complement _ l).mpr hl
    have htopp := (truth_literal_iff truth opposites l.complement).mpr hcopp
    exact hl ((truth_literal_iff truth opposites l).mp
      (closed _ _ (unit_edge F l hc) htopp))
  rcases c with _ | ⟨t, c⟩
  · by_cases hl : l.Sat (assignmentFromTruth truth)
    · exact ⟨l, by simp, hl⟩
    · have hcopp := (Literal.sat_complement _ l).mpr hl
      have htopp := (truth_literal_iff truth opposites l.complement).mpr hcopp
      exact ⟨k, by simp, (truth_literal_iff truth opposites k).mp
        (closed _ _ (binary_edge_left F l k hc) htopp)⟩
  · simp at hlen

def canonicalAssignment (F : Formula (Fin n))
    (R : Fin (2 * n) → Fin (2 * n) → Prop) [DecidableRel R]
    (certificate : ClosureCertificate F R) : Fin n → Bool :=
  assignmentFromTruth (canonicalTruth R certificate.reflexive literalOpposite)

theorem canonicalAssignment_satisfies (F : Formula (Fin n))
    (R : Fin (2 * n) → Fin (2 * n) → Prop) [DecidableRel R]
    (certificate : ClosureCertificate F R) (binary : Binary F)
    (noempty : [] ∉ F) (consistent : NoContradiction R literalOpposite) :
    Sat (canonicalAssignment F R certificate) F := by
  apply satisfies_of_closedTruth F binary noempty
  · exact canonicalTruth_opposite R certificate.reflexive certificate.transitive
      literalOpposite literalOpposite_involution consistent
  · intro a b h
    exact canonicalTruth_closed R certificate.reflexive certificate.transitive
      literalOpposite certificate.reverse (certificate.contains a b h)

theorem source_model_noContradiction (F : Formula (Fin n))
    (R : Fin (2 * n) → Fin (2 * n) → Prop) [DecidableRel R]
    (certificate : ClosureCertificate F R) (assignment : Fin n → Bool)
    (sat : Sat assignment F) : NoContradiction R literalOpposite := by
  apply (noContradiction_iff_truth R certificate.reflexive certificate.transitive
    literalOpposite literalOpposite_involution certificate.reverse).mpr
  refine ⟨truthFromAssignment assignment, truthFromAssignment_opposite assignment, ?_⟩
  intro a b hab htrue
  apply (literalValue_true assignment (decodeLiteral b)).mpr
  exact path_truth F assignment sat (certificate.sound a b hab)
    ((literalValue_true assignment (decodeLiteral a)).mp htrue)

theorem source_sat_iff (F : Formula (Fin n))
    (R : Fin (2 * n) → Fin (2 * n) → Prop) [DecidableRel R]
    (certificate : ClosureCertificate F R) (binary : Binary F) :
    Satisfiable F ↔ [] ∉ F ∧ NoContradiction R literalOpposite := by
  constructor
  · rintro ⟨assignment, sat⟩
    refine ⟨?_, source_model_noContradiction F R certificate assignment sat⟩
    intro hempty
    exact Clause.sat_nil assignment (sat [] hempty)
  · rintro ⟨noempty, consistent⟩
    exact ⟨canonicalAssignment F R certificate,
      canonicalAssignment_satisfies F R certificate binary noempty consistent⟩

/-- Explicit path data: the list contains successive vertices after the start;
the empty path is valid exactly when start equals finish. -/
def PathValid (F : Formula (Fin n)) (a : Fin (2 * n))
    (steps : List (Fin (2 * n))) (b : Fin (2 * n)) : Prop :=
  match steps with
  | [] => a = b
  | v :: rest => Edge F a v ∧ PathValid F v rest b

def pathCheck (F : Formula (Fin n)) (a : Fin (2 * n))
    (steps : List (Fin (2 * n))) (b : Fin (2 * n)) : Bool :=
  match steps with
  | [] => decide (a = b)
  | v :: rest => decide (Edge F a v) && pathCheck F v rest b

theorem pathCheck_spec (F : Formula (Fin n)) (a : Fin (2 * n))
    (steps : List (Fin (2 * n))) (b : Fin (2 * n)) :
    pathCheck F a steps b = true ↔ PathValid F a steps b := by
  induction steps generalizing a with
  | nil => simp [pathCheck, PathValid]
  | cons v rest ih => simp [pathCheck, PathValid, ih]

theorem pathValid_reach (F : Formula (Fin n)) (a : Fin (2 * n))
    (steps : List (Fin (2 * n))) (b : Fin (2 * n))
    (valid : PathValid F a steps b) : Relation.ReflTransGen (Edge F) a b := by
  induction steps generalizing a with
  | nil => exact valid ▸ Relation.ReflTransGen.refl
  | cons v rest ih => exact (ih v valid.2).head valid.1

/-- This finite reader inspects source-derived edges and explicit bounded paths.
It is independent of the procedure that proposes the closure table. -/
def tableCheck (F : Formula (Fin n))
    (table : Fin (2 * n) → Fin (2 * n) → Bool)
    (paths : Fin (2 * n) → Fin (2 * n) → List (Fin (2 * n))) : Bool :=
  decide ((∀ a, table a a = true) ∧
    (∀ a b c, table a b = true → table b c = true → table a c = true) ∧
    (∀ a b, Edge F a b → table a b = true) ∧
    (∀ a b, table a b = true → pathCheck F a (paths a b) b = true) ∧
    (∀ a b, (paths a b).length ≤ 2 * n))

theorem tableCheck_sound (F : Formula (Fin n))
    (table : Fin (2 * n) → Fin (2 * n) → Bool)
    (paths : Fin (2 * n) → Fin (2 * n) → List (Fin (2 * n)))
    (accepted : tableCheck F table paths = true) :
    ClosureCertificate F (fun a b => table a b = true) ∧
      ∀ a b, (paths a b).length ≤ 2 * n := by
  have h := of_decide_eq_true accepted
  refine ⟨⟨h.1, h.2.1, h.2.2.1, ?_⟩, h.2.2.2.2⟩
  intro a b hab
  exact pathValid_reach F a (paths a b) b
    ((pathCheck_spec F a (paths a b) b).mp (h.2.2.2.1 a b hab))

theorem checked_source_sat_iff (F : Formula (Fin n))
    (table : Fin (2 * n) → Fin (2 * n) → Bool)
    (paths : Fin (2 * n) → Fin (2 * n) → List (Fin (2 * n)))
    (binary : binaryCheck F = true) (accepted : tableCheck F table paths = true) :
    Satisfiable F ↔ [] ∉ F ∧
      NoContradiction (fun a b => table a b = true) literalOpposite :=
  source_sat_iff F _ (tableCheck_sound F table paths accepted).1
    ((binaryCheck_spec F).mp binary)

theorem checked_canonical_model (F : Formula (Fin n))
    (table : Fin (2 * n) → Fin (2 * n) → Bool)
    (paths : Fin (2 * n) → Fin (2 * n) → List (Fin (2 * n)))
    (binary : binaryCheck F = true) (accepted : tableCheck F table paths = true)
    (noempty : [] ∉ F)
    (consistent : NoContradiction (fun a b => table a b = true) literalOpposite) :
    Sat (canonicalAssignment F _ (tableCheck_sound F table paths accepted).1) F :=
  canonicalAssignment_satisfies F _ (tableCheck_sound F table paths accepted).1
    ((binaryCheck_spec F).mp binary) noempty consistent

open scoped BigOperators

def totalPathVertices (paths : Fin m → Fin m → List (Fin m)) : Nat :=
  ∑ a, ∑ b, (paths a b).length

/-- The explicit path-length gate bounds all materialized path vertices by m³.
This is a size theorem for accepted certificates, not an unchecked assumption
that arbitrary proposed proof data are small. -/
theorem totalPathVertices_bound (paths : Fin m → Fin m → List (Fin m))
    (bounded : ∀ a b, (paths a b).length ≤ m) :
    totalPathVertices paths ≤ m * m * m := by
  calc
    totalPathVertices paths ≤ ∑ _a : Fin m, ∑ _b : Fin m, m :=
      Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => bounded a b))
    _ = m * m * m := by simp [Nat.mul_assoc]

theorem checked_paths_size (F : Formula (Fin n))
    (table : Fin (2 * n) → Fin (2 * n) → Bool)
    (paths : Fin (2 * n) → Fin (2 * n) → List (Fin (2 * n)))
    (accepted : tableCheck F table paths = true) :
    totalPathVertices paths ≤ (2 * n) * (2 * n) * (2 * n) :=
  totalPathVertices_bound paths (tableCheck_sound F table paths accepted).2

/-- A declared finite inspection schedule charges all transitivity triples,
all vertex pairs, and a linear source-edge scan for each pair and path step. -/
def inspectionWork (vertices edges pathVertices : Nat) : Nat :=
  vertices * vertices * vertices + vertices * vertices +
    (vertices * vertices + pathVertices) * (edges + 1)

theorem inspectionWork_bound (vertices edges pathVertices : Nat)
    (bounded : pathVertices ≤ vertices * vertices * vertices) :
    inspectionWork vertices edges pathVertices ≤
      vertices * vertices * vertices + vertices * vertices +
        (vertices * vertices + vertices * vertices * vertices) * (edges + 1) := by
  exact Nat.add_le_add_left
    (Nat.mul_le_mul_right (edges + 1) (Nat.add_le_add_left bounded (vertices * vertices))) _

end ResourcePush.BinaryImplication
