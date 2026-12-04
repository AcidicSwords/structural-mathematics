import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace QuantumCompetition.RootClosure

variable {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]

/-- A candidate span of Boolean columns. A product can be used precisely when
the chosen envelope contains its truth table. The algebraic statement allows
an arbitrary binary primitive and a general scalar module. -/
inductive Reach (base : Set V) (env : Set V) (gate : V → V → V) : V → Prop
  | input {x} : x ∈ base → Reach base env gate x
  | zero : Reach base env gate 0
  | add {x y} : Reach base env gate x → Reach base env gate y → Reach base env gate (x+y)
  | scale (c : F) {x} : Reach base env gate x → Reach base env gate (c • x)
  | product {x y} : Reach base env gate x → Reach base env gate y →
      gate x y ∈ env → Reach base env gate (gate x y)

variable (base env : Set V) (gate : V → V → V)
include F

def closed (S : Submodule F V) : Prop :=
  base ⊆ S ∧ ∀ x ∈ S, ∀ y ∈ S, gate x y ∈ env → gate x y ∈ S

theorem reach_mem_closed {S : Submodule F V} (h : closed base env gate S)
    {x : V} (hx : Reach (F := F) base env gate x) : x ∈ S := by
  induction hx with
  | input hi => exact h.1 hi
  | zero => exact S.zero_mem
  | add _ _ ih jh => exact S.add_mem ih jh
  | scale c _ ih => exact S.smul_mem c ih
  | product _ _ he ih jh => exact h.2 _ ih _ jh he

def reachable : Submodule F V where
  carrier := {x | Reach (F := F) base env gate x}
  zero_mem' := Reach.zero
  add_mem' := fun ha hb => Reach.add ha hb
  smul_mem' := fun c _ ha => Reach.scale c ha

theorem reachable_closed : closed base env gate (reachable (F := F) base env gate) :=
  ⟨fun _ hx => Reach.input hx, fun _ hx _ hy he => Reach.product hx hy he⟩

theorem reach_iff_all_closed (x : V) :
    Reach (F := F) base env gate x ↔
    ∀ S : Submodule F V, closed base env gate S → x ∈ S := by
  constructor
  · exact fun hx S h => reach_mem_closed base env gate h hx
  · exact fun h => h _ (reachable_closed base env gate)

#print axioms reach_mem_closed
#print axioms reach_iff_all_closed
omit F

section
variable {K M : Type*} [DivisionRing K] [AddCommGroup M] [Module K M]

/-- A separating closed space in the target envelope forces every realizing
history that contains the target to use a strictly larger dimension. -/
theorem extra_dimension {T W S : Submodule K M} [FiniteDimensional K W]
    (initial : Set M) (op : M → M → M) (x : M) (contains : T ≤ W)
    (cert : closed initial (T : Set M) op S) (miss : x ∉ S)
    (realized : Reach (F := K) initial (W : Set M) op x) :
    Module.finrank K T < Module.finrank K W := by
  by_contra! h
  have eq := Submodule.eq_of_le_of_finrank_le contains h
  subst W
  exact miss (reach_mem_closed initial (T : Set M) op cert realized)

#print axioms extra_dimension
end
end QuantumCompetition.RootClosure
