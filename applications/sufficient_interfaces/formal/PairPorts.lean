import Diagonal
import Orders
namespace Joint.Exec
variable {m : Nat}

/-- On each pair, the first clause selects a variable to be true.
The second selects the other variable to be false. Repetition of
one literal puts each clause into the three-slot convention. -/
def pairPlan (side : Bool) (p : DiagPlan m) (i : Fin m) :=
  (i,decide (p i = 0) ^^ side)

def pairedCompletion (p q : DiagPlan m) :=
  ∃ x : Vec (Fin m × Bool), (∀ i, x (pairPlan false p i) = true) ∧
    ∀ i, x (pairPlan true q i) = false

theorem pairPlan_sign (a : DiagWord m) (side : Bool) (i : Fin m) :
    pairPlan side (signPlan a) i = (i,a i ^^ side) := by
  cases e : a i <;> simp [pairPlan,signPlan,e]

theorem pair_diagonal (a b : DiagWord m) :
    pairedCompletion (signPlan a) (signPlan b) ↔ a = b := by
  constructor
  · rintro ⟨x,l,r⟩
    funext i
    have u := l i
    have v := r i
    rw [pairPlan_sign] at u v
    cases ha : a i <;> cases hb : b i <;> simp [ha,hb] at u v ⊢ <;> simp_all
  · rintro rfl
    refine ⟨fun t => decide (t.2 = a t.1),?_,?_⟩ <;> intro i <;>
      rw [pairPlan_sign] <;> cases e : a i <;> simp [e]

theorem pair_ports {P : Type} (ports : List P) (L : DiagPlan m → P → Prop)
    (R : P → DiagPlan m → Prop)
    (exactly : ∀ p q, pairedCompletion p q ↔ ∃ a ∈ ports, L p a ∧ R a q) :
    2^m ≤ ports.length :=
  (diagonal_ports ports (fun x => L (signPlan x)) (fun a y => R a (signPlan y))
    (fun x y => (pair_diagonal x y).symm.trans (exactly _ _))).1

theorem pair_always (m : Nat) : pairedCompletion (signPlan (zero (Fin m))) (signPlan (zero (Fin m))) :=
  (pair_diagonal _ _).mpr rfl
end Joint.Exec
