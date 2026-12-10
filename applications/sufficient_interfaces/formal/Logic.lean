import InfiniteRows
namespace Joint.Exec
variable {I : Type}
abbrev Bit (I : Type) := Vec I → Bool
def Free (is : List I) (x : Vec I) := ∀ j, j ∉ is → x j = false
def Sol (is : List I) (qs : List (Bit I)) (x : Vec I) :=
  Free is x ∧ ∀ f ∈ qs, f x = false
def Quadratic (qs : List (Bit I)) := ∀ f ∈ qs, QuadBit f
variable [DecidableEq I]
def plug (i : I) (g : Bit I) (x : Vec I) : Vec I := fun j => if j=i then g x else x j
def plugRows (qs : List (Bit I)) (i : I) (g : Bit I) : List (Bit I) :=
  qs.map (fun f x => f (plug i g x))
def Forced (is : List I) (qs : List (Bit I)) (i : I) (g : Bit I) :=
  i ∈ is ∧ g ∈ qs ∧ AffBit g ∧ (g (unitBit i) ^^ g (zero I)) = true
omit [DecidableEq I] in
theorem sol_cons (is : List I) (qs : List (Bit I)) (f : Bit I) (x : Vec I) :
    Sol is (f :: qs) x ↔ Sol is qs x ∧ f x = false := by
  simp only [Sol,List.forall_mem_cons]
  exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩, fun h => ⟨h.1.1,h.2,h.1.2⟩⟩
end Joint.Exec
