import Counter
import MixedDemo

/-!
Executable versions of the 24-bit examples. The source uses one row
per unordered pair of coordinates from distinct blocks. The converse
direction of each equation follows from commutativity of Boolean AND.
-/

namespace Joint.Exec

def bits24 : List Bit24 :=
  ([0,1,2] : List (Fin 3)).flatMap (fun a => List.ofFn fun j : Fin 8 => (a,j))

theorem covers24 : Covers bits24 := by
  rintro ⟨a,k⟩
  have all : ∀ b : Fin 3, b ∈ ([0,1,2] : List (Fin 3)) := by decide
  exact List.mem_flatMap.mpr ⟨a,all a,List.mem_ofFn.mpr ⟨k,rfl⟩⟩

theorem nodup24 : bits24.Nodup := by decide

def frameRows24 (T : Vec Bit24 → Vec Bit24) : List (Bit Bit24) :=
  bits24.flatMap fun i =>
    (bits24.filter (fun j => decide (i.1 < j.1))).map fun j x => T x i && T x j

def eqs24 : List (Bit Bit24) := frameRows24 id

def mixEqs24 : List (Bit Bit24) := frameRows24 mix24

theorem frameRows24_quad {T : Vec Bit24 → Vec Bit24} (aff : TernaryAffine T) :
    Quadratic (frameRows24 T) := by
  intro f hf
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hf
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  have component (k : Bit24) : AffBit (fun x => T x k) :=
    fun x y z => congrFun (aff x y z) k
  exact quad_bit_prod (component i) (component j)

theorem eqs24_quad : Quadratic eqs24 :=
  frameRows24_quad (T := id) (fun _ _ _ => rfl)

theorem mixEqs24_quad : Quadratic mixEqs24 := frameRows24_quad mix24_affine

theorem frameRows24_good (T : Vec Bit24 → Vec Bit24) (x : Vec Bit24) :
    (∀ f ∈ frameRows24 T, f x = false) ↔ good (zeroRows 8) (T x) := by
  constructor
  · intro h i j ne
    have step (a b : Bit24) (ab : a.1 < b.1) : (T x a && T x b) = false :=
      h (fun y => T y a && T y b)
        (List.mem_flatMap.mpr ⟨a,covers24 a,List.mem_map.mpr
          ⟨b,List.mem_filter.mpr ⟨covers24 b,decide_eq_true ab⟩,rfl⟩⟩)
    rcases Fin.lt_or_lt_of_ne ne with ij | ji
    · exact step i j ij
    · rw [Bool.and_comm]
      exact step j i ji
  · intro h f hf
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hf
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have lt : i.1 < j.1 := of_decide_eq_true (List.mem_filter.mp hj).2
    exact h i j (Fin.ne_of_lt lt)

theorem eqs24_good : (fun x => ∀ f ∈ eqs24, f x = false) = good (zeroRows 8) :=
  funext fun x => propext (frameRows24_good id x)

theorem mixEqs24_good : (fun x => ∀ f ∈ mixEqs24, f x = false) = mixed24 :=
  funext fun x => propext (frameRows24_good mix24 x)

end Joint.Exec
