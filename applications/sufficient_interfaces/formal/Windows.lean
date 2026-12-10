import ProbeRows

namespace Joint
variable {I : Type} [DecidableEq I] {is : List I}

/-- Probe only the lower triangle, plus the origin and the axes. -/
def sample : List I → List (Vec I)
  | [] => [zero I]
  | i::js => unitBit i :: (js.map (fun j => add (unitBit i) (unitBit j))) ++ sample js

theorem sample_length (xs : List I) :
    (sample xs).length = 1 + xs.length * (xs.length+1) / 2 := by
  suffices 2 * (sample xs).length = 2 + xs.length * (xs.length+1) by omega
  induction xs with
  | nil => rfl
  | cons i js ih =>
    simp only [sample,List.length_cons,List.length_append,List.length_map]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at *
    omega

theorem sample_zero (xs : List I) : zero I ∈ sample xs := by
  induction xs with
  | nil => simp [sample]
  | cons i js ih => simp [sample,ih]

theorem sample_single {i : I} (hi : i ∈ is) : unitBit i ∈ sample is := by
  induction is with
  | nil => cases hi
  | cons a js ih =>
    rcases List.mem_cons.mp hi with rfl | h
    · simp [sample]
    · simp [sample,ih h]

theorem sample_pair {i j : I} (hi : i ∈ is) (hj : j ∈ is) :
    add (unitBit i) (unitBit j) ∈ sample is := by
  induction is with
  | nil => cases hi
  | cons a js ih =>
    rcases List.mem_cons.mp hi with rfl | hi2 <;>
      rcases List.mem_cons.mp hj with rfl | hj
    · rw [add_self]
      exact sample_zero _
    · simp [sample,hj]
      exact .inr (.inl ⟨_,hj,rfl⟩)
    · rw [add_comm]
      simp [sample,hi2]
      exact .inr (.inl ⟨_,hi2,rfl⟩)
    · simp [sample,ih hi2 hj]

theorem sample_injective (ci : Covers is) {f h : Vec I → Bool} (qf : QuadBit f)
    (qh : QuadBit h) (agree : ∀ x ∈ sample is, f x = h x) : f = h := by
  have z (x : Vec I) (hx : x ∈ sample is) : (f x ^^ h x) = false := by
    rw [agree x hx,Bool.xor_self]
  funext x
  have a := quad_zero ci (quad_bit_xor qf qh) (z _ (sample_zero _))
    (fun i => z _ (sample_single (ci i))) (fun i j => z _ (sample_pair (ci i) (ci j))) x
  exact Bool.xor_left_inj.mp (a.trans (Bool.xor_self _).symm)

omit [DecidableEq I] in
theorem pair_hidden (i j : I) :
    ∃ f : Vec I → Bool, QuadBit f ∧
    (∀ x, x i = false ∨ x j = false → f x = false) ∧ ∃ x, f x = true := by
  refine ⟨fun x => x i && x j,quad_bit_prod (aff_bit_input _) (aff_bit_input _),?_,
    fun _ => true,rfl⟩
  intro x h
  rcases h with h | h <;> simp [h]

end Joint
