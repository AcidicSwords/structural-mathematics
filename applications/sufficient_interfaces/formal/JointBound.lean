import PartialRows
import Width
import Debit

namespace Joint

open Classical

variable {I B J : Type} {g : I → B} {P S T U : Vec I → Prop}
variable {is : List I} {i : I} {h : Nat}

/-- The empty set has every translation as a symmetry, but no active
directions. Give an inconsistent branch the zero space. -/
noncomputable def activeDir (P : Vec I → Prop) : Vec I → Prop :=
  if ∃ x, P x then dir P else fun v => v = zero I

theorem activeSpace (P : Vec I → Prop) : Space (activeDir P) := by
  unfold activeDir
  split
  · exact dir_space P
  · exact ⟨rfl, fun x y hx hy => by rw [hx,hy,add_zero]⟩

theorem active_kill (R : GeneralRows g J) (hp : Flat P) (i : I) (b : Bool) :
    Sub (activeDir (branch R P i b)) (kill (dir P) i) := by
  unfold activeDir
  split
  · exact branch_dir_sub_kill R hp i b ‹_›
  · intro v hv
    rw [hv]
    exact (space_kill (dir_space P) i).1

theorem active_common (R : GeneralRows g J) (P : Vec I → Prop) (i : I) :
    Sub (meet (activeDir (branch R P i false)) (activeDir (branch R P i true)))
      (blind R i) := by
  unfold activeDir
  split
  · rename_i f
    split
    · exact branch_common R P i f ‹_›
    · intro v hv
      rw [hv.2]
      exact (blind_space R i).1
  · intro v hv
    rw [hv.1]
    exact (blind_space R i).1

/-- At most h+1 extra independent blind directions per pivot.
The pivot kernel itself saves one dimension. -/
def DefectAtMost (is : List I) (R : GeneralRows g J) (h : Nat) : Prop :=
  ∀ i, dim is (blind R i) ≤ dim is (block g (g i)) + h + 1

theorem full_defect (is : List I) (R : Rows g) : DefectAtMost is (fullRows R) 0 := by
  intro i
  rw [full_blind]
  omega

variable [Nonempty B]

noncomputable def potential (is : List I) (g : I → B) (h : Nat) (S : Vec I → Prop) :=
  (dim is S - 2*h) * (dim is S - 2*h) * (width is g S - h)

/-- The shifted branch arithmetic. All subtractions are truncated at zero. -/
theorem shifted_strict {d a b w u v h : Nat}
    (dp : 2*h < d) (wp : h < w) (ad : a < d) (ba : b ≤ a)
    (uw : u ≤ w) (vw : v ≤ w) (ab : a+b ≤ d+w+h) (av : a+v ≤ d+h) :
    (a-2*h)*(a-2*h)*(u-h) + (b-2*h)*(b-2*h)*(v-h) <
      (d-2*h)*(d-2*h)*(w-h) := by
  by_cases small : a ≤ 2*h
  · have p : 0 < (d-2*h)*(d-2*h)*(w-h) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    rw [Nat.sub_eq_zero_of_le small,Nat.sub_eq_zero_of_le (Nat.le_trans ba small)]
    simpa only [Nat.zero_mul,Nat.zero_add] using p
  · have e : d-2*h = (a-2*h)+(d-a) := by omega
    rw [e]
    exact SpectralCertificates.Debit.strict_decrease (a-2*h) (b-2*h) (w-h)
      (u-h) (v-h) (d-a) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)

/-- Geometric input to the branch estimate. Common variation must lie
in the pivot's blind space. This is the only overlap hypothesis. -/
theorem ordered_children (R : GeneralRows g J) (cov : Covers is)
    (budget : DefectAtMost is R h) (s : Space S) (t : Space T) (u : Space U)
    (diff : g i ≠ best is g S) (live : ∃ v, S v ∧ v i = true)
    (tk : Sub T (kill S i)) (uk : Sub U (kill S i))
    (common : Sub (meet T U) (blind R i))
    (dp : 2*h < dim is S) (wp : h < width is g S) (ord : dim is U ≤ dim is T) :
    potential is g h T + potential is g h U < potential is g h S := by
  have ts : Sub T S := fun x hx => (tk x hx).1
  have us : Sub U S := fun x hx => (uk x hx).1
  have drop := live_kill cov s live
  have dt := mono (is := is) tk
  have both := diamond cov t u (space_kill s i) tk uk
  have narrow := diamond cov (space_meet t u) (space_block g (g i)) (blind_space R i)
    common (block_blind R i)
  have deficit := budget i
  have cap := other_block cov s diff
  have insideS : Sub (meet (meet T U) (block g (g i))) (meet S (block g (g i))) :=
    fun _ hx => ⟨ts _ hx.1.1,hx.2⟩
  have insideU : Sub (meet (meet T U) (block g (g i))) (meet U (block g (g i))) :=
    fun _ hx => ⟨hx.1.2,hx.2⟩
  have hs := mono (is := is) insideS
  have hu := mono (is := is) insideU
  have wu := width_le is g U (g i)
  exact shifted_strict dp wp (Nat.lt_of_le_of_lt dt drop) ord
    (width_mono cov t s ts) (width_mono cov u s us) (by omega) (by omega)

/-- The recursive work bound is derived from the actual equations, for
either ordering and including inconsistent children. -/
theorem branches_decrease (R : GeneralRows g J) (cov : Covers is)
    (budget : DefectAtMost is R h) (hp : Flat P)
    (diff : g i ≠ best is g (dir P)) (live : ∃ v, dir P v ∧ v i = true)
    (dp : 2*h < dim is (dir P)) (wp : h < width is g (dir P)) :
    potential is g h (activeDir (branch R P i false)) +
    potential is g h (activeDir (branch R P i true)) < potential is g h (dir P) := by
  have common := active_common R P i
  have f := active_kill R hp i false
  have t := active_kill R hp i true
  rcases Nat.le_total (dim is (activeDir (branch R P i true)))
    (dim is (activeDir (branch R P i false))) with ord | ord
  · exact ordered_children R cov budget (dir_space _) (activeSpace _) (activeSpace _)
      diff live f t common dp wp ord
  · rw [Nat.add_comm]
    exact ordered_children R cov budget (dir_space _) (activeSpace _) (activeSpace _)
      diff live t f (fun x hx => common x ⟨hx.2,hx.1⟩) dp wp ord

end Joint
