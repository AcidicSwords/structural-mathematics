import CounterProof
import GridProgram
import PairBarrier
import ProgramTests

namespace Joint.Exec
variable {I J : Type} [DecidableEq I] {is : List I} {qs : List (Bit I)}

/-- Transport a count and the actual returned assignment under a reversible
change of coordinates. Only the transformed rows have to be quadratic. -/
theorem solve_through (cov : Covers is) (nd : is.Nodup) (q : Quadratic qs)
    (P : Vec J → Prop) (toBits : Vec J → Vec I) (back : Vec I → Vec J)
    (l : ∀ x, back (toBits x) = x) (r : ∀ y, toBits (back y) = y)
    (h : ∀ x, P x ↔ Roots qs (toBits x)) :
    HasCount P (solve is qs).count ∧
    (0 < (solve is qs).count ↔ P (back (solve is qs).point)) := by
  obtain ⟨hc,_,hp,_⟩ := solve_correct cov nd q
  have count : HasCount P (solve is qs).count := by
    apply hasCount_transport hc back
    · intro x y _ _ e
      rw [←r x,←r y,e]
    · intro x
      refine ⟨fun hx => ⟨_,(h x).mp hx,l x⟩,?_⟩
      rintro ⟨y,hy,rfl⟩
      exact (h _).mpr (by rwa [r])
  exact ⟨count,fun p => (h _).mpr (by rw [r]; exact hp p),
    fun hx => (hasCount_positive count).mpr ⟨_,hx⟩⟩

theorem actual_766 :
    (solve bits24 eqs24).count = 766 ∧
    good (zeroRows 8) (solve bits24 eqs24).point ∧
    16 ≤ (solve bits24 eqs24).leaves := by
  have c := solve_correct covers24 nodup24 eqs24_quad
  have eq : Roots eqs24 = good (zeroRows 8) := eqs24_good
  rw [eq] at c
  have e := hasCount_unique c.1 count_766
  exact ⟨e,c.2.2.1 (by rw [e]; decide),sixteen_optimum.2 _ c.2.1⟩

theorem actual_mixed :
    (solve bits24 mixEqs24).count = (solve bits24 eqs24).count ∧
    mixed24 (mix24 (solve bits24 eqs24).point) ∧
    16 ≤ (solve bits24 mixEqs24).leaves := by
  have fast := solve_through covers24 nodup24 eqs24_quad mixed24 mix24 mix24
    mix24_invol mix24_invol (fun x => (frameRows24_good id (mix24 x)).symm)
  have direct := solve_correct covers24 nodup24 mixEqs24_quad
  have eq : Roots mixEqs24 = mixed24 := mixEqs24_good
  rw [eq] at direct
  exact ⟨hasCount_unique direct.1 fast.1,
    fast.2.mp (by rw [actual_766.1]; decide),mixed_optimum.2 _ direct.2.1⟩

def clauses (js : List I) : List (Bit (I × Bool)) :=
  js.map fun j x => (!x (j,false)) && (!x (j,true))

omit [DecidableEq I] in
theorem clauses_quad (js : List I) : Quadratic (clauses js) := by
  have neg (i : I × Bool) : AffBit (fun x => !(x i)) := by
    simpa using aff_bit_xor (aff_bit_input i) (aff_bit_const true)
  intro f hf
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hf
  exact quad_bit_prod (neg _) (neg _)

omit [DecidableEq I] in
theorem clauses_roots (cov : Covers is) : Roots (clauses is) = PairOK := by
  funext x
  apply propext
  constructor
  · intro h j
    have v : ((!x (j,false)) && (!x (j,true))) = false :=
      h _ (List.mem_map.mpr ⟨j,cov j,rfl⟩)
    cases a : x (j,false) <;> cases b : x (j,true) <;> simp_all
  · intro h f hf
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hf
    have w := h j
    rcases w with w | w <;> simp [w]

/-- Bypass the affine search by independent multiplication. -/
def pairFast (is : List I) := 3^is.length

theorem actual_exponential (ci : Covers is) (nd : is.Nodup)
    {ws : List (I × Bool)} (cw : Covers ws) (nw : ws.Nodup) :
    let a := solve ws (clauses is)
    a.count = pairFast is ∧ 3^is.length ≤ a.leaves * 2^is.length ∧ PairOK a.point := by
  have h := solve_correct cw nw (clauses_quad is)
  rw [clauses_roots ci] at h
  have e := hasCount_unique h.1 (cartesian_count ci nd)
  exact ⟨e,pair_barrier ci nd h.2.1,h.2.2.1 (by rw [e]; exact Nat.pow_pos (by decide))⟩
end Joint.Exec
