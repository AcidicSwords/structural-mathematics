import Counter
import PlugCover
import FreeCount

namespace Joint.Exec
variable {I : Type} [DecidableEq I]
variable {allBits is : List I} {qs : List (Bit I)} {a b : Answer I} {n : Nat}

def Correct (P : Vec I → Prop) (r : Answer I) (n : Nat) :=
  HasCount P r.count ∧ Cover P r.leaves ∧ (0 < r.count → P r.point) ∧
    r.leaves + r.pivots ≤ 2^n

omit [DecidableEq I] in
theorem correct_empty (h : ¬∃ x, Sol is qs x) :
    Correct (Sol is qs) emptyAnswer n :=
  ⟨hasCount_empty h, .leaf (fun x _ _ hx _ _ => (h ⟨x,hx⟩).elim),
   fun bad => (Nat.lt_irrefl 0 bad).elim, Nat.two_pow_pos _⟩

theorem correct_whole (nd : is.Nodup) (ok : ∀ f ∈ qs, ∀ x, Free is x → f x = false) :
    Correct (Sol is qs) (fullAnswer is) n := by
  have eq : Sol is qs = Free is := by
    funext x
    exact propext ⟨fun h => h.1,fun h => ⟨h, fun f hf => ok f hf x h⟩⟩
  refine ⟨solved_count nd ok,?_,?_,Nat.two_pow_pos _⟩
  · rw [eq]
    exact .leaf (free_flat is)
  · rw [eq]
    exact fun _ _ _ => rfl

theorem correct_forced {i : I} {f : Bit I} (fr : Forced is qs i f)
    (c : Correct (Sol (is.filter (fun j => j != i)) (plugRows qs i f)) a n) :
    Correct (Sol is qs) (liftAnswer i f a) (n+1) := by
  obtain ⟨hc,cv,hp,cap⟩ := c
  refine ⟨forced_count fr hc,forced_cover fr cv,fun h => ?_,?_⟩
  · exact ((plug_iff (qs:=qs) fr.1 f _).mpr ⟨a.point,hp h,rfl⟩).1
  · simp only [liftAnswer,Nat.pow_succ]
    have := Nat.two_pow_pos n
    omega

theorem correct_split {i : I} (mi : i ∈ is)
    (l : Correct (Sol (is.filter (fun j => j != i)) (plugRows qs i (fun _ => false))) a n)
    (r : Correct (Sol (is.filter (fun j => j != i)) (plugRows qs i (fun _ => true))) b n) :
    Correct (Sol is qs) (joinAnswer i a b) (n+1) := by
  obtain ⟨lc,lv,lp,lb⟩ := l
  obtain ⟨rc,rv,rp,rb⟩ := r
  refine ⟨split_count mi lc rc,split_cover mi lv rv,?_,?_⟩
  · simp only [joinAnswer]
    intro h
    split
    · exact ((plug_iff (qs:=qs) mi (fun _ => true) _).mpr ⟨b.point,rp (by omega),rfl⟩).1
    · exact ((plug_iff (qs:=qs) mi (fun _ => false) _).mpr ⟨a.point,lp (by omega),rfl⟩).1
  · simp only [joinAnswer,Nat.pow_succ]
    omega

theorem normalize_eq (reduce : Bool) (i : I) (qs : List (Bit I)) (is : List I) :
    Sol (is.filter (fun j => j != i)) (normalize reduce i qs) =
    Sol (is.filter (fun j => j != i)) qs := by
  unfold normalize
  split
  · funext x
    have eq (h : Free (is.filter (fun j => j != i)) x) : plug i (fun _ => false) x = x := by
      funext j
      by_cases e : j = i
      · subst j
        simp [plug,h i (by simp)]
      · simp [plug,e]
    apply propext
    constructor
    · rintro ⟨hx,h⟩
      refine ⟨hx,?_⟩
      intro f hf
      have e := h (fun y => f (plug i (fun _ => false) y)) (List.mem_map.mpr ⟨f,hf,rfl⟩)
      simpa only [eq hx] using e
    · rintro ⟨hx,h⟩
      refine ⟨hx,?_⟩
      intro f hf
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
      simpa [eq hx] using h g hg
  · rfl

theorem normalize_quad (reduce : Bool) (i : I) (hq : Quadratic qs) :
    Quadratic (normalize reduce i qs) := by
  unfold normalize
  split
  · exact plug_quad hq (aff_bit_const false) i
  · exact hq

theorem run_correct (reduce : Bool) (cov : Covers allBits) (nd : is.Nodup)
    (q : Quadratic qs) (fuel : is.length ≤ n) :
    Correct (Sol is qs) (run reduce allBits n is qs) n := by
  induction n generalizing is qs with
  | zero =>
    have e : is = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst is
    rw [run]
    have zero_only (x : Vec I) (hx : Free [] x) : x = zero I :=
      funext fun j => hx j (by simp)
    split
    · rename_i ok
      apply correct_whole nd
      intro f hf x hx
      rw [zero_only _ hx]
      simpa using List.all_eq_true.mp ok f hf
    · rename_i bad
      apply correct_empty
      rintro ⟨x,free,hx⟩
      apply bad
      apply List.all_eq_true.mpr
      intro f hf
      rw [zero_only x free] at hx
      simp [hx f hf]
  | succ n ih =>
    rw [run]
    have good := choose_ok (is:=is) cov q
    cases h : choose allBits is qs <;> rw [h] at good
    case void => exact correct_empty good
    case whole => exact correct_whole nd good
    case pivot f i =>
      change Forced is qs i f at good
      have len := shrink good.1
      have sub := ih (nd.filter (fun j => j != i))
        (normalize_quad reduce i (plug_quad q good.2.2.1 i)) (by omega)
      rw [normalize_eq] at sub
      exact correct_forced good sub
    case fork i =>
      change i ∈ is at good
      have len := shrink good
      exact correct_split good (ih (nd.filter _) (plug_quad q (aff_bit_const false) i) (by omega))
        (ih (nd.filter _) (plug_quad q (aff_bit_const true) i) (by omega))

def Roots (qs : List (Bit I)) (x : Vec I) := ∀ f ∈ qs, f x = false

theorem solve_correct (cov : Covers is) (nd : is.Nodup) (q : Quadratic qs) :
    Correct (Roots qs) (solve is qs) is.length := by
  have eq : Sol is qs = Roots qs := by
    funext x
    exact propext ⟨fun h => h.2,fun h => ⟨fun j nj => (nj (cov j)).elim,h⟩⟩
  rw [←eq]
  exact run_correct true cov nd q (Nat.le_refl _)

theorem solve_certified (cov : Covers is) (nd : is.Nodup) (q : Quadratic qs) :
    let r := solve is qs
    Tally is (Roots qs) r.leaves r.count ∧
      (r.count = 0 ↔ ¬∃ x, Roots qs x) ∧
      (0 < r.count ↔ Roots qs r.point) ∧ r.count.log2 + 1 ≤ is.length + 1 := by
  obtain ⟨hc,cv,hp,_⟩ := solve_correct cov nd q
  obtain ⟨m,tm⟩ := cover_tally (is:=is) cv
  have same := hasCount_unique (tally_sound cov tm) hc
  subst m
  exact ⟨tm,hasCount_zero hc,⟨hp,fun h => (hasCount_positive hc).mpr ⟨_,h⟩⟩,tally_bits cov tm⟩
end Joint.Exec
