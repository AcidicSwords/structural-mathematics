import Mathlib

/-! Exact ternary boundary messages. The source graph/block decomposition
and the polynomial-time Python producer have separate written proofs.
This file formalizes the local message algebra, arbitrary rooted binary
port trees, and the path invariant behind odd-cycle block elimination. -/
namespace SpectralCertificates.ColorAffineBoundary

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

abbrev C := ZMod 3

abbrev permits (a : Option C) (x : C) : Prop := a ≠ some x

def two (a b : Option C) : Option C :=
  match a, b with
  | some x, some y => if x = y then none else some (-x-y)
  | _, _ => none

def shift (a : Option C) (g : C) : Option C := a.map (fun x => x+g)

def rootBad (a b c : Option C) : Bool :=
  match a,b,c with
  | some x,some y,some z => decide (x+y+z=0 ∧ x≠y)
  | _,_,_ => false

-- These are closed finite statements, reduced by the kernel.
theorem two_slot_elimination : ∀ (a b : Option C) (g p : C),
    (∃ x : C, permits a x ∧ permits b x ∧ p ≠ x+g) ↔
      permits (shift (two a b) g) p := by decide

theorem root_failure : ∀ a b c : Option C,
    (¬ ∃ x : C, permits a x ∧ permits b x ∧ permits c x) ↔
      rootBad a b c = true := by decide

theorem symbolic_two : ∀ (ga gb : Bool) (a b g : C),
    shift (two (if ga then some a else none) (if gb then some b else none)) g =
      if (ga && gb && decide (a-b ≠ 0)) then some (-a-b+g) else none := by decide

theorem symbolic_root : ∀ (ga gb gc : Bool) (a b c : C),
    rootBad (if ga then some a else none) (if gb then some b else none)
      (if gc then some c else none) =
      (ga && gb && gc && decide (a-b ≠ 0) && decide (a+b+c = 0)) := by decide

-- Rooted trees of actual ports. A leaf is one fixed exterior prohibition.
-- A fork represents a degree-three interior vertex and its parent edge.
inductive PortTree (Y : Type) where
  | leaf (f : Y → C)
  | fork (a b : PortTree Y) (g : Y → C)

def feasible {Y : Type} : PortTree Y → Y → C → Prop
  | .leaf f, y, p => p ≠ f y
  | .fork a b g, y, p => ∃ x : C, feasible a y x ∧ feasible b y x ∧ p ≠ x+g y

def message {Y : Type} : PortTree Y → Y → Option C
  | .leaf f, y => some (f y)
  | .fork a b g, y => shift (two (message a y) (message b y)) (g y)

theorem message_exact {Y : Type} (t : PortTree Y) (y : Y) (p : C) :
    feasible t y p ↔ permits (message t y) p := by
  induction t generalizing p with
  | leaf f => simp [feasible, message, permits, ne_comm]
  | fork a b g ha hb =>
    simp only [feasible, message, ha, hb]
    exact two_slot_elimination (message a y) (message b y) (g y) p

-- An atom (f,true) is the nonzero test; (f,false) is the zero test.
-- The affine implementation uses affine f. The semantic theorem needs
-- only their values, so it does not assume more about the carrier Y.
abbrev Atom (Y : Type) := (Y → C) × Bool

def atomValue {Y : Type} (a : Atom Y) (y : Y) : Bool :=
  decide (a.1 y ≠ 0) == a.2

def holds {Y : Type} (s : List (Atom Y)) (y : Y) : Bool :=
  s.all (fun a => atomValue a y)

lemma holds_append {Y : Type} (a b : List (Atom Y)) (y : Y) :
    holds (a ++ b) y = (holds a y && holds b y) := by
  induction a with
  | nil => simp [holds]
  | cons x xs ih =>
    change (atomValue x y && holds (xs ++ b) y) =
      ((atomValue x y && holds xs y) && holds b y)
    rw [ih, Bool.and_assoc]

structure Chart (Y : Type) where
  tests : List (Atom Y)
  value : Y → C

def Chart.read {Y : Type} (s : Chart Y) (y : Y) : Option C :=
  if holds s.tests y then some (s.value y) else none

def joinChart {Y : Type} (a b : Chart Y) (g : Y → C) : Chart Y :=
  ⟨a.tests ++ b.tests ++ [(fun y => a.value y-b.value y,true)],
   fun y => -a.value y-b.value y+g y⟩

def compile {Y : Type} : PortTree Y → Chart Y
  | .leaf f => ⟨[], f⟩
  | .fork a b g => joinChart (compile a) (compile b) g

lemma joinChart_read {Y : Type} (a b : Chart Y) (g : Y → C) (y : Y) :
    (joinChart a b g).read y = shift (two (a.read y) (b.read y)) (g y) := by
  change (if holds (a.tests ++ b.tests ++ [(fun y => a.value y-b.value y,true)]) y
    then some (-a.value y-b.value y+g y) else none) =
      shift (two (a.read y) (b.read y)) (g y)
  have hh : holds [(fun y => a.value y-b.value y,true)] y =
      decide (a.value y-b.value y ≠ 0) := by simp [holds, atomValue]
  simp only [holds_append, hh, Chart.read, Bool.and_assoc]
  simpa only [Bool.and_assoc] using
    (symbolic_two (holds a.tests y) (holds b.tests y) (a.value y) (b.value y) (g y)).symm

theorem compiled_message {Y : Type} (t : PortTree Y) (y : Y) :
    (compile t).read y = message t y := by
  induction t with
  | leaf f => rfl
  | fork a b g ha hb =>
    simp only [compile, message, joinChart_read, ha, hb]

def rootTests {Y : Type} (a b c : Chart Y) : List (Atom Y) :=
  a.tests ++ b.tests ++ c.tests ++
    [(fun y => a.value y-b.value y,true), (fun y => a.value y+b.value y+c.value y,false)]

lemma atom_zero {Y : Type} (f : Y → C) (y : Y) :
    atomValue (f,false) y = decide (f y = 0) := by
  by_cases h : f y = 0 <;> simp [atomValue,h]

lemma rootTests_exact {Y : Type} (a b c : Chart Y) (y : Y) :
    holds (rootTests a b c) y = rootBad (a.read y) (b.read y) (c.read y) := by
  simpa [rootTests, Chart.read, holds, atomValue, Bool.and_assoc] using
    (symbolic_root (holds a.tests y) (holds b.tests y) (holds c.tests y)
      (a.value y) (b.value y) (c.value y)).symm

theorem entire_tree_boundary {Y : Type} (a b c : PortTree Y) (y : Y) :
    (¬ ∃ x : C, feasible a y x ∧ feasible b y x ∧ feasible c y x) ↔
      holds (rootTests (compile a) (compile b) (compile c)) y = true := by
  simp only [message_exact, rootTests_exact, compiled_message]
  exact root_failure (message a y) (message b y) (message c y)

-- Path reachability represented by three Boolean entries. We use a
-- singleton tag only after proving nonemptiness is preserved.
def singleton (c : C) : C → Bool := fun x => decide (x=c)

abbrev live (r : C → Bool) : Prop := ∃ x, r x=true

def tag (r : C → Bool) : Option C :=
  if r 0 && !r 1 && !r 2 then some 0
  else if !r 0 && r 1 && !r 2 then some 1
  else if !r 0 && !r 1 && r 2 then some 2
  else none

def step (r : C → Bool) (b : Option C) : C → Bool :=
  fun x => decide (permits b x ∧ ∃ z : C, r z=true ∧ z≠x)

theorem step_summary : ∀ (r : C → Bool) (b : Option C), live r →
    live (step r b) ∧ tag (step r b) = two (tag r) b := by decide

theorem singleton_summary : ∀ c : C, live (singleton c) ∧ tag (singleton c)=some c := by decide

theorem close_summary : ∀ (r : C → Bool) (c : C), live r →
    ((¬ ∃ x : C, r x=true ∧ x≠c) ↔ tag r=some c) := by decide

def pathRun : List (Option C) → (C → Bool) → C → Bool
  | [], r => r
  | b::bs, r => pathRun bs (step r b)

def scan : List (Option C) → Option C → Option C
  | [], s => s
  | b::bs, s => scan bs (two s b)

theorem path_summary (bs : List (Option C)) (r : C → Bool) (hr : live r) :
    live (pathRun bs r) ∧ tag (pathRun bs r)=scan bs (tag r) := by
  induction bs generalizing r with
  | nil => exact ⟨hr,rfl⟩
  | cons b bs ih =>
    have h := step_summary r b hr
    have q := ih (step r b) h.1
    simpa only [pathRun, scan, h.2] using q

theorem path_closed_iff (bs : List (Option C)) (c : C) :
    (¬ ∃ x : C, pathRun bs (singleton c) x=true ∧ x≠c) ↔
    scan bs (some c)=some c := by
  have h := singleton_summary c
  have q := path_summary bs (singleton c) h.1
  rw [close_summary _ _ q.1, q.2, h.2]

lemma scan_none (bs : List (Option C)) : scan bs none=none := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simpa only [scan, two] using ih

theorem two_survive : ∀ (a b x y : C) (u : Option C), a≠b →
    two (some a) u=some x → two (some b) u=some y →
      u=some (-a-b) ∧ x=b ∧ y=a := by decide

-- Two distinct starting colours can remain singleton along a path only
-- if every actual prohibition is the same third colour.
theorem both_paths (bs : List (Option C)) (a b x y : C) (hab : a≠b)
    (ha : scan bs (some a)=some x) (hb : scan bs (some b)=some y) :
    ∀ u ∈ bs, u=some (-a-b) := by
  induction bs generalizing a b x y with
  | nil => simp
  | cons u bs ih =>
    simp only [scan] at ha hb
    cases hA : two (some a) u with
    | none => simp [hA,scan_none] at ha
    | some a' =>
      cases hB : two (some b) u with
      | none => simp [hB,scan_none] at hb
      | some b' =>
        obtain ⟨hu,hx,hy⟩ := two_survive a b a' b' u hab hA hB
        have ha' : scan bs (some b)=some x := by simpa [hA,hx] using ha
        have hb' : scan bs (some a)=some y := by simpa [hB,hy] using hb
        intro w hw
        rcases List.mem_cons.mp hw with h | h
        · rw [h,hu]
        · have h' := ih b a x y (Ne.symm hab) ha' hb' w h
          rw [h',show -b-a = -a-b by ring]

theorem twice_same : ∀ a k : C, a≠k →
    two (two (some a) (some k)) (some k)=some a := by decide

theorem scan_even_constant (n : ℕ) (a k : C) (h : a≠k) :
    scan (List.replicate (2*n) (some k)) (some a)=some a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega]
    simp only [List.replicate_succ, scan, twice_same a k h]
    exact ih

-- In a balanced odd cycle, removing the parent port leaves a positive
-- even-length path. Two impossible root colours force a constant ban;
-- conversely a constant ban forces both of the other root colours out.
theorem odd_cycle_two_bad (bs : List (Option C)) (a b : C) (h : a≠b)
    (ha : ¬ ∃ x : C, pathRun bs (singleton a) x=true ∧ x≠a)
    (hb : ¬ ∃ x : C, pathRun bs (singleton b) x=true ∧ x≠b) :
    ∀ u ∈ bs, u=some (-a-b) :=
  both_paths bs a b a b h ((path_closed_iff bs a).mp ha) ((path_closed_iff bs b).mp hb)

theorem odd_cycle_constant_bad (n : ℕ) (a k : C) (h : a≠k) :
    ¬ ∃ x : C, pathRun (List.replicate (2*n) (some k)) (singleton a) x=true ∧ x≠a :=
  (path_closed_iff _ _).mpr (scan_even_constant n a k h)

#print axioms two_slot_elimination
#print axioms entire_tree_boundary
#print axioms path_summary
#print axioms odd_cycle_two_bad
#print axioms odd_cycle_constant_bad


-- Exact projection of arbitrary forbidden singleton guards. No assumption
-- on the number of incident guards or on the size of their exterior.
theorem rainbow_cover_values : ∀ a b c x : C, a+b+c=0 → a≠b →
    x=a ∨ x=b ∨ x=c := by decide

theorem singleton_guard_projection {ι : Type} (active : ι → Prop) (val : ι → C) :
    (¬ ∃ x : C, ∀ i, active i → x ≠ val i) ↔
      ∃ i j k, active i ∧ active j ∧ active k ∧
        val i+val j+val k=0 ∧ val i≠val j := by
  classical
  constructor
  · intro h
    have cover : ∀ x : C, ∃ i, active i ∧ x=val i := by
      intro x
      by_contra hn
      apply h
      refine ⟨x, ?_⟩
      intro i hi he
      exact hn ⟨i,hi,he⟩
    obtain ⟨i,hi,ei⟩ := cover 0
    obtain ⟨j,hj,ej⟩ := cover 1
    obtain ⟨k,hk,ek⟩ := cover 2
    refine ⟨i,j,k,hi,hj,hk,?_,?_⟩
    · rw [← ei,← ej,← ek]
      decide
    · rw [← ei,← ej]
      decide
  · rintro ⟨i,j,k,hi,hj,hk,hs,hd⟩ ⟨x,hx⟩
    rcases rainbow_cover_values (val i) (val j) (val k) x hs hd with h|h|h
    · exact hx i hi h
    · exact hx j hj h
    · exact hx k hk h

theorem three_values : ∀ x : C, x=0 ∨ x=1 ∨ x=2 := by decide

theorem arbitrary_guard_projection {ι : Type} (bad : ι → C → Prop) :
    (¬ ∃ x : C, ∀ i, ¬ bad i x) ↔
      ∃ i j k, bad i 0 ∧ bad j 1 ∧ bad k 2 := by
  classical
  constructor
  · intro h
    have cover : ∀ x : C, ∃ i, bad i x := by
      intro x
      by_contra hn
      apply h
      exact ⟨x,fun i hi => hn ⟨i,hi⟩⟩
    obtain ⟨i,hi⟩ := cover 0
    obtain ⟨j,hj⟩ := cover 1
    obtain ⟨k,hk⟩ := cover 2
    exact ⟨i,j,k,hi,hj,hk⟩
  · rintro ⟨i,j,k,hi,hj,hk⟩ ⟨x,hx⟩
    rcases three_values x with h|h|h
    · exact hx i (h.symm ▸ hi)
    · exact hx j (h.symm ▸ hj)
    · exact hx k (h.symm ▸ hk)

-- The supplied range certificate is enough to lift an actual value.
theorem range_exclusion {ι : Type} (active : ι → Prop) (val : ι → C)
    (h : ∀ i j k, val i+val j+val k=0 → val i=val j) :
    ∃ x : C, ∀ i, active i → x≠val i := by
  classical
  by_contra hn
  obtain ⟨i,j,k,_,_,_,hs,hd⟩ := (singleton_guard_projection active val).mp hn
  exact hd (h i j k hs)

-- Independent affine differences can force a rainbow. This is the
-- receiver-relative rank-two branch of the universal range theorem.
theorem rainbow_of_surjective_differences {Y : Type} (a b c : Y → C)
    (h : Function.Surjective (fun y => (b y-a y,c y-a y))) :
    ∃ y, a y+b y+c y=0 ∧ a y≠b y := by
  obtain ⟨y,hy⟩ := h (1,2)
  have h1 : b y-a y=1 := congrArg Prod.fst hy
  have h2 : c y-a y=2 := congrArg Prod.snd hy
  refine ⟨y,?_⟩
  have localLaw : ∀ A B C' : C, B-A=1 → C'-A=2 →
      A+B+C'=0 ∧ A≠B := by decide
  exact localLaw (a y) (b y) (c y) h1 h2

#print axioms singleton_guard_projection
#print axioms arbitrary_guard_projection
#print axioms range_exclusion
#print axioms rainbow_of_surjective_differences

end SpectralCertificates.ColorAffineBoundary
