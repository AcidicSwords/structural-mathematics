import PairCover
import PriceLower

/-!
An affine change of coordinates can preserve the exact number of disjoint
affine pieces as well as the witness count. This transfer uses an explicit
map. It makes no assumption about discovery of the map.
-/

namespace Joint

variable {I J : Type}

/-- An affine map on binary vectors, with translations allowed. -/
def TernaryAffine (f : Vec I → Vec J) : Prop :=
  ∀ x y z, f (add (add x y) z) = add (add (f x) (f y)) (f z)

/-- Pulling back through an affine map preserves disjointness, exact union
and flatness. Even a noninjective map suffices. -/
theorem cover_pullback (f : Vec I → Vec J) (hf : TernaryAffine f)
    {P : Vec J → Prop} {k : Nat} (h : Cover P k) :
    Cover (fun x => P (f x)) k := by
  induction h with
  | leaf flat =>
    apply Cover.leaf
    intro x y z hx hy hz
    rw [hf]
    exact flat _ _ _ hx hy hz
  | join _ _ disj union l r =>
    exact Cover.join l r (fun x => disj (f x)) (fun x => union (f x))

/-- An affine section is enough to pull covers in the opposite direction
as well. Consequently the entire spectrum of attainable sizes agrees. -/
theorem cover_frame {P : Vec I → Prop} {Q : Vec J → Prop} {k : Nat}
    (f : Vec I → Vec J) (g : Vec J → Vec I)
    (hf : TernaryAffine f) (hg : TernaryAffine g) (fg : ∀ y, f (g y) = y)
    (bind : ∀ x, P x ↔ Q (f x)) : Cover P k ↔ Cover Q k := by
  constructor
  · intro h
    have eq : Q = fun y => P (g y) := by
      funext y
      apply propext
      rw [bind, fg]
    rw [eq]
    exact cover_pullback g hg h
  · intro h
    have eq : P = fun x => Q (f x) := funext fun x => propext (bind x)
    rw [eq]
    exact cover_pullback f hf h

abbrev Bit24 := Grid (Fin 3) 8

private def pairBit (x : Vec Bit24) (i j : Bit24) := x i ^^ x j

/-- Parity of four bits spanning all three blocks, with a constant shift. -/
def gate24 (x : Vec Bit24) :=
  ((pairBit x (0,0) (1,0) ^^ pairBit x (2,0) (2,1)) ^^ true)

/-- Every transformed bit depends on either three or five original bits. -/
def mix24 (x : Vec Bit24) : Vec Bit24 := fun i => x i ^^ gate24 x

private theorem cancel_gate (a b s : Bool) :
    ((a ^^ s) ^^ (b ^^ s)) = (a ^^ b) := by
  cases a <;> cases b <;> cases s <;> rfl

theorem mix24_invol (x : Vec Bit24) : mix24 (mix24 x) = x := by
  have pair (i j : Bit24) : pairBit (mix24 x) i j = pairBit x i j :=
    cancel_gate _ _ _
  have gate : gate24 (mix24 x) = gate24 x := by simp only [gate24,pair]
  funext i
  simp [mix24,gate,Bool.xor_assoc]

private theorem interchange (a b c d e f : Bool) :
    (((a ^^ b) ^^ c) ^^ ((d ^^ e) ^^ f)) =
      (((a ^^ d) ^^ (b ^^ e)) ^^ (c ^^ f)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

theorem mix24_affine : TernaryAffine mix24 := by
  intro x y z
  have pair (i j : Bit24) : pairBit (add (add x y) z) i j =
      ((pairBit x i j ^^ pairBit y i j) ^^ pairBit z i j) :=
    interchange _ _ _ _ _ _
  have gate : gate24 (add (add x y) z) = ((gate24 x ^^ gate24 y) ^^ gate24 z) := by
    unfold gate24
    rw [pair, pair, interchange]
    exact interchange _ _ _ true true true
  funext i
  unfold mix24
  rw [gate]
  exact interchange _ _ _ _ _ _

def mixed24 (x : Vec Bit24) : Prop := good (zeroRows 8) (mix24 x)

/-- The transformed instance differs extensionally from the original. -/
theorem mixed_separation :
    good (zeroRows 8) (zero _) ∧ ¬mixed24 (zero _) := by
  refine ⟨fun _ _ _ => rfl, ?_⟩
  intro h
  have bad : true = false := h (0,0) (1,0) (by decide)
  cases bad

theorem mixed_cover_iff {k : Nat} : Cover mixed24 k ↔ Cover (good (zeroRows 8)) k :=
  cover_frame mix24 mix24 mix24_affine mix24_affine mix24_invol (fun _ => Iff.rfl)

theorem mixed_sixteen : Cover mixed24 16 := mixed_cover_iff.mpr sixteen

theorem mixed_optimum : Cover mixed24 16 ∧ ∀ k, Cover mixed24 k → 16 ≤ k :=
  ⟨mixed_sixteen, fun k h => sixteen_optimum.2 k (mixed_cover_iff.mp h)⟩

theorem mixed_766 : HasCount mixed24 766 := by
  obtain ⟨_,cov⟩ := grid_covers 8
  exact tally_frame mix24 mix24 mix24_invol mix24_invol (fun _ => Iff.rfl)
    cov (sixteen_count cov)

theorem mixed_tally {is : List Bit24} (cov : Covers is) : Tally is mixed24 16 766 := by
  obtain ⟨n,h⟩ := cover_tally (is := is) mixed_sixteen
  have e := hasCount_unique (tally_sound cov h) mixed_766
  exact e ▸ h

def flipFirst (x : Vec Bit24) (a : Fin 3) : Vec Bit24 :=
  fun i => if i = (a,0) then !(x i) else x i

/-- Each transformed output is sensitive to an input from each other block.
This rules out a coordinate permutation followed by independent bit flips. -/
theorem mixed_sensitivity (x : Vec Bit24) (i : Bit24) (a : Fin 3) (h : i.1 ≠ a) :
    mix24 (flipFirst x a) i = !(mix24 x i) := by
  have ni : i ≠ (a,0) := fun e => h (congrArg Prod.fst e)
  have all : ∀ b : Fin 3, b = 0 ∨ b = 1 ∨ b = 2 := by decide
  rcases all a with rfl | rfl | rfl <;>
    simp [mix24,gate24,pairBit,flipFirst,ni]

end Joint
