import QuadraticPrice
namespace Joint.Exec
variable {I J : Type} {P : Vec I → Prop} {f g : Vec I → Vec J} {n b k d : Nat}
variable {is : List I}

def ErrorSet (P : Vec I → Prop) (f g : Vec I → Vec J) (x : Vec I) :=
  P x ∧ f x ≠ g x

theorem error_count (cnt : HasCount P n) (f g : Vec I → Vec J) :
    ∃ b, HasCount (ErrorSet P f g) b := by
  classical
  obtain ⟨xs,nd,mem,_⟩ := cnt
  exact ⟨_,xs.filter (fun x => decide (f x ≠ g x)),nd.filter _,
    fun x => by simp [mem,ErrorSet],rfl⟩

/-- A non-affine quadratic restriction forces a wrong corner on every
translated parallelogram of one fixed shape. -/
theorem quarter (q : ∀ j, QuadBit (fun x => f x j)) (hp : Flat P)
    (ga : AffineOn g P) (cnt : HasCount P n) (bad : HasCount (ErrorSet P f g) b)
    (few : 4*b < n) : AffineOn f P := by
  intro x y z hx hy hz
  let t := add (add x y) z
  have ht : P t := hp _ _ _ hx hy hz
  let B := fun (u v : Vec I) => ErrorSet P f g (add u v)
  have shift (u : Vec I) : HasCount (B u) b :=
    hasCount_translate bad u (fun _ => Iff.rfl)
  obtain ⟨_,l,bl⟩ := hasCount_union_le (shift x) (shift y)
  obtain ⟨_,r,br⟩ := hasCount_union_le (shift z) (shift t)
  obtain ⟨_,c,bc⟩ := hasCount_union_le l r
  have cp : HasCount (fun v => P (add x v)) n := hasCount_translate cnt x (fun _ => Iff.rfl)
  have ex : ∃ v, P (add x v) ∧ ¬ ((B x v ∨ B y v) ∨ (B z v ∨ B t v)) := by
    apply Classical.byContradiction
    intro no
    have := count_subset cp c (fun v hv => Classical.byContradiction (fun h => no ⟨v,hv,h⟩))
    omega
  obtain ⟨v,hv,ok⟩ := ex
  have inside (u : Vec I) (hu : P u) : P (add u v) := by
    have a := hp u x (add x v) hu hx hv
    rwa [add_assoc,← add_assoc x x v,add_self,zero_add] at a
  have eq (u : Vec I) (hu : P u) (e : ¬ B u v) : f (add u v) = g (add u v) :=
    Classical.byContradiction fun h => e ⟨inside u hu,h⟩
  have xy := ga _ _ _ hv (inside y hy) (inside z hz)
  have idn : add (add (add x v) (add y v)) (add z v) = add t v := by
    funext i
    have law : ∀ a b c p : Bool,
        (((a ^^ p) ^^ (b ^^ p)) ^^ (c ^^ p)) = (((a ^^ b) ^^ c) ^^ p) := by decide
    exact law _ _ _ _
  rw [idn,←eq t ht (fun h => ok (.inr (.inr h))),←eq x hx (fun h => ok (.inl (.inl h))),
    ←eq y hy (fun h => ok (.inl (.inr h))),←eq z hz (fun h => ok (.inr (.inl h)))] at xy
  funext j
  have a := q j v x y z
  dsimp only at a
  change f (add (add (add x y) z) v) = _ at xy
  rw [xy] at a
  have cancel : ∀ b c d e s u r : Bool,
      ((((b ^^ c) ^^ d) ^^ e) = (((b ^^ s) ^^ (c ^^ u)) ^^ (d ^^ r))) →
      e = ((s ^^ u) ^^ r) := by decide
  exact cancel _ _ _ _ _ _ _ a

/-- The error is joint across the full vector of outputs. -/
theorem noisy_regions (ci : Covers is) (q : ∀ j, QuadBit (fun x => f x j))
    (limit : ∀ A : Vec I → Prop, Flat A → (∃ x, A x) → AffineOn f A → dim is (dir A) ≤ d)
    (regions : AffineRegions g P k) (cnt : HasCount P n)
    (bad : HasCount (ErrorSet P f g) b) : n ≤ k * 2^d + 4*b ∧ (0 < b → n < k * 2^d + 4*b) := by
  induction regions generalizing n b with
  | @leaf A flat ga =>
    by_cases h : 4*b < n
    · have ne := (hasCount_positive cnt).mp (by omega)
      have e := hasCount_unique cnt (flat_count ci flat ne)
      have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (limit A flat ne (quarter q flat ga cnt bad h))
      rw [Nat.one_mul]
      omega
    · have := Nat.two_pow_pos d; rw [Nat.one_mul]; omega
  | @join A B R k l left right disj join ih jh =>
    have part {U : Vec I → Prop} {s : Nat} (r : AffineRegions g U s) :
        ∃ t, HasCount U t := by
      obtain ⟨t,h,_⟩ := region_count_bound ci (fun _ _ _ _ => dim_le is _) r
      exact ⟨t,h⟩
    obtain ⟨a,ha⟩ := part left
    obtain ⟨c,hc⟩ := part right
    obtain ⟨u,hu⟩ := error_count ha f g
    obtain ⟨v,hv⟩ := error_count hc f g
    have eq := hasCount_unique cnt (hasCount_join ha hc disj join)
    have err := hasCount_unique bad (hasCount_join hu hv (fun x h e => disj x h.1 e.1)
      (fun x => by simp only [ErrorSet,join,or_and_right]))
    have lo := ih ha hu
    have hi := jh hc hv
    rw [Nat.add_mul]
    omega
end Joint.Exec
