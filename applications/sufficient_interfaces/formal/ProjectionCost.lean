import FlatImage
import Product
import GraphExact

/-!
A function graph has exactly the same attainable affine partition sizes
as its input split into affine regions on each of which the function is
affine. The output type need not be finite. The lower bounds only use
the dimension of these input regions.
-/
namespace Joint.Exec
variable {I J : Type}

def FunctionGraph (f : Vec I → Vec J) (z : Vec (Sum I J)) : Prop :=
  bitRight z = f (bitLeft z)

def AffineOn (f : Vec I → Vec J) (P : Vec I → Prop) : Prop :=
  ∀ x y z, P x → P y → P z →
    f (add (add x y) z) = add (add (f x) (f y)) (f z)

inductive AffineRegions (f : Vec I → Vec J) : (Vec I → Prop) → Nat → Prop
  | leaf {P} (hp : Flat P) (aff : AffineOn f P) : AffineRegions f P 1
  | join {P Q R} {m n : Nat} (l : AffineRegions f P m) (r : AffineRegions f Q n)
      (disj : ∀ x, P x → Q x → False)
      (union : ∀ x, R x ↔ P x ∨ Q x) : AffineRegions f R (m+n)

variable {f : Vec I → Vec J} {P : Vec I → Prop} {L : Vec (Sum I J) → Prop}
variable {is : List I} {k d : Nat}

/-- Evaluate a candidate leaf on the graph. -/
def graphDomain (f : Vec I → Vec J) (L : Vec (Sum I J) → Prop) (x : Vec I) :=
  L (zipBits x (f x))

theorem graph_domain_flat (hp : Flat L) (ok : Sub L (FunctionGraph f)) :
    Flat (graphDomain f L) ∧ AffineOn f (graphDomain f L) := by
  have lift (x y z : Vec I) (hx : graphDomain f L x) (hy : graphDomain f L y)
      (hz : graphDomain f L z) :
      L (zipBits (add (add x y) z) (add (add (f x) (f y)) (f z))) := by
    have e : zipBits (add (add x y) z) (add (add (f x) (f y)) (f z)) =
        add (add (zipBits x (f x)) (zipBits y (f y))) (zipBits z (f z)) := by
      funext i
      cases i <;> rfl
    rw [e]
    exact hp _ _ _ hx hy hz
  have aff : AffineOn f (graphDomain f L) :=
    fun x y z hx hy hz => (ok _ (lift x y z hx hy hz)).symm
  refine ⟨?_,aff⟩
  intro x y z hx hy hz
  unfold graphDomain
  rw [aff x y z hx hy hz]
  exact lift x y z hx hy hz

theorem project_regions (c : Cover L k) (ok : Sub L (FunctionGraph f)) :
    AffineRegions f (graphDomain f L) k := by
  induction c with
  | leaf hp =>
    obtain ⟨flat,aff⟩ := graph_domain_flat hp ok
    exact .leaf flat aff
  | join _ _ disj union l r =>
    exact .join (l (fun x h => ok x ((union x).mpr (.inl h))))
      (r (fun x h => ok x ((union x).mpr (.inr h))))
      (fun x => disj (zipBits x (f x))) (fun x => union (zipBits x (f x)))

theorem lift_regions (r : AffineRegions f P k) :
    Cover (fun z => FunctionGraph f z ∧ P (bitLeft z)) k := by
  induction r with
  | leaf hp aff =>
    apply Cover.leaf
    rintro x y z ⟨ex,hx⟩ ⟨ey,hy⟩ ⟨ez,hz⟩
    refine ⟨?_,hp _ _ _ hx hy hz⟩
    change add (add (bitRight x) (bitRight y)) (bitRight z) =
      f (add (add (bitLeft x) (bitLeft y)) (bitLeft z))
    unfold FunctionGraph at ex ey ez
    rw [ex,ey,ez,aff _ _ _ hx hy hz]
  | join _ _ disj union l r =>
    apply Cover.join l r
    · exact fun z hx hy => disj _ hx.2 hy.2
    · intro z
      rw [union,and_or_left]

theorem graph_cover_iff :
    Cover (FunctionGraph f) k ↔ AffineRegions f (fun _ => True) k := by
  constructor
  · intro c
    have r := project_regions c (fun _ hx => hx)
    have e : graphDomain f (FunctionGraph f) = (fun _ => True) :=
      funext fun _ => propext ⟨fun _ => trivial, fun _ => rfl⟩
    rwa [e] at r
  · intro r
    simpa only [and_true] using lift_regions r

theorem region_count_bound (cov : Covers is)
    (flatcost : ∀ A : Vec I → Prop, Flat A → (∃ x, A x) → AffineOn f A → dim is (dir A) ≤ d)
    (r : AffineRegions f P k) : ∃ n, HasCount P n ∧ n ≤ k * 2^d := by
  induction r with
  | @leaf A hp aff =>
    by_cases h : ∃ x, A x
    · refine ⟨_,flat_count cov hp h,?_⟩
      rw [Nat.one_mul]
      exact Nat.pow_le_pow_right (by decide) (flatcost A hp h aff)
    · exact ⟨0,hasCount_empty h,Nat.zero_le _⟩
  | join _ _ disj union l r =>
    obtain ⟨a,ha,ba⟩ := l
    obtain ⟨b,hb,bb⟩ := r
    exact ⟨a+b,hasCount_join ha hb disj union,by rw [Nat.add_mul]; exact Nat.add_le_add ba bb⟩

theorem graph_cost (cov : Covers is) (nd : is.Nodup)
    (flatcost : ∀ P : Vec I → Prop, Flat P → (∃ x, P x) →
      (∀ x y z, P x → P y → P z → f (add (add x y) z) = add (add (f x) (f y)) (f z)) →
      dim is (dir P) ≤ d)
    (cover : Cover (FunctionGraph f) k) : 2^is.length ≤ k * 2^d := by
  obtain ⟨_,hc,b⟩ := region_count_bound cov (f := f) flatcost (graph_cover_iff.mp cover)
  rw [hasCount_unique (entire_cube cov nd) hc]
  exact b

/-- The correspondence also holds after restricting to arbitrary accepted
inputs. No closure property of the acceptance predicate is required. -/
theorem restricted_graph_iff :
    Cover (fun z => FunctionGraph f z ∧ P (bitLeft z)) k ↔ AffineRegions f P k := by
  refine ⟨?_,lift_regions⟩
  intro c
  have r := project_regions (f := f) c (fun _ hx => hx.1)
  have e : graphDomain f (fun z => FunctionGraph f z ∧ P (bitLeft z)) = P :=
    funext fun _ => propext ⟨fun h => h.2, fun h => ⟨rfl,h⟩⟩
  rwa [e] at r

theorem restricted_graph_cost {n : Nat} (cov : Covers is) (cnt : HasCount P n)
    (flatcost : ∀ A : Vec I → Prop, Sub A P → Flat A → (∃ x, A x) →
      AffineOn f A → dim is (dir A) ≤ d)
    (cover : Cover (fun z => FunctionGraph f z ∧ P (bitLeft z)) k) :
    n ≤ k * 2^d := by
  have r := restricted_graph_iff.mp cover
  have bound {A : Vec I → Prop} {l : Nat} (ar : AffineRegions f A l) (sub : Sub A P) :
      ∃ m, HasCount A m ∧ m ≤ l * 2^d := by
    induction ar with
    | @leaf A hp aff =>
      by_cases h : ∃ x, A x
      · refine ⟨_,flat_count cov hp h,?_⟩
        rw [Nat.one_mul]
        exact Nat.pow_le_pow_right (by decide) (flatcost A sub hp h aff)
      · exact ⟨0,hasCount_empty h,Nat.zero_le _⟩
    | join _ _ disj union l r =>
      obtain ⟨a,ha,ba⟩ := l (fun x hx => sub x ((union x).mpr (.inl hx)))
      obtain ⟨b,hb,bb⟩ := r (fun x hx => sub x ((union x).mpr (.inr hx)))
      exact ⟨a+b,hasCount_join ha hb disj union,by rw [Nat.add_mul]; exact Nat.add_le_add ba bb⟩
  obtain ⟨_,hc,b⟩ := bound r (fun _ h => h)
  rw [hasCount_unique cnt hc]
  exact b

/-- A union bound after projection proves the same lower bound for
arbitrary exact lists of flats, even when those flats overlap. -/
theorem graph_cost_overlap (cov : Covers is) (nd : is.Nodup)
    (flatcost : ∀ P : Vec I → Prop, Flat P → (∃ x, P x) → AffineOn f P →
      dim is (dir P) ≤ d)
    (pieces : List (Vec (Sum I J) → Prop))
    (flat : ∀ A, A ∈ pieces → Flat A)
    (exactly : ∀ z, FunctionGraph f z ↔ ∃ A, A ∈ pieces ∧ A z) :
    2^is.length ≤ pieces.length * 2^d := by
  let union := fun (L : List (Vec (Sum I J) → Prop)) (x : Vec I) =>
    ∃ A, A ∈ L ∧ graphDomain f A x
  have bound (L : List (Vec (Sum I J) → Prop)) (sub : ∀ A, A ∈ L → A ∈ pieces) :
      ∃ n, HasCount (union L) n ∧ n ≤ L.length * 2^d := by
    induction L with
    | nil => exact ⟨0,hasCount_empty (by rintro ⟨_,_,hm,_⟩; cases hm),Nat.zero_le _⟩
    | cons A L ih =>
      have am := sub A (by simp)
      have good : Sub A (FunctionGraph f) :=
        fun x hx => (exactly x).mpr ⟨A,am,hx⟩
      obtain ⟨hp,hf⟩ := graph_domain_flat (flat A am) good
      obtain ⟨a,ha,ba⟩ := region_count_bound cov flatcost (.leaf hp hf)
      obtain ⟨b,hb,bb⟩ := ih (fun Q hm => sub Q (List.mem_cons_of_mem _ hm))
      obtain ⟨c,hc,bc⟩ := hasCount_union_le ha hb
      have eq : union (A::L) = (fun x => graphDomain f A x ∨ union L x) := by
        funext x
        apply propext
        constructor
        · rintro ⟨Q,hm,hx⟩
          rcases List.mem_cons.mp hm with rfl | hs
          · exact Or.inl hx
          · exact Or.inr ⟨Q,hs,hx⟩
        · rintro (h | ⟨Q,hm,h⟩)
          · exact ⟨A,by simp,h⟩
          · exact ⟨Q,List.mem_cons_of_mem _ hm,h⟩
      rw [eq,List.length_cons,Nat.add_mul]
      exact ⟨c,hc,Nat.le_trans bc (by rw [Nat.add_comm]; exact Nat.add_le_add bb ba)⟩
  obtain ⟨_,h,b⟩ := bound pieces (fun _ h => h)
  have eq : union pieces = (fun _ => True) :=
    funext fun x => propext ⟨fun _ => trivial, fun _ => (exactly (zipBits x (f x))).mp rfl⟩
  rw [eq] at h
  rw [hasCount_unique (entire_cube cov nd) h]
  exact b

end Joint.Exec
