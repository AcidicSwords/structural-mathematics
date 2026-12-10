import PairBarrier
import Product

/-!
Independent AND gates. An output bit determines a quadratic graph on
its pair. In every flat subset at least one input corner must be missing
at each pair. Translating the missing corners to zero then puts the
projection inside the previously bounded PairOK family.
-/
namespace Joint.Exec
variable {I : Type}

def GraphAnd (z : Vec (Sum (I × Bool) I)) : Prop :=
  ∀ i, z (.inr i) = (z (.inl (i,false)) && z (.inl (i,true)))

variable {P : Vec (Sum (I × Bool) I) → Prop}

theorem graph_missing (hp : Flat P) (ok : Sub P GraphAnd) (i : I) :
    ∃ a : Bool → Bool, ∀ x, P x →
      ¬ (x (.inl (i,false)) = a false ∧ x (.inl (i,true)) = a true) := by
  classical
  by_cases h : ∀ a : Bool → Bool, ∃ x, P x ∧
      x (.inl (i,false)) = a false ∧ x (.inl (i,true)) = a true
  · obtain ⟨x,hx,xf,xt⟩ := h (fun _ => false)
    obtain ⟨y,hy,yf,yt⟩ := h (fun b => b)
    obtain ⟨z,hz,zf,zt⟩ := h (fun b => !b)
    have bad := ok _ (hp _ _ _ hx hy hz) i
    simp [add,ok x hx i,ok y hy i,ok z hz i,xf,xt,yf,yt,zf,zt] at bad
  · obtain ⟨a,ha⟩ := Classical.not_forall.mp h
    exact ⟨a,fun x hx e => ha ⟨x,hx,e⟩⟩

theorem graph_translation (hp : Flat P) (ok : Sub P GraphAnd) :
    ∃ v : Vec (I × Bool), Sub (fun x => firstProjection P (add v x)) PairOK := by
  let a := fun i => Classical.choose (graph_missing hp ok i)
  let v : Vec (I × Bool) := fun t => a t.1 t.2
  refine ⟨v,?_⟩
  rintro x ⟨y,h⟩ i
  cases xf : x (i,false)
  · cases xt : x (i,true)
    · have miss := Classical.choose_spec (graph_missing hp ok i) _ h
      apply False.elim
      apply miss
      change (add v x (i,false) = a i false ∧ add v x (i,true) = a i true)
      simp [v,add,xf,xt]
    · exact Or.inr rfl
  · exact Or.inl rfl

theorem graph_leaf {is : List I} (cov : Covers is) (hp : Flat P) (ok : Sub P GraphAnd) :
    ∃ n, HasCount P n ∧ n ≤ 2^is.length := by
  obtain ⟨v,sub⟩ := graph_translation hp ok
  have flat : Flat (fun x => firstProjection P (add v x)) := by
    rintro x y z ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩
    refine ⟨add (add a b) c,?_⟩
    have e : zipBits (add v (add (add x y) z)) (add (add a b) c) =
        add (add (zipBits (add v x) a) (zipBits (add v y) b)) (zipBits (add v z) c) := by
      funext t
      cases t with
      | inr _ => rfl
      | inl j =>
        have eq : ∀ a b c d : Bool,
            (a ^^ ((b ^^ c) ^^ d)) = (((a ^^ b) ^^ (a ^^ c)) ^^ (a ^^ d)) := by decide
        exact eq (v j) (x j) (y j) (z j)
    rw [e]
    exact hp _ _ _ ha hb hc
  obtain ⟨n,cn,b⟩ := pair_leaf is flat sub
    (fun _ _ _ _ j nj => False.elim (nj (cov j)))
  have proj : HasCount (firstProjection P) n := by
    apply hasCount_translate cn v
    intro x
    change firstProjection P x ↔ firstProjection P (add v (add v x))
    rw [←add_assoc,add_self,zero_add]
  let lift := fun x : Vec (I × Bool) => zipBits x (fun i => x (i,false) && x (i,true))
  have recover (z : Vec (Sum (I × Bool) I)) (hz : P z) : lift (bitLeft z) = z := by
    funext j
    cases j with
    | inl _ => rfl
    | inr i => exact (ok z hz i).symm
  refine ⟨n,?_,b⟩
  apply hasCount_transport proj lift
  · intro x y _ _ e
    exact congrArg bitLeft e
  · intro z
    constructor
    · intro hz
      exact ⟨_,(independent_hull P _ hz).1,recover z hz⟩
    · rintro ⟨x,⟨y,h⟩,rfl⟩
      have e : lift x = zipBits x y := recover _ h
      rwa [e]

theorem graph_cover_bound {is : List I} {k : Nat} (cov : Covers is)
    (c : Cover P k) (ok : Sub P GraphAnd) :
    ∃ n, HasCount P n ∧ n ≤ k * 2^is.length := by
  induction c with
  | leaf h =>
    rw [Nat.one_mul]
    exact graph_leaf cov h ok
  | join _ _ disj union l r =>
    obtain ⟨a,ha,ba⟩ := l (fun x hx => ok x ((union x).mpr (Or.inl hx)))
    obtain ⟨b,hb,bb⟩ := r (fun x hx => ok x ((union x).mpr (Or.inr hx)))
    exact ⟨a+b,hasCount_join ha hb disj union,by rw [Nat.add_mul]; exact Nat.add_le_add ba bb⟩

theorem graph_barrier {is : List I} {k : Nat} (cov : Covers is)
    (cnt : HasCount (GraphAnd (I:=I)) (2^is.length * 2^is.length))
    (c : Cover (GraphAnd (I:=I)) k) : 2^is.length ≤ k := by
  obtain ⟨n,h,b⟩ := graph_cover_bound cov c (fun _ hx => hx)
  rw [←hasCount_unique cnt h] at b
  exact Nat.le_of_mul_le_mul_right b (Nat.pow_pos (by decide))

/-- Allowing overlaps between the affine pieces cannot make the minimum
smaller than this bound. -/
theorem graph_overlap_barrier {is : List I} (cov : Covers is)
    (cnt : HasCount (GraphAnd (I:=I)) (2^is.length * 2^is.length))
    (leaves : List (Vec (Sum (I × Bool) I) → Prop))
    (flat : ∀ P, P ∈ leaves → Flat P)
    (exactly : ∀ x, GraphAnd x ↔ ∃ P, P ∈ leaves ∧ P x) :
    2^is.length ≤ leaves.length := by
  let union : List (Vec (Sum (I × Bool) I) → Prop) → Vec (Sum (I × Bool) I) → Prop :=
    fun L x => ∃ P, P ∈ L ∧ P x
  have bound (L : List (Vec (Sum (I × Bool) I) → Prop)) (sub : ∀ P, P ∈ L → P ∈ leaves) :
      ∃ n, HasCount (union L) n ∧ n ≤ L.length * 2 ^ is.length := by
    induction L with
    | nil =>
      exact ⟨0,hasCount_empty (by rintro ⟨_,_,hm,_⟩; cases hm),Nat.zero_le _⟩
    | cons P L ih =>
      have pm := sub P (by simp)
      have good : Sub P GraphAnd :=
        fun x hx => (exactly x).mpr ⟨P,pm,hx⟩
      obtain ⟨a,ha,ba⟩ := graph_leaf cov (flat P pm) good
      obtain ⟨b,hb,bb⟩ := ih (fun Q hm => sub Q (List.mem_cons_of_mem _ hm))
      obtain ⟨c,hc,bc⟩ := hasCount_union_le ha hb
      have eq : union (P::L) = (fun x => P x ∨ union L x) := by
        funext x
        apply propext
        constructor
        · rintro ⟨Q,hm,hx⟩
          rcases List.mem_cons.mp hm with rfl | hs
          · exact Or.inl hx
          · exact Or.inr ⟨Q,hs,hx⟩
        · rintro (h | ⟨Q,hm,h⟩)
          · exact ⟨P,by simp,h⟩
          · exact ⟨Q,List.mem_cons_of_mem _ hm,h⟩
      rw [eq,List.length_cons,Nat.add_mul,Nat.one_mul]
      exact ⟨c,hc,by omega⟩
  obtain ⟨n,h,b⟩ := bound leaves (fun _ h => h)
  have eq : GraphAnd (I:=I) = union leaves := funext fun x => propext (exactly x)
  rw [←eq] at h
  rw [←hasCount_unique cnt h] at b
  exact Nat.le_of_mul_le_mul_right b (Nat.pow_pos (by decide))

end Joint.Exec
