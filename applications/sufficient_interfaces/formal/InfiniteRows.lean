import ThinRows
import Windows
import FromSource
namespace Joint
variable {I K B : Type} [DecidableEq I] {is : List I} {g : I → B}

def combo (F : K → Vec I → Bool) (w : List K) (x : Vec I) :=
  xorList (fun k => F k x) w

omit [DecidableEq I] in
theorem combo_append (F : K → Vec I → Bool) (l r : List K) (x : Vec I) :
    combo F (l++r) x = (combo F l x ^^ combo F r x) := by
  induction l with
  | nil => simp [combo,xorList]
  | cons k l ih =>
    change (F k x ^^ combo F (l++r) x) = ((F k x ^^ combo F l x) ^^ combo F r x)
    rw [ih,Bool.xor_assoc]

def Records (F : K → Vec I → Bool) (ks : List K) :=
  ∀ w : List K, ∃ u : List K, (∀ j ∈ u, j ∈ ks) ∧ combo F u = combo F w

/-- A single finite set of actual source indices suffices simultaneously
for every finite XOR, on every assignment. The index type is arbitrary. -/
theorem finite_records (ci : Covers is) (F : K → Vec I → Bool) (q : ∀ k, QuadBit (F k)) :
    ∃ ks : List K, ks.Nodup ∧ ks.length ≤ 1 + is.length * (is.length+1) / 2 ∧
      Records F ks := by
  let D := {x // x ∈ sample is}
  let G : K → Vec D := fun k t => F k t.val
  have covers : Covers (sample is).attach := fun d => List.mem_attach _ d
  obtain ⟨ks,nd,b,sp⟩ := thin_nodup covers G
  rw [List.length_attach,sample_length] at b
  have eq (w : List K) (d : D) : foldRows G w d = combo F w d.val := by
    induction w with
    | nil => rfl
    | cons k w ih => exact congrArg (fun y => F k d.val ^^ y) ih
  refine ⟨ks,nd,b,?_⟩
  intro w
  induction w with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons k w ih =>
    obtain ⟨u,hu,eu⟩ := sp k
    obtain ⟨v,hv,ev⟩ := ih
    have one : combo F u = F k := by
      apply sample_injective ci (quad_bit_sum q u) (q k)
      intro x hx
      let d : D := ⟨x,hx⟩
      exact (eq u d).symm.trans (congrFun eu d)
    refine ⟨u++v, fun j hj => (List.mem_append.mp hj).elim (hu j) (hv j),?_⟩
    funext x
    rw [combo_append,one,ev]
    rfl

omit [DecidableEq I] in
theorem records_zero {F : K → Vec I → Bool} {ks : List K} (r : Records F ks) (x : Vec I) :
    (∀ k ∈ ks, F k x = false) ↔ ∀ k, F k x = false := by
  constructor
  · intro h k
    obtain ⟨w,hw,eq⟩ := r [k]
    have b : combo F w x = false := xorList_zero _ _ (fun j hj => h j (hw j hj))
    rw [eq] at b
    simpa [combo,xorList] using b
  · exact fun h k _ => h k

omit [DecidableEq I] in
theorem records_targets {F : K → Vec I → Bool} {ks : List K} (r : Records F ks)
    (f : Vec I → Bool) :
    (∃ w, AffBit (fun x => f x ^^ combo F w x)) ↔
    ∃ u, (∀ k ∈ u, k ∈ ks) ∧ AffBit (fun x => f x ^^ combo F u x) := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨u,hu,eq⟩ := r w
    exact ⟨u,hu,by rw [eq]; exact hw⟩
  · rintro ⟨u,_,h⟩
    exact ⟨u,h⟩

/- Existence of a finite row set is compatible with arbitrarily late
discovery. Each proposed uniform prefix misses a constant contradiction. -/
omit [DecidableEq I] in
theorem delayed_row (n : Nat) :
    ∃ F : Nat → Vec I → Bool, (∀ k, QuadBit (F k)) ∧
      (∀ k < n, ∀ x, F k x = false) ∧ ¬ ∃ x, ∀ k, F k x = false := by
  refine ⟨fun k _ => decide (k=n), fun k => quad_of_aff (aff_bit_const _),?_,?_⟩
  · intro k hk _
    exact decide_eq_false (Nat.ne_of_lt hk)
  · rintro ⟨x,h⟩
    simpa using h n

variable [Nonempty B]
/-- For an arbitrary source index type, full polar availability in
the given frame is enough for a finite disjoint certificate. -/
theorem unbounded_source_count (ci : Covers is) (Q : K → CrossPoly g)
    {P : Vec I → Prop} (flat : Flat P)
    (available : ∀ i j, g i ≠ g j → ∃ w, AffBit (remainder Q i [j] w)) :
    ∃ ks : List K, ks.Nodup ∧ ks.length ≤ 1 + is.length * (is.length+1)/2 ∧
      Records (fun k => crossValue (Q k)) ks ∧
      ∃ k n, k ≤ is.length^3+1 ∧ Tally is (meet P (crossSystem Q)) k n ∧
        HasCount (meet P (crossSystem Q)) n ∧
        (n = 0 ↔ ¬ ∃ x, P x ∧ crossSystem Q x) := by
  classical
  obtain ⟨ks,nd,bd,r⟩ := finite_records ci (fun k => crossValue (Q k))
    (fun k => quad_cross _)
  refine ⟨ks,nd,bd,r,?_⟩
  let D := {k // k ∈ ks}
  let V : D → CrossPoly g := fun d => Q d.val
  have ck : Covers ks.attach := fun d => List.mem_attach _ d
  have eq : crossSystem V = crossSystem Q := by
    funext x
    apply propext
    refine ⟨fun h => (records_zero r x).mp (fun k hk => h ⟨k,hk⟩),fun h d => h d.val⟩
  have ok : completeTest is ks.attach V = true := by
    apply (completeTest_iff V ci ck).mpr
    intro i j diff
    obtain ⟨u,hu,ha⟩ := (records_targets r (target i [j])).mp (available i j diff)
    have lift (l : List K) (sub : ∀ k ∈ l, k ∈ ks) :
        ∃ v : List D, combo (fun d => crossValue (V d)) v = combo (fun k => crossValue (Q k)) l := by
      induction l with
      | nil => exact ⟨[],rfl⟩
      | cons a l ih =>
        obtain ⟨v,hv⟩ := ih (fun k h => sub k (List.mem_cons_of_mem _ h))
        refine ⟨⟨a,sub a (by simp)⟩::v,?_⟩
        funext x
        exact congrArg (fun b => crossValue (Q a) x ^^ b) (congrFun hv x)
    obtain ⟨v,hv⟩ := lift u hu
    refine ⟨v,?_⟩
    rw [←hv] at ha
    exact ha
  obtain ⟨k,n,b,t,c,no,_⟩ := recognized_count V ci ck flat ok
  rw [eq] at t c
  change n = 0 ↔ ¬ ∃ x, P x ∧ crossSystem V x at no
  rw [eq] at no
  exact ⟨k,n,b,t,c,no⟩

end Joint
