import Tally

/-!
Independent counting on disjoint coordinates, its exact converse via
block exchange, and a reversible XOR change of frame. The independence
test quantifies over witnesses. No bound on its acquisition is asserted.
-/
namespace Joint

variable {I J : Type}

def bitLeft (z : Vec (Sum I J)) : Vec I := fun i => z (.inl i)

def bitRight (z : Vec (Sum I J)) : Vec J := fun j => z (.inr j)

def zipBits (x : Vec I) (y : Vec J) : Vec (Sum I J)
  | .inl i => x i
  | .inr j => y j

theorem zipBits_eta (z : Vec (Sum I J)) : zipBits (bitLeft z) (bitRight z) = z := by
  funext i
  cases i <;> rfl

def independent (P : Vec I → Prop) (Q : Vec J → Prop) (z : Vec (Sum I J)) :=
  P (bitLeft z) ∧ Q (bitRight z)

variable {P : Vec I → Prop} {Q : Vec J → Prop} {m n : Nat}

theorem hasCount_product (p : HasCount P m) (q : HasCount Q n) :
    HasCount (independent P Q) (m*n) := by
  obtain ⟨xs,nd,hx,rfl⟩ := p
  have eq : P = (fun x => x ∈ xs) := funext fun x => propext (hx x).symm
  rw [eq]
  clear hx eq
  induction xs with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    apply hasCount_empty
    rintro ⟨_,h,_⟩
    exact List.not_mem_nil h
  | cons a xs ih =>
    obtain ⟨na,tail⟩ := List.nodup_cons.mp nd
    have first : HasCount (independent (fun x => x = a) Q) n := by
      apply hasCount_transport q (zipBits a)
      · intro x y _ _ e
        exact congrArg bitRight e
      · intro z
        constructor
        · rintro ⟨eq,h⟩
          exact ⟨bitRight z,h,by rw [←eq,zipBits_eta]⟩
        · rintro ⟨y,hy,rfl⟩
          exact ⟨rfl,hy⟩
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply hasCount_join first (ih tail)
    · intro z e h
      exact na (e.1 ▸ h.1)
    · intro z
      simp only [independent,List.mem_cons,or_and_right]

theorem product_positive (p : HasCount P m) (q : HasCount Q n) :
    0 < m*n ↔ (∃ x, P x) ∧ (∃ y, Q y) := by
  rw [hasCount_positive (hasCount_product p q)]
  constructor
  · rintro ⟨z,h,k⟩
    exact ⟨⟨_,h⟩,⟨_,k⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    exact ⟨zipBits x y,hx,hy⟩

variable (R : Vec (Sum I J) → Prop)

def firstProjection (x : Vec I) := ∃ y, R (zipBits x y)

def secondProjection (y : Vec J) := ∃ x, R (zipBits x y)

def ExchangeClosed := ∀ z w, R z → R w → R (zipBits (bitLeft z) (bitRight w))

theorem independent_hull : Sub R (independent (firstProjection R) (secondProjection R)) := by
  intro z hz
  have ok : R (zipBits (bitLeft z) (bitRight z)) := by rwa [zipBits_eta]
  exact ⟨⟨_,ok⟩,⟨_,ok⟩⟩

theorem exchange_iff_product :
    ExchangeClosed R ↔ R = independent (firstProjection R) (secondProjection R) := by
  constructor
  · intro h
    funext z
    apply propext
    refine ⟨independent_hull R z,?_⟩
    rintro ⟨⟨y,hy⟩,⟨x,hx⟩⟩
    have ok : R (zipBits (bitLeft z) (bitRight z)) := h (zipBits (bitLeft z) y) (zipBits x (bitRight z)) hy hx
    rwa [zipBits_eta] at ok
  · intro e z w hz hw
    rw [e] at hz hw ⊢
    exact ⟨hz.1,hw.2⟩

theorem count_subset {A B : Vec I → Prop} (a : HasCount A m) (b : HasCount B n)
    (sub : Sub A B) : m ≤ n := by
  obtain ⟨xs,nd,hx,rfl⟩ := a
  obtain ⟨ys,_,hy,rfl⟩ := b
  exact list_count_bound nd (fun x h => (hy x).mpr (sub _ ((hx x).mp h)))

theorem product_sharp {k : Nat} (r : HasCount R k)
    (p : HasCount (firstProjection R) m) (q : HasCount (secondProjection R) n) :
    k ≤ m*n ∧ (k = m*n ↔ ExchangeClosed R) := by
  have pq := hasCount_product p q
  refine ⟨count_subset r pq (independent_hull R),?_⟩
  rw [exchange_iff_product]
  constructor
  · intro e
    funext z
    apply propext
    refine ⟨independent_hull R z,?_⟩
    intro hz
    apply Classical.byContradiction
    intro miss
    have one : HasCount (fun x => x = z) 1 :=
      ⟨[z],by simp,fun _ => List.mem_singleton,rfl⟩
    have h : HasCount (fun x => R x ∨ x = z) (k+1) :=
      hasCount_join r one (fun x hx ex => miss (ex ▸ hx)) (fun _ => Iff.rfl)
    have b := count_subset h pq (by
      rintro x (hx | rfl)
      · exact independent_hull R x hx
      · exact hz)
    omega
  · intro e
    rw [e] at r
    exact hasCount_unique r pq

/-- A reversible triangular XOR, allowed to use any function of the
left block. Choosing the identity on equal blocks gives parallel CNOTs. -/
def xorShear (f : Vec I → Vec J) (z : Vec (Sum I J)) :=
  zipBits (bitLeft z) (add (f (bitLeft z)) (bitRight z))

theorem xorShear_involutive (f : Vec I → Vec J) (z : Vec (Sum I J)) :
    xorShear f (xorShear f z) = z := by
  change zipBits (bitLeft z) (add (f (bitLeft z)) (add (f (bitLeft z)) (bitRight z))) = z
  rw [←add_assoc,add_self,zero_add,zipBits_eta]

theorem xor_product (f : Vec I → Vec J) (p : HasCount P m) (q : HasCount Q n) :
    HasCount (fun z : Vec (Sum I J) =>
      P (bitLeft z) ∧ Q (add (f (bitLeft z)) (bitRight z))) (m*n) :=
  (hasCount_frame (xorShear f) (xorShear f) (xorShear_involutive f)
    (xorShear_involutive f) (Q := independent P Q) (fun _ => Iff.rfl)).mpr
      (hasCount_product p q)

/-- A fully correlated pair has the same two marginals as the independent
square. The shear removes the equality constraint into a pinned zero. -/
def diagonalPair (P : Vec I → Prop) (z : Vec (Sum I I)) :=
  P (bitLeft z) ∧ bitLeft z = bitRight z

theorem diagonal_count (p : HasCount P m) :
    HasCount (diagonalPair P) m ∧
    firstProjection (diagonalPair P) = P ∧
    secondProjection (diagonalPair P) = P ∧
    (ExchangeClosed (diagonalPair P) ↔ m ≤ 1) := by
  have pin : HasCount (fun x => x = zero I) 1 :=
    ⟨[zero I],by simp,fun _ => List.mem_singleton,rfl⟩
  have r : HasCount (diagonalPair P) m := by
    have h := xor_product id p pin
    rw [Nat.mul_one] at h
    have eq : diagonalPair P = (fun z : Vec (Sum I I) =>
        P (bitLeft z) ∧ add (bitLeft z) (bitRight z) = zero I) := by
      funext z
      apply propext
      constructor
      · rintro ⟨hz,e⟩
        exact ⟨hz,by rw [e,add_self]⟩
      · rintro ⟨hz,e⟩
        refine ⟨hz,?_⟩
        have he := congrArg (fun x => add x (bitRight z)) e
        simpa only [add_assoc,add_self,add_zero,zero_add] using he
    rw [eq]
    exact h
  have left : firstProjection (diagonalPair P) = P := by
    funext x
    apply propext
    exact ⟨fun ⟨_,h⟩ => h.1,fun hx => ⟨x,hx,rfl⟩⟩
  have right : secondProjection (diagonalPair P) = P := by
    funext y
    apply propext
    constructor
    · rintro ⟨x,h⟩
      have e : x = y := h.2
      exact e ▸ (show P x from h.1)
    · intro hy
      exact ⟨y,hy,rfl⟩
  refine ⟨r,left,right,?_⟩
  have hm := product_sharp _ r (m := m) (n := m) (by rwa [left]) (by rwa [right])
  rw [←hm.2]
  constructor
  · intro e
    by_cases b : m ≤ 1
    · exact b
    · have lt := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge b) (show 0 < m by omega)
      rw [Nat.mul_one] at lt
      omega
  · intro le
    rcases (show m = 0 ∨ m = 1 by omega) with h | h <;> simp [h]

end Joint
