import Logic

/-!
Compile acyclic Boolean circuits into a quadratic system with exactly
one equation per gate. A pinned output adds one more equation. Each
accepted input has precisely one solution above it, hence the compiler
preserves counts as well as satisfiability.
-/
namespace Joint.Exec

inductive Net (I : Type) : Type → Type 1
  | inputs : Net I I
  | gate {J : Type} (prev : Net I J) (f : Bit J) (q : QuadBit f) : Net I (Option J)

variable {I J : Type}

def andGate (c : Net I J) (i j : J) : Net I (Option J) :=
  .gate c (fun x => x i && x j) (quad_bit_prod (aff_bit_input i) (aff_bit_input j))

def xorGate (c : Net I J) (i j : J) : Net I (Option J) :=
  .gate c (fun x => x i ^^ x j) (quad_of_aff (aff_bit_xor (aff_bit_input i) (aff_bit_input j)))

def notGate (c : Net I J) (i : J) : Net I (Option J) :=
  .gate c (fun x => x i ^^ true) (quad_of_aff (aff_bit_xor (aff_bit_input i) (aff_bit_const true)))

def wireList : {J : Type} → Net I J → List I → List J
  | _, .inputs, is => is
  | _, .gate c _ _, is => none :: (wireList c is).map some

def gateCount : {J : Type} → Net I J → Nat
  | _, .inputs => 0
  | _, .gate c _ _ => gateCount c + 1

def tailBits (y : Vec (Option J)) : Vec J := fun j => y (some j)

def netRun : {J : Type} → Net I J → Vec I → Vec J
  | _, .inputs, x => x
  | _, .gate c f _, x => fun j => match j with
    | none => f (netRun c x)
    | some k => netRun c x k

def netRead : {J : Type} → Net I J → Vec J → Vec I
  | _, .inputs, y => y
  | _, .gate c _ _, y => netRead c (tailBits y)

def netRows : {J : Type} → Net I J → List (Bit J)
  | _, .inputs => []
  | _, .gate c f _ => (fun y => y none ^^ f (tailBits y)) ::
      (netRows c).map (fun h y => h (tailBits y))

def netPin (c : Net I J) (out : J) : List (Bit J) :=
  (fun y => y out ^^ true) :: netRows c

def netAccept (c : Net I J) (out : J) (x : Vec I) := netRun c x out = true

theorem wire_covers (c : Net I J) {is : List I} (cov : Covers is) : Covers (wireList c is) := by
  induction c with
  | inputs => exact cov
  | gate c _ _ ih =>
    intro j
    cases j with
    | none => exact List.mem_cons_self
    | some j => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,ih j,rfl⟩)

theorem wire_length (c : Net I J) (is : List I) :
    (wireList c is).length = is.length + gateCount c := by
  induction c with
  | inputs => rfl
  | gate c _ _ ih => simp [wireList,gateCount,ih,Nat.add_assoc]

theorem rows_length (c : Net I J) : (netRows c).length = gateCount c := by
  induction c with
  | inputs => rfl
  | gate c _ _ ih => simp [netRows,gateCount,ih]

theorem tail_quadratic {f : Bit J} (q : QuadBit f) :
    QuadBit (fun y : Vec (Option J) => f (tailBits y)) :=
  fun u x y z => q (tailBits u) (tailBits x) (tailBits y) (tailBits z)

theorem rows_quadratic (c : Net I J) : Quadratic (netRows c) := by
  induction c with
  | inputs => intro _ h; contradiction
  | gate c f q ih =>
    intro h hh
    rcases List.mem_cons.mp hh with rfl | hmem
    · exact quad_bit_xor (quad_of_aff (aff_bit_input none)) (tail_quadratic q)
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hmem
      exact tail_quadratic (ih v hv)

theorem pin_quadratic (c : Net I J) (out : J) : Quadratic (netPin c out) := by
  intro h hh
  rcases List.mem_cons.mp hh with rfl | hmem
  · exact quad_of_aff (aff_bit_xor (aff_bit_input out) (aff_bit_const true))
  · exact rows_quadratic c h hmem

theorem net_read_run (c : Net I J) (x : Vec I) : netRead c (netRun c x) = x := by
  induction c with
  | inputs => rfl
  | gate c f _ ih => exact ih

theorem net_run_rows (c : Net I J) (x : Vec I) :
    ∀ h ∈ netRows c, h (netRun c x) = false := by
  induction c with
  | inputs => intro _ h; contradiction
  | gate c f _ ih =>
    intro h hh
    rcases List.mem_cons.mp hh with rfl | hmem
    · exact Bool.xor_self (f (netRun c x))
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hmem
      exact ih v hv

theorem net_run_read (c : Net I J) {y : Vec J}
    (ok : ∀ h ∈ netRows c, h y = false) : netRun c (netRead c y) = y := by
  induction c with
  | inputs => rfl
  | gate c f q ih =>
    have prev : ∀ h ∈ netRows c, h (tailBits y) = false :=
      fun h hh => ok (fun z => h (tailBits z))
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨h,hh,rfl⟩))
    have old := ih prev
    have e : (y none ^^ f (tailBits y)) = false := ok _ List.mem_cons_self
    funext j
    cases j with
    | some j => exact congrFun old j
    | none =>
      change f (netRun c (netRead c (tailBits y))) = y none
      rw [old]
      cases a : y none <;> cases b : f (tailBits y) <;> simp_all

theorem wire_nodup (c : Net I J) {is : List I} (nd : is.Nodup) :
    (wireList c is).Nodup := by
  induction c with
  | inputs => exact nd
  | @gate J c _ _ ih =>
    have lift (xs : List J) (hx : xs.Nodup) : (xs.map some).Nodup := by
      induction xs with
      | nil => simp
      | cons i xs ih =>
        obtain ⟨fresh,tail⟩ := List.nodup_cons.mp hx
        rw [List.map_cons,List.nodup_cons]
        refine ⟨?_,ih tail⟩
        intro hm
        obtain ⟨j,hj,e⟩ := List.mem_map.mp hm
        exact fresh (Option.some.inj e ▸ hj)
    rw [wireList,List.nodup_cons]
    exact ⟨by simp,lift _ ih⟩

theorem pin_length (c : Net I J) (out : J) :
    (netPin c out).length = gateCount c + 1 := by
  rw [netPin,List.length_cons,rows_length]

theorem net_run_sol (c : Net I J) {is : List I} (cov : Covers is) (x : Vec I) :
    Sol (wireList c is) (netRows c) (netRun c x) :=
  ⟨fun j h => False.elim (h (wire_covers c cov j)),net_run_rows c x⟩

theorem net_unique (c : Net I J) {is : List I} (cov : Covers is) (x : Vec I) :
    ∃ y, (netRead c y = x ∧ Sol (wireList c is) (netRows c) y) ∧
      ∀ z, netRead c z = x → Sol (wireList c is) (netRows c) z → z = y := by
  refine ⟨netRun c x,⟨net_read_run c x,net_run_sol c cov x⟩,?_⟩
  intro z e h
  rw [←e,net_run_read c h.2]

theorem pin_sol_iff (c : Net I J) (out : J) (js : List J) (y : Vec J) :
    Sol js (netPin c out) y ↔ Sol js (netRows c) y ∧ y out = true := by
  constructor
  · intro h
    have e : (y out ^^ true) = false := h.2 _ List.mem_cons_self
    refine ⟨⟨h.1,fun f hf => h.2 f (List.mem_cons_of_mem _ hf)⟩,?_⟩
    cases b : y out <;> simp [b] at e ⊢
  · rintro ⟨⟨free,rows⟩,e⟩
    refine ⟨free,?_⟩
    intro h hh
    rcases List.mem_cons.mp hh with rfl | hm
    · change (y out ^^ true) = false
      rw [e]
      rfl
    · exact rows _ hm

theorem net_accept_sol (c : Net I J) (out : J) {is : List I} (cov : Covers is) (x : Vec I) :
    netAccept c out x ↔ Sol (wireList c is) (netPin c out) (netRun c x) := by
  rw [pin_sol_iff]
  exact ⟨fun h => ⟨net_run_sol c cov x,h⟩,fun h => h.2⟩

theorem net_sol_accept (c : Net I J) (out : J) {is : List I} (cov : Covers is)
    {y : Vec J} (h : Sol (wireList c is) (netPin c out) y) :
    netAccept c out (netRead c y) ∧ netRun c (netRead c y) = y := by
  have hy := (pin_sol_iff c out _ y).mp h
  have e := net_run_read c hy.1.2
  exact ⟨(net_accept_sol c out cov _).mpr (by rwa [e]),e⟩

theorem circuit_count_iff (c : Net I J) (out : J) {is : List I} (cov : Covers is)
    {n : Nat} :
    HasCount (netAccept c out) n ↔ HasCount (Sol (wireList c is) (netPin c out)) n := by
  constructor
  · intro count
    apply hasCount_transport count (netRun c)
    · intro x y _ _ e
      simpa only [net_read_run] using congrArg (netRead c) e
    · intro y
      constructor
      · intro h
        exact ⟨netRead c y,net_sol_accept c out cov h⟩
      · rintro ⟨x,hx,rfl⟩
        exact (net_accept_sol c out cov x).mp hx
  · intro count
    apply hasCount_transport count (netRead c)
    · intro y z hy hz e
      have a := (net_sol_accept c out cov hy).2
      have b := (net_sol_accept c out cov hz).2
      rw [←a,e,b]
    · intro x
      constructor
      · intro h
        exact ⟨netRun c x,(net_accept_sol c out cov x).mp h,net_read_run c x⟩
      · rintro ⟨y,hy,rfl⟩
        exact (net_sol_accept c out cov hy).1

end Joint.Exec
