import VertexExact

/-!
Disjoint copies of a relation have additive vertex cover cost. The
enumeration is explicit, including the degenerate case of zero copies.
The lower bound tolerates repeated vertices in any candidate cover.
-/
namespace Joint.Exec

variable {I : Type} {E : I → I → Prop}

def copies (r : Nat) (E : I → I → Prop) (a b : Fin r × I) :=
  a.1 = b.1 ∧ E a.2 b.2

instance copiesDecidable (r : Nat) (E : I → I → Prop) [DecidableRel E] :
    DecidableRel (copies r E) := fun a b => by unfold copies; infer_instance

theorem copies_irrefl (irr : ∀ i, ¬ E i i) (r : Nat) :
    ∀ i, ¬ copies r E i i := fun i h => irr i.2 h.2

def copyList (r : Nat) (xs : List I) : List (Fin r × I) :=
  (List.ofFn (fun j : Fin r => j)).flatMap (fun j => xs.map (Prod.mk j))

theorem copyList_mem {r : Nat} (j : Fin r) (i : I) (xs : List I) :
    (j,i) ∈ copyList r xs ↔ i ∈ xs := by
  constructor
  · intro h
    obtain ⟨a,_,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have e1 : x = i := congrArg Prod.snd e
    exact e1 ▸ hx
  · intro h
    exact List.mem_flatMap.mpr ⟨j,List.mem_ofFn.mpr ⟨j,rfl⟩,List.mem_map.mpr ⟨i,h,rfl⟩⟩

theorem copyList_length (r : Nat) (xs : List I) :
    (copyList r xs).length = r * xs.length := by
  have length (l : List (Fin r)) :
      (l.flatMap (fun j => xs.map (Prod.mk j))).length = l.length * xs.length := by
    induction l with
    | nil => simp
    | cons j l ih => simp only [List.flatMap_cons,List.length_append,List.length_map,
        ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [copyList,length,List.length_ofFn]

theorem copies_up {vs : List I} (h : VertexSet E vs) (r : Nat) :
    ∃ ws, VertexSet (copies r E) ws ∧ ws.length = r * vs.length := by
  refine ⟨copyList r vs,?_,copyList_length r vs⟩
  rintro ⟨a,i⟩ ⟨b,j⟩ edge
  exact (h i j edge.2).imp (copyList_mem a i vs).mpr (copyList_mem b j vs).mpr

theorem copy_numbers_nodup (r : Nat) : (List.ofFn (fun j : Fin r => j)).Nodup := by
  have distinct {s : Nat} (f : Fin s → Fin r) (inj : ∀ i j, f i = f j → i = j) :
      (List.ofFn f).Nodup := by
    induction s with
    | zero => simp
    | succ n ih =>
      rw [List.ofFn_succ,List.nodup_cons]
      constructor
      · intro h
        obtain ⟨i,h⟩ := List.mem_ofFn.mp h
        exact Fin.succ_ne_zero i (inj _ _ h)
      · exact ih _ (fun i j h => Fin.succ_inj.mp (inj _ _ h))
  exact distinct _ (fun _ _ h => h)

theorem copyList_nodup {is : List I} (nd : is.Nodup) (r : Nat) :
    (copyList r is).Nodup := by
  have one (j : Fin r) (xs : List I) (dx : xs.Nodup) : (xs.map (Prod.mk j)).Nodup := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp dx
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih tail⟩
      intro hm
      obtain ⟨a,ha,e⟩ := List.mem_map.mp hm
      have e1 : a = x := congrArg Prod.snd e
      exact fresh (e1 ▸ ha)
  have all (l : List (Fin r)) (dl : l.Nodup) :
      (l.flatMap (fun j => is.map (Prod.mk j))).Nodup := by
    induction l with
    | nil => simp
    | cons j l ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp dl
      rw [List.flatMap_cons]
      apply List.pairwise_append.mpr
      refine ⟨one _ _ nd,ih tail,?_⟩
      rintro x hx y hy rfl
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨k,hk,hb⟩ := List.mem_flatMap.mp hy
      obtain ⟨b,_,e⟩ := List.mem_map.mp hb
      have e1 : k = j := congrArg Prod.fst e
      exact fresh (e1 ▸ hk)
  exact all _ (copy_numbers_nodup r)

theorem copies_list {is : List I} (ci : Covers is) (nd : is.Nodup) (r : Nat) :
    ∃ js : List (Fin r × I), Covers js ∧ js.Nodup ∧ js.length = r * is.length :=
  ⟨copyList r is,fun ⟨j,i⟩ => (copyList_mem j i is).mpr (ci i),copyList_nodup nd r,
    copyList_length r is⟩

theorem copies_low {t : Nat} (lower : ∀ vs, VertexSet E vs → t ≤ vs.length) (r : Nat) :
    ∀ ws, VertexSet (copies r E) ws → r*t ≤ ws.length := by
  have split (j : Fin r) (xs : List (Fin r × I)) :
      (xs.filter (fun x => x.1 == j)).length + (xs.filter (fun x => x.1 != j)).length =
      xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : x.1 = j
      · simp only [List.filter_cons, h, beq_self_eq_true, bne_self_eq_false, if_true,
          Bool.false_eq_true,if_false,List.length_cons]
        omega
      · have a : (x.1 == j) = false := by simp [h]
        have b : (x.1 != j) = true := bne_iff_ne.mpr h
        simp only [List.filter_cons,a,b,if_true,Bool.false_eq_true,if_false,List.length_cons]
        omega
  have bound (l : List (Fin r)) (dl : l.Nodup) (ws : List (Fin r × I))
      (covers : ∀ j ∈ l, ∀ i k, E i k → (j,i) ∈ ws ∨ (j,k) ∈ ws) :
      l.length * t ≤ ws.length := by
    induction l generalizing ws with
    | nil => simp
    | cons j l ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp dl
      let now := ws.filter (fun x => x.1 == j)
      let rest := ws.filter (fun x => x.1 != j)
      have keep (i : I) (hi : (j,i) ∈ ws) : i ∈ now.map Prod.snd :=
        List.mem_map.mpr ⟨(j,i),List.mem_filter.mpr ⟨hi,by simp⟩,rfl⟩
      have one : VertexSet E (now.map Prod.snd) :=
        fun i k e => (covers j (by simp) i k e).imp (keep i) (keep k)
      have nj (a : Fin r) (ha : a ∈ l) (i : I) (hi : (a,i) ∈ ws) : (a,i) ∈ rest :=
        List.mem_filter.mpr ⟨hi,bne_iff_ne.mpr (fun eq => fresh (eq ▸ ha))⟩
      have rem := ih tail rest (fun a ha i k e =>
        (covers a (List.mem_cons_of_mem _ ha) i k e).imp (nj a ha i) (nj a ha k))
      have cost := lower _ one
      rw [List.length_map] at cost
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.le_trans (Nat.add_le_add cost rem) (Nat.le_of_eq (split j ws))
  intro ws h
  have b := bound _ (copy_numbers_nodup r) ws
    (fun j _ i k e => h (j,i) (j,k) ⟨rfl,e⟩)
  rwa [List.length_ofFn] at b

end Joint.Exec
