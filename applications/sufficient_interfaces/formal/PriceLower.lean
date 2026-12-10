import LeafGeometry
import PairCover
import BitPrice

namespace Joint
namespace Price
abbrev Trio (t : Nat) := Vec (Grid (Fin 3) t)
variable {t k d e cap : Nat} {P Q R : Trio t → Prop} {a b c : Fin 3}

def off (P : Trio t → Prop) (a : Fin 3) (x : Trio t) :=
  P x ∧ x ≠ zero _ ∧ block Prod.fst a x
def value (es : List Nat) : Nat := (es.map fun i => 2^i).sum
def price (es : List Nat) : Nat := (es.map fun i => if i=0 then 1 else 2).sum
def Bill (P : Trio t → Prop) (b c : Fin 3) (d : Nat) :=
  ∃ l r : List Nat, HasCount (off P b) (value l) ∧
    HasCount (off P c) (value r) ∧ price l + price r ≤ d

private theorem sum_app (l r : List Nat) : (l++r).sum = l.sum+r.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,Nat.add_assoc]

theorem bill_join (l : Bill P b c d) (r : Bill Q b c e)
    (disj : ∀ x, P x → Q x → False) (un : ∀ x, R x ↔ P x ∨ Q x)
    (hd : d+e ≤ cap) : Bill R b c cap := by
  obtain ⟨u,v,hu,hv,hl⟩ := l
  obtain ⟨w,z,hw,hz,hr⟩ := r
  have merge {j : Fin 3} {xs ys : List Nat} (p : HasCount (off P j) (value xs))
      (q : HasCount (off Q j) (value ys)) : HasCount (off R j) (value (xs++ys)) := by
    rw [show value (xs++ys) = value xs + value ys by simp [value,sum_app]]
    apply hasCount_join p q (fun x h g => disj x h.1 g.1)
    intro x
    simp only [off,un,or_and_right]
  refine ⟨u++w,v++z,merge hu hw,merge hv hz,?_⟩
  simp only [price,List.map_append,sum_app] at *
  omega

theorem off_none (s : Sub P (good (zeroRows t))) (p : Sub P (block Prod.fst a))
    (h : b ≠ a) : HasCount (off P b) 0 := by
  apply hasCount_empty
  rintro ⟨x,hx,nz,bl⟩
  obtain ⟨i,_,uniq⟩ := unique_block (s x hx) nz
  exact h ((uniq b bl).trans (uniq a (p x hx)).symm)

theorem pure_bill (s : Sub P (good (zeroRows t))) (p : Sub P (block Prod.fst a))
    (no : ¬ P (zero _)) (hc : HasCount P (2^e)) (bc : b ≠ c)
    (bd : (if e=0 then 1 else 2) ≤ cap) : Bill P b c cap := by
  have piece (i : Fin 3) : HasCount (off P i) (value (if i=a then [e] else [])) := by
    by_cases h : i = a
    · subst i
      have eq : off P a = P := by
        funext x
        apply propext
        exact ⟨fun u => u.1, fun u => ⟨u,fun z => no (z ▸ u),p x u⟩⟩
      simpa [value,eq] using hc
    · rw [if_neg h]
      exact off_none s p h
  refine ⟨_,_,piece b,piece c,?_⟩
  by_cases h : b = a
  · have h' : c ≠ a := fun q => bc (h.trans q.symm)
    simpa [price,h,h'] using bd
  by_cases h' : c = a
  · simpa [price,h,h'] using bd
  simp [price,h,h']

theorem single_bill {x : Trio t} (g : good (zeroRows t) x) (nz : x ≠ zero _)
    (bc : b ≠ c) : Bill (fun z => z=x) b c 1 := by
  obtain ⟨i,hi,_⟩ := unique_block g nz
  refine pure_bill (P:=fun z => z=x) (a:=i) (e:=0) (fun _ he => he.symm ▸ g)
    (fun _ he => he.symm ▸ hi) (Ne.symm nz) ?_ bc (by decide)
  exact ⟨[x],by simp,fun z => List.mem_singleton,rfl⟩

theorem leaf_bill (f : Flat P) (s : Sub P (good (zeroRows t)))
    (no : ¬ P (zero _)) (bc : b ≠ c) : Bill P b c 2 := by
  by_cases ne : ∃ x, P x
  · rcases leaf_shape f s with ⟨a,p⟩ | ⟨x,y,xy,nx,ny,u⟩
    · obtain ⟨is,cov⟩ := grid_covers t
      exact pure_bill s p no (flat_count cov f ne) bc (by split <;> omega)
    · exact bill_join (single_bill (s x ((u x).mpr (.inl rfl))) nx bc)
        (single_bill (s y ((u y).mpr (.inr rfl))) ny bc)
        (fun _ h k => xy (h.symm.trans k)) u (by decide)
  · have z (a : Fin 3) : HasCount (off P a) 0 :=
      hasCount_empty (fun ⟨x,hx⟩ => ne ⟨x,hx.1⟩)
    exact ⟨[],[],z b,z c,by decide⟩

theorem cover_price (cv : Cover P k) (s : Sub P (good (zeroRows t))) :
    (¬ P (zero _) → ∀ b c, b ≠ c → Bill P b c (2*k)) ∧
    (P (zero _) → ∃ b c, b ≠ c ∧ Bill P b c (2*k-2)) := by
  induction cv with
  | @leaf P f =>
    refine ⟨fun no _ _ bc => leaf_bill f s no bc,?_⟩
    intro pz
    rcases leaf_shape f s with ⟨a,p⟩ | ⟨x,y,_,nx,ny,u⟩
    · have third : ∀ a : Fin 3, ∃ b c : Fin 3, b≠c ∧ b≠a ∧ c≠a := by
        intro j
        by_cases h : j=0
        · exact ⟨1,2,by omega,by omega,by omega⟩
        by_cases h' : j=1
        · exact ⟨0,2,by omega,by omega,by omega⟩
        exact ⟨0,1,by omega,by omega,by omega⟩
      obtain ⟨b,c,bc,ba,ca⟩ := third a
      exact ⟨b,c,bc,[],[],off_none s p ba,off_none s p ca,by decide⟩
    · exact False.elim (((u _).mp pz).elim (Ne.symm nx) (Ne.symm ny))
  | @join P Q R m n l r disj un ihl ihr =>
    obtain ⟨lp,lz⟩ := ihl (fun x hx => s x ((un x).mpr (.inl hx)))
    obtain ⟨rp,rz⟩ := ihr (fun x hx => s x ((un x).mpr (.inr hx)))
    have pos {a : Nat} {W : Trio t → Prop} (cv : Cover W a) : 0 < a := by
      induction cv <;> omega
    have := pos l
    have := pos r
    constructor
    · intro no b c bc
      exact bill_join (lp (fun h => no ((un _).mpr (.inl h))) b c bc)
        (rp (fun h => no ((un _).mpr (.inr h))) b c bc) disj un (by omega)
    · intro h
      rcases (un _).mp h with p | q
      · obtain ⟨b,c,bc,bl⟩ := lz p
        exact ⟨b,c,bc,bill_join bl (rp (disj _ p) b c bc) disj un (by omega)⟩
      · obtain ⟨b,c,bc,br⟩ := rz q
        exact ⟨b,c,bc,bill_join (lp (fun p => disj _ p q) b c bc) br disj un (by omega)⟩

theorem total_off (a : Fin 3) : HasCount (off (good (zeroRows t)) a) (2^t-1) := by
  have eq : off (good (zeroRows t)) a =
      (fun x : Trio t => x ≠ zero _ ∧ block Prod.fst a x) := by
    funext x
    apply propext
    refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    intro i j hij
    by_cases hi : i.1 = a
    · have hj : j.1 ≠ a := fun e => hij (hi.trans e.symm)
      rw [h.2 j hj,Bool.and_false]
      rfl
    · rw [h.2 i hi,Bool.false_and]
      rfl
  rw [eq]
  exact off_count a
end Price

open Price
theorem three_lower {t k : Nat} (cv : Cover (good (zeroRows (t+1))) k) :
    2*(t+1) ≤ k := by
  obtain ⟨b,c,_,l,r,hl,hr,bd⟩ :=
    (cover_price cv (fun _ h => h)).2 (fun _ _ _ => rfl)
  have bl := bit_price_lower l t (hasCount_unique hl (total_off b))
  have br := bit_price_lower r t (hasCount_unique hr (total_off c))
  unfold price at bd
  omega

theorem three_optimum (t : Nat) :
    Cover (good (zeroRows (t+1))) (2*(t+1)) ∧
    ∀ k, Cover (good (zeroRows (t+1))) k → 2*(t+1) ≤ k :=
  ⟨three_cover t, fun _ h => three_lower h⟩

theorem sixteen_optimum :
    Cover (good (zeroRows 8)) 16 ∧ ∀ k, Cover (good (zeroRows 8)) k → 16 ≤ k :=
  three_optimum 7
end Joint
