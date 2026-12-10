import ParitySlice
namespace Joint.Exec
variable {I : Type} [DecidableEq I] {E : I → I → Prop} [DecidableRel E]
variable {P : Vec I → Prop} {g : Vec I → Vec (I × I)}
variable {n b k s : Nat} {is : List I}

/-- Projection does not have to be explicitly inverted. Cover the masked
cube by the parity slice and the two translates of the error list. -/
theorem flip_leaf (ci : Covers is) (irr : ∀ i, ¬ E i i)
    (floor : ∀ vs, VertexSet E vs → s ≤ vs.length) (flat : Flat P) (ga : AffineOn g P)
    (cnt : HasCount P n) (bad : HasCount (ErrorSet P (edgeMap E) g) b) :
    n ≤ 2^(is.length-s) + 2*b := by
  by_cases ne : ∃ x, P x
  · obtain ⟨l,nd,len,onto⟩ := projection_basis is ci flat ne
    obtain ⟨u,hu,eu⟩ := onto (fun _ => false)
    obtain ⟨v,hv,ev⟩ := onto (fun _ => true)
    let d := add u v
    let c := fun p => !((g u p) ^^ (g v p))
    obtain ⟨_,⟨sl,_,sm,rfl⟩,bound⟩ := parity_size ci irr floor l c
    let mask := fun (x : Vec I) (i : I) => if i ∈ l then x i else false
    obtain ⟨ys,_,ym,rfl⟩ := bad
    obtain ⟨ws,nw,mw,sz⟩ := free_count nd
    have eq : n = ws.length := by rw [sz,len]; exact hasCount_unique cnt (flat_count ci flat ne)
    have le : ws.length ≤ (sl ++ (ys.map mask ++ ys.map (fun x => mask (add d x)))).length := by
      apply list_count_bound nw
      intro z hz
      obtain ⟨x,hx,agree⟩ := onto z
      have free := (mw z).mp hz
      have same : mask x = z := by
        funext i
        by_cases h : i ∈ l
        · simp [mask,h,agree i h]
        · simp [mask,h,free i h]
      have hx' : P (add d x) := flat _ _ _ hu hv hx
      simp only [List.mem_append]
      by_cases e : edgeMap E x = g x
      · by_cases e' : edgeMap E (add d x) = g (add d x)
        · apply Or.inl
          apply (sm z).mpr
          refine ⟨free,?_⟩
          intro i hi j hj edge
          have q := congrFun (ga u v x hu hv hx) (i,j)
          change g (add d x) (i,j) = _ at q
          rw [←e',←e] at q
          simp only [edgeMap,if_pos edge,d,add,eu i hi,eu j hj,ev i hi,ev j hj,
            agree i hi,agree j hj] at q
          have law : ∀ a b t r : Bool,
              (((false ^^ true) ^^ a) && ((false ^^ true) ^^ b)) = ((t ^^ r) ^^ (a && b)) →
              (a ^^ b) = !(t ^^ r) := by decide
          exact law _ _ _ _ q
        · right; right
          have inv : add d (add d x) = x := by rw [←add_assoc,add_self,zero_add]
          exact List.mem_map.mpr ⟨add d x,(ym _).mpr ⟨hx',e'⟩,by simpa only [inv] using same⟩
      · exact .inr (.inl (List.mem_map.mpr ⟨x,(ym _).mpr ⟨hx,e⟩,same⟩))
    simp only [List.length_append,List.length_map] at le
    omega
  · have := hasCount_unique cnt (hasCount_empty ne)
    rw [this]; exact Nat.zero_le _

theorem flip_regions (ci : Covers is) (irr : ∀ i, ¬ E i i)
    (floor : ∀ vs, VertexSet E vs → s ≤ vs.length)
    (regions : AffineRegions g P k) (cnt : HasCount P n)
    (bad : HasCount (ErrorSet P (edgeMap E) g) b) : n ≤ k * 2^(is.length-s) + 2*b := by
  induction regions generalizing n b with
  | @leaf A flat ga =>
    rw [Nat.one_mul]
    exact flip_leaf ci irr floor flat ga cnt bad
  | @join A B R k l left right disj join ih jh =>
    have part {U : Vec I → Prop} {a : Nat} (r : AffineRegions g U a) :
        ∃ t, HasCount U t := by
      obtain ⟨t,h,_⟩ := region_count_bound ci (fun _ _ _ _ => dim_le is _) r
      exact ⟨t,h⟩
    obtain ⟨a,ha⟩ := part left
    obtain ⟨c,hc⟩ := part right
    obtain ⟨u,hu⟩ := error_count ha (edgeMap E) g
    obtain ⟨v,hv⟩ := error_count hc (edgeMap E) g
    have eq := hasCount_unique cnt (hasCount_join ha hc disj join)
    have err := hasCount_unique bad (hasCount_join hu hv (fun x h e => disj x h.1 e.1)
      (fun x => by simp only [ErrorSet,join,or_and_right]))
    have lo := ih ha hu
    have hi := jh hc hv
    rw [Nat.add_mul]
    omega
end Joint.Exec
