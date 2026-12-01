import Mathlib

/-! Positive arithmetic DAGs: occurrence flow and the Newton polytope of the
actual expanded polynomial. Both slots remain present when a child is shared. -/

namespace SpectralCertificates.OccurrenceFlow

open scoped Pointwise NNReal NNRat
open MvPolynomial

abbrev Exponent (d : ℕ) := Fin d →₀ ℕ
abbrev Vector (d : ℕ) := Fin d → ℝ
abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℚ≥0

def point {d : ℕ} (b : Exponent d) : Vector d := fun i => b i

def supportPoints {d : ℕ} (p : Poly d) : Set (Vector d) := point '' (p.support : Set _)

private theorem points_add {d : ℕ} (p q : Poly d) :
    supportPoints (p+q) = supportPoints p ∪ supportPoints q := by
  have supp : (p+q).support = p.support ∪ q.support := by
    ext i
    simp [MvPolynomial.mem_support_iff]
    tauto
  simp only [supportPoints,supp,Finset.coe_union,Set.image_union]

private theorem points_mul {d : ℕ} (p q : Poly d) :
    supportPoints (p*q) = supportPoints p + supportPoints q := by
  classical
  have addpoint (a b : Exponent d) : point (a+b) = point a + point b := by
    funext i
    simp [point]
  ext x
  constructor
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hk)
    exact ⟨point a,⟨a,ha,rfl⟩,point b,⟨b,hb,rfl⟩,hab ▸ (addpoint a b).symm⟩
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    refine ⟨a+b,?_,addpoint a b⟩
    apply MvPolynomial.mem_support_iff.mpr
    rw [MvPolynomial.coeff_mul]
    apply ne_of_gt
    exact Finset.sum_pos' (fun _ _ => zero_le _) ⟨(a,b),Finset.mem_antidiagonal.mpr rfl,
      mul_pos (pos_iff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp ha))
        (pos_iff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hb))⟩

inductive Gate (d n : ℕ) where
  | leaf (coefficient : ℚ≥0) (positive : coefficient ≠ 0) (exponent : Exponent d)
  | sum (left right : Fin n)
  | product (left right : Fin n)

/-- A topological ordering. At stage n the two child slots may independently
reference any earlier node, including the same one. A root is any gate index. -/
inductive Circuit (d : ℕ) : ℕ → Type where
  | empty : Circuit d 0
  | append {n : ℕ} (earlier : Circuit d n) (last : Gate d n) : Circuit d (n+1)

noncomputable def Gate.eval {d n : ℕ} (g : Gate d n) (v : Fin n → Poly d) : Poly d :=
  match g with
  | .leaf c _ b => monomial b c
  | .sum i j => v i + v j
  | .product i j => v i * v j

noncomputable def polynomials {d : ℕ} : {n : ℕ} → Circuit d n → Fin n → Poly d
  | _, .empty => Fin.elim0
  | _, .append c g => Fin.lastCases (g.eval (polynomials c)) (polynomials c)

private theorem points_leaf {d : ℕ} (a : ℚ≥0) (ha : a ≠ 0) (b : Exponent d) :
    supportPoints (monomial b a) = {point b} := by
  classical
  simp [supportPoints,MvPolynomial.support_monomial,ha]

private theorem has_term {d n : ℕ} (c : Circuit d n) (i : Fin n) :
    (supportPoints (polynomials c i)).Nonempty := by
  induction c with
  | empty => exact Fin.elim0 i
  | append earlier g ih =>
    induction i using Fin.lastCases with
    | cast i => simpa [polynomials] using ih i
    | last =>
      simp only [polynomials,Fin.lastCases_last]
      cases g with
      | leaf a ha b => rw [Gate.eval,points_leaf a ha]; exact Set.singleton_nonempty _
      | sum i j => rw [Gate.eval,points_add]; exact (ih i).inl
      | product i j => rw [Gate.eval,points_mul]; exact (ih i).add (ih j)

/-- Newton polytope in ordinary real exponent coordinates, including its proof
of compactness from the finite support of the expanded positive polynomial. -/
noncomputable def newton {d n : ℕ} (c : Circuit d n) (i : Fin n) : ConvexBody (Vector d) where
  carrier := convexHull ℝ (supportPoints (polynomials c i))
  convex' := convex_convexHull _ _
  isCompact' := (((polynomials c i).support.finite_toSet).image point).isCompact_convexHull
  nonempty' := (has_term c i).convexHull

/-- Eliminate the gates from last to first. The argument m is external incoming
mass. Elimination adds each occupied slot to the mass at its actual child.
Only leaves contribute an exponent. Initializing one root with unit mass gives
the source conservation equations. -/
noncomputable def projected {d : ℕ} : {n : ℕ} → Circuit d n → (Fin n → ℝ≥0) → Set (Vector d)
  | _, .empty, _ => {0}
  | n+1, .append c g, m =>
    let rest := fun i : Fin n => m i.castSucc
    let z := m (Fin.last n)
    match g with
    | .leaf _ _ b => projected c rest + {z • point b}
    | .sum i j => {v | ∃ a b : ℝ≥0, a+b=z ∧ v ∈ projected c (rest+Pi.single i a+Pi.single j b)}
    | .product i j => projected c (rest+Pi.single i z+Pi.single j z)

private noncomputable def aggregate {d n : ℕ} (c : Circuit d n) (m : Fin n → ℝ≥0) :
    ConvexBody (Vector d) := ∑ i, m i • newton c i

private theorem add_slot {d n : ℕ} (c : Circuit d n) (m : Fin n → ℝ≥0) (i : Fin n) (a : ℝ≥0) :
    aggregate c (m+Pi.single i a) = aggregate c m + a • newton c i := by
  classical
  simp [aggregate,Pi.add_apply,add_smul,Finset.sum_add_distrib,Pi.single_apply,ite_smul]

private theorem split_join {d : ℕ} (P Q : ConvexBody (Vector d)) (z : ℝ≥0) :
    {u : Vector d | ∃ a b : ℝ≥0, a+b=z ∧ u ∈ a • (P : Set (Vector d)) + b • (Q : Set (Vector d))} =
      z • convexJoin ℝ (P : Set (Vector d)) (Q : Set (Vector d)) := by
  ext u
  constructor
  · rintro ⟨a,b,hab,_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    by_cases hz : z = 0
    · obtain ⟨rfl,rfl⟩ := add_eq_zero.mp (hab.trans hz)
      rw [hz]
      exact ⟨x,subset_convexJoin_left Q.nonempty hx,by simp⟩
    · let c := a/z
      let e := b/z
      have ce : c+e=1 := by simp [c,e,← add_div,hab,hz]
      refine ⟨c • x + e • y,mem_convexJoin.mpr ⟨x,hx,y,hy,
        (c:ℝ),(e:ℝ),c.2,e.2,by exact_mod_cast ce,rfl⟩,?_⟩
      change z • (c • x + e • y) = a • x + b • y
      rw [smul_add,smul_smul,smul_smul]
      have hc : z*c=a := by dsimp [c]; field_simp
      have he : z*e=b := by dsimp [e]; field_simp
      rw [hc,he]
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨x,hx,y,hy,c,e,hc,he,hce,rfl⟩ := mem_convexJoin.mp hu
    let a : ℝ≥0 := ⟨c,hc⟩
    let b : ℝ≥0 := ⟨e,he⟩
    have ab : a+b=1 := Subtype.ext hce
    refine ⟨z*a,z*b,by rw [← mul_add,ab,mul_one],
      (z*a) • x,⟨x,hx,rfl⟩,(z*b) • y,⟨y,hy,rfl⟩,?_⟩
    change (z*a) • x + (z*b) • y = z • (a • x + b • y)
    rw [smul_add,smul_smul,smul_smul]

private theorem previous {d n : ℕ} (c : Circuit d n) (g : Gate d n) (i : Fin n) :
    newton (.append c g) i.castSucc = newton c i := by
  apply ConvexBody.ext
  simp [newton,polynomials]

private theorem aggregate_append {d n : ℕ} (c : Circuit d n) (g : Gate d n) (m : Fin (n+1) → ℝ≥0) :
    aggregate (.append c g) m = aggregate c (fun i => m i.castSucc) +
      m (Fin.last n) • newton (.append c g) (Fin.last n) := by
  simp only [aggregate, Fin.sum_univ_castSucc, previous]

/-- Arbitrary incoming masses give exactly the weighted Minkowski sum of the
gate Newton polytopes. The recursion sums both edge slots at a repeated child. -/
theorem occurrence_projection {d n : ℕ} (c : Circuit d n) (m : Fin n → ℝ≥0) :
    projected c m = (↑(∑ i, m i • newton c i) : Set (Vector d)) := by
  change projected c m = (aggregate c m : Set _)
  induction c with
  | empty => simp [projected,aggregate,Set.singleton_zero]
  | @append n c g ih =>
    let rest (i : Fin n) := m i.castSucc
    let z := m (Fin.last n)
    rw [aggregate_append]
    cases g with
    | leaf a ha b =>
      change projected c rest + {z • point b} = (↑(aggregate c rest + z • _) : Set _)
      have lastLeaf : (newton (.append c (.leaf a ha b)) (Fin.last n) : Set _) = {point b} := by
        simp [newton,polynomials,Gate.eval,points_leaf a ha,convexHull_singleton]
      rw [ih,ConvexBody.coe_add,ConvexBody.coe_smul',lastLeaf,Set.smul_set_singleton]
    | product i j =>
      change projected c (rest+Pi.single i z+Pi.single j z) = (↑(aggregate c rest + z • _) : Set _)
      have lastProd : newton (.append c (.product i j)) (Fin.last n) = newton c i + newton c j := by
        apply ConvexBody.ext
        simp [newton,polynomials,Gate.eval,points_mul,convexHull_add]
      rw [ih,add_slot,add_slot,lastProd,smul_add,add_assoc]
    | sum i j =>
      have lastSum : (newton (.append c (.sum i j)) (Fin.last n) : Set (Vector d)) =
          convexJoin ℝ (newton c i : Set (Vector d)) (newton c j : Set (Vector d)) := by
        change convexHull ℝ (supportPoints (polynomials _ _)) = _
        simp only [polynomials,Fin.lastCases_last,Gate.eval,points_add]
        exact convexHull_union (has_term c i) (has_term c j)
      change {v | ∃ a b : ℝ≥0, a+b=z ∧ v ∈ projected c (rest+Pi.single i a+Pi.single j b)} =
        (↑(aggregate c rest + z • _) : Set _)
      simp_rw [ih,add_slot,ConvexBody.coe_add,ConvexBody.coe_smul']
      rw [lastSum,← split_join]
      ext v
      constructor
      · rintro ⟨a,b,hab,_,⟨x,hx,u,hu,rfl⟩,y,hy,rfl⟩
        exact ⟨x,hx,u+y,⟨a,b,hab,u,hu,y,hy,rfl⟩,(add_assoc ..).symm⟩
      · rintro ⟨x,hx,_,⟨a,b,hab,u,hu,y,hy,rfl⟩,rfl⟩
        exact ⟨a,b,hab,x+u,⟨x,hx,u,hu,rfl⟩,y,hy,add_assoc ..⟩

/-- With unit mass injected at the chosen root, the flow projection is the
Newton polytope of the expanded source polynomial, for any topological DAG. -/
theorem root_newton {d n : ℕ} (c : Circuit d n) (root : Fin n) :
    projected c (Pi.single root 1) = convexHull ℝ (supportPoints (polynomials c root)) := by
  classical
  rw [occurrence_projection]
  change (aggregate c (Pi.single root 1) : Set (Vector d)) = _
  have zero : aggregate c 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply ConvexBody.ext
    exact Set.zero_smul_set (newton c i).nonempty
  have h := add_slot c (0 : Fin n → ℝ≥0) root 1
  rw [zero_add,zero,zero_add,one_smul] at h
  rw [h]
  rfl

open scoped Matrix

private def weight {d : ℕ} (w : Vector d) : Vector d →ₗ[ℝ] ℝ where
  toFun x := x ⬝ᵥ w
  map_add' x y := add_dotProduct x y w
  map_smul' a x := smul_dotProduct a x w

noncomputable def order {d : ℕ} : {n : ℕ} → Circuit d n → Vector d → Fin n → ℝ
  | _, .empty, _ => Fin.elim0
  | _, .append c g, w =>
    let p := order c w
    Fin.lastCases (match g with
      | .leaf _ _ b => point b ⬝ᵥ w
      | .sum i j => min (p i) (p j)
      | .product i j => p i+p j) p

/-- The min/plus evaluation on the DAG attains the directional minimum at an
actual support monomial. It preserves multiplicity at product slots. -/
theorem directional_order {d n : ℕ} (c : Circuit d n) (w : Vector d) (k : Fin n) :
    IsLeast ((fun x : Vector d => x ⬝ᵥ w) '' supportPoints (polynomials c k)) (order c w k) := by
  induction c with
  | empty => exact Fin.elim0 k
  | append c g ih =>
    induction k using Fin.lastCases with
    | cast k => simpa [order,polynomials] using ih k
    | last =>
      simp only [polynomials,order,Fin.lastCases_last]
      cases g with
      | leaf a ha b => simp [Gate.eval,points_leaf a ha]
      | sum i j =>
        rw [Gate.eval,points_add,Set.image_union]
        change IsLeast _ (min (order c w i) (order c w j))
        refine ⟨?_,fun z hz => ?_⟩
        · rcases le_total (order c w i) (order c w j) with h | h
          · rw [min_eq_left h]; exact Or.inl (ih i).1
          · rw [min_eq_right h]; exact Or.inr (ih j).1
        · rcases hz with h | h
          · exact (min_le_left ..).trans ((ih i).2 h)
          · exact (min_le_right ..).trans ((ih j).2 h)
      | product i j =>
        rw [Gate.eval,points_mul]
        obtain ⟨x,hx,hxi⟩ := (ih i).1
        obtain ⟨y,hy,hyj⟩ := (ih j).1
        refine ⟨⟨x+y,⟨x,hx,y,hy,rfl⟩,(add_dotProduct x y w).trans (congrArg₂ (·+·) hxi hyj)⟩,?_⟩
        rintro _ ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
        exact (add_le_add ((ih i).2 ⟨a,ha,rfl⟩) ((ih j).2 ⟨b,hb,rfl⟩)).trans_eq
          (add_dotProduct a b w).symm

/-- A hypograph witness assigns a number to every actual gate and obeys both
sum inequalities, the product inequality, and the original leaf bound. -/
def Hypograph {d : ℕ} : {n : ℕ} → Circuit d n → Vector d → (Fin n → ℝ) → Prop
  | _, .empty, _, _ => True
  | n+1, .append c g, w, h =>
    let old := fun i : Fin n => h i.castSucc
    Hypograph c w old ∧ match g with
      | .leaf _ _ b => h (Fin.last n) ≤ point b ⬝ᵥ w
      | .sum i j => h (Fin.last n) ≤ old i ∧ h (Fin.last n) ≤ old j
      | .product i j => h (Fin.last n) ≤ old i + old j

/-- The directional evaluation is the simultaneous greatest feasible gate
assignment, so maximizing the root hypograph gives the same source value. -/
theorem hypograph_greatest {d n : ℕ} (c : Circuit d n) (w : Vector d) :
    IsGreatest {h | Hypograph c w h} (order c w) := by
  induction c with
  | empty => exact ⟨trivial,fun _ _ i => Fin.elim0 i⟩
  | @append n c g ih =>
    constructor
    · refine ⟨by simpa [order] using ih.1,?_⟩
      cases g <;> simp [order]
    · intro h hh i
      obtain ⟨hOld,hNew⟩ := hh
      have le := ih.2 hOld
      induction i using Fin.lastCases with
      | cast i => simpa [order] using le i
      | last =>
        cases g with
        | leaf a ha b => simpa [order] using hNew
        | sum i j => simpa [order] using le_min (hNew.1.trans (le i)) (hNew.2.trans (le j))
        | product i j => simpa [order] using hNew.trans (add_le_add (le i) (le j))

/-- Every feasible projected flow dominates every feasible hypograph witness
in the same direction, and both extremal values are actually attained. -/
theorem flow_duality {d n : ℕ} (c : Circuit d n) (root : Fin n) (w : Vector d) :
    IsLeast ((fun x : Vector d => x ⬝ᵥ w) '' projected c (Pi.single root 1)) (order c w root) ∧
      ∀ h, Hypograph c w h → ∀ x ∈ projected c (Pi.single root 1), h root ≤ x ⬝ᵥ w := by
  rw [root_newton]
  have original := directional_order c w root
  have lower : convexHull ℝ (supportPoints (polynomials c root)) ⊆
      {x : Vector d | order c w root ≤ x ⬝ᵥ w} := convexHull_min
    (fun x hx => original.2 ⟨x,hx,rfl⟩) (convex_halfSpace_ge (weight w).isLinear _)
  exact ⟨⟨Set.image_mono (subset_convexHull ℝ _) original.1,
    (by rintro _ ⟨x,hx,rfl⟩; exact lower hx)⟩,
    fun h hh x hx => ((hypograph_greatest c w).2 hh root).trans (lower hx)⟩

/-- A feasible flow and direction with equal objective values give a global
sharp primal slack and dual rate gap. This certificate needs no solver assumptions. -/
theorem rate_certificate {d n : ℕ} (c : Circuit d n) (root : Fin n) (α v w : Vector d)
    (hv : v ∈ projected c (Pi.single root 1)) (feasible : v ≤ α) (hw : ∀ i, 1 ≤ w i)
    (equal : ∑ i, (α i-v i) = α ⬝ᵥ w - order c w root) :
    (∀ y ∈ projected c (Pi.single root 1), y ≤ α → ∑ i, (α i-y i) ≤ ∑ i, (α i-v i)) ∧
    (∀ u : Vector d, (∀ i, 1 ≤ u i) → α ⬝ᵥ w - order c w root ≤ α ⬝ᵥ u - order c u root) := by
  have weak (y u : Vector d) (hy : y ∈ projected c (Pi.single root 1)) (fy : y ≤ α)
      (gu : ∀ i, 1 ≤ u i) : ∑ i, (α i-y i) ≤ α ⬝ᵥ u - order c u root := by
    have comp : ∑ i, (α i-y i) ≤ ∑ i, (α i-y i)*u i := Finset.sum_le_sum
      (fun i _ => le_mul_of_one_le_right (sub_nonneg.mpr (fy i)) (gu i))
    simp only [sub_mul,Finset.sum_sub_distrib] at comp
    have lb := (flow_duality c root u).1.2 ⟨y,hy,rfl⟩
    simpa only [Finset.sum_sub_distrib,dotProduct] using comp.trans (sub_le_sub_left lb _)
  exact ⟨fun y hy fy => (weak y w hy fy hw).trans_eq equal.symm,
    fun u hu => equal.symm.le.trans (weak v u hv feasible hu)⟩

private noncomputable def squareSum : Circuit 2 4 :=
  .append (.append (.append (.append .empty (.leaf 1 one_ne_zero (Finsupp.single 0 1)))
    (.leaf 1 one_ne_zero (Finsupp.single 1 1))) (.sum 0 1)) (.product 2 2)

set_option maxRecDepth 3000 in
/-- At the two identical product slots of (x+y)² the half/half sum flow visits
the shared sum twice. Boolean gate masses yield the wrong projected point. -/
theorem duplicate_slots :
    ![1,1] ∈ projected squareSum (Pi.single (3 : Fin 4) 1) ∧
      ![(1/2 : ℝ),1/2] ∉ projected squareSum (Pi.single (3 : Fin 4) 1) := by
  constructor
  · change ∃ a b : ℝ≥0, _ ∧ _
    refine ⟨1,1,?_,?_⟩
    · norm_num (config := {decide := true}) [Pi.single_apply,Fin.last]
    · simp [projected,Pi.single_apply,Fin.last,point,Set.singleton_add_singleton,
        Finsupp.single_apply,Fin.isValue]
      ext i
      fin_cases i <;> norm_num [point,Finsupp.single_apply]
  · intro h
    have le := (flow_duality squareSum (3 : Fin 4) ![1,1]).1.2 ⟨_,h,rfl⟩
    norm_num [order,squareSum,point,Finsupp.single_apply,dotProduct,Fin.sum_univ_two] at le
    simp only [show (3:Fin 4) = Fin.last 3 by decide, show (2:Fin 3) = Fin.last 2 by decide,
      show (1:Fin 2) = Fin.last 1 by decide, show (0:Fin 2) = (0:Fin 1).castSucc by decide,
      show (0:Fin 1) = Fin.last 0 by decide, Fin.lastCases_last,Fin.lastCases_castSucc] at le
    norm_num at le

private noncomputable def cusp : Circuit 2 3 :=
  .append (.append (.append .empty (.leaf 1 one_ne_zero (Finsupp.single 0 3)))
    (.leaf 1 one_ne_zero (Finsupp.single 1 2))) (.sum 0 1)

/-- The source gate whose flow is certified below evaluates to the denominator of
the analytical example at these same input coordinates. -/
theorem cusp_evaluation (x y : ℝ) :
    MvPolynomial.eval₂ (algebraMap ℚ≥0 ℝ) ![x,y] (polynomials cusp 2) = x^3+y^2 := by
  simp only [polynomials,cusp,show (2:Fin 3) = Fin.last 2 by decide,
    show (1:Fin 2) = Fin.last 1 by decide,show (0:Fin 2) = (0:Fin 1).castSucc by decide,
    show (0:Fin 1) = Fin.last 0 by decide,Fin.lastCases_last,Fin.lastCases_castSucc,Gate.eval]
  simp [MvPolynomial.eval₂_monomial]

set_option maxRecDepth 3000 in
/-- For Q=x³+y² and numerator x²y the actual half/half gate flow and dual
direction (1,3/2) meet at slack 1/2. Both variables refer to the same circuit. -/
theorem cusp_certificate :
    ![(3/2 : ℝ),1] ∈ projected cusp (Pi.single (2 : Fin 3) 1) ∧
      (∀ y ∈ projected cusp (Pi.single (2 : Fin 3) 1), y ≤ ![2,1] →
        ∑ i, (![2,1] i-y i) ≤ (1/2 : ℝ)) ∧
      ∀ u : Vector 2, (∀ i, 1 ≤ u i) → (1/2 : ℝ) ≤ ![2,1] ⬝ᵥ u - order cusp u 2 := by
  have hv : ![(3/2 : ℝ),1] ∈ projected cusp (Pi.single (2 : Fin 3) 1) := by
    change ∃ a b : ℝ≥0, _ ∧ _
    refine ⟨1/2,1/2,?_,?_⟩
    · apply Subtype.ext
      norm_num (config := {decide := true}) [Pi.single_apply,Fin.last]
    · simp [projected,Pi.single_apply,Fin.last,point,Set.singleton_add_singleton,
        Finsupp.single_apply,Fin.isValue]
      ext i
      fin_cases i <;> norm_num [point,Finsupp.single_apply,NNReal.smul_def,smul_eq_mul]
  have fy : (![(3/2 : ℝ),1] : Vector 2) ≤ ![2,1] := by intro i; fin_cases i <;> norm_num
  have hw : ∀ i : Fin 2, (1:ℝ) ≤ ![1,3/2] i := by intro i; fin_cases i <;> norm_num
  have eq : ∑ i, ((![2,1] : Vector 2) i-![(3/2 : ℝ),1] i) =
      ![2,1] ⬝ᵥ (![1,3/2] : Vector 2) - order cusp ![1,3/2] 2 := by
    norm_num [cusp,order,point,Finsupp.single_apply,dotProduct,Fin.sum_univ_two]
    simp only [show (2:Fin 3) = Fin.last 2 by decide, show (1:Fin 2) = Fin.last 1 by decide,
      show (0:Fin 2) = (0:Fin 1).castSucc by decide, show (0:Fin 1) = Fin.last 0 by decide,
      Fin.lastCases_last,Fin.lastCases_castSucc]
    norm_num
  obtain ⟨primal,dual⟩ := rate_certificate cusp (2 : Fin 3) _ _ _ hv fy hw eq
  rw [← eq] at dual
  have slack : ∑ i, ((![2,1] : Vector 2) i-![(3/2 : ℝ),1] i) = (1/2 : ℝ) := by
    norm_num [Fin.sum_univ_two]
  rw [slack] at primal dual
  exact ⟨hv,primal,dual⟩

/-- At every radius 0<ρ≤1, the largest value of x²y/(x³+y²) over the positive box
of radius ρ is exactly √ρ/2. It is attained at (ρ,ρ√ρ). -/
theorem cusp_exact_constant (ρ : ℝ) (hρ : 0 < ρ) (h1 : ρ ≤ 1) :
    IsGreatest {z : ℝ | ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ max x y = ρ ∧ z = x^2*y/(x^3+y^2)}
      (Real.sqrt ρ/2) := by
  have hs := Real.sq_sqrt hρ.le
  have hp := Real.sqrt_pos.mpr hρ
  constructor
  · refine ⟨ρ,ρ*Real.sqrt ρ,hρ,mul_pos hρ hp,max_eq_left ?_,?_⟩
    · have hsmall : Real.sqrt ρ ≤ 1 := (Real.sqrt_le_one).mpr h1
      simpa using mul_le_mul_of_nonneg_left hsmall hρ.le
    · apply (eq_div_iff (by positivity : ρ^3+(ρ*Real.sqrt ρ)^2 ≠ 0)).mpr
      rw [mul_pow,hs]
      ring
  · rintro _ ⟨x,y,hx,hy,rfl,rfl⟩
    have sq := Real.sq_sqrt hx.le
    have lower := mul_nonneg (Real.sqrt_nonneg x) (sq_nonneg (x*Real.sqrt x - y))
    have bound : x^2*y / (x^3+y^2) ≤ Real.sqrt x / 2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [show Real.sqrt x ^ 3 = x * Real.sqrt x by rw [pow_succ,sq]]
    exact bound.trans (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (le_max_left ..)) (by norm_num))

open Filter Topology

/-- On the positive unit box, a real exponent δ and constant C bound the cusp ratio
exactly when δ ≤ 1/2 and C ≥ 1/2. This includes the endpoint and arbitrary real δ. -/
theorem cusp_rate_and_constant (δ C : ℝ) :
    (∀ x y : ℝ, 0 < x → 0 < y → max x y ≤ 1 →
      x^2*y/(x^3+y^2) ≤ C * (max x y)^δ) ↔ δ ≤ 1/2 ∧ 1/2 ≤ C := by
  constructor
  · intro h
    have atRadius (r : ℝ) (hr : 0 < r) (h1 : r ≤ 1) : Real.sqrt r/2 ≤ C*r^δ := by
      obtain ⟨x,y,hx,hy,hm,he⟩ := (cusp_exact_constant r hr h1).1
      rw [he, ← hm]
      exact h x y hx hy (hm ▸ h1)
    have coeff : 1/2 ≤ C := by simpa using atRadius 1 one_pos le_rfl
    refine ⟨?_,coeff⟩
    by_contra! larger
    let f := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    have ht : Filter.Tendsto (fun r : ℝ => r) f (nhds 0) := nhdsWithin_le_nhds
    have hp : 0 < δ-1/2 := by linarith
    have tend : Filter.Tendsto (fun r : ℝ => C * r^(δ-1/2)) f (nhds 0) := by
      simpa only [Real.zero_rpow hp.ne', mul_zero] using (ht.rpow_const (Or.inr hp.le)).const_mul C
    have ev : ∀ᶠ r : ℝ in f, 1/2 ≤ C*r^(δ-1/2) := by
      have small : ∀ᶠ r : ℝ in f, r < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
      have pos : ∀ᶠ r : ℝ in f, 0 < r := self_mem_nhdsWithin
      filter_upwards [small,pos] with r h1 hr
      have hbound := atRadius r hr h1.le
      rw [Real.sqrt_eq_rpow] at hbound
      apply (mul_le_mul_right (Real.rpow_pos_of_pos hr (1/2 : ℝ))).mp
      rw [mul_assoc, ← Real.rpow_add hr,sub_add_cancel]
      linarith
    have impossible : (1/2 : ℝ) ≤ 0 := ge_of_tendsto tend ev
    norm_num at impossible
  · rintro ⟨rate,coeff⟩ x y hx hy h1
    let r := max x y
    have hr : 0 < r := hx.trans_le (le_max_left _ _)
    have actual := (cusp_exact_constant r hr h1).2 ⟨x,y,hx,hy,rfl,rfl⟩
    rw [Real.sqrt_eq_rpow] at actual
    calc
      x^2*y/(x^3+y^2) ≤ r ^ (1/2 : ℝ)/2 := actual
      _ = 1/2 * r ^ (1/2 : ℝ) := by ring
      _ ≤ C*r^δ := mul_le_mul coeff (Real.rpow_le_rpow_of_exponent_ge hr h1 rate)
        (Real.rpow_nonneg hr.le _) (by linarith)


/-- Signed addition can erase the support of both input terms. -/
theorem signed_cancellation :
    ∃ p q : MvPolynomial (Fin 1) ℤ,
      p.support.Nonempty ∧ q.support.Nonempty ∧ (p+q).support = ∅ :=
  ⟨X 0,-X 0,MvPolynomial.support_nonempty.mpr (X_ne_zero 0),
    MvPolynomial.support_nonempty.mpr (neg_ne_zero.mpr (X_ne_zero 0)),by simp⟩

/-! ## Explicit mass and ordered-slot flows -/

abbrev GateMass := ℝ≥0 × ℝ≥0 × ℝ≥0
abbrev Flow (n : ℕ) := Fin n → GateMass

private def liftGate {d n : ℕ} : Gate d n → Gate d (n+1)
  | .leaf a h b => .leaf a h b
  | .sum i j => .sum i.castSucc j.castSucc
  | .product i j => .product i.castSucc j.castSucc

/-- Every child reference is expressed in the indexing of the complete circuit. -/
def gateAt {d : ℕ} : {n : ℕ} → Circuit d n → Fin n → Gate d n
  | _, .empty => Fin.elim0
  | _, .append c g => Fin.lastCases (liftGate g) (fun i => liftGate (gateAt c i))

/-- Each existing slot contributes to its own child. A repeated child receives both contributions. -/
def sends {d n : ℕ} (g : Gate d n) (p : GateMass) : Fin n → ℝ≥0 :=
  match g with
  | .leaf _ _ _ => 0
  | .sum i j | .product i j => Pi.single i p.2.1 + Pi.single j p.2.2

/-- In the padded three-coordinate representation a leaf has no outgoing slots. -/
def slotLaw {d n : ℕ} (g : Gate d n) (p : GateMass) : Prop :=
  match g with
  | .leaf _ _ _ => p.2.1 = 0 ∧ p.2.2 = 0
  | .sum _ _ => p.2.1 + p.2.2 = p.1
  | .product _ _ => p.2.1 = p.1 ∧ p.2.2 = p.1

def incoming {d n : ℕ} (c : Circuit d n) (f : Flow n) (i : Fin n) : ℝ≥0 :=
  ∑ j, sends (gateAt c j) (f j) i

/-- The full flow set consists of the shared gate masses and all ordered edge-slot masses
satisfying the local gate laws and every external-plus-incoming conservation equation. -/
def feasible {d n : ℕ} (c : Circuit d n) (m : Fin n → ℝ≥0) : Set (Flow n) :=
  {f | ∀ i, (f i).1 = m i + incoming c f i ∧ slotLaw (gateAt c i) (f i)}

private def leafVector {d n : ℕ} : Gate d n → Vector d
  | .leaf _ _ b => point b
  | .sum _ _ | .product _ _ => 0

def flowPoint {d n : ℕ} (c : Circuit d n) (f : Flow n) : Vector d :=
  ∑ i, (f i).1 • leafVector (gateAt c i)

private abbrev earlier {n : ℕ} {X : Type*} (f : Fin (n+1) → X) (i : Fin n) := f i.castSucc

private theorem sends_lift {d n : ℕ} (g : Gate d n) (p : GateMass) (i : Fin n) :
    sends (liftGate g) p i.castSucc = sends g p i := by
  cases g <;> simp [sends, liftGate, Pi.single_apply]

private theorem sends_last {d n : ℕ} (g : Gate d n) (p : GateMass) :
    sends (liftGate g) p (Fin.last n) = 0 := by
  cases g <;> simp [sends, liftGate, Pi.single_apply, Fin.castSucc_ne_last, Ne.symm (Fin.castSucc_ne_last _)]

private theorem law_lift {d n : ℕ} (g : Gate d n) (p : GateMass) :
    slotLaw (liftGate g) p ↔ slotLaw g p := by cases g <;> rfl

private theorem coefficient_lift {d n : ℕ} (g : Gate d n) :
    leafVector (liftGate g) = leafVector g := by cases g <;> rfl

private theorem incoming_earlier {d n : ℕ} (c : Circuit d n) (g : Gate d n)
    (f : Flow (n+1)) (i : Fin n) :
    incoming (.append c g) f i.castSucc = incoming c (earlier f) i + sends g (f (Fin.last n)) i := by
  rw [incoming, Fin.sum_univ_castSucc]
  simp only [gateAt, Fin.lastCases_castSucc, Fin.lastCases_last, sends_lift]
  rfl

private theorem incoming_last {d n : ℕ} (c : Circuit d n) (g : Gate d n)
    (f : Flow (n+1)) : incoming (.append c g) f (Fin.last n) = 0 := by
  rw [incoming, Fin.sum_univ_castSucc]
  simp [gateAt, sends_last]

private theorem feasible_append {d n : ℕ} (c : Circuit d n) (g : Gate d n)
    (m : Fin (n+1) → ℝ≥0) (f : Flow (n+1)) :
    f ∈ feasible (.append c g) m ↔
    (f (Fin.last n)).1 = m (Fin.last n) ∧ slotLaw g (f (Fin.last n)) ∧
      earlier f ∈ feasible c (earlier m + sends g (f (Fin.last n))) := by
  constructor
  · intro h
    have last := h (Fin.last n)
    refine ⟨by simpa [incoming_last] using last.1, (law_lift g _).mp (by simpa [gateAt] using last.2), ?_⟩
    intro i
    have old := h i.castSucc
    exact ⟨by simpa [incoming_earlier, earlier, add_assoc, add_left_comm, add_comm] using old.1,
      (law_lift _ _).mp (by simpa [gateAt] using old.2)⟩
  · rintro ⟨hz, law, old⟩ i
    induction i using Fin.lastCases with
    | last => exact ⟨by simpa [incoming_last] using hz, by simpa [gateAt,law_lift] using law⟩
    | cast i =>
      exact ⟨by simpa [incoming_earlier, earlier, add_assoc, add_left_comm, add_comm] using (old i).1,
        by simpa [gateAt,law_lift,earlier] using (old i).2⟩

private theorem leaf_sum {d n : ℕ} (c : Circuit d n) (g : Gate d n) (f : Flow (n+1)) :
    flowPoint (.append c g) f = flowPoint c (earlier f) + (f (Fin.last n)).1 • leafVector g := by
  rw [flowPoint, Fin.sum_univ_castSucc]
  simp only [gateAt, Fin.lastCases_castSucc, Fin.lastCases_last, coefficient_lift]
  rfl

private theorem with_last {n : ℕ} (x : GateMass) (f : Flow n) :
    earlier (Fin.lastCases x f) = f := by funext i; simp [earlier]

private theorem append_witness {d n : ℕ} (c : Circuit d n) (g : Gate d n)
    (m : Fin (n+1) → ℝ≥0) (p : GateMass) (hz : p.1 = m (Fin.last n)) (law : slotLaw g p)
    (f : Flow n) (hf : f ∈ feasible c (earlier m + sends g p)) :
    Fin.lastCases p f ∈ feasible (.append c g) m ∧
      flowPoint (.append c g) (Fin.lastCases p f) = flowPoint c f + p.1 • leafVector g := by
  constructor
  · rw [feasible_append]
    simpa only [Fin.lastCases_last, with_last] using And.intro hz (And.intro law hf)
  · rw [leaf_sum, with_last, Fin.lastCases_last]

private theorem appended_image {d n : ℕ} (c : Circuit d n) (g : Gate d n)
    (m : Fin (n+1) → ℝ≥0) (v : Vector d) :
    v ∈ flowPoint (.append c g) '' feasible (.append c g) m ↔
      ∃ p : GateMass, p.1 = m (Fin.last n) ∧ slotLaw g p ∧
        ∃ w ∈ flowPoint c '' feasible c (earlier m + sends g p), w + p.1 • leafVector g = v := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨hz,law,old⟩ := (feasible_append c g m f).mp hf
    exact ⟨_,hz,law,_,⟨_,old,rfl⟩,(leaf_sum c g f).symm⟩
  · rintro ⟨p,hz,law,_,⟨f,hf,rfl⟩,rfl⟩
    exact ⟨Fin.lastCases p f, append_witness c g m p hz law f hf⟩

/-- The explicit mass-and-ordered-slot formulation projects to precisely the recursive
elimination on any DAG and any external mass assignment. -/
theorem explicit_projection {d n : ℕ} (c : Circuit d n) (m : Fin n → ℝ≥0) :
    flowPoint c '' feasible c m = projected c m := by
  induction c with
  | empty =>
    ext v
    constructor
    · rintro ⟨f,_,rfl⟩
      simp [flowPoint, projected]
    · intro hv
      have hz : v = 0 := hv
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, by simp [flowPoint, hz]⟩
  | @append n c g ih =>
    ext v
    rw [appended_image]
    simp only [ih]
    let z := m (Fin.last n)
    cases g with
    | leaf a ha e =>
      constructor
      · rintro ⟨p,hp,_,w,hw,hv⟩
        exact ⟨w, by simpa [sends] using hw, z • point e, rfl, by simpa [leafVector,z,hp] using hv⟩
      · rintro ⟨w,hw,t,ht,hv⟩
        have et : t = z • point e := ht
        refine ⟨(z,0,0),rfl,⟨rfl,rfl⟩,w,by simpa [sends] using hw, ?_⟩
        simpa [et,leafVector] using hv
    | sum i j =>
      constructor
      · rintro ⟨p,hp,law,w,hw,hv⟩
        have he : p.2.1+p.2.2=z := law.trans hp
        have wv : w=v := by simpa [leafVector] using hv
        exact ⟨_,_,he,wv ▸ (by simpa [sends, add_assoc, earlier] using hw)⟩
      · rintro ⟨a,b,hab,hv⟩
        exact ⟨(z,a,b),rfl,hab,v,by simpa [sends, add_assoc, earlier] using hv, by simp [leafVector]⟩
    | product i j =>
      constructor
      · rintro ⟨p,hp,⟨hl,hr⟩,w,hw,hv⟩
        have wv : w=v := by simpa [leafVector] using hv
        rw [← wv]
        simpa [projected, sends, hl, hr, hp, add_assoc, earlier] using hw
      · intro hv
        exact ⟨(z,z,z),rfl,⟨rfl,rfl⟩,v,by simpa [projected, sends, z, add_assoc, earlier] using hv,
          by simp [leafVector]⟩

private theorem slot_bounds {d n : ℕ} (g : Gate d n) (p : GateMass) (h : slotLaw g p) :
    p.2.1 ≤ p.1 ∧ p.2.2 ≤ p.1 := by
  cases g with
  | leaf _ _ _ =>
    obtain ⟨hl,hr⟩ := h
    simp [hl,hr]
  | sum i j =>
    change p.2.1+p.2.2=p.1 at h
    rw [← h]
    exact ⟨le_add_of_nonneg_right (zero_le _), le_add_of_nonneg_left (zero_le _)⟩
  | product i j => exact ⟨h.1.le,h.2.le⟩

private theorem transmitted_bound {d n : ℕ} (g : Gate d n) (p : GateMass) (h : slotLaw g p) :
    (∑ i, sends g p i) ≤ 2 * p.1 := by
  have bound := add_le_add (slot_bounds g p h).1 (slot_bounds g p h).2
  rw [two_mul]
  cases g <;> simp [sends, Pi.single_apply, Finset.sum_add_distrib, bound]

private theorem external_bound {d n : ℕ} (g : Gate d n) (m : Fin (n+1) → ℝ≥0)
    (p : GateMass) (hz : p.1 = m (Fin.last n)) (h : slotLaw g p) :
    (∑ i, (earlier m + sends g p) i) ≤ 2*(∑ i, m i) := by
  have ht := transmitted_bound g p h
  rw [hz] at ht
  rw [Fin.sum_univ_castSucc m]
  simp only [Pi.add_apply, Finset.sum_add_distrib, earlier, mul_add]
  exact add_le_add (by rw [two_mul]; exact le_add_of_nonneg_left (zero_le _)) ht

private theorem node_bound {d n : ℕ} (c : Circuit d n) (m : Fin n → ℝ≥0) (f : Flow n)
    (hf : f ∈ feasible c m) : ∀ i, (f i).1 ≤ 2^n*(∑ j, m j) := by
  induction c with
  | empty => exact fun i => Fin.elim0 i
  | @append n c g ih =>
    obtain ⟨hz,hlaw,hold⟩ := (feasible_append c g m f).mp hf
    intro i
    induction i using Fin.lastCases with
    | last =>
      calc
        (f (Fin.last n)).1 = m (Fin.last n) := hz
        _ ≤ ∑ i, m i := Finset.single_le_sum (fun j _ => zero_le (m j)) (Finset.mem_univ _)
        _ ≤ _ := le_mul_of_one_le_left (zero_le _) (one_le_pow₀ (by norm_num))
    | cast i =>
      calc
        (f i.castSucc).1 ≤ 2^n*(∑ j, (earlier m + sends g (f (Fin.last n))) j) := ih _ _ hold i
        _ ≤ 2^n*(2*(∑ j, m j)) := mul_le_mul_left' (external_bound g m _ hz hlaw) _
        _ = 2^(n+1)*(∑ j, m j) := by rw [pow_succ, mul_assoc]

/-- Each gate and each ordered slot has mass at most 2ⁿ times the total injected mass.
In particular, for a unit injection at any single root the bound is 2ⁿ. -/
theorem flow_bounds {d n : ℕ} (c : Circuit d n) (m : Fin n → ℝ≥0) (f : Flow n)
    (hf : f ∈ feasible c m) (i : Fin n) :
    let B := 2^n*(∑ j, m j)
    (f i).1 ≤ B ∧ (f i).2.1 ≤ B ∧ (f i).2.2 ≤ B := by
  have mass := node_bound c m f hf i
  have slots := slot_bounds (gateAt c i) (f i) (hf i).2
  exact ⟨mass, slots.1.trans mass, slots.2.trans mass⟩

/-- An arbitrary external mass vector admits a flow, including the empty and zero cases. -/
theorem flow_nonempty {d n : ℕ} (c : Circuit d n) (m : Fin n → ℝ≥0) : (feasible c m).Nonempty := by
  induction c with
  | empty => exact ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  | @append n c g ih =>
    let z := m (Fin.last n)
    have chooseSlots : ∃ p : GateMass, p.1=z ∧ slotLaw g p := by
      cases g with
      | leaf _ _ _ => exact ⟨(z,0,0),rfl,rfl,rfl⟩
      | sum _ _ => exact ⟨(z,z,0),rfl,add_zero _⟩
      | product _ _ => exact ⟨(z,z,z),rfl,rfl,rfl⟩
    obtain ⟨p,hz,law⟩ := chooseSlots
    obtain ⟨f,hf⟩ := ih (earlier m + sends g p)
    exact ⟨_,(append_witness c g m p hz law f hf).1⟩

private theorem continuous_slot {d n : ℕ} (g : Gate d n) (i j : Fin n) :
    Continuous (fun f : Flow n => sends g (f j) i) := by
  cases g with
  | leaf _ _ _ => exact continuous_const
  | sum a b | product a b =>
    simp only [sends, Pi.add_apply, Pi.single_apply]
    split_ifs <;> fun_prop

private theorem closed_gate {d n : ℕ} (g : Gate d n) (i : Fin n) :
    IsClosed {f : Flow n | slotLaw g (f i)} := by
  cases g with
  | leaf _ _ _ => exact (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)
  | sum _ _ => exact isClosed_eq (by fun_prop) (by fun_prop)
  | product _ _ => exact (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))

theorem flow_closed {d n : ℕ} (c : Circuit d n) (m : Fin n → ℝ≥0) : IsClosed (feasible c m) := by
  have eq : feasible c m = ⋂ i, ({f : Flow n | (f i).1 = m i + incoming c f i} ∩
      {f | slotLaw (gateAt c i) (f i)}) := by ext f; simp [feasible]
  rw [eq]
  apply isClosed_iInter
  intro i
  apply IsClosed.inter _ (closed_gate _ _)
  apply isClosed_eq (by fun_prop)
  exact continuous_const.add (continuous_finset_sum _ fun j _ => continuous_slot (gateAt c j) i j)

/-- The full feasible set is compact in its finite product of nonnegative real coordinates. -/
theorem flow_compact {d n : ℕ} (c : Circuit d n) (m : Fin n → ℝ≥0) : IsCompact (feasible c m) := by
  let B := 2^n*(∑ j, m j)
  let upper : Flow n := fun _ => (B,B,B)
  apply isCompact_Icc.of_isClosed_subset (flow_closed c m) (t := feasible c m) (s := Set.Icc 0 upper)
  intro f hf
  refine ⟨fun _ => ⟨zero_le _, zero_le _, zero_le _⟩, ?_⟩
  exact fun i => flow_bounds c m f hf i

private theorem sends_mix {d n : ℕ} (g : Gate d n) (i : Fin n) (p q : GateMass) (a b : ℝ≥0) :
    sends g (a • p + b • q) i = a * sends g p i + b * sends g q i := by
  cases g with
  | leaf _ _ _ => simp [sends]
  | sum l r | product l r =>
    simp only [sends, Pi.add_apply, Pi.single_apply]
    split_ifs <;> simp [smul_eq_mul]
    all_goals ring

private theorem law_mix {d n : ℕ} (g : Gate d n) (p q : GateMass) (a b : ℝ≥0)
    (hp : slotLaw g p) (hq : slotLaw g q) : slotLaw g (a • p + b • q) := by
  cases g with
  | leaf _ _ _ =>
    change p.2.1 = 0 ∧ p.2.2 = 0 at hp
    change q.2.1 = 0 ∧ q.2.2 = 0 at hq
    change a * p.2.1 + b * q.2.1 = 0 ∧ a * p.2.2 + b * q.2.2 = 0
    simp [hp.1,hp.2,hq.1,hq.2]
  | sum _ _ =>
    change p.2.1 + p.2.2 = p.1 at hp
    change q.2.1 + q.2.2 = q.1 at hq
    change (a * p.2.1 + b * q.2.1) + (a * p.2.2 + b * q.2.2) = a * p.1 + b * q.1
    rw [← hp, ← hq]
    ring
  | product _ _ =>
    change p.2.1 = p.1 ∧ p.2.2 = p.1 at hp
    change q.2.1 = q.1 ∧ q.2.2 = q.1 at hq
    change a * p.2.1 + b * q.2.1 = a * p.1 + b * q.1 ∧
      a * p.2.2 + b * q.2.2 = a * p.1 + b * q.1
    simp [hp.1,hp.2,hq.1,hq.2]

/-- Feasible mass and slot assignments are closed under convex combinations at fixed external mass. -/
theorem flow_convex {d n : ℕ} (c : Circuit d n) (m : Fin n → ℝ≥0) :
    Convex ℝ≥0 (feasible c m) := by
  intro f hf g hg a b _ _ hab i
  refine ⟨?_, law_mix _ _ _ _ _ (hf i).2 (hg i).2⟩
  have inc : incoming c (a • f + b • g) i = a * incoming c f i + b * incoming c g i := by
    simp only [incoming,Pi.add_apply,Pi.smul_apply,sends_mix,Finset.sum_add_distrib,Finset.mul_sum]
  change a * (f i).1 + b * (g i).1 = m i + _
  rw [(hf i).1,(hg i).1,inc]
  calc a * (m i + incoming c f i) + b * (m i + incoming c g i) =
      (a + b) * m i + (a * incoming c f i + b * incoming c g i) := by ring
    _ = _ := by rw [hab,one_mul]

def hasSlots {d n : ℕ} : Gate d n → Bool
  | .leaf _ _ _ => false
  | .sum _ _ | .product _ _ => true

/-- Gate inputs are indexed by slots, so the indices for the two inputs to a repeated child differ. -/
abbrev BinaryGate {d n : ℕ} (c : Circuit d n) := {i : Fin n // hasSlots (gateAt c i) = true}
abbrev FlowCoordinate {d n : ℕ} (c : Circuit d n) := Fin n ⊕ (BinaryGate c × Bool)

def coordinates {d n : ℕ} (c : Circuit d n) (f : Flow n) : FlowCoordinate c → ℝ≥0
  | .inl i => (f i).1
  | .inr (i,false) => (f i.val).2.1
  | .inr (i,true) => (f i.val).2.2

/-- Recording one mass per gate and just the two slot values of binary gates determines the
entire feasible flow. The exact number of retained coordinates is bounded by three per gate. -/
theorem active_coordinates {d n : ℕ} (c : Circuit d n) (m : Fin n → ℝ≥0) :
    Set.InjOn (coordinates c) (feasible c m) ∧
    Fintype.card (FlowCoordinate c) = n + 2 * Fintype.card (BinaryGate c) ∧
    Fintype.card (FlowCoordinate c) ≤ 3 * n := by
  have card : Fintype.card (FlowCoordinate c) = n + 2 * Fintype.card (BinaryGate c) := by
    simp [FlowCoordinate, Nat.mul_comm]
  refine ⟨?_, card, ?_⟩
  · intro f hf g hg eq
    funext i
    have mass : (f i).1 = (g i).1 := congrFun eq (.inl i)
    apply Prod.ext mass
    by_cases h : hasSlots (gateAt c i) = true
    · exact Prod.ext (congrFun eq (.inr (⟨i,h⟩,false))) (congrFun eq (.inr (⟨i,h⟩,true)))
    · have a := (hf i).2
      have b := (hg i).2
      cases E : gateAt c i with
      | leaf _ _ _ =>
        rw [E] at a b
        exact Prod.ext (a.1.trans b.1.symm) (a.2.trans b.2.symm)
      | sum _ _ | product _ _ => simp [E,hasSlots] at h
  · have le : Fintype.card (BinaryGate c) ≤ n := by
      simpa using (Fintype.card_le_of_injective (fun j : BinaryGate c => j.val) Subtype.val_injective)
    omega

/-- The extended formulation at a unit root projects to the Newton polytope of the
actual expanded polynomial. The projection uses only the masses of its labelled leaves. -/
theorem feasible_newton {d n : ℕ} (c : Circuit d n) (root : Fin n) :
    flowPoint c '' feasible c (Pi.single root 1) = convexHull ℝ (supportPoints (polynomials c root)) :=
  (explicit_projection _ _).trans (root_newton _ _)

set_option maxRecDepth 4000 in
/-- The root of (x+y)² sends one unit in each occurrence of the same child.
Its shared sum receives two units. Recording just one unit there violates conservation. -/
theorem repeated_child_flow :
    (![ ((1 : ℝ≥0),0,0), (1,0,0), (2,1,1), (1,1,1)] : Flow 4) ∈
        feasible squareSum (Pi.single (3 : Fin 4) 1) ∧
    (![ ((1 : ℝ≥0),0,0), (1,0,0), (1,1,1), (1,1,1)] : Flow 4) ∉
        feasible squareSum (Pi.single (3 : Fin 4) 1) := by
  have gates : gateAt squareSum = ![
      Gate.leaf 1 one_ne_zero (Finsupp.single 0 1), Gate.leaf 1 one_ne_zero (Finsupp.single 1 1),
      Gate.sum 0 1, Gate.product 2 2] := by
    funext i
    induction i using Fin.lastCases with
    | last => simp only [squareSum,gateAt,Fin.lastCases_last,liftGate]; rfl
    | cast i =>
      induction i using Fin.lastCases with
      | last => simp only [squareSum,gateAt,Fin.lastCases_castSucc,Fin.lastCases_last,liftGate]; rfl
      | cast i =>
        induction i using Fin.lastCases with
        | last => simp only [squareSum,gateAt,Fin.lastCases_castSucc,Fin.lastCases_last,liftGate]; rfl
        | cast i =>
          induction i using Fin.lastCases with
          | last => simp only [squareSum,gateAt,Fin.lastCases_castSucc,Fin.lastCases_last,liftGate]; rfl
          | cast i => exact i.elim0
  constructor
  · intro i
    fin_cases i <;> norm_num (config := {decide := true}) [incoming,gates,sends,slotLaw,
      Pi.single_apply,Fin.sum_univ_succ,Fin.isValue]
  · intro hf
    have bad := (hf (2 : Fin 4)).1
    norm_num (config := {decide := true}) [incoming,gates,sends,Pi.single_apply,Fin.sum_univ_succ,
      Fin.isValue] at bad
    exact (by norm_num : (1 : ℝ≥0) ≠ 2) bad

/-! ## Entropy and finite-scale evaluation -/

/-- Natural-log entropy carried by two outgoing slot masses.
The formula extends to either zero slot and to a gate of zero mass. -/
noncomputable def splitEntropy (a b : ℝ) : ℝ :=
  (a+b)*Real.log (a+b)-a*Real.log a-b*Real.log b

private theorem one_slot_bound (a k : ℝ) (ha : 0 ≤ a) (hk : 0 < k) :
    a*Real.log k-a*Real.log a ≤ k-a := by
  obtain rfl | ha := ha.eq_or_lt
  · simpa using hk.le
  calc
    a*Real.log k-a*Real.log a = a*Real.log (k/a) := by
      rw [Real.log_div hk.ne' ha.ne']; ring
    _ ≤ a*(k/a-1) := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hk ha)) ha.le
    _ = k-a := by field_simp

private theorem split_bound {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 < x) (hy : 0 < y) :
    splitEntropy a b + a*Real.log x + b*Real.log y ≤ (a+b)*Real.log (x+y) := by
  by_cases hz : a+b=0
  · have az : a=0 := by linarith
    have bz : b=0 := by linarith
    simp [az,bz,splitEntropy]
  have hp : 0 < a+b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hz)
  have hs : 0 < x+y := add_pos hx hy
  have h1 := one_slot_bound a ((a+b)*x/(x+y)) ha (div_pos (mul_pos hp hx) hs)
  have h2 := one_slot_bound b ((a+b)*y/(x+y)) hb (div_pos (mul_pos hp hy) hs)
  have sum : (a+b)*x/(x+y)+(a+b)*y/(x+y) = a+b := by field_simp; ring
  rw [Real.log_div (mul_pos hp hx).ne' hs.ne', Real.log_mul hp.ne' hx.ne'] at h1
  rw [Real.log_div (mul_pos hp hy).ne' hs.ne', Real.log_mul hp.ne' hy.ne'] at h2
  unfold splitEntropy
  nlinarith only [h1,h2,sum]

private theorem split_attained (z : ℝ≥0) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∃ a b : ℝ≥0, a+b=z ∧
      splitEntropy a b + a*Real.log x+b*Real.log y = (z : ℝ)*Real.log (x+y) := by
  by_cases hz : z=0
  · exact ⟨0,0,by simp [hz],by simp [hz,splitEntropy]⟩
  have hp : 0 < (z:ℝ) := by exact_mod_cast (lt_of_le_of_ne (zero_le z) (Ne.symm hz))
  have hs : 0 < x+y := add_pos hx hy
  let a : ℝ≥0 := ⟨(z:ℝ)*x/(x+y),(div_pos (mul_pos hp hx) hs).le⟩
  let b : ℝ≥0 := ⟨(z:ℝ)*y/(x+y),(div_pos (mul_pos hp hy) hs).le⟩
  have sum : (a:ℝ)+(b:ℝ)=z := by dsimp [a,b]; field_simp; ring
  refine ⟨a,b,Subtype.ext sum,?_⟩
  have left : Real.log (a:ℝ) = Real.log z+Real.log x-Real.log (x+y) := by
    change Real.log ((z:ℝ)*x/(x+y)) = _
    rw [Real.log_div (mul_pos hp hx).ne' hs.ne', Real.log_mul hp.ne' hx.ne']
  have right : Real.log (b:ℝ) = Real.log z+Real.log y-Real.log (x+y) := by
    change Real.log ((z:ℝ)*y/(x+y)) = _
    rw [Real.log_div (mul_pos hp hy).ne' hs.ne', Real.log_mul hp.ne' hy.ne']
  rw [splitEntropy,sum,left,right]
  rw [← sum]
  ring
private noncomputable def gateNumber {d n : ℕ} (t : Vector d) (v : Fin n → ℝ) :
    Gate d n → ℝ
  | .leaf a _ b => (a : ℝ)*Real.exp (point b ⬝ᵥ t)
  | .sum i j => v i + v j
  | .product i j => v i * v j

private noncomputable def evaluated {d n : ℕ} (c : Circuit d n) (t : Vector d) (i : Fin n) : ℝ :=
  (polynomials c i).eval₂ (NNRat.castHom ℝ) (fun j => Real.exp (t j))

private theorem eval_gate {d n : ℕ} (g : Gate d n) (p : Fin n → Poly d) (t : Vector d) :
    (g.eval p).eval₂ (NNRat.castHom ℝ) (fun j => Real.exp (t j)) =
    gateNumber t (fun i => (p i).eval₂ (NNRat.castHom ℝ) (fun j => Real.exp (t j))) g := by
  cases g with
  | leaf a ha b =>
    simp only [Gate.eval,gateNumber,MvPolynomial.eval₂_monomial,NNRat.coe_castHom]
    rw [Finsupp.prod_fintype _ _ (by simp),dotProduct,Real.exp_sum]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [point,Real.exp_nat_mul]
  | sum i j => simp [Gate.eval,gateNumber,MvPolynomial.eval₂_add]
  | product i j => simp [Gate.eval,gateNumber,MvPolynomial.eval₂_mul]

private theorem evaluated_positive {d n : ℕ} (c : Circuit d n) (t : Vector d) :
    ∀ i, 0 < evaluated c t i := by
  induction c with
  | empty => intro i; exact Fin.elim0 i
  | @append n c g ih =>
    intro i
    induction i using Fin.lastCases with
    | cast i => simpa only [evaluated,polynomials,Fin.lastCases_castSucc] using ih i
    | last =>
      simp only [evaluated,polynomials,Fin.lastCases_last,eval_gate]
      cases g with
      | leaf a ha b =>
        exact mul_pos (by exact_mod_cast (pos_iff_ne_zero.mpr ha)) (Real.exp_pos _)
      | sum i j => exact add_pos (ih i) (ih j)
      | product i j => exact mul_pos (ih i) (ih j)

private noncomputable def localLogMass {d n : ℕ} (g : Gate d n) (p : GateMass) : ℝ :=
  match g with
  | .leaf a _ _ => (p.1 : ℝ)*Real.log (a : ℝ)
  | .sum _ _ => splitEntropy p.2.1 p.2.2
  | .product _ _ => 0

private noncomputable def contribution {d n : ℕ} (g : Gate d n) (p : GateMass) (t : Vector d) : ℝ :=
  localLogMass g p + (p.1 : ℝ) * (leafVector g ⬝ᵥ t)

private noncomputable def weightedLogs {n : ℕ} (m : Fin n → ℝ≥0) (v : Fin n → ℝ) : ℝ :=
  ∑ i, (m i : ℝ)*Real.log (v i)

private theorem weighted_add {n : ℕ} (a b : Fin n → ℝ≥0) (v : Fin n → ℝ) :
    weightedLogs (a+b) v = weightedLogs a v + weightedLogs b v := by
  simp [weightedLogs,add_mul,Finset.sum_add_distrib]

private theorem weighted_single {n : ℕ} (i : Fin n) (a : ℝ≥0) (v : Fin n → ℝ) :
    weightedLogs (Pi.single i a) v = (a : ℝ)*Real.log (v i) := by
  classical
  unfold weightedLogs
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

private theorem gate_variational_le {d n : ℕ} (g : Gate d n) (p : GateMass) (t : Vector d)
    (v : Fin n → ℝ) (hv : ∀ i, 0 < v i) (h : slotLaw g p) :
    contribution g p t + weightedLogs (sends g p) v ≤ (p.1 : ℝ)*Real.log (gateNumber t v g) := by
  cases g with
  | leaf a ha b =>
    have pa : 0 < (a:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr ha)
    simp [contribution,localLogMass,gateNumber,sends,leafVector,weightedLogs,
      Real.log_mul pa.ne' (Real.exp_pos _).ne',mul_add]
  | sum i j =>
    have sum := congrArg NNReal.toReal h
    change (p.2.1:ℝ)+(p.2.2:ℝ)=(p.1:ℝ) at sum
    simpa [contribution,localLogMass,gateNumber,leafVector,sends,weighted_add,weighted_single,
      ← sum,add_assoc] using split_bound p.2.1.coe_nonneg p.2.2.coe_nonneg (hv i) (hv j)
  | product i j =>
    obtain ⟨hl,hr⟩ := h
    simp [contribution,localLogMass,gateNumber,leafVector,sends,weighted_add,weighted_single,
      hl,hr,Real.log_mul (hv i).ne' (hv j).ne',mul_add]

private theorem gate_variational_eq {d n : ℕ} (g : Gate d n) (z : ℝ≥0) (t : Vector d)
    (v : Fin n → ℝ) (hv : ∀ i, 0 < v i) :
    ∃ p : GateMass, p.1=z ∧ slotLaw g p ∧
      contribution g p t + weightedLogs (sends g p) v = (z : ℝ)*Real.log (gateNumber t v g) := by
  cases g with
  | leaf a ha b =>
    have pa : 0 < (a:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr ha)
    refine ⟨(z,0,0),rfl,⟨rfl,rfl⟩,?_⟩
    simp [contribution,localLogMass,gateNumber,sends,leafVector,weightedLogs,
      Real.log_mul pa.ne' (Real.exp_pos _).ne',mul_add]
  | sum i j =>
    obtain ⟨a,b,sum,attain⟩ := split_attained z (hv i) (hv j)
    refine ⟨(z,a,b),rfl,sum,?_⟩
    simpa [contribution,localLogMass,gateNumber,leafVector,sends,weighted_add,weighted_single,
      add_assoc] using attain
  | product i j =>
    refine ⟨(z,z,z),rfl,⟨rfl,rfl⟩,?_⟩
    simp [contribution,localLogMass,gateNumber,leafVector,sends,weighted_add,weighted_single,
      Real.log_mul (hv i).ne' (hv j).ne',mul_add]
private noncomputable def flowScore {d n : ℕ} (c : Circuit d n) (f : Flow n) (t : Vector d) : ℝ :=
  ∑ i, contribution (gateAt c i) (f i) t

private theorem score_append {d n : ℕ} (c : Circuit d n) (g : Gate d n)
    (f : Flow (n+1)) (t : Vector d) :
    flowScore (.append c g) f t = flowScore c (earlier f) t + contribution g (f (Fin.last n)) t := by
  have lift (g : Gate d n) (p : GateMass) : contribution (liftGate g) p t = contribution g p t := by
    cases g <;> rfl
  rw [flowScore,Fin.sum_univ_castSucc]
  simp only [gateAt,Fin.lastCases_last,Fin.lastCases_castSucc,lift]
  rfl

private theorem weighted_append {d n : ℕ} (c : Circuit d n) (g : Gate d n)
    (m : Fin (n+1) → ℝ≥0) (t : Vector d) :
    weightedLogs m (evaluated (.append c g) t) =
      weightedLogs (earlier m) (evaluated c t) +
        (m (Fin.last n) : ℝ)*Real.log (gateNumber t (evaluated c t) g) := by
  rw [weightedLogs,Fin.sum_univ_castSucc]
  simp only [evaluated,polynomials,Fin.lastCases_last,Fin.lastCases_castSucc,eval_gate]
  rfl

private theorem all_flow_scores {d n : ℕ} (c : Circuit d n) (m : Fin n → ℝ≥0) (t : Vector d) :
    IsGreatest ((fun f => flowScore c f t) '' feasible c m) (weightedLogs m (evaluated c t)) := by
  induction c with
  | empty =>
    constructor
    · exact ⟨Fin.elim0,fun i => Fin.elim0 i,by simp [flowScore,weightedLogs]⟩
    · rintro _ ⟨f,_,rfl⟩
      simp [flowScore,weightedLogs]
  | @append n c g ih =>
    let v := evaluated c t
    have hv : ∀ i, 0 < v i := evaluated_positive c t
    let z := m (Fin.last n)
    rw [weighted_append]
    constructor
    · obtain ⟨p,hz,law,att⟩ := gate_variational_eq g z t v hv
      obtain ⟨f,hf,old⟩ := (ih (earlier m+sends g p)).1
      obtain ⟨good,_⟩ := append_witness c g m p hz law f hf
      refine ⟨Fin.lastCases p f,good,?_⟩
      dsimp only at old ⊢
      rw [score_append,with_last,Fin.lastCases_last,old,weighted_add]
      change weightedLogs (earlier m) v + weightedLogs (sends g p) v + contribution g p t =
        weightedLogs (earlier m) v + (z:ℝ)*Real.log (gateNumber t v g)
      linarith only [att]
    · rintro _ ⟨f,hf,rfl⟩
      obtain ⟨hz,law,old⟩ := (feasible_append c g m f).mp hf
      have b := (ih (earlier m+sends g (f (Fin.last n)))).2 ⟨_,old,rfl⟩
      rw [weighted_add] at b
      have localBound := gate_variational_le g (f (Fin.last n)) t v hv law
      rw [hz] at localBound
      dsimp only
      rw [score_append]
      change flowScore c (earlier f) t + contribution g (f (Fin.last n)) t ≤
        weightedLogs (earlier m) v + (m (Fin.last n):ℝ)*Real.log (gateNumber t v g)
      change flowScore c (earlier f) t ≤
        weightedLogs (earlier m) v + weightedLogs (sends g (f (Fin.last n))) v at b
      linarith only [b,localBound]

/-- Gate log mass in bits. Positive leaf coefficients contribute their mass times
log₂ coefficient, and the two ordered sum slots contribute their binary entropy. -/
noncomputable def logMass {d n : ℕ} (c : Circuit d n) (f : Flow n) : ℝ :=
  (∑ i, localLogMass (gateAt c i) (f i)) / Real.log 2

private theorem score_decomposition {d n : ℕ} (c : Circuit d n) (f : Flow n) (t : Vector d) :
    flowScore c f t = (∑ i, localLogMass (gateAt c i) (f i)) + flowPoint c f ⬝ᵥ t := by
  classical
  have form : (flowPoint c f) ⬝ᵥ t = ∑ i, ((f i).1:ℝ) * (leafVector (gateAt c i) ⬝ᵥ t) := by
    change (weight t) (∑ i, (f i).1 • leafVector (gateAt c i)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (((f i).1:ℝ) • leafVector (gateAt c i)) ⬝ᵥ t = _
    exact smul_dotProduct ((f i).1 : ℝ) _ _
  rw [form]
  simp only [flowScore,contribution,Finset.sum_add_distrib]

/-- At every positive input the original expanded polynomial's logarithm is
exactly the attained maximum of log mass plus projected exponent times log input,
over the feasible flows of that very shared circuit. -/
theorem entropy_variational {d n : ℕ} (c : Circuit d n) (root : Fin n)
    (x : Vector d) (hx : ∀ i, 0 < x i) :
    IsGreatest ((fun f => logMass c f + flowPoint c f ⬝ᵥ (fun i => Real.logb 2 (x i))) ''
      feasible c (Pi.single root 1))
      (Real.logb 2 ((polynomials c root).eval₂ (NNRat.castHom ℝ) x)) := by
  let t : Vector d := fun i => Real.log (x i)
  have back : (fun j => Real.exp (t j)) = x := funext fun j => Real.exp_log (hx j)
  have root_value : weightedLogs (Pi.single root 1) (evaluated c t) =
      Real.log ((polynomials c root).eval₂ (NNRat.castHom ℝ) x) := by
    rw [weighted_single]
    simp only [NNReal.coe_one,one_mul,evaluated,back]
  have rescale (f : Flow n) :
      flowScore c f t / Real.log 2 = logMass c f +
        flowPoint c f ⬝ᵥ (fun i => Real.logb 2 (x i)) := by
    rw [score_decomposition,add_div]
    congr 1
    simp only [dotProduct,Real.logb,Finset.sum_div,mul_div_assoc,t]
  have best := all_flow_scores c (Pi.single root 1) t
  rw [root_value] at best
  constructor
  · obtain ⟨f,hf,attains⟩ := best.1
    exact ⟨f,hf,(rescale f).symm.trans (congrArg (· / Real.log 2) attains)⟩
  · rintro _ ⟨f,hf,rfl⟩
    exact (rescale f).symm.le.trans (div_le_div_of_nonneg_right (best.2 ⟨f,hf,rfl⟩)
      (Real.log_pos (by norm_num : (1:ℝ)<2)).le)
/-- The zero-extended slot formula is the perspective of ordinary binary
entropy. Dividing it by log 2 gives the manuscript's convention in bits. -/
theorem split_binary_entropy {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    splitEntropy a b = (a+b)*Real.binEntropy (a/(a+b)) := by
  obtain rfl | ha := ha.eq_or_lt
  · simp [splitEntropy]
  obtain rfl | hb := hb.eq_or_lt
  · simp [splitEntropy,ha.ne']
  have h := add_pos ha hb
  have rest : 1-a/(a+b)=b/(a+b) := by field_simp
  rw [splitEntropy,Real.binEntropy,rest,Real.log_inv,Real.log_inv,Real.log_div ha.ne' h.ne',Real.log_div hb.ne' h.ne']
  field_simp
  ring

private theorem split_scale {u a b : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    splitEntropy (u*a) (u*b) = u*splitEntropy a b := by
  obtain rfl | hu := hu.eq_or_lt
  · simp [splitEntropy]
  obtain rfl | ha := ha.eq_or_lt
  · simp [splitEntropy]
  obtain rfl | hb := hb.eq_or_lt
  · simp [splitEntropy]
  rw [splitEntropy,← mul_add,Real.log_mul hu.ne' (add_pos ha hb).ne',
    Real.log_mul hu.ne' ha.ne',Real.log_mul hu.ne' hb.ne',splitEntropy]
  ring

private theorem split_superadd {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (he : 0 ≤ e) :
    splitEntropy a b+splitEntropy c e ≤ splitEntropy (a+c) (b+e) := by
  by_cases hx : a+c=0
  · have az : a=0 := by linarith
    have cz : c=0 := by linarith
    simp [az,cz,splitEntropy]
  by_cases hy : b+e=0
  · have bz : b=0 := by linarith
    have ez : e=0 := by linarith
    simp [bz,ez,splitEntropy]
  have px := lt_of_le_of_ne (add_nonneg ha hc) (Ne.symm hx)
  have py := lt_of_le_of_ne (add_nonneg hb he) (Ne.symm hy)
  have H := split_bound ha hb px py
  have K := split_bound hc he px py
  change splitEntropy a b+splitEntropy c e ≤
    ((a+c)+(b+e))*Real.log ((a+c)+(b+e))-(a+c)*Real.log (a+c)-(b+e)*Real.log (b+e)
  nlinarith only [H,K]

private theorem continuous_split {X : Type*} [TopologicalSpace X] {l r : X → ℝ}
    (hl : Continuous l) (hr : Continuous r) : Continuous (fun x => splitEntropy (l x) (r x)) :=
  ((Real.continuous_mul_log.comp (hl.add hr)).sub (Real.continuous_mul_log.comp hl)).sub
    (Real.continuous_mul_log.comp hr)

/-- The entropy reward is continuous even on the zero-mass faces of the feasible set. -/
theorem continuous_logMass {d n : ℕ} (c : Circuit d n) : Continuous (logMass c) := by
  apply Continuous.div_const
  apply continuous_finset_sum
  intro i _
  cases h : gateAt c i with
  | leaf a ha b =>
    simp only [localLogMass]
    fun_prop
  | sum j k =>
    simp only [localLogMass]
    apply continuous_split <;> fun_prop
  | product j k =>
    simp only [localLogMass]
    exact continuous_const

/-- Mixing two slot flows preserves at least the corresponding weighted mean
of their log masses, including zero coordinates and boundary flows. -/
theorem logMass_concave {d n : ℕ} (c : Circuit d n) (f g : Flow n) (u v : ℝ≥0) :
    (u:ℝ)*logMass c f + (v:ℝ)*logMass c g ≤ logMass c (u • f + v • g) := by
  have terms (i : Fin n) :
      (u:ℝ)* localLogMass (gateAt c i) (f i) + (v:ℝ)*localLogMass (gateAt c i) (g i) ≤
        localLogMass (gateAt c i) ((u • f + v • g) i) := by
    cases h : gateAt c i with
    | leaf a ha b =>
      change (u:ℝ)*((f i).1*Real.log (a:ℝ)) + (v:ℝ)*((g i).1*Real.log (a:ℝ)) ≤
        ((u:ℝ)*(f i).1+(v:ℝ)*(g i).1)*Real.log (a:ℝ)
      exact le_of_eq (by ring)
    | sum j k =>
      change (u:ℝ)*splitEntropy (f i).2.1 (f i).2.2 + (v:ℝ)*splitEntropy (g i).2.1 (g i).2.2 ≤
        splitEntropy ((u:ℝ)*(f i).2.1+(v:ℝ)*(g i).2.1) ((u:ℝ)*(f i).2.2+(v:ℝ)*(g i).2.2)
      rw [← split_scale u.coe_nonneg (f i).2.1.coe_nonneg (f i).2.2.coe_nonneg,
          ← split_scale v.coe_nonneg (g i).2.1.coe_nonneg (g i).2.2.coe_nonneg]
      apply split_superadd <;> positivity
    | product j k => simp [localLogMass]
  unfold logMass
  simp only [← mul_div_assoc,← add_div,Finset.mul_sum,← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => terms i))
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).le

private theorem split_lower {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * min a b * Real.log 2 ≤ splitEntropy a b := by
  have diagonal (t : ℝ) (ht : 0 ≤ t) : splitEntropy t t = 2*t*Real.log 2 := by
    have h := split_scale ht (a:=1) (b:=1) zero_le_one zero_le_one
    rw [mul_one] at h
    rw [h]
    simp [splitEntropy]
    ring_nf
  rcases le_total a b with le | le
  · have extra := split_superadd ha ha (c:=0) (e:=b-a) (by norm_num) (sub_nonneg.mpr le)
    rw [diagonal a ha] at extra
    rw [min_eq_left le]
    simpa [splitEntropy,show a + (b-a) = b by ring] using extra
  · have extra := split_superadd hb hb (c:=a-b) (e:=0) (sub_nonneg.mpr le) (by norm_num)
    rw [diagonal b hb] at extra
    rw [min_eq_right le]
    simpa [splitEntropy,show b + (a-b) = a by ring] using extra

/-- Rationally evaluable gate contribution to the lower bound in bits. -/
noncomputable def gateFloorBound {d n : ℕ} (g : Gate d n) (p : GateMass) : ℝ :=
  match g with
  | .leaf a _ _ => (p.1:ℝ)*(⌊Real.logb 2 (a:ℝ)⌋:ℤ)
  | .sum _ _ => 2*min (p.2.1:ℝ) p.2.2
  | .product _ _ => 0

/-- The lower certificate uses only integer coefficient-log floors, gate masses
and twice the smaller sum-slot mass. It bounds the true log mass in bits. -/
theorem entropy_floor_certificate {d n : ℕ} (c : Circuit d n) (f : Flow n) :
    (∑ i, gateFloorBound (gateAt c i) (f i)) ≤ logMass c f := by
  have lp := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [logMass,Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  cases h : gateAt c i with
  | leaf a ha b =>
    change ((f i).1:ℝ)*(⌊Real.logb 2 (a:ℝ)⌋:ℤ) ≤ ((f i).1:ℝ)*Real.log (a:ℝ)/Real.log 2
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (Int.floor_le _) (f i).1.coe_nonneg
  | sum j k => exact (le_div_iff₀ lp).mpr (split_lower (f i).2.1.coe_nonneg (f i).2.2.coe_nonneg)
  | product j k => simp [gateFloorBound,localLogMass]

/-! ## Exposed-face entropy and the leading coefficient -/

open Filter Topology Set MvPolynomial Matrix
open scoped Pointwise NNReal NNRat

section ExposedFace

private theorem compact_penalty {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {S : Set X} (compact : IsCompact S) {F G : X → ℝ} (hF : Continuous F) (hG : Continuous G)
    (nonneg : ∀ f ∈ S, 0 ≤ G f) (values : ℕ → ℝ) {K : ℝ} (lim : Tendsto values atTop (𝓝 K))
    (peaks : ∀ n : ℕ, IsGreatest ((fun f => F f - n * G f) '' S) (values n)) :
    IsGreatest (F '' {f ∈ S | G f = 0}) K := by
  choose f hf he using fun n => (peaks n).1
  obtain ⟨z,hz,φ,hφ,conv⟩ := compact.tendsto_subseq hf
  have fs := hF.continuousAt.tendsto.comp conv
  have gs := hG.continuousAt.tendsto.comp conv
  have val := lim.comp hφ.tendsto_atTop
  have inf : Tendsto (fun n : ℕ => (φ n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have diff : Tendsto (fun n => (F (f (φ n)) - values (φ n)) / (φ n : ℝ)) atTop (𝓝 0) :=
    (fs.sub val).div_atTop inf
  have gz : G z = 0 := by
    apply tendsto_nhds_unique gs (diff.congr' ?_)
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop 1] with n hn
    have pos : (φ n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    change (F (f (φ n)) - values (φ n)) / (φ n : ℝ) = G (f (φ n))
    rw [← he (φ n),div_eq_iff pos]
    ring
  have ub (x : X) (hx : x ∈ S) (gx : G x = 0) : F x ≤ K := by
    apply ge_of_tendsto' lim
    intro n
    have bound := (peaks n).2 ⟨x,hx,rfl⟩
    simpa [gx] using bound
  have lower : K ≤ F z := by
    apply le_of_tendsto_of_tendsto val fs
    exact Eventually.of_forall fun n => by
      change values (φ n) ≤ F (f (φ n))
      rw [← he (φ n)]
      exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (nonneg _ (hf _)))
  exact ⟨⟨z,⟨hz,gz⟩, lower.antisymm' (ub _ hz gz)⟩,fun _ ⟨x,⟨hx,gx⟩,eq⟩ => eq ▸ ub x hx gx⟩

private noncomputable def faceTerm {d : ℕ} (P : Poly d) (a : Vector d) (b : Exponent d) : ℝ :=
  ((P.coeff b : ℚ≥0) : ℝ) * ∏ i, a i ^ b i

/-- The actual coefficient of the exposed face at a positive prefactor: the expanded
source monomials of least directional weight, evaluated at that prefactor. -/
noncomputable def faceCoefficient {d n : ℕ} (c : Circuit d n) (root : Fin n) (a w : Vector d) : ℝ := by
  classical
  exact ∑ b ∈ (polynomials c root).support,
    if point b ⬝ᵥ w = order c w root then faceTerm (polynomials c root) a b else 0

private theorem normalized_expansion {d : ℕ} (P : Poly d) (a w : Vector d) (o t : ℝ) :
    Real.exp (t*o) * P.eval₂ (NNRat.castHom ℝ) (fun i => a i * Real.exp (-t*w i)) =
      ∑ b ∈ P.support, faceTerm P a b * Real.exp (-(t*(point b ⬝ᵥ w-o))) := by
  classical
  rw [MvPolynomial.eval₂_eq',Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have prod : (∏ i, Real.exp (-t*w i)^b i) = Real.exp (-t*(point b ⬝ᵥ w)) := by
    rw [dotProduct,Finset.mul_sum,Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [point]
    ring
  simp only [mul_pow,Finset.prod_mul_distrib,prod,faceTerm,NNRat.coe_castHom]
  calc Real.exp (t*o) * (((P.coeff b : ℚ≥0) : ℝ) * ((∏ i, a i ^ b i) * Real.exp (-t*(point b ⬝ᵥ w)))) =
      (((P.coeff b : ℚ≥0) : ℝ) * ∏ i, a i ^ b i) * (Real.exp (t*o) * Real.exp (-t*(point b ⬝ᵥ w))) := by ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

private theorem faceTerm_pos {d : ℕ} (P : Poly d) (a : Vector d) (ha : ∀ i, 0 < a i)
    {b : Exponent d} (hb : b ∈ P.support) : 0 < faceTerm P a b := by
  have pos : 0 < P.coeff b := pos_iff_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hb)
  unfold faceTerm
  exact mul_pos (by exact_mod_cast pos) (Finset.prod_pos fun i _ => pow_pos (ha i) _)

/-- Along x_i = a_i exp(-t w_i), the normalized polynomial converges to the strictly
positive exposed-face coefficient. The direction can have entries of either sign. -/
theorem exposed_coefficient_limit {d n : ℕ} (c : Circuit d n) (root : Fin n) (a w : Vector d)
    (ha : ∀ i, 0 < a i) :
    0 < faceCoefficient c root a w ∧
      Tendsto (fun t : ℝ => Real.exp (t*order c w root) *
        (polynomials c root).eval₂ (NNRat.castHom ℝ) (fun i => a i * Real.exp (-t*w i)))
        atTop (𝓝 (faceCoefficient c root a w)) := by
  classical
  let P := polynomials c root
  let o := order c w root
  have smallest := directional_order c w root
  obtain ⟨_,⟨b,hb,rfl⟩,hit⟩ := smallest.1
  have bound (e : Exponent d) (he : e ∈ P.support) : o ≤ point e ⬝ᵥ w :=
    smallest.2 ⟨_,⟨e,he,rfl⟩,rfl⟩
  constructor
  · apply Finset.sum_pos'
    · intro e he
      split_ifs <;> first | exact (faceTerm_pos P a ha he).le | exact le_rfl
    · exact ⟨b,hb,by simpa only [hit,if_true] using faceTerm_pos P a ha hb⟩
  · simp only [normalized_expansion,faceCoefficient]
    apply tendsto_finset_sum
    intro e he
    change Tendsto (fun t : ℝ => faceTerm P a e * Real.exp (-(t*(point e ⬝ᵥ w - o)))) atTop
      (𝓝 (if point e ⬝ᵥ w = o then faceTerm P a e else 0))
    by_cases h : point e ⬝ᵥ w = o
    · simp only [h,o,sub_self,mul_zero,neg_zero,Real.exp_zero,mul_one,if_true]
      exact tendsto_const_nhds
    · have gap : 0 < point e ⬝ᵥ w - o := sub_pos.mpr (lt_of_le_of_ne (bound e he) (Ne.symm h))
      have van := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const gap)
      simpa only [h,if_false,mul_zero,Function.comp_apply,id_eq] using
        ((tendsto_const_nhds (x := faceTerm P a e)).mul van)

private theorem face_log_input {d : ℕ} (a w v : Vector d) (ha : ∀ i, 0 < a i) (t : ℝ) :
    v ⬝ᵥ (fun i => Real.logb 2 (a i * Real.exp (-t*w i))) =
      v ⬝ᵥ (fun i => Real.logb 2 (a i)) - t/Real.log 2 * (v ⬝ᵥ w) := by
  have entry (i : Fin d) : Real.logb 2 (a i * Real.exp (-t*w i)) =
      Real.logb 2 (a i) - t / Real.log 2 * w i := by
    rw [Real.logb_mul (ha i).ne' (Real.exp_pos _).ne']
    unfold Real.logb
    rw [Real.log_exp]
    ring
  simp only [dotProduct,entry,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem face_eval_pos {d n : ℕ} (c : Circuit d n) (root : Fin n) (a : Vector d)
    (ha : ∀ i, 0 < a i) : 0 < (polynomials c root).eval₂ (NNRat.castHom ℝ) a := by
  obtain ⟨_,⟨b,hb,rfl⟩,_⟩ := (directional_order c (0 : Vector d) root).1
  rw [MvPolynomial.eval₂_eq']
  exact Finset.sum_pos (fun e he => faceTerm_pos _ a ha he) ⟨b,hb⟩

/-- On the manuscript's base-two ray the difference from the leading linear log term
converges to the logarithm in bits of the exposed coefficient. -/
theorem binary_face_intercept {d n : ℕ} (c : Circuit d n) (root : Fin n) (a w : Vector d)
    (ha : ∀ i, 0 < a i) :
    Tendsto (fun τ : ℝ =>
      Real.logb 2 ((polynomials c root).eval₂ (NNRat.castHom ℝ)
        (fun i => a i * (2:ℝ) ^ (-(τ*w i)))) + τ*order c w root)
      atTop (𝓝 (Real.logb 2 (faceCoefficient c root a w))) := by
  have lc := exposed_coefficient_limit c root a w ha
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have changeTime : Tendsto (fun τ : ℝ => τ*Real.log 2) atTop atTop := tendsto_id.atTop_mul_const lp
  have result := ((Real.continuousAt_logb (b:=2) lc.1.ne').tendsto.comp lc.2).comp changeTime
  apply result.congr
  intro τ
  have input (i : Fin d) : (2:ℝ) ^ (-(τ*w i)) = Real.exp (-(τ*Real.log 2)*w i) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    ring
  change Real.logb 2 (Real.exp (τ*Real.log 2*order c w root) * _) = _
  simp only [input]
  rw [Real.logb_mul (Real.exp_pos _).ne' (face_eval_pos c root _ (fun i => mul_pos (ha i) (Real.exp_pos _))).ne']
  simp only [Real.logb,Real.log_exp]
  field_simp [lp.ne']
  ring

/-- The logarithm in bits of the true exposed-face coefficient is the attained maximum
of log mass plus the prefactor score, restricted to actual flows of least directional weight. -/
theorem exposed_face_entropy {d n : ℕ} (c : Circuit d n) (root : Fin n) (a w : Vector d)
    (ha : ∀ i, 0 < a i) :
    IsGreatest ((fun f => logMass c f + flowPoint c f ⬝ᵥ (fun i => Real.logb 2 (a i))) ''
      {f ∈ feasible c (Pi.single root 1) | flowPoint c f ⬝ᵥ w = order c w root})
      (Real.logb 2 (faceCoefficient c root a w)) := by
  classical
  let S := feasible c (Pi.single root 1)
  let o := order c w root
  let x (t : ℝ) (i : Fin d) := a i * Real.exp (-t*w i)
  let P := polynomials c root
  let F (f : Flow n) := logMass c f + flowPoint c f ⬝ᵥ (fun i => Real.logb 2 (a i))
  let G (f : Flow n) := (flowPoint c f ⬝ᵥ w - o)/Real.log 2
  let H (t : ℝ) := Real.logb 2 (Real.exp (t*o) * P.eval₂ (NNRat.castHom ℝ) (x t))
  have lx : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have pos (t : ℝ) (i : Fin d) : 0 < x t i := mul_pos (ha i) (Real.exp_pos _)
  have evpos (t : ℝ) : 0 < P.eval₂ (NNRat.castHom ℝ) (x t) := face_eval_pos c root _ (pos t)
  have shift (t : ℝ) : H t = Real.logb 2 (P.eval₂ (NNRat.castHom ℝ) (x t)) + t*o/Real.log 2 := by
    dsimp only [H]
    rw [Real.logb_mul (Real.exp_pos _).ne' (evpos t).ne']
    simp only [Real.logb,Real.log_exp,add_comm]
  have adjust (t : ℝ) (f : Flow n) : F f-t*G f =
      (logMass c f + flowPoint c f ⬝ᵥ (fun i => Real.logb 2 (x t i))) + t*o/Real.log 2 := by
    dsimp only [F,G,x]
    rw [face_log_input a w _ ha t]
    ring
  have cont : Continuous (flowPoint c) := by unfold flowPoint; fun_prop
  have cdot (y : Vector d) : Continuous (fun f => flowPoint c f ⬝ᵥ y) := by
    unfold dotProduct
    exact continuous_finset_sum _ (fun i _ => ((continuous_apply i).comp cont).mul continuous_const)
  have cF : Continuous F := (continuous_logMass c).add (cdot _)
  have cG : Continuous G := (cdot w).sub continuous_const |>.div_const _
  have nonneg (f : Flow n) (hf : f ∈ S) : 0 ≤ G f := by
    have proj : flowPoint c f ∈ projected c (Pi.single root 1) := by
      rw [← explicit_projection]
      exact ⟨f,hf,rfl⟩
    exact div_nonneg (sub_nonneg.mpr ((flow_duality c root w).1.2 ⟨_,proj,rfl⟩)) lx.le
  have polyLimit := exposed_coefficient_limit c root a w ha
  have lim : Tendsto (fun k : ℕ => H k) atTop (𝓝 (Real.logb 2 (faceCoefficient c root a w))) :=
    ((Real.continuousAt_logb polyLimit.1.ne').tendsto.comp polyLimit.2).comp tendsto_natCast_atTop_atTop
  have peaks (k : ℕ) : IsGreatest ((fun f => F f - k * G f) '' S) (H k) := by
    have all := entropy_variational c root (x k) (pos k)
    constructor
    · obtain ⟨f,hf,eq⟩ := all.1
      exact ⟨f,hf,(adjust k f).trans ((congrArg (· + (k:ℝ)*o/Real.log 2) eq).trans (shift k).symm)⟩
    · rintro _ ⟨f,hf,rfl⟩
      change F f - (k:ℝ)*G f ≤ H k
      rw [adjust,shift]
      exact add_le_add_right (all.2 ⟨f,hf,rfl⟩) _
  have best := compact_penalty (flow_compact c (Pi.single root 1)) cF cG nonneg _ lim peaks
  have same : {f ∈ S | G f = 0} = {f ∈ S | flowPoint c f ⬝ᵥ w = o} := by
    ext f
    simp only [G,Set.mem_setOf_eq,div_eq_zero_iff,sub_eq_zero,lx.ne',or_false]
  rw [same] at best
  exact best

end ExposedFace

end SpectralCertificates.OccurrenceFlow
