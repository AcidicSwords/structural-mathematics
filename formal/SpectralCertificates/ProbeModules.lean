import SpectralCertificates.Compression

/-! Rectangular operator modules for FI.05 and the direct orbit criterion of OC.03.
The span scalars `O` may be a valuation ring and the entries may lie in its field `K`.
All rows of a probe use the same operator. -/

namespace SpectralCertificates.Compression

variable {O K : Type*} [CommRing O] [CommRing K] [Algebra O K]
variable {a b c k : Type*} [Fintype a]

/-- The shared-probe relation on the underlying sets of two O-submodules. -/
abbrev ModuleProbeEquiv (k : Type*) (S T : Submodule O (Matrix a b K)) : Prop :=
  ProbeEquiv (k := k) (S : Set (Matrix a b K)) (T : Set (Matrix a b K))

/-- Compatible products with independent factors, followed by the O-linear span. -/
def spanProduct [Fintype b] (S : Submodule O (Matrix a b K)) (T : Submodule O (Matrix b c K)) :
    Submodule O (Matrix a c K) :=
  Submodule.span O (rawProd (S : Set (Matrix a b K)) (T : Set (Matrix b c K)))

/-- FI.05: the existential shared-probe definition is equality of linear images. -/
theorem probeEquiv_iff_map_eq (S T : Submodule O (Matrix a b K)) :
    ModuleProbeEquiv k S T ↔ ∀ X : Matrix k a K,
      S.map (mulLeftLinearMap b O X) = T.map (mulLeftLinearMap b O X) := by
  constructor
  · intro h X
    exact Submodule.ext (h X)
  · intro h X Y
    change Y ∈ S.map (mulLeftLinearMap b O X) ↔
      Y ∈ T.map (mulLeftLinearMap b O X)
    rw [h X]

/-- Equality of the probe images of two generating sets passes to their spans. -/
theorem probeEquiv_span (S T : Set (Matrix a b K)) (h : ProbeEquiv (k := k) S T) :
    ModuleProbeEquiv k (Submodule.span O S) (Submodule.span O T) := by
  apply (probeEquiv_iff_map_eq _ _).2
  intro X
  let f := mulLeftLinearMap b O X
  have hImage : f '' S = f '' T := Set.ext (h X)
  change (Submodule.span O S).map f = (Submodule.span O T).map f
  rw [Submodule.map_span, Submodule.map_span, hImage]

/-- FI.05 product congruence for rectangular O-submodules, in both directions. -/
theorem probeEquiv_spanProduct [Fintype b] [Fintype c] [Fintype k] (S S' : Submodule O (Matrix a b K))
    (T T' : Submodule O (Matrix b c K))
    (hS : ModuleProbeEquiv k S S') (hT : ModuleProbeEquiv k T T') :
    ModuleProbeEquiv k (spanProduct S T) (spanProduct S' T') :=
  probeEquiv_span _ _ (product_equiv _ _ _ _ hS hT)

/-- FI.05 sum congruence. The supremum of submodules is their module sum. -/
theorem probeEquiv_sup (S S' T T' : Submodule O (Matrix a b K))
    (hS : ModuleProbeEquiv k S S') (hT : ModuleProbeEquiv k T T') :
    ModuleProbeEquiv k (S ⊔ T) (S' ⊔ T') := by
  apply (probeEquiv_iff_map_eq _ _).2
  intro X
  rw [Submodule.map_sup, Submodule.map_sup, (probeEquiv_iff_map_eq _ _).1 hS X,
    (probeEquiv_iff_map_eq _ _).1 hT X]

/-- Congruence also holds for the sum indexed by any family of allowed contexts. -/
theorem probeEquiv_iSup {ι : Type*} (S T : ι → Submodule O (Matrix a b K))
    (h : ∀ i, ModuleProbeEquiv k (S i) (T i)) :
    ModuleProbeEquiv k (⨆ i, S i) (⨆ i, T i) := by
  apply (probeEquiv_iff_map_eq _ _).2
  intro X
  simpa only [Submodule.map_iSup] using
    iSup_congr (fun i => (probeEquiv_iff_map_eq _ _).1 (h i) X)

/-- FI.05 equation (5), as the intersection of inverse images of the probe images. -/
def probeHull (k : Type*) (S : Submodule O (Matrix a b K)) : Submodule O (Matrix a b K) :=
  ⨅ X : Matrix k a K, (S.map (mulLeftLinearMap b O X)).comap
    (mulLeftLinearMap b O X)

theorem mem_probeHull {S : Submodule O (Matrix a b K)} {A : Matrix a b K} :
    A ∈ probeHull k S ↔ ∀ X : Matrix k a K, ∃ B ∈ S, X * B = X * A := by
  simp only [probeHull, Submodule.mem_iInf, Submodule.mem_comap, Submodule.mem_map,
    mulLeftLinearMap_apply]

theorem le_probeHull (S : Submodule O (Matrix a b K)) : S ≤ probeHull k S :=
  fun A hA => mem_probeHull.mpr fun _ => ⟨A, hA, rfl⟩

/-- The hull has precisely the same images as the source. -/
theorem probeHull_equiv (S : Submodule O (Matrix a b K)) :
    ModuleProbeEquiv k (probeHull k S) S := by
  intro X Y
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact mem_probeHull.mp hA X
  · rintro ⟨A, hA, rfl⟩
    exact ⟨A, le_probeHull S hA, rfl⟩

/-- Every module with the same probe images is contained in the hull. -/
theorem le_probeHull_of_equiv {S T : Submodule O (Matrix a b K)}
    (h : ModuleProbeEquiv k T S) : T ≤ probeHull k S := by
  intro A hA
  exact mem_probeHull.mpr fun X => (h X (X * A)).1 ⟨A, hA, rfl⟩

theorem probeHull_idem (S : Submodule O (Matrix a b K)) :
    probeHull k (probeHull k S) = probeHull k S := by
  apply Submodule.ext
  intro A
  exact mem_probeHull.trans ((forall_congr' fun X => probeHull_equiv S X (X * A)).trans
    mem_probeHull.symm)

/-- FI.05 boundary: an empty row index cannot bound entries. Even the zero
source has the full hull because all observable matrices have zero rows. -/
theorem probeHull_zeroRows (S : Submodule O (Matrix a b K)) : probeHull (Fin 0) S = ⊤ := by
  apply top_unique
  intro A _
  apply mem_probeHull.mpr
  intro X
  refine ⟨0, S.zero_mem, ?_⟩
  ext i
  exact Fin.elim0 i

/-- Apply the matrix word in written product order to a rectangular seed on its right. -/
def wordReturn {ι : Type*} (T : ι → Matrix a a K) (B : Matrix a b K) :
    List ι → Matrix a b K
  | [] => B
  | i :: w => T i * wordReturn T B w

/-- OC.03 direct compilation. The candidate is spanned by actual tagged words.
Seed membership and one transition per letter in the hull suffice for every word. -/
theorem direct_context_of_words {ι : Type*} (T : ι → Matrix a a K) (B : Matrix a b K)
    (tags : Set (List ι)) (N : Submodule O (Matrix a b K))
    (hTags : N = Submodule.span O (wordReturn T B '' tags))
    (hSeed : B ∈ probeHull k N)
    (hStep : ∀ i A, A ∈ N → T i * A ∈ probeHull k N) :
    ModuleProbeEquiv k N (Submodule.span O (Set.range (wordReturn T B))) := by
  have hSource : N ≤ Submodule.span O (Set.range (wordReturn T B)) := by
    rw [hTags]
    exact Submodule.span_mono (Set.image_subset_range _ _)
  have hWord (w : List ι) : wordReturn T B w ∈ probeHull k N := by
    induction w with
    | nil => exact hSeed
    | cons i w ih =>
      apply mem_probeHull.mpr
      intro X
      obtain ⟨A, hA, hXA⟩ := mem_probeHull.mp ih (X * T i)
      obtain ⟨C, hC, hXC⟩ := mem_probeHull.mp (hStep i A hA) X
      exact ⟨C, hC, hXC.trans (by simpa only [wordReturn, Matrix.mul_assoc] using hXA)⟩
  have hAll : Submodule.span O (Set.range (wordReturn T B)) ≤ probeHull k N := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    exact hWord w
  intro X Y
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨A, hSource hA, rfl⟩
  · rintro ⟨A, hA, rfl⟩
    exact mem_probeHull.mp (hAll hA) X

end SpectralCertificates.Compression
