import Mathlib

/-!
Two-terminal source response algebra. The graph-subset interpretation and
independent enumeration are in math/REFLECTION_SCHUR.md and
tests/verify_two_terminal.py. These declarations prove the interface algebra,
not yet the complete graph-source-to-interface theorem.
-/
namespace SpectralCertificates.TwoTerminal

variable {R : Type*} [CommSemiring R]

@[ext]
structure Boundary (R : Type*) [CommSemiring R] where
  connected : R
  separated : R

def edge (v : R) : Boundary R := ⟨v, 1⟩

def series (q : R) (a b : Boundary R) : Boundary R :=
  ⟨a.connected * b.connected,
   a.connected * b.separated + a.separated * b.connected +
     q * a.separated * b.separated⟩

def parallel (a b : Boundary R) : Boundary R :=
  ⟨a.connected * b.connected + a.connected * b.separated +
     a.separated * b.connected, a.separated * b.separated⟩

def fullPartition (q : R) (a : Boundary R) : R :=
  q * a.connected + q*q*a.separated

def seriesChart (q : R) (a : Boundary R) : R × R :=
  (a.connected, a.connected + q*a.separated)

def parallelChart (a : Boundary R) : R × R :=
  (a.separated, a.connected + a.separated)

def seriesUnit : Boundary R := ⟨1, 0⟩
def parallelUnit : Boundary R := ⟨0, 1⟩

theorem series_associative (q : R) (a b c : Boundary R) :
    series q (series q a b) c = series q a (series q b c) := by
  ext <;> dsimp [series] <;> ring

theorem parallel_associative (a b c : Boundary R) :
    parallel (parallel a b) c = parallel a (parallel b c) := by
  ext <;> dsimp [parallel] <;> ring

theorem parallel_commutative (a b : Boundary R) :
    parallel a b = parallel b a := by
  ext <;> dsimp [parallel] <;> ring

theorem series_unit_left (q : R) (a : Boundary R) :
    series q (seriesUnit (R := R)) a = a := by
  ext <;> simp [series, seriesUnit]

theorem series_unit_right (q : R) (a : Boundary R) :
    series q a (seriesUnit (R := R)) = a := by
  ext <;> simp [series, seriesUnit]

theorem parallel_unit_left (a : Boundary R) :
    parallel (parallelUnit (R := R)) a = a := by
  ext <;> simp [parallel, parallelUnit]

theorem parallel_unit_right (a : Boundary R) :
    parallel a (parallelUnit (R := R)) = a := by
  ext <;> simp [parallel, parallelUnit]

theorem seriesChart_mul (q : R) (a b : Boundary R) :
    seriesChart q (series q a b) =
      (a.connected * b.connected,
       (a.connected + q*a.separated) * (b.connected + q*b.separated)) := by
  apply Prod.ext
  · rfl
  · dsimp [seriesChart, series]
    ring

theorem parallelChart_mul (a b : Boundary R) :
    parallelChart (parallel a b) =
      (a.separated * b.separated,
       (a.connected + a.separated) * (b.connected + b.separated)) := by
  apply Prod.ext
  · rfl
  · dsimp [parallelChart, parallel]
    ring

theorem series_partition_crossmultiply (q : R) (a b : Boundary R) :
    q * fullPartition q (series q a b) =
      fullPartition q a * fullPartition q b := by
  dsimp [fullPartition, series]
  ring

def fixedSame (a : Boundary R) : R := a.connected + a.separated
def fixedDifferent (a : Boundary R) : R := a.separated

theorem fixedSame_parallel_mul (a b : Boundary R) :
    fixedSame (parallel a b) = fixedSame a * fixedSame b := by
  dsimp [fixedSame, parallel]
  ring

theorem fixedDifferent_parallel_mul (a b : Boundary R) :
    fixedDifferent (parallel a b) = fixedDifferent a * fixedDifferent b := by
  rfl

theorem fixedSame_series_convolution (a b : Boundary R) :
    fixedSame (series (2 : R) a b) =
      fixedSame a * fixedSame b + fixedDifferent a * fixedDifferent b := by
  dsimp [fixedSame, fixedDifferent, series]
  ring

theorem fixedDifferent_series_convolution (a b : Boundary R) :
    fixedDifferent (series (2 : R) a b) =
      fixedSame a * fixedDifferent b + fixedDifferent a * fixedSame b := by
  dsimp [fixedSame, fixedDifferent, series]
  ring

section ContextFaithfulness
variable {K : Type*} [CommRing K]

theorem connected_parallel_edge (a : Boundary K) (v : K) :
    (parallel a (edge v)).connected =
      a.connected + v * (a.connected + a.separated) := by
  dsimp [parallel, edge]
  ring

theorem two_probe_complete (a b : Boundary K)
    (h1 : (parallel a (edge (1 : K))).connected =
          (parallel b (edge (1 : K))).connected)
    (h2 : (parallel a (edge (2 : K))).connected =
          (parallel b (edge (2 : K))).connected) : a = b := by
  have hc : a.connected = b.connected := by
    rw [connected_parallel_edge, connected_parallel_edge] at h1 h2
    linear_combination 2*h1 - h2
  have hd : a.separated = b.separated := by
    rw [connected_parallel_edge, connected_parallel_edge] at h1 h2
    linear_combination 2*h2 - 3*h1
  exact Boundary.ext hc hd

end ContextFaithfulness

@[ext]
structure TreePort (R : Type*) [CommSemiring R] where
  tree : R
  forest : R

def treeSeries (a b : TreePort R) : TreePort R :=
  ⟨a.tree * b.tree, a.tree*b.forest + a.forest*b.tree⟩

def treeParallel (a b : TreePort R) : TreePort R :=
  ⟨a.tree*b.forest + a.forest*b.tree, a.forest*b.forest⟩

def treeDual (a : TreePort R) : TreePort R := ⟨a.forest, a.tree⟩

theorem treeDual_series_parallel (a b : TreePort R) :
    treeDual (treeSeries a b) = treeParallel (treeDual a) (treeDual b) := by
  ext <;> dsimp [treeDual, treeSeries, treeParallel] <;> ring

theorem treeDual_parallel_series (a b : TreePort R) :
    treeDual (treeParallel a b) = treeSeries (treeDual a) (treeDual b) := by
  ext <;> dsimp [treeDual, treeSeries, treeParallel] <;> ring

section TreeContext
variable {K : Type*} [CommRing K]

def attachPath (a : TreePort K) (length : K) : K :=
  (treeParallel a ⟨1, length⟩).tree

theorem path_response (a : TreePort K) (length : K) :
    attachPath a length = length*a.tree + a.forest := by
  dsimp [attachPath, treeParallel]
  ring

theorem tree_two_probe_complete (a b : TreePort K)
    (h1 : attachPath a (1 : K) = attachPath b (1 : K))
    (h2 : attachPath a (2 : K) = attachPath b (2 : K)) : a = b := by
  have ht : a.tree = b.tree := by
    rw [path_response, path_response] at h1 h2
    linear_combination h2 - h1
  have hf : a.forest = b.forest := by
    rw [path_response, path_response] at h1 h2
    linear_combination 2*h1 - h2
  exact TreePort.ext ht hf

end TreeContext
end SpectralCertificates.TwoTerminal
