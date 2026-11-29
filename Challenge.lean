module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset

public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Sierksma's conjecture for seven points in the plane

The seven labels distinguish coincident points, and the three parts are unordered.
Pablo Soberón's arXiv:2604.18485 gives an elementary proof of Stephan Hell's bound.
-/

namespace SierksmaSevenPoints

/-- The real coordinate plane. -/
abbrev Point := Fin 2 → ℝ

/-- An unordered partition of the seven labels into three nonempty parts. -/
def IsThreePartition (P : Finset (Finset (Fin 7))) : Prop :=
  P.card = 3 ∧ (∀ A ∈ P, A.Nonempty) ∧
    (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧ P.biUnion id = Finset.univ

/-- A three-partition whose three convex hulls have a common point. -/
def IsTverbergPartition (x : Fin 7 → Point) (P : Finset (Finset (Fin 7))) : Prop :=
  IsThreePartition P ∧ ∃ q : Point, ∀ A ∈ P, q ∈ convexHull ℝ (x '' (A : Set (Fin 7)))

/-- All unordered Tverberg partitions of a labelled configuration. -/
noncomputable def tverbergPartitions (x : Fin 7 → Point) : Finset (Finset (Finset (Fin 7))) :=
  @Finset.filter _ (IsTverbergPartition x) (Classical.decPred _) Finset.univ

/-- Every planar configuration of seven labelled points has at least four Tverberg partitions. -/
theorem sierksma_seven_points (x : Fin 7 → Point) : 4 ≤ (tverbergPartitions x).card := by
  sorry

/-- In particular the bound holds for any seven-element set, indexed by its equivalence with `Fin 7`. -/
theorem sierksma_seven_points_set (X : Finset Point) (hX : X.card = 7) :
    4 ≤ (tverbergPartitions (fun i => ((Finset.equivFinOfCardEq hX).symm i).val)).card := by
  sorry

end SierksmaSevenPoints

