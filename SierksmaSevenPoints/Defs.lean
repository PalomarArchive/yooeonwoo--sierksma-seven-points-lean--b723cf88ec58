module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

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

end SierksmaSevenPoints

