module

public import SierksmaSevenPoints.Defs
import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic.FunProp

@[expose] public section

namespace SierksmaSevenPoints

open Set

private abbrev Weights (A : Finset (Fin 7)) :=
  {w : A → ℝ // (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

private theorem compactWeights (A : Finset (Fin 7)) : CompactSpace (Weights A) := by
  let S : Set (A → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hs : IsClosed S := by
    have he : S = (⋂ i : A, {w : A → ℝ | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1} := by
      ext w; simp [S]
    rw [he]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  apply isCompact_iff_compactSpace.mp
  apply IsCompact.of_isClosed_subset isCompact_Icc hs
  change S ⊆ Set.Icc 0 1
  intro w hw
  refine ⟨hw.1, fun i => ?_⟩
  calc
    w i ≤ ∑ j, w j := Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
    _ = 1 := hw.2

private def bary (x : Fin 7 → Point) {A : Finset (Fin 7)} (w : Weights A) : Point :=
  ∑ i : A, w.1 i • x i

private theorem hull_iff (A : Finset (Fin 7)) (x : Fin 7 → Point) (q : Point) :
    q ∈ convexHull ℝ (x '' (A : Set (Fin 7))) ↔ ∃ w : Weights A, bary x w = q := by
  classical
  rw [Set.image_eq_range, convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨s, w, hpos, hone, heq⟩
    let v : A → ℝ := fun i => if i ∈ s then w i else 0
    have ha : A.attach ∩ s = s := Finset.inter_eq_right.mpr (fun i _ => Finset.mem_attach A i)
    have hv : ∑ i, v i = 1 := by simpa [v, ha] using hone
    refine ⟨⟨v, fun i => by dsimp [v]; split_ifs with h; exact hpos i h; exact le_rfl, hv⟩, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hone] at heq
    simpa [bary, v, ite_smul, ha] using heq
  · rintro ⟨w, rfl⟩
    exact ⟨Finset.univ, w.1, fun i _ => w.2.1 i, w.2.2, by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ w.2.2]; rfl⟩

/-- The configurations admitting a fixed labelled Tverberg partition form a closed set. -/
theorem isClosed_tverbergPartition (P : Finset (Finset (Fin 7))) :
    IsClosed {x | IsTverbergPartition x P} := by
  classical
  by_cases h : IsThreePartition P
  · have hp : P.Nonempty := Finset.card_pos.mp (by rw [h.1]; decide)
    let A₀ : P := ⟨hp.choose, hp.choose_spec⟩
    let W := (A : P) → Weights A.val
    let (A : P) : CompactSpace (Weights A.val) := compactWeights _
    let C : Set ((Fin 7 → Point) × W) :=
      ⋂ A : P, {z | bary z.1 (z.2 A) = bary z.1 (z.2 A₀)}
    have cont (A : P) : Continuous (fun z : (Fin 7 → Point) × W => bary z.1 (z.2 A)) := by
      unfold bary
      apply continuous_finsetSum
      intro i _
      apply Continuous.smul (f := fun z : (Fin 7 → Point) × W => (z.2 A).val i)
        (g := fun z : (Fin 7 → Point) × W => z.1 i.val)
      · exact (continuous_apply _).comp (continuous_subtype_val.comp ((continuous_apply _).comp continuous_snd))
      · exact (continuous_apply _).comp continuous_fst
    have hc : IsClosed C := by
      apply isClosed_iInter
      intro A
      exact isClosed_eq (cont A) (cont A₀)
    convert isClosedMap_fst_of_compactSpace C hc using 1
    ext x
    constructor
    · rintro ⟨_, q, hq⟩
      choose w hw using fun A : P => (hull_iff _ x q).mp (hq A.1 A.2)
      exact ⟨(x, w), Set.mem_iInter.mpr (fun A => (hw A).trans (hw A₀).symm), rfl⟩
    · rintro ⟨⟨y,w⟩, hw, rfl⟩
      exact ⟨h, bary y (w A₀), fun A hA =>
        (hull_iff _ y _).mpr ⟨w ⟨A,hA⟩, Set.mem_iInter.mp hw ⟨A,hA⟩⟩⟩
  · simp [IsTverbergPartition, h]

/-- A fixed lower bound on the number of partitions persists under limits. -/
theorem isClosed_partitionCount (n : ℕ) : IsClosed {x | n ≤ (tverbergPartitions x).card} := by
  classical
  let T := {F : Finset (Finset (Finset (Fin 7))) // F.card = n}
  have h : {x | n ≤ (tverbergPartitions x).card} =
      ⋃ F : T, ⋂ P : F.val, {x | IsTverbergPartition x P.val} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · intro hx
      obtain ⟨F,hF,hcard⟩ := Finset.exists_subset_card_eq hx
      exact ⟨⟨F,hcard⟩, fun P => (Finset.mem_filter.mp (hF P.2)).2⟩
    · rintro ⟨F,hF⟩
      rw [← F.property]
      exact Finset.card_le_card (fun P hP => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hF ⟨P,hP⟩⟩)
  rw [h]
  exact isClosed_iUnion_of_finite fun _ => isClosed_iInter fun _ => isClosed_tverbergPartition _

end SierksmaSevenPoints

