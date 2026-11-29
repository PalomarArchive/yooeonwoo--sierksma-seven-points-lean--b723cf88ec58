module

public import SierksmaSevenPoints.Generic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

@[expose] public section

namespace SierksmaSevenPoints

open Function

/-- Relabelling a configuration carries distinct partitions to distinct partitions. -/
theorem count_comp_le (x : Fin 7 → Point) (e : Equiv.Perm (Fin 7)) :
    (tverbergPartitions (x ∘ e)).card ≤ (tverbergPartitions x).card := by
  classical
  let g := e.finsetCongr
  let f := g.finsetCongr
  rw [← Finset.card_map f.toEmbedding]
  apply Finset.card_le_card
  intro T hT
  obtain ⟨P,hP,rfl⟩ := Finset.mem_map.mp hT
  obtain ⟨⟨hn,ha,hd,hu⟩, q, hq⟩ := (Finset.mem_filter.mp hP).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ⟨?_, ?_, ?_, ?_⟩, q, ?_⟩
  · simpa [f, Equiv.finsetCongr_apply] using hn
  · intro A hA
    obtain ⟨B,hB,rfl⟩ := Finset.mem_map.mp hA
    exact (ha B hB).map
  · intro A hA B hB hAB
    obtain ⟨C,hC,rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨D,hD,rfl⟩ := Finset.mem_map.mp hB
    exact (Finset.disjoint_map _).mpr (hd C hC D hD (fun h => hAB (congrArg g h)))
  · apply Finset.eq_univ_of_forall
    intro i
    have hi : e.symm i ∈ P.biUnion id := hu ▸ Finset.mem_univ _
    obtain ⟨C,hC,hCi⟩ := Finset.mem_biUnion.mp hi
    exact Finset.mem_biUnion.mpr ⟨g C, Finset.mem_map_of_mem _ hC,
      Finset.mem_map.mpr ⟨_, hCi, e.apply_symm_apply i⟩⟩
  · intro A hA
    obtain ⟨C,hC,rfl⟩ := Finset.mem_map.mp hA
    convert hq C hC using 1
    simp [g, Equiv.finsetCongr_apply, Finset.coe_map, Set.image_image]

theorem Generic.coord_injective {x : Fin 7 → Point} (h : Generic x) :
    Injective (fun i => x i 0) := by
  intro i j he
  by_contra hij
  let p : Fin 7 → Fin 7 := ![i,j,i,i,i,i,i]
  have H := h 0 p ⟨(fun u _ => if u = i then 1 else 0), by simp [test, p, Ne.symm hij]⟩
  exact H (sub_eq_zero.mpr he)

theorem Generic.area_ne {x : Fin 7 → Point} (h : Generic x) {i j k : Fin 7}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : area (x i) (x j) (x k) ≠ 0 := by
  let p : Fin 7 → Fin 7 := ![i,j,k,i,i,i,i]
  let y : Fin 7 → Point := fun u => ![if u = j then 1 else 0, if u = k then 1 else 0]
  exact h 1 p ⟨y, by simp [y,p,test,area,hij,hik,hjk,hjk.symm]⟩

/-- After moving a leftmost vertex to label zero, its other six rays occur in positive order. -/
def RadialOrder (x : Fin 7 → Point) : Prop :=
  ∀ i j : Fin 7, 0 < i → i < j → 0 < area (x 0) (x i) (x j)

theorem normalize {x : Fin 7 → Point} (h : Generic x) :
    ∃ e : Equiv.Perm (Fin 7), RadialOrder (x ∘ e) := by
  classical
  let e₁ := Tuple.sort (fun i => x i 0)
  let y := x ∘ e₁
  have hy : Generic y := h.comp e₁
  have hs : StrictMono (fun i => y i 0) :=
    (Tuple.monotone_sort _).strictMono_of_injective (h.coord_injective.comp e₁.injective)
  let u (i : Fin 6) := y i.succ 0 - y 0 0
  let v (i : Fin 6) := y i.succ 1 - y 0 1
  have hu (i) : 0 < u i := sub_pos.mpr (hs (Fin.succ_pos i))
  let slope (i : Fin 6) := v i / u i
  have hi : Injective slope := by
    intro i j he
    by_contra hn
    have hz := hy.area_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm (Fin.succ_injective _ |>.ne hn)
    apply hz
    have he' := (div_eq_div_iff (hu i).ne' (hu j).ne').mp he
    change u i * v j - v i * u j = 0
    linarith
  let e₂ := Tuple.sort slope
  have hs₂ : StrictMono (slope ∘ e₂) :=
    (Tuple.monotone_sort _).strictMono_of_injective (hi.comp e₂.injective)
  let e₃ := ((finSuccEquiv 6).trans e₂.optionCongr).trans (finSuccEquiv 6).symm
  refine ⟨e₃.trans e₁, ?_⟩
  intro i j h₀ hij
  obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt h₀)
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt (h₀.trans hij))
  have hsl := hs₂ (Fin.succ_lt_succ_iff.mp hij)
  have hr := (div_lt_div_iff₀ (hu (e₂ i)) (hu (e₂ j))).mp hsl
  change 0 < area (y (e₃ 0)) (y (e₃ i.succ)) (y (e₃ j.succ))
  simp [e₃, Equiv.trans_apply, Equiv.optionCongr] 
  change 0 < u (e₂ i) * v (e₂ j) - v (e₂ i) * u (e₂ j)
  linarith

end SierksmaSevenPoints

