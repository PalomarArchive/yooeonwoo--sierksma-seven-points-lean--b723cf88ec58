module

public import SierksmaSevenPoints.Defs

@[expose] public section

namespace SierksmaSevenPoints

/-- A finite test of the partition conditions for three named blocks. -/
theorem partCheck {A B C : Finset (Fin 7)}
    (h : ({A,B,C} : Finset _).card = 3 ∧ A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      ({A,B,C} : Finset _).biUnion id = Finset.univ) :
    IsThreePartition {A,B,C} := by
  obtain ⟨hn,ha,hb,hc,hab,hac,hbc,hu⟩ := h
  refine ⟨hn, ?_, ?_, hu⟩
  · intro X hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl <;> assumption
  · intro X hX Y hY hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY
    rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl <;>
      first | contradiction | assumption | exact hab.symm | exact hac.symm | exact hbc.symm

end SierksmaSevenPoints

