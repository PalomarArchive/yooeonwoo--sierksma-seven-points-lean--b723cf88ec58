module

public import SierksmaSevenPoints.Cases.Exhaustion

@[expose] public section

namespace SierksmaSevenPoints

/-- The closed counting bound follows from the sign cases after radial reindexing. -/
theorem lower_bound_proved (x : Fin 7 → Point) : 4 ≤ (tverbergPartitions x).card := by
  apply of_generic_bound _ x
  intro y hy
  obtain ⟨e, he⟩ := normalize hy
  exact (Cases.radial_bound (hy.comp e) he).trans (count_comp_le y e)

end SierksmaSevenPoints

