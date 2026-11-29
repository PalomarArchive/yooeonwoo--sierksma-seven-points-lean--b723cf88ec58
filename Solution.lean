module

public import SierksmaSevenPoints

public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace SierksmaSevenPoints

/-- Hell's bound for every planar configuration of seven labelled points, including repetitions. -/
theorem sierksma_seven_points (x : Fin 7 → Point) : 4 ≤ (tverbergPartitions x).card :=
  lower_bound_proved x

/-- In particular the bound holds for any seven-element set, indexed by its equivalence with `Fin 7`. -/
theorem sierksma_seven_points_set (X : Finset Point) (hX : X.card = 7) :
    4 ≤ (tverbergPartitions (fun i => ((Finset.equivFinOfCardEq hX).symm i).val)).card :=
  sierksma_seven_points _

end SierksmaSevenPoints

