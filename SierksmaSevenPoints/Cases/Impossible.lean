module

public import SierksmaSevenPoints.Cases.Symmetry

@[expose] public section

namespace SierksmaSevenPoints.Cases

theorem impossible012true {v0 v1 v2 v3 v4 : Point}
    (h123 : Sgn true (area v1 v2 v3)) (h014 : Sgn true (area v0 v1 v4)) (h124 : Sgn false (area v1 v2 v4)) (h013 : Sgn true (area v0 v1 v3)) (h134 : Sgn true (area v1 v3 v4)) (h012 : Sgn true (area v0 v1 v2)) : False := by
  have he : -((area v1 v2 v3) * (area v0 v1 v4)) + ((area v1 v2 v4) * (area v0 v1 v3)) + -((area v1 v3 v4) * (area v0 v1 v2)) = 0 := by unfold area; ring
  have p0 := sign_mul h123 h014
  change 0 < (area v1 v2 v3) * (area v0 v1 v4) at p0
  have p1 := sign_mul h124 h013
  change (area v1 v2 v4) * (area v0 v1 v3) < 0 at p1
  have p2 := sign_mul h134 h012
  change 0 < (area v1 v3 v4) * (area v0 v1 v2) at p2
  linarith only [he, p0, p1, p2]

theorem impossible012false {v0 v1 v2 v3 v4 : Point}
    (h123 : Sgn false (area v1 v2 v3)) (h014 : Sgn true (area v0 v1 v4)) (h124 : Sgn true (area v1 v2 v4)) (h013 : Sgn true (area v0 v1 v3)) (h134 : Sgn false (area v1 v3 v4)) (h012 : Sgn true (area v0 v1 v2)) : False := by
  have he : -((area v1 v2 v3) * (area v0 v1 v4)) + ((area v1 v2 v4) * (area v0 v1 v3)) + -((area v1 v3 v4) * (area v0 v1 v2)) = 0 := by unfold area; ring
  have p0 := sign_mul h123 h014
  change (area v1 v2 v3) * (area v0 v1 v4) < 0 at p0
  have p1 := sign_mul h124 h013
  change 0 < (area v1 v2 v4) * (area v0 v1 v3) at p1
  have p2 := sign_mul h134 h012
  change (area v1 v3 v4) * (area v0 v1 v2) < 0 at p2
  linarith only [he, p0, p1, p2]

theorem impossible013true {v0 v1 v2 v3 v4 : Point}
    (h123 : Sgn true (area v1 v2 v3)) (h024 : Sgn true (area v0 v2 v4)) (h124 : Sgn false (area v1 v2 v4)) (h023 : Sgn true (area v0 v2 v3)) (h234 : Sgn true (area v2 v3 v4)) (h012 : Sgn true (area v0 v1 v2)) : False := by
  have he : -((area v1 v2 v3) * (area v0 v2 v4)) + ((area v1 v2 v4) * (area v0 v2 v3)) + -((area v2 v3 v4) * (area v0 v1 v2)) = 0 := by unfold area; ring
  have p0 := sign_mul h123 h024
  change 0 < (area v1 v2 v3) * (area v0 v2 v4) at p0
  have p1 := sign_mul h124 h023
  change (area v1 v2 v4) * (area v0 v2 v3) < 0 at p1
  have p2 := sign_mul h234 h012
  change 0 < (area v2 v3 v4) * (area v0 v1 v2) at p2
  linarith only [he, p0, p1, p2]

theorem impossible013false {v0 v1 v2 v3 v4 : Point}
    (h123 : Sgn false (area v1 v2 v3)) (h024 : Sgn true (area v0 v2 v4)) (h124 : Sgn true (area v1 v2 v4)) (h023 : Sgn true (area v0 v2 v3)) (h234 : Sgn false (area v2 v3 v4)) (h012 : Sgn true (area v0 v1 v2)) : False := by
  have he : -((area v1 v2 v3) * (area v0 v2 v4)) + ((area v1 v2 v4) * (area v0 v2 v3)) + -((area v2 v3 v4) * (area v0 v1 v2)) = 0 := by unfold area; ring
  have p0 := sign_mul h123 h024
  change (area v1 v2 v3) * (area v0 v2 v4) < 0 at p0
  have p1 := sign_mul h124 h023
  change 0 < (area v1 v2 v4) * (area v0 v2 v3) at p1
  have p2 := sign_mul h234 h012
  change (area v2 v3 v4) * (area v0 v1 v2) < 0 at p2
  linarith only [he, p0, p1, p2]

theorem impossible023true {v0 v1 v2 v3 v4 : Point}
    (h123 : Sgn true (area v1 v2 v3)) (h034 : Sgn true (area v0 v3 v4)) (h134 : Sgn false (area v1 v3 v4)) (h023 : Sgn true (area v0 v2 v3)) (h234 : Sgn true (area v2 v3 v4)) (h013 : Sgn true (area v0 v1 v3)) : False := by
  have he : -((area v1 v2 v3) * (area v0 v3 v4)) + ((area v1 v3 v4) * (area v0 v2 v3)) + -((area v2 v3 v4) * (area v0 v1 v3)) = 0 := by unfold area; ring
  have p0 := sign_mul h123 h034
  change 0 < (area v1 v2 v3) * (area v0 v3 v4) at p0
  have p1 := sign_mul h134 h023
  change (area v1 v3 v4) * (area v0 v2 v3) < 0 at p1
  have p2 := sign_mul h234 h013
  change 0 < (area v2 v3 v4) * (area v0 v1 v3) at p2
  linarith only [he, p0, p1, p2]

theorem impossible023false {v0 v1 v2 v3 v4 : Point}
    (h123 : Sgn false (area v1 v2 v3)) (h034 : Sgn true (area v0 v3 v4)) (h134 : Sgn true (area v1 v3 v4)) (h023 : Sgn true (area v0 v2 v3)) (h234 : Sgn false (area v2 v3 v4)) (h013 : Sgn true (area v0 v1 v3)) : False := by
  have he : -((area v1 v2 v3) * (area v0 v3 v4)) + ((area v1 v3 v4) * (area v0 v2 v3)) + -((area v2 v3 v4) * (area v0 v1 v3)) = 0 := by unfold area; ring
  have p0 := sign_mul h123 h034
  change (area v1 v2 v3) * (area v0 v3 v4) < 0 at p0
  have p1 := sign_mul h134 h023
  change 0 < (area v1 v3 v4) * (area v0 v2 v3) at p1
  have p2 := sign_mul h234 h013
  change (area v2 v3 v4) * (area v0 v1 v3) < 0 at p2
  linarith only [he, p0, p1, p2]

theorem impossible123true {v0 v1 v2 v3 v4 : Point}
    (h124 : Sgn true (area v1 v2 v4)) (h034 : Sgn true (area v0 v3 v4)) (h134 : Sgn false (area v1 v3 v4)) (h024 : Sgn true (area v0 v2 v4)) (h234 : Sgn true (area v2 v3 v4)) (h014 : Sgn true (area v0 v1 v4)) : False := by
  have he : -((area v1 v2 v4) * (area v0 v3 v4)) + ((area v1 v3 v4) * (area v0 v2 v4)) + -((area v2 v3 v4) * (area v0 v1 v4)) = 0 := by unfold area; ring
  have p0 := sign_mul h124 h034
  change 0 < (area v1 v2 v4) * (area v0 v3 v4) at p0
  have p1 := sign_mul h134 h024
  change (area v1 v3 v4) * (area v0 v2 v4) < 0 at p1
  have p2 := sign_mul h234 h014
  change 0 < (area v2 v3 v4) * (area v0 v1 v4) at p2
  linarith only [he, p0, p1, p2]

theorem impossible123false {v0 v1 v2 v3 v4 : Point}
    (h124 : Sgn false (area v1 v2 v4)) (h034 : Sgn true (area v0 v3 v4)) (h134 : Sgn true (area v1 v3 v4)) (h024 : Sgn true (area v0 v2 v4)) (h234 : Sgn false (area v2 v3 v4)) (h014 : Sgn true (area v0 v1 v4)) : False := by
  have he : -((area v1 v2 v4) * (area v0 v3 v4)) + ((area v1 v3 v4) * (area v0 v2 v4)) + -((area v2 v3 v4) * (area v0 v1 v4)) = 0 := by unfold area; ring
  have p0 := sign_mul h124 h034
  change (area v1 v2 v4) * (area v0 v3 v4) < 0 at p0
  have p1 := sign_mul h134 h024
  change 0 < (area v1 v3 v4) * (area v0 v2 v4) at p1
  have p2 := sign_mul h234 h014
  change (area v2 v3 v4) * (area v0 v1 v4) < 0 at p2
  linarith only [he, p0, p1, p2]

end SierksmaSevenPoints.Cases
