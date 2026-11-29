module

public import SierksmaSevenPoints.Cases.Symmetry
public import SierksmaSevenPoints.PartCheck

@[expose] public section

namespace SierksmaSevenPoints.Cases

theorem ws4016325 {x : Fin 7 → Point}
    (h146 : Sgn false (area (x 1) (x 4) (x 6)))
    (h046 : Sgn true (area (x 0) (x 4) (x 6)))
    (h014 : Sgn true (area (x 0) (x 1) (x 4)))
    (h245 : Sgn false (area (x 2) (x 4) (x 5)))
    (h345 : Sgn true (area (x 3) (x 4) (x 5)))
    (h234 : Sgn false (area (x 2) (x 3) (x 4))) : IsTverbergPartition x {{4}, {0,1,6}, {3,2,5}} :=
  singletonWitness x 4 0 1 6 3 2 5 (partCheck (by decide))
    (pa021 h146) (pa201 h046) h014 (pa021 h245) (pa201 h345) (pa102 h234)

theorem ws4025136 {x : Fin 7 → Point}
    (h245 : Sgn false (area (x 2) (x 4) (x 5)))
    (h045 : Sgn true (area (x 0) (x 4) (x 5)))
    (h024 : Sgn true (area (x 0) (x 2) (x 4)))
    (h346 : Sgn false (area (x 3) (x 4) (x 6)))
    (h146 : Sgn true (area (x 1) (x 4) (x 6)))
    (h134 : Sgn true (area (x 1) (x 3) (x 4))) : IsTverbergPartition x {{4}, {0,2,5}, {1,3,6}} :=
  singletonWitness x 4 0 2 5 1 3 6 (partCheck (by decide))
    (pa021 h245) (pa201 h045) h024 (pa021 h346) (pa201 h146) h134

theorem ws4025316 {x : Fin 7 → Point}
    (h245 : Sgn false (area (x 2) (x 4) (x 5)))
    (h045 : Sgn true (area (x 0) (x 4) (x 5)))
    (h024 : Sgn true (area (x 0) (x 2) (x 4)))
    (h146 : Sgn false (area (x 1) (x 4) (x 6)))
    (h346 : Sgn true (area (x 3) (x 4) (x 6)))
    (h134 : Sgn false (area (x 1) (x 3) (x 4))) : IsTverbergPartition x {{4}, {0,2,5}, {3,1,6}} :=
  singletonWitness x 4 0 2 5 3 1 6 (partCheck (by decide))
    (pa021 h245) (pa201 h045) h024 (pa021 h146) (pa201 h346) (pa102 h134)

theorem ws4026135 {x : Fin 7 → Point}
    (h246 : Sgn false (area (x 2) (x 4) (x 6)))
    (h046 : Sgn true (area (x 0) (x 4) (x 6)))
    (h024 : Sgn true (area (x 0) (x 2) (x 4)))
    (h345 : Sgn false (area (x 3) (x 4) (x 5)))
    (h145 : Sgn true (area (x 1) (x 4) (x 5)))
    (h134 : Sgn true (area (x 1) (x 3) (x 4))) : IsTverbergPartition x {{4}, {0,2,6}, {1,3,5}} :=
  singletonWitness x 4 0 2 6 1 3 5 (partCheck (by decide))
    (pa021 h246) (pa201 h046) h024 (pa021 h345) (pa201 h145) h134

theorem ws4026315 {x : Fin 7 → Point}
    (h246 : Sgn false (area (x 2) (x 4) (x 6)))
    (h046 : Sgn true (area (x 0) (x 4) (x 6)))
    (h024 : Sgn true (area (x 0) (x 2) (x 4)))
    (h145 : Sgn false (area (x 1) (x 4) (x 5)))
    (h345 : Sgn true (area (x 3) (x 4) (x 5)))
    (h134 : Sgn false (area (x 1) (x 3) (x 4))) : IsTverbergPartition x {{4}, {0,2,6}, {3,1,5}} :=
  singletonWitness x 4 0 2 6 3 1 5 (partCheck (by decide))
    (pa021 h246) (pa201 h046) h024 (pa021 h145) (pa201 h345) (pa102 h134)

theorem ws4035126 {x : Fin 7 → Point}
    (h345 : Sgn false (area (x 3) (x 4) (x 5)))
    (h045 : Sgn true (area (x 0) (x 4) (x 5)))
    (h034 : Sgn true (area (x 0) (x 3) (x 4)))
    (h246 : Sgn false (area (x 2) (x 4) (x 6)))
    (h146 : Sgn true (area (x 1) (x 4) (x 6)))
    (h124 : Sgn true (area (x 1) (x 2) (x 4))) : IsTverbergPartition x {{4}, {0,3,5}, {1,2,6}} :=
  singletonWitness x 4 0 3 5 1 2 6 (partCheck (by decide))
    (pa021 h345) (pa201 h045) h034 (pa021 h246) (pa201 h146) h124

theorem ws4035216 {x : Fin 7 → Point}
    (h345 : Sgn false (area (x 3) (x 4) (x 5)))
    (h045 : Sgn true (area (x 0) (x 4) (x 5)))
    (h034 : Sgn true (area (x 0) (x 3) (x 4)))
    (h146 : Sgn false (area (x 1) (x 4) (x 6)))
    (h246 : Sgn true (area (x 2) (x 4) (x 6)))
    (h124 : Sgn false (area (x 1) (x 2) (x 4))) : IsTverbergPartition x {{4}, {0,3,5}, {2,1,6}} :=
  singletonWitness x 4 0 3 5 2 1 6 (partCheck (by decide))
    (pa021 h345) (pa201 h045) h034 (pa021 h146) (pa201 h246) (pa102 h124)

theorem ws4036125 {x : Fin 7 → Point}
    (h346 : Sgn false (area (x 3) (x 4) (x 6)))
    (h046 : Sgn true (area (x 0) (x 4) (x 6)))
    (h034 : Sgn true (area (x 0) (x 3) (x 4)))
    (h245 : Sgn false (area (x 2) (x 4) (x 5)))
    (h145 : Sgn true (area (x 1) (x 4) (x 5)))
    (h124 : Sgn true (area (x 1) (x 2) (x 4))) : IsTverbergPartition x {{4}, {0,3,6}, {1,2,5}} :=
  singletonWitness x 4 0 3 6 1 2 5 (partCheck (by decide))
    (pa021 h346) (pa201 h046) h034 (pa021 h245) (pa201 h145) h124

theorem ws4036215 {x : Fin 7 → Point}
    (h346 : Sgn false (area (x 3) (x 4) (x 6)))
    (h046 : Sgn true (area (x 0) (x 4) (x 6)))
    (h034 : Sgn true (area (x 0) (x 3) (x 4)))
    (h145 : Sgn false (area (x 1) (x 4) (x 5)))
    (h245 : Sgn true (area (x 2) (x 4) (x 5)))
    (h124 : Sgn false (area (x 1) (x 2) (x 4))) : IsTverbergPartition x {{4}, {0,3,6}, {2,1,5}} :=
  singletonWitness x 4 0 3 6 2 1 5 (partCheck (by decide))
    (pa021 h346) (pa201 h046) h034 (pa021 h145) (pa201 h245) (pa102 h124)

end SierksmaSevenPoints.Cases
