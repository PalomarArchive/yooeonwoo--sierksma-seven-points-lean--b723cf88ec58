module

public import SierksmaSevenPoints.Cases.Symmetry
public import SierksmaSevenPoints.PartCheck

@[expose] public section

namespace SierksmaSevenPoints.Cases

theorem wc0314256 {x : Fin 7 → Point}
    (h014 : Sgn true (area (x 0) (x 1) (x 4)))
    (h134 : Sgn true (area (x 1) (x 3) (x 4)))
    (h013 : Sgn true (area (x 0) (x 1) (x 3)))
    (h034 : Sgn true (area (x 0) (x 3) (x 4)))
    (d031456 : Sgn true (bracket (x 0) (x 3) (x 1) (x 4) (x 5) (x 6)))
    (d031426 : Sgn false (bracket (x 0) (x 3) (x 1) (x 4) (x 2) (x 6)))
    (d031425 : Sgn true (bracket (x 0) (x 3) (x 1) (x 4) (x 2) (x 5))) : IsTverbergPartition x {{0,3}, {1,4}, {2,5,6}} :=
  crossingWitness x 0 3 1 4 2 5 6 (partCheck (by decide))
    (pa120 h014) (pa021 h134) (pa021 h013) h034 d031456 (pd012354 d031426) d031425

theorem wc0314526 {x : Fin 7 → Point}
    (h014 : Sgn true (area (x 0) (x 1) (x 4)))
    (h134 : Sgn true (area (x 1) (x 3) (x 4)))
    (h013 : Sgn true (area (x 0) (x 1) (x 3)))
    (h034 : Sgn true (area (x 0) (x 3) (x 4)))
    (d031426 : Sgn true (bracket (x 0) (x 3) (x 1) (x 4) (x 2) (x 6)))
    (d031456 : Sgn false (bracket (x 0) (x 3) (x 1) (x 4) (x 5) (x 6)))
    (d031425 : Sgn false (bracket (x 0) (x 3) (x 1) (x 4) (x 2) (x 5))) : IsTverbergPartition x {{0,3}, {1,4}, {5,2,6}} :=
  crossingWitness x 0 3 1 4 5 2 6 (partCheck (by decide))
    (pa120 h014) (pa021 h134) (pa021 h013) h034 d031426 (pd012354 d031456) (pd012354 d031425)

theorem wc0315246 {x : Fin 7 → Point}
    (h015 : Sgn true (area (x 0) (x 1) (x 5)))
    (h135 : Sgn true (area (x 1) (x 3) (x 5)))
    (h013 : Sgn true (area (x 0) (x 1) (x 3)))
    (h035 : Sgn true (area (x 0) (x 3) (x 5)))
    (d031546 : Sgn true (bracket (x 0) (x 3) (x 1) (x 5) (x 4) (x 6)))
    (d031526 : Sgn false (bracket (x 0) (x 3) (x 1) (x 5) (x 2) (x 6)))
    (d031524 : Sgn true (bracket (x 0) (x 3) (x 1) (x 5) (x 2) (x 4))) : IsTverbergPartition x {{0,3}, {1,5}, {2,4,6}} :=
  crossingWitness x 0 3 1 5 2 4 6 (partCheck (by decide))
    (pa120 h015) (pa021 h135) (pa021 h013) h035 d031546 (pd012354 d031526) d031524

theorem wc0315426 {x : Fin 7 → Point}
    (h015 : Sgn true (area (x 0) (x 1) (x 5)))
    (h135 : Sgn true (area (x 1) (x 3) (x 5)))
    (h013 : Sgn true (area (x 0) (x 1) (x 3)))
    (h035 : Sgn true (area (x 0) (x 3) (x 5)))
    (d031526 : Sgn true (bracket (x 0) (x 3) (x 1) (x 5) (x 2) (x 6)))
    (d031546 : Sgn false (bracket (x 0) (x 3) (x 1) (x 5) (x 4) (x 6)))
    (d031524 : Sgn false (bracket (x 0) (x 3) (x 1) (x 5) (x 2) (x 4))) : IsTverbergPartition x {{0,3}, {1,5}, {4,2,6}} :=
  crossingWitness x 0 3 1 5 4 2 6 (partCheck (by decide))
    (pa120 h015) (pa021 h135) (pa021 h013) h035 d031526 (pd012354 d031546) (pd012354 d031524)

theorem wc0316245 {x : Fin 7 → Point}
    (h016 : Sgn true (area (x 0) (x 1) (x 6)))
    (h136 : Sgn true (area (x 1) (x 3) (x 6)))
    (h013 : Sgn true (area (x 0) (x 1) (x 3)))
    (h036 : Sgn true (area (x 0) (x 3) (x 6)))
    (d031645 : Sgn true (bracket (x 0) (x 3) (x 1) (x 6) (x 4) (x 5)))
    (d031625 : Sgn false (bracket (x 0) (x 3) (x 1) (x 6) (x 2) (x 5)))
    (d031624 : Sgn true (bracket (x 0) (x 3) (x 1) (x 6) (x 2) (x 4))) : IsTverbergPartition x {{0,3}, {1,6}, {2,4,5}} :=
  crossingWitness x 0 3 1 6 2 4 5 (partCheck (by decide))
    (pa120 h016) (pa021 h136) (pa021 h013) h036 d031645 (pd012354 d031625) d031624

theorem wc0316425 {x : Fin 7 → Point}
    (h016 : Sgn true (area (x 0) (x 1) (x 6)))
    (h136 : Sgn true (area (x 1) (x 3) (x 6)))
    (h013 : Sgn true (area (x 0) (x 1) (x 3)))
    (h036 : Sgn true (area (x 0) (x 3) (x 6)))
    (d031625 : Sgn true (bracket (x 0) (x 3) (x 1) (x 6) (x 2) (x 5)))
    (d031645 : Sgn false (bracket (x 0) (x 3) (x 1) (x 6) (x 4) (x 5)))
    (d031624 : Sgn false (bracket (x 0) (x 3) (x 1) (x 6) (x 2) (x 4))) : IsTverbergPartition x {{0,3}, {1,6}, {4,2,5}} :=
  crossingWitness x 0 3 1 6 4 2 5 (partCheck (by decide))
    (pa120 h016) (pa021 h136) (pa021 h013) h036 d031625 (pd012354 d031645) (pd012354 d031624)

theorem wc0324156 {x : Fin 7 → Point}
    (h024 : Sgn true (area (x 0) (x 2) (x 4)))
    (h234 : Sgn true (area (x 2) (x 3) (x 4)))
    (h023 : Sgn true (area (x 0) (x 2) (x 3)))
    (h034 : Sgn true (area (x 0) (x 3) (x 4)))
    (d032456 : Sgn true (bracket (x 0) (x 3) (x 2) (x 4) (x 5) (x 6)))
    (d031624 : Sgn true (bracket (x 0) (x 3) (x 1) (x 6) (x 2) (x 4)))
    (d031524 : Sgn false (bracket (x 0) (x 3) (x 1) (x 5) (x 2) (x 4))) : IsTverbergPartition x {{0,3}, {2,4}, {1,5,6}} :=
  crossingWitness x 0 3 2 4 1 5 6 (partCheck (by decide))
    (pa120 h024) (pa021 h234) (pa021 h023) h034 d032456 (pd014532 d031624) (pd014523 d031524)

theorem wc0324516 {x : Fin 7 → Point}
    (h024 : Sgn true (area (x 0) (x 2) (x 4)))
    (h234 : Sgn true (area (x 2) (x 3) (x 4)))
    (h023 : Sgn true (area (x 0) (x 2) (x 3)))
    (h034 : Sgn true (area (x 0) (x 3) (x 4)))
    (d031624 : Sgn false (bracket (x 0) (x 3) (x 1) (x 6) (x 2) (x 4)))
    (d032456 : Sgn false (bracket (x 0) (x 3) (x 2) (x 4) (x 5) (x 6)))
    (d031524 : Sgn true (bracket (x 0) (x 3) (x 1) (x 5) (x 2) (x 4))) : IsTverbergPartition x {{0,3}, {2,4}, {5,1,6}} :=
  crossingWitness x 0 3 2 4 5 1 6 (partCheck (by decide))
    (pa120 h024) (pa021 h234) (pa021 h023) h034 (pd014523 d031624) (pd012354 d032456) (pd014532 d031524)

theorem wc0325146 {x : Fin 7 → Point}
    (h025 : Sgn true (area (x 0) (x 2) (x 5)))
    (h235 : Sgn true (area (x 2) (x 3) (x 5)))
    (h023 : Sgn true (area (x 0) (x 2) (x 3)))
    (h035 : Sgn true (area (x 0) (x 3) (x 5)))
    (d032546 : Sgn true (bracket (x 0) (x 3) (x 2) (x 5) (x 4) (x 6)))
    (d031625 : Sgn true (bracket (x 0) (x 3) (x 1) (x 6) (x 2) (x 5)))
    (d031425 : Sgn false (bracket (x 0) (x 3) (x 1) (x 4) (x 2) (x 5))) : IsTverbergPartition x {{0,3}, {2,5}, {1,4,6}} :=
  crossingWitness x 0 3 2 5 1 4 6 (partCheck (by decide))
    (pa120 h025) (pa021 h235) (pa021 h023) h035 d032546 (pd014532 d031625) (pd014523 d031425)

theorem wc0325416 {x : Fin 7 → Point}
    (h025 : Sgn true (area (x 0) (x 2) (x 5)))
    (h235 : Sgn true (area (x 2) (x 3) (x 5)))
    (h023 : Sgn true (area (x 0) (x 2) (x 3)))
    (h035 : Sgn true (area (x 0) (x 3) (x 5)))
    (d031625 : Sgn false (bracket (x 0) (x 3) (x 1) (x 6) (x 2) (x 5)))
    (d032546 : Sgn false (bracket (x 0) (x 3) (x 2) (x 5) (x 4) (x 6)))
    (d031425 : Sgn true (bracket (x 0) (x 3) (x 1) (x 4) (x 2) (x 5))) : IsTverbergPartition x {{0,3}, {2,5}, {4,1,6}} :=
  crossingWitness x 0 3 2 5 4 1 6 (partCheck (by decide))
    (pa120 h025) (pa021 h235) (pa021 h023) h035 (pd014523 d031625) (pd012354 d032546) (pd014532 d031425)

theorem wc0326145 {x : Fin 7 → Point}
    (h026 : Sgn true (area (x 0) (x 2) (x 6)))
    (h236 : Sgn true (area (x 2) (x 3) (x 6)))
    (h023 : Sgn true (area (x 0) (x 2) (x 3)))
    (h036 : Sgn true (area (x 0) (x 3) (x 6)))
    (d032645 : Sgn true (bracket (x 0) (x 3) (x 2) (x 6) (x 4) (x 5)))
    (d031526 : Sgn true (bracket (x 0) (x 3) (x 1) (x 5) (x 2) (x 6)))
    (d031426 : Sgn false (bracket (x 0) (x 3) (x 1) (x 4) (x 2) (x 6))) : IsTverbergPartition x {{0,3}, {2,6}, {1,4,5}} :=
  crossingWitness x 0 3 2 6 1 4 5 (partCheck (by decide))
    (pa120 h026) (pa021 h236) (pa021 h023) h036 d032645 (pd014532 d031526) (pd014523 d031426)

theorem wc0326415 {x : Fin 7 → Point}
    (h026 : Sgn true (area (x 0) (x 2) (x 6)))
    (h236 : Sgn true (area (x 2) (x 3) (x 6)))
    (h023 : Sgn true (area (x 0) (x 2) (x 3)))
    (h036 : Sgn true (area (x 0) (x 3) (x 6)))
    (d031526 : Sgn false (bracket (x 0) (x 3) (x 1) (x 5) (x 2) (x 6)))
    (d032645 : Sgn false (bracket (x 0) (x 3) (x 2) (x 6) (x 4) (x 5)))
    (d031426 : Sgn true (bracket (x 0) (x 3) (x 1) (x 4) (x 2) (x 6))) : IsTverbergPartition x {{0,3}, {2,6}, {4,1,5}} :=
  crossingWitness x 0 3 2 6 4 1 5 (partCheck (by decide))
    (pa120 h026) (pa021 h236) (pa021 h023) h036 (pd014523 d031526) (pd012354 d032645) (pd014532 d031426)

theorem wc0415236 {x : Fin 7 → Point}
    (h015 : Sgn true (area (x 0) (x 1) (x 5)))
    (h145 : Sgn true (area (x 1) (x 4) (x 5)))
    (h014 : Sgn true (area (x 0) (x 1) (x 4)))
    (h045 : Sgn true (area (x 0) (x 4) (x 5)))
    (d041536 : Sgn true (bracket (x 0) (x 4) (x 1) (x 5) (x 3) (x 6)))
    (d041526 : Sgn false (bracket (x 0) (x 4) (x 1) (x 5) (x 2) (x 6)))
    (d041523 : Sgn true (bracket (x 0) (x 4) (x 1) (x 5) (x 2) (x 3))) : IsTverbergPartition x {{0,4}, {1,5}, {2,3,6}} :=
  crossingWitness x 0 4 1 5 2 3 6 (partCheck (by decide))
    (pa120 h015) (pa021 h145) (pa021 h014) h045 d041536 (pd012354 d041526) d041523

theorem wc0415326 {x : Fin 7 → Point}
    (h015 : Sgn true (area (x 0) (x 1) (x 5)))
    (h145 : Sgn true (area (x 1) (x 4) (x 5)))
    (h014 : Sgn true (area (x 0) (x 1) (x 4)))
    (h045 : Sgn true (area (x 0) (x 4) (x 5)))
    (d041526 : Sgn true (bracket (x 0) (x 4) (x 1) (x 5) (x 2) (x 6)))
    (d041536 : Sgn false (bracket (x 0) (x 4) (x 1) (x 5) (x 3) (x 6)))
    (d041523 : Sgn false (bracket (x 0) (x 4) (x 1) (x 5) (x 2) (x 3))) : IsTverbergPartition x {{0,4}, {1,5}, {3,2,6}} :=
  crossingWitness x 0 4 1 5 3 2 6 (partCheck (by decide))
    (pa120 h015) (pa021 h145) (pa021 h014) h045 d041526 (pd012354 d041536) (pd012354 d041523)

theorem wc0416235 {x : Fin 7 → Point}
    (h016 : Sgn true (area (x 0) (x 1) (x 6)))
    (h146 : Sgn true (area (x 1) (x 4) (x 6)))
    (h014 : Sgn true (area (x 0) (x 1) (x 4)))
    (h046 : Sgn true (area (x 0) (x 4) (x 6)))
    (d041635 : Sgn true (bracket (x 0) (x 4) (x 1) (x 6) (x 3) (x 5)))
    (d041625 : Sgn false (bracket (x 0) (x 4) (x 1) (x 6) (x 2) (x 5)))
    (d041623 : Sgn true (bracket (x 0) (x 4) (x 1) (x 6) (x 2) (x 3))) : IsTverbergPartition x {{0,4}, {1,6}, {2,3,5}} :=
  crossingWitness x 0 4 1 6 2 3 5 (partCheck (by decide))
    (pa120 h016) (pa021 h146) (pa021 h014) h046 d041635 (pd012354 d041625) d041623

theorem wc0416325 {x : Fin 7 → Point}
    (h016 : Sgn true (area (x 0) (x 1) (x 6)))
    (h146 : Sgn true (area (x 1) (x 4) (x 6)))
    (h014 : Sgn true (area (x 0) (x 1) (x 4)))
    (h046 : Sgn true (area (x 0) (x 4) (x 6)))
    (d041625 : Sgn true (bracket (x 0) (x 4) (x 1) (x 6) (x 2) (x 5)))
    (d041635 : Sgn false (bracket (x 0) (x 4) (x 1) (x 6) (x 3) (x 5)))
    (d041623 : Sgn false (bracket (x 0) (x 4) (x 1) (x 6) (x 2) (x 3))) : IsTverbergPartition x {{0,4}, {1,6}, {3,2,5}} :=
  crossingWitness x 0 4 1 6 3 2 5 (partCheck (by decide))
    (pa120 h016) (pa021 h146) (pa021 h014) h046 d041625 (pd012354 d041635) (pd012354 d041623)

theorem wc0425136 {x : Fin 7 → Point}
    (h025 : Sgn true (area (x 0) (x 2) (x 5)))
    (h245 : Sgn true (area (x 2) (x 4) (x 5)))
    (h024 : Sgn true (area (x 0) (x 2) (x 4)))
    (h045 : Sgn true (area (x 0) (x 4) (x 5)))
    (d042536 : Sgn true (bracket (x 0) (x 4) (x 2) (x 5) (x 3) (x 6)))
    (d041625 : Sgn true (bracket (x 0) (x 4) (x 1) (x 6) (x 2) (x 5)))
    (d041325 : Sgn false (bracket (x 0) (x 4) (x 1) (x 3) (x 2) (x 5))) : IsTverbergPartition x {{0,4}, {2,5}, {1,3,6}} :=
  crossingWitness x 0 4 2 5 1 3 6 (partCheck (by decide))
    (pa120 h025) (pa021 h245) (pa021 h024) h045 d042536 (pd014532 d041625) (pd014523 d041325)

theorem wc0425316 {x : Fin 7 → Point}
    (h025 : Sgn true (area (x 0) (x 2) (x 5)))
    (h245 : Sgn true (area (x 2) (x 4) (x 5)))
    (h024 : Sgn true (area (x 0) (x 2) (x 4)))
    (h045 : Sgn true (area (x 0) (x 4) (x 5)))
    (d041625 : Sgn false (bracket (x 0) (x 4) (x 1) (x 6) (x 2) (x 5)))
    (d042536 : Sgn false (bracket (x 0) (x 4) (x 2) (x 5) (x 3) (x 6)))
    (d041325 : Sgn true (bracket (x 0) (x 4) (x 1) (x 3) (x 2) (x 5))) : IsTverbergPartition x {{0,4}, {2,5}, {3,1,6}} :=
  crossingWitness x 0 4 2 5 3 1 6 (partCheck (by decide))
    (pa120 h025) (pa021 h245) (pa021 h024) h045 (pd014523 d041625) (pd012354 d042536) (pd014532 d041325)

theorem wc0426135 {x : Fin 7 → Point}
    (h026 : Sgn true (area (x 0) (x 2) (x 6)))
    (h246 : Sgn true (area (x 2) (x 4) (x 6)))
    (h024 : Sgn true (area (x 0) (x 2) (x 4)))
    (h046 : Sgn true (area (x 0) (x 4) (x 6)))
    (d042635 : Sgn true (bracket (x 0) (x 4) (x 2) (x 6) (x 3) (x 5)))
    (d041526 : Sgn true (bracket (x 0) (x 4) (x 1) (x 5) (x 2) (x 6)))
    (d041326 : Sgn false (bracket (x 0) (x 4) (x 1) (x 3) (x 2) (x 6))) : IsTverbergPartition x {{0,4}, {2,6}, {1,3,5}} :=
  crossingWitness x 0 4 2 6 1 3 5 (partCheck (by decide))
    (pa120 h026) (pa021 h246) (pa021 h024) h046 d042635 (pd014532 d041526) (pd014523 d041326)

theorem wc0426315 {x : Fin 7 → Point}
    (h026 : Sgn true (area (x 0) (x 2) (x 6)))
    (h246 : Sgn true (area (x 2) (x 4) (x 6)))
    (h024 : Sgn true (area (x 0) (x 2) (x 4)))
    (h046 : Sgn true (area (x 0) (x 4) (x 6)))
    (d041526 : Sgn false (bracket (x 0) (x 4) (x 1) (x 5) (x 2) (x 6)))
    (d042635 : Sgn false (bracket (x 0) (x 4) (x 2) (x 6) (x 3) (x 5)))
    (d041326 : Sgn true (bracket (x 0) (x 4) (x 1) (x 3) (x 2) (x 6))) : IsTverbergPartition x {{0,4}, {2,6}, {3,1,5}} :=
  crossingWitness x 0 4 2 6 3 1 5 (partCheck (by decide))
    (pa120 h026) (pa021 h246) (pa021 h024) h046 (pd014523 d041526) (pd012354 d042635) (pd014532 d041326)

theorem wc0435126 {x : Fin 7 → Point}
    (h035 : Sgn true (area (x 0) (x 3) (x 5)))
    (h345 : Sgn true (area (x 3) (x 4) (x 5)))
    (h034 : Sgn true (area (x 0) (x 3) (x 4)))
    (h045 : Sgn true (area (x 0) (x 4) (x 5)))
    (d042635 : Sgn false (bracket (x 0) (x 4) (x 2) (x 6) (x 3) (x 5)))
    (d041635 : Sgn true (bracket (x 0) (x 4) (x 1) (x 6) (x 3) (x 5)))
    (d041235 : Sgn false (bracket (x 0) (x 4) (x 1) (x 2) (x 3) (x 5))) : IsTverbergPartition x {{0,4}, {3,5}, {1,2,6}} :=
  crossingWitness x 0 4 3 5 1 2 6 (partCheck (by decide))
    (pa120 h035) (pa021 h345) (pa021 h034) h045 (pd014523 d042635) (pd014532 d041635) (pd014523 d041235)

theorem wc0435216 {x : Fin 7 → Point}
    (h035 : Sgn true (area (x 0) (x 3) (x 5)))
    (h345 : Sgn true (area (x 3) (x 4) (x 5)))
    (h034 : Sgn true (area (x 0) (x 3) (x 4)))
    (h045 : Sgn true (area (x 0) (x 4) (x 5)))
    (d041635 : Sgn false (bracket (x 0) (x 4) (x 1) (x 6) (x 3) (x 5)))
    (d042635 : Sgn true (bracket (x 0) (x 4) (x 2) (x 6) (x 3) (x 5)))
    (d041235 : Sgn true (bracket (x 0) (x 4) (x 1) (x 2) (x 3) (x 5))) : IsTverbergPartition x {{0,4}, {3,5}, {2,1,6}} :=
  crossingWitness x 0 4 3 5 2 1 6 (partCheck (by decide))
    (pa120 h035) (pa021 h345) (pa021 h034) h045 (pd014523 d041635) (pd014532 d042635) (pd014532 d041235)

theorem wc0436125 {x : Fin 7 → Point}
    (h036 : Sgn true (area (x 0) (x 3) (x 6)))
    (h346 : Sgn true (area (x 3) (x 4) (x 6)))
    (h034 : Sgn true (area (x 0) (x 3) (x 4)))
    (h046 : Sgn true (area (x 0) (x 4) (x 6)))
    (d042536 : Sgn false (bracket (x 0) (x 4) (x 2) (x 5) (x 3) (x 6)))
    (d041536 : Sgn true (bracket (x 0) (x 4) (x 1) (x 5) (x 3) (x 6)))
    (d041236 : Sgn false (bracket (x 0) (x 4) (x 1) (x 2) (x 3) (x 6))) : IsTverbergPartition x {{0,4}, {3,6}, {1,2,5}} :=
  crossingWitness x 0 4 3 6 1 2 5 (partCheck (by decide))
    (pa120 h036) (pa021 h346) (pa021 h034) h046 (pd014523 d042536) (pd014532 d041536) (pd014523 d041236)

theorem wc0436215 {x : Fin 7 → Point}
    (h036 : Sgn true (area (x 0) (x 3) (x 6)))
    (h346 : Sgn true (area (x 3) (x 4) (x 6)))
    (h034 : Sgn true (area (x 0) (x 3) (x 4)))
    (h046 : Sgn true (area (x 0) (x 4) (x 6)))
    (d041536 : Sgn false (bracket (x 0) (x 4) (x 1) (x 5) (x 3) (x 6)))
    (d042536 : Sgn true (bracket (x 0) (x 4) (x 2) (x 5) (x 3) (x 6)))
    (d041236 : Sgn true (bracket (x 0) (x 4) (x 1) (x 2) (x 3) (x 6))) : IsTverbergPartition x {{0,4}, {3,6}, {2,1,5}} :=
  crossingWitness x 0 4 3 6 2 1 5 (partCheck (by decide))
    (pa120 h036) (pa021 h346) (pa021 h034) h046 (pd014523 d041536) (pd014532 d042536) (pd014532 d041236)

theorem wc1425036 {x : Fin 7 → Point}
    (h125 : Sgn true (area (x 1) (x 2) (x 5)))
    (h245 : Sgn true (area (x 2) (x 4) (x 5)))
    (h124 : Sgn true (area (x 1) (x 2) (x 4)))
    (h145 : Sgn true (area (x 1) (x 4) (x 5)))
    (d142536 : Sgn true (bracket (x 1) (x 4) (x 2) (x 5) (x 3) (x 6)))
    (d061425 : Sgn false (bracket (x 0) (x 6) (x 1) (x 4) (x 2) (x 5)))
    (d031425 : Sgn true (bracket (x 0) (x 3) (x 1) (x 4) (x 2) (x 5))) : IsTverbergPartition x {{1,4}, {2,5}, {0,3,6}} :=
  crossingWitness x 1 4 2 5 0 3 6 (partCheck (by decide))
    (pa120 h125) (pa021 h245) (pa021 h124) h145 d142536 (pd234510 d061425) (pd234501 d031425)

theorem wc1426035 {x : Fin 7 → Point}
    (h126 : Sgn true (area (x 1) (x 2) (x 6)))
    (h246 : Sgn true (area (x 2) (x 4) (x 6)))
    (h124 : Sgn true (area (x 1) (x 2) (x 4)))
    (h146 : Sgn true (area (x 1) (x 4) (x 6)))
    (d142635 : Sgn true (bracket (x 1) (x 4) (x 2) (x 6) (x 3) (x 5)))
    (d051426 : Sgn false (bracket (x 0) (x 5) (x 1) (x 4) (x 2) (x 6)))
    (d031426 : Sgn true (bracket (x 0) (x 3) (x 1) (x 4) (x 2) (x 6))) : IsTverbergPartition x {{1,4}, {2,6}, {0,3,5}} :=
  crossingWitness x 1 4 2 6 0 3 5 (partCheck (by decide))
    (pa120 h126) (pa021 h246) (pa021 h124) h146 d142635 (pd234510 d051426) (pd234501 d031426)

theorem wc1435026 {x : Fin 7 → Point}
    (h135 : Sgn true (area (x 1) (x 3) (x 5)))
    (h345 : Sgn true (area (x 3) (x 4) (x 5)))
    (h134 : Sgn true (area (x 1) (x 3) (x 4)))
    (h145 : Sgn true (area (x 1) (x 4) (x 5)))
    (d142635 : Sgn false (bracket (x 1) (x 4) (x 2) (x 6) (x 3) (x 5)))
    (d061435 : Sgn false (bracket (x 0) (x 6) (x 1) (x 4) (x 3) (x 5)))
    (d021435 : Sgn true (bracket (x 0) (x 2) (x 1) (x 4) (x 3) (x 5))) : IsTverbergPartition x {{1,4}, {3,5}, {0,2,6}} :=
  crossingWitness x 1 4 3 5 0 2 6 (partCheck (by decide))
    (pa120 h135) (pa021 h345) (pa021 h134) h145 (pd014523 d142635) (pd234510 d061435) (pd234501 d021435)

theorem wc1436025 {x : Fin 7 → Point}
    (h136 : Sgn true (area (x 1) (x 3) (x 6)))
    (h346 : Sgn true (area (x 3) (x 4) (x 6)))
    (h134 : Sgn true (area (x 1) (x 3) (x 4)))
    (h146 : Sgn true (area (x 1) (x 4) (x 6)))
    (d142536 : Sgn false (bracket (x 1) (x 4) (x 2) (x 5) (x 3) (x 6)))
    (d051436 : Sgn false (bracket (x 0) (x 5) (x 1) (x 4) (x 3) (x 6)))
    (d021436 : Sgn true (bracket (x 0) (x 2) (x 1) (x 4) (x 3) (x 6))) : IsTverbergPartition x {{1,4}, {3,6}, {0,2,5}} :=
  crossingWitness x 1 4 3 6 0 2 5 (partCheck (by decide))
    (pa120 h136) (pa021 h346) (pa021 h134) h146 (pd014523 d142536) (pd234510 d051436) (pd234501 d021436)

theorem wc1524036 {x : Fin 7 → Point}
    (h124 : Sgn true (area (x 1) (x 2) (x 4)))
    (h245 : Sgn false (area (x 2) (x 4) (x 5)))
    (h125 : Sgn true (area (x 1) (x 2) (x 5)))
    (h145 : Sgn false (area (x 1) (x 4) (x 5)))
    (d152436 : Sgn true (bracket (x 1) (x 5) (x 2) (x 4) (x 3) (x 6)))
    (d061524 : Sgn false (bracket (x 0) (x 6) (x 1) (x 5) (x 2) (x 4)))
    (d031524 : Sgn true (bracket (x 0) (x 3) (x 1) (x 5) (x 2) (x 4))) : IsTverbergPartition x {{1,5}, {2,4}, {0,3,6}} :=
  crossingWitness x 1 5 2 4 0 3 6 (partCheck (by decide))
    (pa120 h124) h245 (pa021 h125) (pa021 h145) d152436 (pd234510 d061524) (pd234501 d031524)

theorem wc1526034 {x : Fin 7 → Point}
    (h126 : Sgn true (area (x 1) (x 2) (x 6)))
    (h256 : Sgn true (area (x 2) (x 5) (x 6)))
    (h125 : Sgn true (area (x 1) (x 2) (x 5)))
    (h156 : Sgn true (area (x 1) (x 5) (x 6)))
    (d152634 : Sgn true (bracket (x 1) (x 5) (x 2) (x 6) (x 3) (x 4)))
    (d041526 : Sgn false (bracket (x 0) (x 4) (x 1) (x 5) (x 2) (x 6)))
    (d031526 : Sgn true (bracket (x 0) (x 3) (x 1) (x 5) (x 2) (x 6))) : IsTverbergPartition x {{1,5}, {2,6}, {0,3,4}} :=
  crossingWitness x 1 5 2 6 0 3 4 (partCheck (by decide))
    (pa120 h126) (pa021 h256) (pa021 h125) h156 d152634 (pd234510 d041526) (pd234501 d031526)

theorem wc1534026 {x : Fin 7 → Point}
    (h134 : Sgn true (area (x 1) (x 3) (x 4)))
    (h345 : Sgn false (area (x 3) (x 4) (x 5)))
    (h135 : Sgn true (area (x 1) (x 3) (x 5)))
    (h145 : Sgn false (area (x 1) (x 4) (x 5)))
    (d152634 : Sgn false (bracket (x 1) (x 5) (x 2) (x 6) (x 3) (x 4)))
    (d061534 : Sgn false (bracket (x 0) (x 6) (x 1) (x 5) (x 3) (x 4)))
    (d021534 : Sgn true (bracket (x 0) (x 2) (x 1) (x 5) (x 3) (x 4))) : IsTverbergPartition x {{1,5}, {3,4}, {0,2,6}} :=
  crossingWitness x 1 5 3 4 0 2 6 (partCheck (by decide))
    (pa120 h134) h345 (pa021 h135) (pa021 h145) (pd014523 d152634) (pd234510 d061534) (pd234501 d021534)

theorem wc1536024 {x : Fin 7 → Point}
    (h136 : Sgn true (area (x 1) (x 3) (x 6)))
    (h356 : Sgn true (area (x 3) (x 5) (x 6)))
    (h135 : Sgn true (area (x 1) (x 3) (x 5)))
    (h156 : Sgn true (area (x 1) (x 5) (x 6)))
    (d152436 : Sgn false (bracket (x 1) (x 5) (x 2) (x 4) (x 3) (x 6)))
    (d041536 : Sgn false (bracket (x 0) (x 4) (x 1) (x 5) (x 3) (x 6)))
    (d021536 : Sgn true (bracket (x 0) (x 2) (x 1) (x 5) (x 3) (x 6))) : IsTverbergPartition x {{1,5}, {3,6}, {0,2,4}} :=
  crossingWitness x 1 5 3 6 0 2 4 (partCheck (by decide))
    (pa120 h136) (pa021 h356) (pa021 h135) h156 (pd014523 d152436) (pd234510 d041536) (pd234501 d021536)

theorem wc1624035 {x : Fin 7 → Point}
    (h124 : Sgn true (area (x 1) (x 2) (x 4)))
    (h246 : Sgn false (area (x 2) (x 4) (x 6)))
    (h126 : Sgn true (area (x 1) (x 2) (x 6)))
    (h146 : Sgn false (area (x 1) (x 4) (x 6)))
    (d162435 : Sgn true (bracket (x 1) (x 6) (x 2) (x 4) (x 3) (x 5)))
    (d051624 : Sgn false (bracket (x 0) (x 5) (x 1) (x 6) (x 2) (x 4)))
    (d031624 : Sgn true (bracket (x 0) (x 3) (x 1) (x 6) (x 2) (x 4))) : IsTverbergPartition x {{1,6}, {2,4}, {0,3,5}} :=
  crossingWitness x 1 6 2 4 0 3 5 (partCheck (by decide))
    (pa120 h124) h246 (pa021 h126) (pa021 h146) d162435 (pd234510 d051624) (pd234501 d031624)

theorem wc1625034 {x : Fin 7 → Point}
    (h125 : Sgn true (area (x 1) (x 2) (x 5)))
    (h256 : Sgn false (area (x 2) (x 5) (x 6)))
    (h126 : Sgn true (area (x 1) (x 2) (x 6)))
    (h156 : Sgn false (area (x 1) (x 5) (x 6)))
    (d162534 : Sgn true (bracket (x 1) (x 6) (x 2) (x 5) (x 3) (x 4)))
    (d041625 : Sgn false (bracket (x 0) (x 4) (x 1) (x 6) (x 2) (x 5)))
    (d031625 : Sgn true (bracket (x 0) (x 3) (x 1) (x 6) (x 2) (x 5))) : IsTverbergPartition x {{1,6}, {2,5}, {0,3,4}} :=
  crossingWitness x 1 6 2 5 0 3 4 (partCheck (by decide))
    (pa120 h125) h256 (pa021 h126) (pa021 h156) d162534 (pd234510 d041625) (pd234501 d031625)

theorem wc1634025 {x : Fin 7 → Point}
    (h134 : Sgn true (area (x 1) (x 3) (x 4)))
    (h346 : Sgn false (area (x 3) (x 4) (x 6)))
    (h136 : Sgn true (area (x 1) (x 3) (x 6)))
    (h146 : Sgn false (area (x 1) (x 4) (x 6)))
    (d162534 : Sgn false (bracket (x 1) (x 6) (x 2) (x 5) (x 3) (x 4)))
    (d051634 : Sgn false (bracket (x 0) (x 5) (x 1) (x 6) (x 3) (x 4)))
    (d021634 : Sgn true (bracket (x 0) (x 2) (x 1) (x 6) (x 3) (x 4))) : IsTverbergPartition x {{1,6}, {3,4}, {0,2,5}} :=
  crossingWitness x 1 6 3 4 0 2 5 (partCheck (by decide))
    (pa120 h134) h346 (pa021 h136) (pa021 h146) (pd014523 d162534) (pd234510 d051634) (pd234501 d021634)

theorem wc1635024 {x : Fin 7 → Point}
    (h135 : Sgn true (area (x 1) (x 3) (x 5)))
    (h356 : Sgn false (area (x 3) (x 5) (x 6)))
    (h136 : Sgn true (area (x 1) (x 3) (x 6)))
    (h156 : Sgn false (area (x 1) (x 5) (x 6)))
    (d162435 : Sgn false (bracket (x 1) (x 6) (x 2) (x 4) (x 3) (x 5)))
    (d041635 : Sgn false (bracket (x 0) (x 4) (x 1) (x 6) (x 3) (x 5)))
    (d021635 : Sgn true (bracket (x 0) (x 2) (x 1) (x 6) (x 3) (x 5))) : IsTverbergPartition x {{1,6}, {3,5}, {0,2,4}} :=
  crossingWitness x 1 6 3 5 0 2 4 (partCheck (by decide))
    (pa120 h135) h356 (pa021 h136) (pa021 h156) (pd014523 d162435) (pd234510 d041635) (pd234501 d021635)

theorem wc2435016 {x : Fin 7 → Point}
    (h235 : Sgn true (area (x 2) (x 3) (x 5)))
    (h345 : Sgn true (area (x 3) (x 4) (x 5)))
    (h234 : Sgn true (area (x 2) (x 3) (x 4)))
    (h245 : Sgn true (area (x 2) (x 4) (x 5)))
    (d162435 : Sgn true (bracket (x 1) (x 6) (x 2) (x 4) (x 3) (x 5)))
    (d062435 : Sgn false (bracket (x 0) (x 6) (x 2) (x 4) (x 3) (x 5)))
    (d012435 : Sgn true (bracket (x 0) (x 1) (x 2) (x 4) (x 3) (x 5))) : IsTverbergPartition x {{2,4}, {3,5}, {0,1,6}} :=
  crossingWitness x 2 4 3 5 0 1 6 (partCheck (by decide))
    (pa120 h235) (pa021 h345) (pa021 h234) h245 (pd234501 d162435) (pd234510 d062435) (pd234501 d012435)

theorem wc2534016 {x : Fin 7 → Point}
    (h234 : Sgn true (area (x 2) (x 3) (x 4)))
    (h345 : Sgn false (area (x 3) (x 4) (x 5)))
    (h235 : Sgn true (area (x 2) (x 3) (x 5)))
    (h245 : Sgn false (area (x 2) (x 4) (x 5)))
    (d162534 : Sgn true (bracket (x 1) (x 6) (x 2) (x 5) (x 3) (x 4)))
    (d062534 : Sgn false (bracket (x 0) (x 6) (x 2) (x 5) (x 3) (x 4)))
    (d012534 : Sgn true (bracket (x 0) (x 1) (x 2) (x 5) (x 3) (x 4))) : IsTverbergPartition x {{2,5}, {3,4}, {0,1,6}} :=
  crossingWitness x 2 5 3 4 0 1 6 (partCheck (by decide))
    (pa120 h234) h345 (pa021 h235) (pa021 h245) (pd234501 d162534) (pd234510 d062534) (pd234501 d012534)

theorem wc2536014 {x : Fin 7 → Point}
    (h236 : Sgn true (area (x 2) (x 3) (x 6)))
    (h356 : Sgn true (area (x 3) (x 5) (x 6)))
    (h235 : Sgn true (area (x 2) (x 3) (x 5)))
    (h256 : Sgn true (area (x 2) (x 5) (x 6)))
    (d142536 : Sgn true (bracket (x 1) (x 4) (x 2) (x 5) (x 3) (x 6)))
    (d042536 : Sgn false (bracket (x 0) (x 4) (x 2) (x 5) (x 3) (x 6)))
    (d012536 : Sgn true (bracket (x 0) (x 1) (x 2) (x 5) (x 3) (x 6))) : IsTverbergPartition x {{2,5}, {3,6}, {0,1,4}} :=
  crossingWitness x 2 5 3 6 0 1 4 (partCheck (by decide))
    (pa120 h236) (pa021 h356) (pa021 h235) h256 (pd234501 d142536) (pd234510 d042536) (pd234501 d012536)

theorem wc2634015 {x : Fin 7 → Point}
    (h234 : Sgn true (area (x 2) (x 3) (x 4)))
    (h346 : Sgn false (area (x 3) (x 4) (x 6)))
    (h236 : Sgn true (area (x 2) (x 3) (x 6)))
    (h246 : Sgn false (area (x 2) (x 4) (x 6)))
    (d152634 : Sgn true (bracket (x 1) (x 5) (x 2) (x 6) (x 3) (x 4)))
    (d052634 : Sgn false (bracket (x 0) (x 5) (x 2) (x 6) (x 3) (x 4)))
    (d012634 : Sgn true (bracket (x 0) (x 1) (x 2) (x 6) (x 3) (x 4))) : IsTverbergPartition x {{2,6}, {3,4}, {0,1,5}} :=
  crossingWitness x 2 6 3 4 0 1 5 (partCheck (by decide))
    (pa120 h234) h346 (pa021 h236) (pa021 h246) (pd234501 d152634) (pd234510 d052634) (pd234501 d012634)

theorem wc2635014 {x : Fin 7 → Point}
    (h235 : Sgn true (area (x 2) (x 3) (x 5)))
    (h356 : Sgn false (area (x 3) (x 5) (x 6)))
    (h236 : Sgn true (area (x 2) (x 3) (x 6)))
    (h256 : Sgn false (area (x 2) (x 5) (x 6)))
    (d142635 : Sgn true (bracket (x 1) (x 4) (x 2) (x 6) (x 3) (x 5)))
    (d042635 : Sgn false (bracket (x 0) (x 4) (x 2) (x 6) (x 3) (x 5)))
    (d012635 : Sgn true (bracket (x 0) (x 1) (x 2) (x 6) (x 3) (x 5))) : IsTverbergPartition x {{2,6}, {3,5}, {0,1,4}} :=
  crossingWitness x 2 6 3 5 0 1 4 (partCheck (by decide))
    (pa120 h235) h356 (pa021 h236) (pa021 h256) (pd234501 d142635) (pd234510 d042635) (pd234501 d012635)

theorem wc4126035 {x : Fin 7 → Point}
    (h246 : Sgn false (area (x 2) (x 4) (x 6)))
    (h126 : Sgn false (area (x 1) (x 2) (x 6)))
    (h124 : Sgn false (area (x 1) (x 2) (x 4)))
    (h146 : Sgn false (area (x 1) (x 4) (x 6)))
    (d142635 : Sgn false (bracket (x 1) (x 4) (x 2) (x 6) (x 3) (x 5)))
    (d051426 : Sgn true (bracket (x 0) (x 5) (x 1) (x 4) (x 2) (x 6)))
    (d031426 : Sgn false (bracket (x 0) (x 3) (x 1) (x 4) (x 2) (x 6))) : IsTverbergPartition x {{4,1}, {2,6}, {0,3,5}} :=
  crossingWitness x 4 1 2 6 0 3 5 (partCheck (by decide))
    (pa021 h246) (pa120 h126) (pa201 h124) (pa102 h146) (pd102345 d142635) (pd324510 d051426) (pd324501 d031426)

theorem wc4135026 {x : Fin 7 → Point}
    (h345 : Sgn false (area (x 3) (x 4) (x 5)))
    (h135 : Sgn false (area (x 1) (x 3) (x 5)))
    (h134 : Sgn false (area (x 1) (x 3) (x 4)))
    (h145 : Sgn false (area (x 1) (x 4) (x 5)))
    (d142635 : Sgn true (bracket (x 1) (x 4) (x 2) (x 6) (x 3) (x 5)))
    (d061435 : Sgn true (bracket (x 0) (x 6) (x 1) (x 4) (x 3) (x 5)))
    (d021435 : Sgn false (bracket (x 0) (x 2) (x 1) (x 4) (x 3) (x 5))) : IsTverbergPartition x {{4,1}, {3,5}, {0,2,6}} :=
  crossingWitness x 4 1 3 5 0 2 6 (partCheck (by decide))
    (pa021 h345) (pa120 h135) (pa201 h134) (pa102 h145) (pd104523 d142635) (pd324510 d061435) (pd324501 d021435)

theorem wc4136025 {x : Fin 7 → Point}
    (h346 : Sgn false (area (x 3) (x 4) (x 6)))
    (h136 : Sgn false (area (x 1) (x 3) (x 6)))
    (h134 : Sgn false (area (x 1) (x 3) (x 4)))
    (h146 : Sgn false (area (x 1) (x 4) (x 6)))
    (d142536 : Sgn true (bracket (x 1) (x 4) (x 2) (x 5) (x 3) (x 6)))
    (d051436 : Sgn true (bracket (x 0) (x 5) (x 1) (x 4) (x 3) (x 6)))
    (d021436 : Sgn false (bracket (x 0) (x 2) (x 1) (x 4) (x 3) (x 6))) : IsTverbergPartition x {{4,1}, {3,6}, {0,2,5}} :=
  crossingWitness x 4 1 3 6 0 2 5 (partCheck (by decide))
    (pa021 h346) (pa120 h136) (pa201 h134) (pa102 h146) (pd104523 d142536) (pd324510 d051436) (pd324501 d021436)

theorem wc4235016 {x : Fin 7 → Point}
    (h345 : Sgn false (area (x 3) (x 4) (x 5)))
    (h235 : Sgn false (area (x 2) (x 3) (x 5)))
    (h234 : Sgn false (area (x 2) (x 3) (x 4)))
    (h245 : Sgn false (area (x 2) (x 4) (x 5)))
    (d162435 : Sgn false (bracket (x 1) (x 6) (x 2) (x 4) (x 3) (x 5)))
    (d062435 : Sgn true (bracket (x 0) (x 6) (x 2) (x 4) (x 3) (x 5)))
    (d012435 : Sgn false (bracket (x 0) (x 1) (x 2) (x 4) (x 3) (x 5))) : IsTverbergPartition x {{4,2}, {3,5}, {0,1,6}} :=
  crossingWitness x 4 2 3 5 0 1 6 (partCheck (by decide))
    (pa021 h345) (pa120 h235) (pa201 h234) (pa102 h245) (pd324501 d162435) (pd324510 d062435) (pd324501 d012435)

theorem wc4236015 {x : Fin 7 → Point}
    (h346 : Sgn false (area (x 3) (x 4) (x 6)))
    (h236 : Sgn false (area (x 2) (x 3) (x 6)))
    (h234 : Sgn false (area (x 2) (x 3) (x 4)))
    (h246 : Sgn false (area (x 2) (x 4) (x 6)))
    (d152436 : Sgn false (bracket (x 1) (x 5) (x 2) (x 4) (x 3) (x 6)))
    (d052436 : Sgn true (bracket (x 0) (x 5) (x 2) (x 4) (x 3) (x 6)))
    (d012436 : Sgn false (bracket (x 0) (x 1) (x 2) (x 4) (x 3) (x 6))) : IsTverbergPartition x {{4,2}, {3,6}, {0,1,5}} :=
  crossingWitness x 4 2 3 6 0 1 5 (partCheck (by decide))
    (pa021 h346) (pa120 h236) (pa201 h234) (pa102 h246) (pd324501 d152436) (pd324510 d052436) (pd324501 d012436)

theorem wc5124036 {x : Fin 7 → Point}
    (h245 : Sgn true (area (x 2) (x 4) (x 5)))
    (h124 : Sgn false (area (x 1) (x 2) (x 4)))
    (h125 : Sgn false (area (x 1) (x 2) (x 5)))
    (h145 : Sgn true (area (x 1) (x 4) (x 5)))
    (d152436 : Sgn false (bracket (x 1) (x 5) (x 2) (x 4) (x 3) (x 6)))
    (d061524 : Sgn true (bracket (x 0) (x 6) (x 1) (x 5) (x 2) (x 4)))
    (d031524 : Sgn false (bracket (x 0) (x 3) (x 1) (x 5) (x 2) (x 4))) : IsTverbergPartition x {{5,1}, {2,4}, {0,3,6}} :=
  crossingWitness x 5 1 2 4 0 3 6 (partCheck (by decide))
    h245 (pa120 h124) (pa201 h125) (pa201 h145) (pd102345 d152436) (pd324510 d061524) (pd324501 d031524)

theorem wc5126034 {x : Fin 7 → Point}
    (h256 : Sgn false (area (x 2) (x 5) (x 6)))
    (h126 : Sgn false (area (x 1) (x 2) (x 6)))
    (h125 : Sgn false (area (x 1) (x 2) (x 5)))
    (h156 : Sgn false (area (x 1) (x 5) (x 6)))
    (d152634 : Sgn false (bracket (x 1) (x 5) (x 2) (x 6) (x 3) (x 4)))
    (d041526 : Sgn true (bracket (x 0) (x 4) (x 1) (x 5) (x 2) (x 6)))
    (d031526 : Sgn false (bracket (x 0) (x 3) (x 1) (x 5) (x 2) (x 6))) : IsTverbergPartition x {{5,1}, {2,6}, {0,3,4}} :=
  crossingWitness x 5 1 2 6 0 3 4 (partCheck (by decide))
    (pa021 h256) (pa120 h126) (pa201 h125) (pa102 h156) (pd102345 d152634) (pd324510 d041526) (pd324501 d031526)

theorem wc5134026 {x : Fin 7 → Point}
    (h345 : Sgn true (area (x 3) (x 4) (x 5)))
    (h134 : Sgn false (area (x 1) (x 3) (x 4)))
    (h135 : Sgn false (area (x 1) (x 3) (x 5)))
    (h145 : Sgn true (area (x 1) (x 4) (x 5)))
    (d152634 : Sgn true (bracket (x 1) (x 5) (x 2) (x 6) (x 3) (x 4)))
    (d061534 : Sgn true (bracket (x 0) (x 6) (x 1) (x 5) (x 3) (x 4)))
    (d021534 : Sgn false (bracket (x 0) (x 2) (x 1) (x 5) (x 3) (x 4))) : IsTverbergPartition x {{5,1}, {3,4}, {0,2,6}} :=
  crossingWitness x 5 1 3 4 0 2 6 (partCheck (by decide))
    h345 (pa120 h134) (pa201 h135) (pa201 h145) (pd104523 d152634) (pd324510 d061534) (pd324501 d021534)

theorem wc5136024 {x : Fin 7 → Point}
    (h356 : Sgn false (area (x 3) (x 5) (x 6)))
    (h136 : Sgn false (area (x 1) (x 3) (x 6)))
    (h135 : Sgn false (area (x 1) (x 3) (x 5)))
    (h156 : Sgn false (area (x 1) (x 5) (x 6)))
    (d152436 : Sgn true (bracket (x 1) (x 5) (x 2) (x 4) (x 3) (x 6)))
    (d041536 : Sgn true (bracket (x 0) (x 4) (x 1) (x 5) (x 3) (x 6)))
    (d021536 : Sgn false (bracket (x 0) (x 2) (x 1) (x 5) (x 3) (x 6))) : IsTverbergPartition x {{5,1}, {3,6}, {0,2,4}} :=
  crossingWitness x 5 1 3 6 0 2 4 (partCheck (by decide))
    (pa021 h356) (pa120 h136) (pa201 h135) (pa102 h156) (pd104523 d152436) (pd324510 d041536) (pd324501 d021536)

theorem wc5234016 {x : Fin 7 → Point}
    (h345 : Sgn true (area (x 3) (x 4) (x 5)))
    (h234 : Sgn false (area (x 2) (x 3) (x 4)))
    (h235 : Sgn false (area (x 2) (x 3) (x 5)))
    (h245 : Sgn true (area (x 2) (x 4) (x 5)))
    (d162534 : Sgn false (bracket (x 1) (x 6) (x 2) (x 5) (x 3) (x 4)))
    (d062534 : Sgn true (bracket (x 0) (x 6) (x 2) (x 5) (x 3) (x 4)))
    (d012534 : Sgn false (bracket (x 0) (x 1) (x 2) (x 5) (x 3) (x 4))) : IsTverbergPartition x {{5,2}, {3,4}, {0,1,6}} :=
  crossingWitness x 5 2 3 4 0 1 6 (partCheck (by decide))
    h345 (pa120 h234) (pa201 h235) (pa201 h245) (pd324501 d162534) (pd324510 d062534) (pd324501 d012534)

theorem wc5236014 {x : Fin 7 → Point}
    (h356 : Sgn false (area (x 3) (x 5) (x 6)))
    (h236 : Sgn false (area (x 2) (x 3) (x 6)))
    (h235 : Sgn false (area (x 2) (x 3) (x 5)))
    (h256 : Sgn false (area (x 2) (x 5) (x 6)))
    (d142536 : Sgn false (bracket (x 1) (x 4) (x 2) (x 5) (x 3) (x 6)))
    (d042536 : Sgn true (bracket (x 0) (x 4) (x 2) (x 5) (x 3) (x 6)))
    (d012536 : Sgn false (bracket (x 0) (x 1) (x 2) (x 5) (x 3) (x 6))) : IsTverbergPartition x {{5,2}, {3,6}, {0,1,4}} :=
  crossingWitness x 5 2 3 6 0 1 4 (partCheck (by decide))
    (pa021 h356) (pa120 h236) (pa201 h235) (pa102 h256) (pd324501 d142536) (pd324510 d042536) (pd324501 d012536)

theorem wc6125034 {x : Fin 7 → Point}
    (h256 : Sgn true (area (x 2) (x 5) (x 6)))
    (h125 : Sgn false (area (x 1) (x 2) (x 5)))
    (h126 : Sgn false (area (x 1) (x 2) (x 6)))
    (h156 : Sgn true (area (x 1) (x 5) (x 6)))
    (d162534 : Sgn false (bracket (x 1) (x 6) (x 2) (x 5) (x 3) (x 4)))
    (d041625 : Sgn true (bracket (x 0) (x 4) (x 1) (x 6) (x 2) (x 5)))
    (d031625 : Sgn false (bracket (x 0) (x 3) (x 1) (x 6) (x 2) (x 5))) : IsTverbergPartition x {{6,1}, {2,5}, {0,3,4}} :=
  crossingWitness x 6 1 2 5 0 3 4 (partCheck (by decide))
    h256 (pa120 h125) (pa201 h126) (pa201 h156) (pd102345 d162534) (pd324510 d041625) (pd324501 d031625)

theorem wc6134025 {x : Fin 7 → Point}
    (h346 : Sgn true (area (x 3) (x 4) (x 6)))
    (h134 : Sgn false (area (x 1) (x 3) (x 4)))
    (h136 : Sgn false (area (x 1) (x 3) (x 6)))
    (h146 : Sgn true (area (x 1) (x 4) (x 6)))
    (d162534 : Sgn true (bracket (x 1) (x 6) (x 2) (x 5) (x 3) (x 4)))
    (d051634 : Sgn true (bracket (x 0) (x 5) (x 1) (x 6) (x 3) (x 4)))
    (d021634 : Sgn false (bracket (x 0) (x 2) (x 1) (x 6) (x 3) (x 4))) : IsTverbergPartition x {{6,1}, {3,4}, {0,2,5}} :=
  crossingWitness x 6 1 3 4 0 2 5 (partCheck (by decide))
    h346 (pa120 h134) (pa201 h136) (pa201 h146) (pd104523 d162534) (pd324510 d051634) (pd324501 d021634)

theorem wc6135024 {x : Fin 7 → Point}
    (h356 : Sgn true (area (x 3) (x 5) (x 6)))
    (h135 : Sgn false (area (x 1) (x 3) (x 5)))
    (h136 : Sgn false (area (x 1) (x 3) (x 6)))
    (h156 : Sgn true (area (x 1) (x 5) (x 6)))
    (d162435 : Sgn true (bracket (x 1) (x 6) (x 2) (x 4) (x 3) (x 5)))
    (d041635 : Sgn true (bracket (x 0) (x 4) (x 1) (x 6) (x 3) (x 5)))
    (d021635 : Sgn false (bracket (x 0) (x 2) (x 1) (x 6) (x 3) (x 5))) : IsTverbergPartition x {{6,1}, {3,5}, {0,2,4}} :=
  crossingWitness x 6 1 3 5 0 2 4 (partCheck (by decide))
    h356 (pa120 h135) (pa201 h136) (pa201 h156) (pd104523 d162435) (pd324510 d041635) (pd324501 d021635)

theorem wc6234015 {x : Fin 7 → Point}
    (h346 : Sgn true (area (x 3) (x 4) (x 6)))
    (h234 : Sgn false (area (x 2) (x 3) (x 4)))
    (h236 : Sgn false (area (x 2) (x 3) (x 6)))
    (h246 : Sgn true (area (x 2) (x 4) (x 6)))
    (d152634 : Sgn false (bracket (x 1) (x 5) (x 2) (x 6) (x 3) (x 4)))
    (d052634 : Sgn true (bracket (x 0) (x 5) (x 2) (x 6) (x 3) (x 4)))
    (d012634 : Sgn false (bracket (x 0) (x 1) (x 2) (x 6) (x 3) (x 4))) : IsTverbergPartition x {{6,2}, {3,4}, {0,1,5}} :=
  crossingWitness x 6 2 3 4 0 1 5 (partCheck (by decide))
    h346 (pa120 h234) (pa201 h236) (pa201 h246) (pd324501 d152634) (pd324510 d052634) (pd324501 d012634)

theorem wc6235014 {x : Fin 7 → Point}
    (h356 : Sgn true (area (x 3) (x 5) (x 6)))
    (h235 : Sgn false (area (x 2) (x 3) (x 5)))
    (h236 : Sgn false (area (x 2) (x 3) (x 6)))
    (h256 : Sgn true (area (x 2) (x 5) (x 6)))
    (d142635 : Sgn false (bracket (x 1) (x 4) (x 2) (x 6) (x 3) (x 5)))
    (d042635 : Sgn true (bracket (x 0) (x 4) (x 2) (x 6) (x 3) (x 5)))
    (d012635 : Sgn false (bracket (x 0) (x 1) (x 2) (x 6) (x 3) (x 5))) : IsTverbergPartition x {{6,2}, {3,5}, {0,1,4}} :=
  crossingWitness x 6 2 3 5 0 1 4 (partCheck (by decide))
    h356 (pa120 h235) (pa201 h236) (pa201 h256) (pd324501 d142635) (pd324510 d042635) (pd324501 d012635)

theorem ws3014526 {x : Fin 7 → Point}
    (h134 : Sgn false (area (x 1) (x 3) (x 4)))
    (h034 : Sgn true (area (x 0) (x 3) (x 4)))
    (h013 : Sgn true (area (x 0) (x 1) (x 3)))
    (h236 : Sgn false (area (x 2) (x 3) (x 6)))
    (h356 : Sgn false (area (x 3) (x 5) (x 6)))
    (h235 : Sgn true (area (x 2) (x 3) (x 5))) : IsTverbergPartition x {{3}, {0,1,4}, {5,2,6}} :=
  singletonWitness x 3 0 1 4 5 2 6 (partCheck (by decide))
    (pa021 h134) (pa201 h034) h013 (pa021 h236) (pa210 h356) (pa201 h235)

theorem ws3015426 {x : Fin 7 → Point}
    (h135 : Sgn false (area (x 1) (x 3) (x 5)))
    (h035 : Sgn true (area (x 0) (x 3) (x 5)))
    (h013 : Sgn true (area (x 0) (x 1) (x 3)))
    (h236 : Sgn false (area (x 2) (x 3) (x 6)))
    (h346 : Sgn false (area (x 3) (x 4) (x 6)))
    (h234 : Sgn true (area (x 2) (x 3) (x 4))) : IsTverbergPartition x {{3}, {0,1,5}, {4,2,6}} :=
  singletonWitness x 3 0 1 5 4 2 6 (partCheck (by decide))
    (pa021 h135) (pa201 h035) h013 (pa021 h236) (pa210 h346) (pa201 h234)

theorem ws3016245 {x : Fin 7 → Point}
    (h136 : Sgn false (area (x 1) (x 3) (x 6)))
    (h036 : Sgn true (area (x 0) (x 3) (x 6)))
    (h013 : Sgn true (area (x 0) (x 1) (x 3)))
    (h345 : Sgn true (area (x 3) (x 4) (x 5)))
    (h235 : Sgn true (area (x 2) (x 3) (x 5)))
    (h234 : Sgn false (area (x 2) (x 3) (x 4))) : IsTverbergPartition x {{3}, {0,1,6}, {2,4,5}} :=
  singletonWitness x 3 0 1 6 2 4 5 (partCheck (by decide))
    (pa021 h136) (pa201 h036) h013 (pa120 h345) (pa201 h235) (pa021 h234)

theorem ws3016425 {x : Fin 7 → Point}
    (h136 : Sgn false (area (x 1) (x 3) (x 6)))
    (h036 : Sgn true (area (x 0) (x 3) (x 6)))
    (h013 : Sgn true (area (x 0) (x 1) (x 3)))
    (h235 : Sgn false (area (x 2) (x 3) (x 5)))
    (h345 : Sgn false (area (x 3) (x 4) (x 5)))
    (h234 : Sgn true (area (x 2) (x 3) (x 4))) : IsTverbergPartition x {{3}, {0,1,6}, {4,2,5}} :=
  singletonWitness x 3 0 1 6 4 2 5 (partCheck (by decide))
    (pa021 h136) (pa201 h036) h013 (pa021 h235) (pa210 h345) (pa201 h234)

theorem ws3024156 {x : Fin 7 → Point}
    (h234 : Sgn false (area (x 2) (x 3) (x 4)))
    (h034 : Sgn true (area (x 0) (x 3) (x 4)))
    (h023 : Sgn true (area (x 0) (x 2) (x 3)))
    (h356 : Sgn true (area (x 3) (x 5) (x 6)))
    (h136 : Sgn true (area (x 1) (x 3) (x 6)))
    (h135 : Sgn false (area (x 1) (x 3) (x 5))) : IsTverbergPartition x {{3}, {0,2,4}, {1,5,6}} :=
  singletonWitness x 3 0 2 4 1 5 6 (partCheck (by decide))
    (pa021 h234) (pa201 h034) h023 (pa120 h356) (pa201 h136) (pa021 h135)

theorem ws3024516 {x : Fin 7 → Point}
    (h234 : Sgn false (area (x 2) (x 3) (x 4)))
    (h034 : Sgn true (area (x 0) (x 3) (x 4)))
    (h023 : Sgn true (area (x 0) (x 2) (x 3)))
    (h136 : Sgn false (area (x 1) (x 3) (x 6)))
    (h356 : Sgn false (area (x 3) (x 5) (x 6)))
    (h135 : Sgn true (area (x 1) (x 3) (x 5))) : IsTverbergPartition x {{3}, {0,2,4}, {5,1,6}} :=
  singletonWitness x 3 0 2 4 5 1 6 (partCheck (by decide))
    (pa021 h234) (pa201 h034) h023 (pa021 h136) (pa210 h356) (pa201 h135)

theorem ws3025146 {x : Fin 7 → Point}
    (h235 : Sgn false (area (x 2) (x 3) (x 5)))
    (h035 : Sgn true (area (x 0) (x 3) (x 5)))
    (h023 : Sgn true (area (x 0) (x 2) (x 3)))
    (h346 : Sgn true (area (x 3) (x 4) (x 6)))
    (h136 : Sgn true (area (x 1) (x 3) (x 6)))
    (h134 : Sgn false (area (x 1) (x 3) (x 4))) : IsTverbergPartition x {{3}, {0,2,5}, {1,4,6}} :=
  singletonWitness x 3 0 2 5 1 4 6 (partCheck (by decide))
    (pa021 h235) (pa201 h035) h023 (pa120 h346) (pa201 h136) (pa021 h134)

theorem ws3025416 {x : Fin 7 → Point}
    (h235 : Sgn false (area (x 2) (x 3) (x 5)))
    (h035 : Sgn true (area (x 0) (x 3) (x 5)))
    (h023 : Sgn true (area (x 0) (x 2) (x 3)))
    (h136 : Sgn false (area (x 1) (x 3) (x 6)))
    (h346 : Sgn false (area (x 3) (x 4) (x 6)))
    (h134 : Sgn true (area (x 1) (x 3) (x 4))) : IsTverbergPartition x {{3}, {0,2,5}, {4,1,6}} :=
  singletonWitness x 3 0 2 5 4 1 6 (partCheck (by decide))
    (pa021 h235) (pa201 h035) h023 (pa021 h136) (pa210 h346) (pa201 h134)

theorem ws3026145 {x : Fin 7 → Point}
    (h236 : Sgn false (area (x 2) (x 3) (x 6)))
    (h036 : Sgn true (area (x 0) (x 3) (x 6)))
    (h023 : Sgn true (area (x 0) (x 2) (x 3)))
    (h345 : Sgn true (area (x 3) (x 4) (x 5)))
    (h135 : Sgn true (area (x 1) (x 3) (x 5)))
    (h134 : Sgn false (area (x 1) (x 3) (x 4))) : IsTverbergPartition x {{3}, {0,2,6}, {1,4,5}} :=
  singletonWitness x 3 0 2 6 1 4 5 (partCheck (by decide))
    (pa021 h236) (pa201 h036) h023 (pa120 h345) (pa201 h135) (pa021 h134)

theorem ws3026415 {x : Fin 7 → Point}
    (h236 : Sgn false (area (x 2) (x 3) (x 6)))
    (h036 : Sgn true (area (x 0) (x 3) (x 6)))
    (h023 : Sgn true (area (x 0) (x 2) (x 3)))
    (h135 : Sgn false (area (x 1) (x 3) (x 5)))
    (h345 : Sgn false (area (x 3) (x 4) (x 5)))
    (h134 : Sgn true (area (x 1) (x 3) (x 4))) : IsTverbergPartition x {{3}, {0,2,6}, {4,1,5}} :=
  singletonWitness x 3 0 2 6 4 1 5 (partCheck (by decide))
    (pa021 h236) (pa201 h036) h023 (pa021 h135) (pa210 h345) (pa201 h134)

theorem ws4015236 {x : Fin 7 → Point}
    (h145 : Sgn false (area (x 1) (x 4) (x 5)))
    (h045 : Sgn true (area (x 0) (x 4) (x 5)))
    (h014 : Sgn true (area (x 0) (x 1) (x 4)))
    (h346 : Sgn false (area (x 3) (x 4) (x 6)))
    (h246 : Sgn true (area (x 2) (x 4) (x 6)))
    (h234 : Sgn true (area (x 2) (x 3) (x 4))) : IsTverbergPartition x {{4}, {0,1,5}, {2,3,6}} :=
  singletonWitness x 4 0 1 5 2 3 6 (partCheck (by decide))
    (pa021 h145) (pa201 h045) h014 (pa021 h346) (pa201 h246) h234

theorem ws4015326 {x : Fin 7 → Point}
    (h145 : Sgn false (area (x 1) (x 4) (x 5)))
    (h045 : Sgn true (area (x 0) (x 4) (x 5)))
    (h014 : Sgn true (area (x 0) (x 1) (x 4)))
    (h246 : Sgn false (area (x 2) (x 4) (x 6)))
    (h346 : Sgn true (area (x 3) (x 4) (x 6)))
    (h234 : Sgn false (area (x 2) (x 3) (x 4))) : IsTverbergPartition x {{4}, {0,1,5}, {3,2,6}} :=
  singletonWitness x 4 0 1 5 3 2 6 (partCheck (by decide))
    (pa021 h145) (pa201 h045) h014 (pa021 h246) (pa201 h346) (pa102 h234)

theorem ws4016235 {x : Fin 7 → Point}
    (h146 : Sgn false (area (x 1) (x 4) (x 6)))
    (h046 : Sgn true (area (x 0) (x 4) (x 6)))
    (h014 : Sgn true (area (x 0) (x 1) (x 4)))
    (h345 : Sgn false (area (x 3) (x 4) (x 5)))
    (h245 : Sgn true (area (x 2) (x 4) (x 5)))
    (h234 : Sgn true (area (x 2) (x 3) (x 4))) : IsTverbergPartition x {{4}, {0,1,6}, {2,3,5}} :=
  singletonWitness x 4 0 1 6 2 3 5 (partCheck (by decide))
    (pa021 h146) (pa201 h046) h014 (pa021 h345) (pa201 h245) h234

end SierksmaSevenPoints.Cases
