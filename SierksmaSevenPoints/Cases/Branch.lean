module

public import SierksmaSevenPoints.Cases.Symmetry

@[expose] public section

namespace SierksmaSevenPoints.Cases

theorem split012345 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) ∨ Sgn false (bracket (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :=
  signs (bracket_ne hg 0 1 2 3 4 5 (by norm_num [fixture, bracket, area]))

theorem split012346 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 1) (x 2) (x 3) (x 4) (x 6)) ∨ Sgn false (bracket (x 0) (x 1) (x 2) (x 3) (x 4) (x 6)) :=
  signs (bracket_ne hg 0 1 2 3 4 6 (by norm_num [fixture, bracket, area]))

theorem split012356 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 1) (x 2) (x 3) (x 5) (x 6)) ∨ Sgn false (bracket (x 0) (x 1) (x 2) (x 3) (x 5) (x 6)) :=
  signs (bracket_ne hg 0 1 2 3 5 6 (by norm_num [fixture, bracket, area]))

theorem split012435 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 1) (x 2) (x 4) (x 3) (x 5)) ∨ Sgn false (bracket (x 0) (x 1) (x 2) (x 4) (x 3) (x 5)) :=
  signs (bracket_ne hg 0 1 2 4 3 5 (by norm_num [fixture, bracket, area]))

theorem split012436 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 1) (x 2) (x 4) (x 3) (x 6)) ∨ Sgn false (bracket (x 0) (x 1) (x 2) (x 4) (x 3) (x 6)) :=
  signs (bracket_ne hg 0 1 2 4 3 6 (by norm_num [fixture, bracket, area]))

theorem split012456 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 1) (x 2) (x 4) (x 5) (x 6)) ∨ Sgn false (bracket (x 0) (x 1) (x 2) (x 4) (x 5) (x 6)) :=
  signs (bracket_ne hg 0 1 2 4 5 6 (by norm_num [fixture, bracket, area]))

theorem split012534 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 1) (x 2) (x 5) (x 3) (x 4)) ∨ Sgn false (bracket (x 0) (x 1) (x 2) (x 5) (x 3) (x 4)) :=
  signs (bracket_ne hg 0 1 2 5 3 4 (by norm_num [fixture, bracket, area]))

theorem split012536 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 1) (x 2) (x 5) (x 3) (x 6)) ∨ Sgn false (bracket (x 0) (x 1) (x 2) (x 5) (x 3) (x 6)) :=
  signs (bracket_ne hg 0 1 2 5 3 6 (by norm_num [fixture, bracket, area]))

theorem split012546 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 1) (x 2) (x 5) (x 4) (x 6)) ∨ Sgn false (bracket (x 0) (x 1) (x 2) (x 5) (x 4) (x 6)) :=
  signs (bracket_ne hg 0 1 2 5 4 6 (by norm_num [fixture, bracket, area]))

theorem split012634 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 1) (x 2) (x 6) (x 3) (x 4)) ∨ Sgn false (bracket (x 0) (x 1) (x 2) (x 6) (x 3) (x 4)) :=
  signs (bracket_ne hg 0 1 2 6 3 4 (by norm_num [fixture, bracket, area]))

theorem split012635 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 1) (x 2) (x 6) (x 3) (x 5)) ∨ Sgn false (bracket (x 0) (x 1) (x 2) (x 6) (x 3) (x 5)) :=
  signs (bracket_ne hg 0 1 2 6 3 5 (by norm_num [fixture, bracket, area]))

theorem split012645 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 1) (x 2) (x 6) (x 4) (x 5)) ∨ Sgn false (bracket (x 0) (x 1) (x 2) (x 6) (x 4) (x 5)) :=
  signs (bracket_ne hg 0 1 2 6 4 5 (by norm_num [fixture, bracket, area]))

theorem split013456 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 1) (x 3) (x 4) (x 5) (x 6)) ∨ Sgn false (bracket (x 0) (x 1) (x 3) (x 4) (x 5) (x 6)) :=
  signs (bracket_ne hg 0 1 3 4 5 6 (by norm_num [fixture, bracket, area]))

theorem split013546 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 1) (x 3) (x 5) (x 4) (x 6)) ∨ Sgn false (bracket (x 0) (x 1) (x 3) (x 5) (x 4) (x 6)) :=
  signs (bracket_ne hg 0 1 3 5 4 6 (by norm_num [fixture, bracket, area]))

theorem split013645 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 1) (x 3) (x 6) (x 4) (x 5)) ∨ Sgn false (bracket (x 0) (x 1) (x 3) (x 6) (x 4) (x 5)) :=
  signs (bracket_ne hg 0 1 3 6 4 5 (by norm_num [fixture, bracket, area]))

theorem split021345 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 2) (x 1) (x 3) (x 4) (x 5)) ∨ Sgn false (bracket (x 0) (x 2) (x 1) (x 3) (x 4) (x 5)) :=
  signs (bracket_ne hg 0 2 1 3 4 5 (by norm_num [fixture, bracket, area]))

theorem split021346 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 2) (x 1) (x 3) (x 4) (x 6)) ∨ Sgn false (bracket (x 0) (x 2) (x 1) (x 3) (x 4) (x 6)) :=
  signs (bracket_ne hg 0 2 1 3 4 6 (by norm_num [fixture, bracket, area]))

theorem split021356 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 2) (x 1) (x 3) (x 5) (x 6)) ∨ Sgn false (bracket (x 0) (x 2) (x 1) (x 3) (x 5) (x 6)) :=
  signs (bracket_ne hg 0 2 1 3 5 6 (by norm_num [fixture, bracket, area]))

theorem split021435 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 2) (x 1) (x 4) (x 3) (x 5)) ∨ Sgn false (bracket (x 0) (x 2) (x 1) (x 4) (x 3) (x 5)) :=
  signs (bracket_ne hg 0 2 1 4 3 5 (by norm_num [fixture, bracket, area]))

theorem split021436 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 2) (x 1) (x 4) (x 3) (x 6)) ∨ Sgn false (bracket (x 0) (x 2) (x 1) (x 4) (x 3) (x 6)) :=
  signs (bracket_ne hg 0 2 1 4 3 6 (by norm_num [fixture, bracket, area]))

theorem split021456 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 2) (x 1) (x 4) (x 5) (x 6)) ∨ Sgn false (bracket (x 0) (x 2) (x 1) (x 4) (x 5) (x 6)) :=
  signs (bracket_ne hg 0 2 1 4 5 6 (by norm_num [fixture, bracket, area]))

theorem split021534 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 2) (x 1) (x 5) (x 3) (x 4)) ∨ Sgn false (bracket (x 0) (x 2) (x 1) (x 5) (x 3) (x 4)) :=
  signs (bracket_ne hg 0 2 1 5 3 4 (by norm_num [fixture, bracket, area]))

theorem split021536 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 2) (x 1) (x 5) (x 3) (x 6)) ∨ Sgn false (bracket (x 0) (x 2) (x 1) (x 5) (x 3) (x 6)) :=
  signs (bracket_ne hg 0 2 1 5 3 6 (by norm_num [fixture, bracket, area]))

theorem split021546 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 2) (x 1) (x 5) (x 4) (x 6)) ∨ Sgn false (bracket (x 0) (x 2) (x 1) (x 5) (x 4) (x 6)) :=
  signs (bracket_ne hg 0 2 1 5 4 6 (by norm_num [fixture, bracket, area]))

theorem split021634 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 2) (x 1) (x 6) (x 3) (x 4)) ∨ Sgn false (bracket (x 0) (x 2) (x 1) (x 6) (x 3) (x 4)) :=
  signs (bracket_ne hg 0 2 1 6 3 4 (by norm_num [fixture, bracket, area]))

theorem split021635 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 2) (x 1) (x 6) (x 3) (x 5)) ∨ Sgn false (bracket (x 0) (x 2) (x 1) (x 6) (x 3) (x 5)) :=
  signs (bracket_ne hg 0 2 1 6 3 5 (by norm_num [fixture, bracket, area]))

theorem split021645 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 2) (x 1) (x 6) (x 4) (x 5)) ∨ Sgn false (bracket (x 0) (x 2) (x 1) (x 6) (x 4) (x 5)) :=
  signs (bracket_ne hg 0 2 1 6 4 5 (by norm_num [fixture, bracket, area]))

theorem split023456 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 2) (x 3) (x 4) (x 5) (x 6)) ∨ Sgn false (bracket (x 0) (x 2) (x 3) (x 4) (x 5) (x 6)) :=
  signs (bracket_ne hg 0 2 3 4 5 6 (by norm_num [fixture, bracket, area]))

theorem split023546 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 2) (x 3) (x 5) (x 4) (x 6)) ∨ Sgn false (bracket (x 0) (x 2) (x 3) (x 5) (x 4) (x 6)) :=
  signs (bracket_ne hg 0 2 3 5 4 6 (by norm_num [fixture, bracket, area]))

theorem split023645 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 2) (x 3) (x 6) (x 4) (x 5)) ∨ Sgn false (bracket (x 0) (x 2) (x 3) (x 6) (x 4) (x 5)) :=
  signs (bracket_ne hg 0 2 3 6 4 5 (by norm_num [fixture, bracket, area]))

theorem split031245 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 3) (x 1) (x 2) (x 4) (x 5)) ∨ Sgn false (bracket (x 0) (x 3) (x 1) (x 2) (x 4) (x 5)) :=
  signs (bracket_ne hg 0 3 1 2 4 5 (by norm_num [fixture, bracket, area]))

theorem split031246 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 3) (x 1) (x 2) (x 4) (x 6)) ∨ Sgn false (bracket (x 0) (x 3) (x 1) (x 2) (x 4) (x 6)) :=
  signs (bracket_ne hg 0 3 1 2 4 6 (by norm_num [fixture, bracket, area]))

theorem split031256 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 3) (x 1) (x 2) (x 5) (x 6)) ∨ Sgn false (bracket (x 0) (x 3) (x 1) (x 2) (x 5) (x 6)) :=
  signs (bracket_ne hg 0 3 1 2 5 6 (by norm_num [fixture, bracket, area]))

theorem split031425 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 3) (x 1) (x 4) (x 2) (x 5)) ∨ Sgn false (bracket (x 0) (x 3) (x 1) (x 4) (x 2) (x 5)) :=
  signs (bracket_ne hg 0 3 1 4 2 5 (by norm_num [fixture, bracket, area]))

theorem split031426 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 3) (x 1) (x 4) (x 2) (x 6)) ∨ Sgn false (bracket (x 0) (x 3) (x 1) (x 4) (x 2) (x 6)) :=
  signs (bracket_ne hg 0 3 1 4 2 6 (by norm_num [fixture, bracket, area]))

theorem split031456 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 3) (x 1) (x 4) (x 5) (x 6)) ∨ Sgn false (bracket (x 0) (x 3) (x 1) (x 4) (x 5) (x 6)) :=
  signs (bracket_ne hg 0 3 1 4 5 6 (by norm_num [fixture, bracket, area]))

theorem split031524 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 3) (x 1) (x 5) (x 2) (x 4)) ∨ Sgn false (bracket (x 0) (x 3) (x 1) (x 5) (x 2) (x 4)) :=
  signs (bracket_ne hg 0 3 1 5 2 4 (by norm_num [fixture, bracket, area]))

theorem split031526 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 3) (x 1) (x 5) (x 2) (x 6)) ∨ Sgn false (bracket (x 0) (x 3) (x 1) (x 5) (x 2) (x 6)) :=
  signs (bracket_ne hg 0 3 1 5 2 6 (by norm_num [fixture, bracket, area]))

theorem split031546 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 3) (x 1) (x 5) (x 4) (x 6)) ∨ Sgn false (bracket (x 0) (x 3) (x 1) (x 5) (x 4) (x 6)) :=
  signs (bracket_ne hg 0 3 1 5 4 6 (by norm_num [fixture, bracket, area]))

theorem split031624 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 3) (x 1) (x 6) (x 2) (x 4)) ∨ Sgn false (bracket (x 0) (x 3) (x 1) (x 6) (x 2) (x 4)) :=
  signs (bracket_ne hg 0 3 1 6 2 4 (by norm_num [fixture, bracket, area]))

theorem split031625 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 3) (x 1) (x 6) (x 2) (x 5)) ∨ Sgn false (bracket (x 0) (x 3) (x 1) (x 6) (x 2) (x 5)) :=
  signs (bracket_ne hg 0 3 1 6 2 5 (by norm_num [fixture, bracket, area]))

theorem split031645 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 3) (x 1) (x 6) (x 4) (x 5)) ∨ Sgn false (bracket (x 0) (x 3) (x 1) (x 6) (x 4) (x 5)) :=
  signs (bracket_ne hg 0 3 1 6 4 5 (by norm_num [fixture, bracket, area]))

theorem split032456 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 3) (x 2) (x 4) (x 5) (x 6)) ∨ Sgn false (bracket (x 0) (x 3) (x 2) (x 4) (x 5) (x 6)) :=
  signs (bracket_ne hg 0 3 2 4 5 6 (by norm_num [fixture, bracket, area]))

theorem split032546 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 3) (x 2) (x 5) (x 4) (x 6)) ∨ Sgn false (bracket (x 0) (x 3) (x 2) (x 5) (x 4) (x 6)) :=
  signs (bracket_ne hg 0 3 2 5 4 6 (by norm_num [fixture, bracket, area]))

theorem split032645 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 3) (x 2) (x 6) (x 4) (x 5)) ∨ Sgn false (bracket (x 0) (x 3) (x 2) (x 6) (x 4) (x 5)) :=
  signs (bracket_ne hg 0 3 2 6 4 5 (by norm_num [fixture, bracket, area]))

theorem split041235 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 4) (x 1) (x 2) (x 3) (x 5)) ∨ Sgn false (bracket (x 0) (x 4) (x 1) (x 2) (x 3) (x 5)) :=
  signs (bracket_ne hg 0 4 1 2 3 5 (by norm_num [fixture, bracket, area]))

theorem split041236 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 4) (x 1) (x 2) (x 3) (x 6)) ∨ Sgn false (bracket (x 0) (x 4) (x 1) (x 2) (x 3) (x 6)) :=
  signs (bracket_ne hg 0 4 1 2 3 6 (by norm_num [fixture, bracket, area]))

theorem split041256 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 4) (x 1) (x 2) (x 5) (x 6)) ∨ Sgn false (bracket (x 0) (x 4) (x 1) (x 2) (x 5) (x 6)) :=
  signs (bracket_ne hg 0 4 1 2 5 6 (by norm_num [fixture, bracket, area]))

theorem split041325 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 4) (x 1) (x 3) (x 2) (x 5)) ∨ Sgn false (bracket (x 0) (x 4) (x 1) (x 3) (x 2) (x 5)) :=
  signs (bracket_ne hg 0 4 1 3 2 5 (by norm_num [fixture, bracket, area]))

theorem split041326 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 4) (x 1) (x 3) (x 2) (x 6)) ∨ Sgn false (bracket (x 0) (x 4) (x 1) (x 3) (x 2) (x 6)) :=
  signs (bracket_ne hg 0 4 1 3 2 6 (by norm_num [fixture, bracket, area]))

theorem split041356 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 4) (x 1) (x 3) (x 5) (x 6)) ∨ Sgn false (bracket (x 0) (x 4) (x 1) (x 3) (x 5) (x 6)) :=
  signs (bracket_ne hg 0 4 1 3 5 6 (by norm_num [fixture, bracket, area]))

theorem split041523 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 4) (x 1) (x 5) (x 2) (x 3)) ∨ Sgn false (bracket (x 0) (x 4) (x 1) (x 5) (x 2) (x 3)) :=
  signs (bracket_ne hg 0 4 1 5 2 3 (by norm_num [fixture, bracket, area]))

theorem split041526 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 4) (x 1) (x 5) (x 2) (x 6)) ∨ Sgn false (bracket (x 0) (x 4) (x 1) (x 5) (x 2) (x 6)) :=
  signs (bracket_ne hg 0 4 1 5 2 6 (by norm_num [fixture, bracket, area]))

theorem split041536 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 4) (x 1) (x 5) (x 3) (x 6)) ∨ Sgn false (bracket (x 0) (x 4) (x 1) (x 5) (x 3) (x 6)) :=
  signs (bracket_ne hg 0 4 1 5 3 6 (by norm_num [fixture, bracket, area]))

theorem split041623 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 4) (x 1) (x 6) (x 2) (x 3)) ∨ Sgn false (bracket (x 0) (x 4) (x 1) (x 6) (x 2) (x 3)) :=
  signs (bracket_ne hg 0 4 1 6 2 3 (by norm_num [fixture, bracket, area]))

theorem split041625 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 4) (x 1) (x 6) (x 2) (x 5)) ∨ Sgn false (bracket (x 0) (x 4) (x 1) (x 6) (x 2) (x 5)) :=
  signs (bracket_ne hg 0 4 1 6 2 5 (by norm_num [fixture, bracket, area]))

theorem split041635 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 4) (x 1) (x 6) (x 3) (x 5)) ∨ Sgn false (bracket (x 0) (x 4) (x 1) (x 6) (x 3) (x 5)) :=
  signs (bracket_ne hg 0 4 1 6 3 5 (by norm_num [fixture, bracket, area]))

theorem split042356 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 4) (x 2) (x 3) (x 5) (x 6)) ∨ Sgn false (bracket (x 0) (x 4) (x 2) (x 3) (x 5) (x 6)) :=
  signs (bracket_ne hg 0 4 2 3 5 6 (by norm_num [fixture, bracket, area]))

theorem split042536 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 4) (x 2) (x 5) (x 3) (x 6)) ∨ Sgn false (bracket (x 0) (x 4) (x 2) (x 5) (x 3) (x 6)) :=
  signs (bracket_ne hg 0 4 2 5 3 6 (by norm_num [fixture, bracket, area]))

theorem split042635 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 4) (x 2) (x 6) (x 3) (x 5)) ∨ Sgn false (bracket (x 0) (x 4) (x 2) (x 6) (x 3) (x 5)) :=
  signs (bracket_ne hg 0 4 2 6 3 5 (by norm_num [fixture, bracket, area]))

theorem split051234 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 5) (x 1) (x 2) (x 3) (x 4)) ∨ Sgn false (bracket (x 0) (x 5) (x 1) (x 2) (x 3) (x 4)) :=
  signs (bracket_ne hg 0 5 1 2 3 4 (by norm_num [fixture, bracket, area]))

theorem split051236 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 5) (x 1) (x 2) (x 3) (x 6)) ∨ Sgn false (bracket (x 0) (x 5) (x 1) (x 2) (x 3) (x 6)) :=
  signs (bracket_ne hg 0 5 1 2 3 6 (by norm_num [fixture, bracket, area]))

theorem split051246 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 5) (x 1) (x 2) (x 4) (x 6)) ∨ Sgn false (bracket (x 0) (x 5) (x 1) (x 2) (x 4) (x 6)) :=
  signs (bracket_ne hg 0 5 1 2 4 6 (by norm_num [fixture, bracket, area]))

theorem split051324 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 5) (x 1) (x 3) (x 2) (x 4)) ∨ Sgn false (bracket (x 0) (x 5) (x 1) (x 3) (x 2) (x 4)) :=
  signs (bracket_ne hg 0 5 1 3 2 4 (by norm_num [fixture, bracket, area]))

theorem split051326 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 5) (x 1) (x 3) (x 2) (x 6)) ∨ Sgn false (bracket (x 0) (x 5) (x 1) (x 3) (x 2) (x 6)) :=
  signs (bracket_ne hg 0 5 1 3 2 6 (by norm_num [fixture, bracket, area]))

theorem split051346 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 5) (x 1) (x 3) (x 4) (x 6)) ∨ Sgn false (bracket (x 0) (x 5) (x 1) (x 3) (x 4) (x 6)) :=
  signs (bracket_ne hg 0 5 1 3 4 6 (by norm_num [fixture, bracket, area]))

theorem split051423 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 5) (x 1) (x 4) (x 2) (x 3)) ∨ Sgn false (bracket (x 0) (x 5) (x 1) (x 4) (x 2) (x 3)) :=
  signs (bracket_ne hg 0 5 1 4 2 3 (by norm_num [fixture, bracket, area]))

theorem split051426 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 5) (x 1) (x 4) (x 2) (x 6)) ∨ Sgn false (bracket (x 0) (x 5) (x 1) (x 4) (x 2) (x 6)) :=
  signs (bracket_ne hg 0 5 1 4 2 6 (by norm_num [fixture, bracket, area]))

theorem split051436 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 5) (x 1) (x 4) (x 3) (x 6)) ∨ Sgn false (bracket (x 0) (x 5) (x 1) (x 4) (x 3) (x 6)) :=
  signs (bracket_ne hg 0 5 1 4 3 6 (by norm_num [fixture, bracket, area]))

theorem split051623 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 5) (x 1) (x 6) (x 2) (x 3)) ∨ Sgn false (bracket (x 0) (x 5) (x 1) (x 6) (x 2) (x 3)) :=
  signs (bracket_ne hg 0 5 1 6 2 3 (by norm_num [fixture, bracket, area]))

theorem split051624 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 5) (x 1) (x 6) (x 2) (x 4)) ∨ Sgn false (bracket (x 0) (x 5) (x 1) (x 6) (x 2) (x 4)) :=
  signs (bracket_ne hg 0 5 1 6 2 4 (by norm_num [fixture, bracket, area]))

theorem split051634 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 5) (x 1) (x 6) (x 3) (x 4)) ∨ Sgn false (bracket (x 0) (x 5) (x 1) (x 6) (x 3) (x 4)) :=
  signs (bracket_ne hg 0 5 1 6 3 4 (by norm_num [fixture, bracket, area]))

theorem split052346 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 5) (x 2) (x 3) (x 4) (x 6)) ∨ Sgn false (bracket (x 0) (x 5) (x 2) (x 3) (x 4) (x 6)) :=
  signs (bracket_ne hg 0 5 2 3 4 6 (by norm_num [fixture, bracket, area]))

theorem split052436 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 5) (x 2) (x 4) (x 3) (x 6)) ∨ Sgn false (bracket (x 0) (x 5) (x 2) (x 4) (x 3) (x 6)) :=
  signs (bracket_ne hg 0 5 2 4 3 6 (by norm_num [fixture, bracket, area]))

theorem split052634 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 5) (x 2) (x 6) (x 3) (x 4)) ∨ Sgn false (bracket (x 0) (x 5) (x 2) (x 6) (x 3) (x 4)) :=
  signs (bracket_ne hg 0 5 2 6 3 4 (by norm_num [fixture, bracket, area]))

theorem split061234 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 6) (x 1) (x 2) (x 3) (x 4)) ∨ Sgn false (bracket (x 0) (x 6) (x 1) (x 2) (x 3) (x 4)) :=
  signs (bracket_ne hg 0 6 1 2 3 4 (by norm_num [fixture, bracket, area]))

theorem split061235 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 6) (x 1) (x 2) (x 3) (x 5)) ∨ Sgn false (bracket (x 0) (x 6) (x 1) (x 2) (x 3) (x 5)) :=
  signs (bracket_ne hg 0 6 1 2 3 5 (by norm_num [fixture, bracket, area]))

theorem split061245 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 6) (x 1) (x 2) (x 4) (x 5)) ∨ Sgn false (bracket (x 0) (x 6) (x 1) (x 2) (x 4) (x 5)) :=
  signs (bracket_ne hg 0 6 1 2 4 5 (by norm_num [fixture, bracket, area]))

theorem split061324 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 6) (x 1) (x 3) (x 2) (x 4)) ∨ Sgn false (bracket (x 0) (x 6) (x 1) (x 3) (x 2) (x 4)) :=
  signs (bracket_ne hg 0 6 1 3 2 4 (by norm_num [fixture, bracket, area]))

theorem split061325 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 6) (x 1) (x 3) (x 2) (x 5)) ∨ Sgn false (bracket (x 0) (x 6) (x 1) (x 3) (x 2) (x 5)) :=
  signs (bracket_ne hg 0 6 1 3 2 5 (by norm_num [fixture, bracket, area]))

theorem split061345 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 6) (x 1) (x 3) (x 4) (x 5)) ∨ Sgn false (bracket (x 0) (x 6) (x 1) (x 3) (x 4) (x 5)) :=
  signs (bracket_ne hg 0 6 1 3 4 5 (by norm_num [fixture, bracket, area]))

theorem split061423 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 6) (x 1) (x 4) (x 2) (x 3)) ∨ Sgn false (bracket (x 0) (x 6) (x 1) (x 4) (x 2) (x 3)) :=
  signs (bracket_ne hg 0 6 1 4 2 3 (by norm_num [fixture, bracket, area]))

theorem split061425 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 6) (x 1) (x 4) (x 2) (x 5)) ∨ Sgn false (bracket (x 0) (x 6) (x 1) (x 4) (x 2) (x 5)) :=
  signs (bracket_ne hg 0 6 1 4 2 5 (by norm_num [fixture, bracket, area]))

theorem split061435 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 6) (x 1) (x 4) (x 3) (x 5)) ∨ Sgn false (bracket (x 0) (x 6) (x 1) (x 4) (x 3) (x 5)) :=
  signs (bracket_ne hg 0 6 1 4 3 5 (by norm_num [fixture, bracket, area]))

theorem split061523 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 6) (x 1) (x 5) (x 2) (x 3)) ∨ Sgn false (bracket (x 0) (x 6) (x 1) (x 5) (x 2) (x 3)) :=
  signs (bracket_ne hg 0 6 1 5 2 3 (by norm_num [fixture, bracket, area]))

theorem split061524 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 6) (x 1) (x 5) (x 2) (x 4)) ∨ Sgn false (bracket (x 0) (x 6) (x 1) (x 5) (x 2) (x 4)) :=
  signs (bracket_ne hg 0 6 1 5 2 4 (by norm_num [fixture, bracket, area]))

theorem split061534 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 6) (x 1) (x 5) (x 3) (x 4)) ∨ Sgn false (bracket (x 0) (x 6) (x 1) (x 5) (x 3) (x 4)) :=
  signs (bracket_ne hg 0 6 1 5 3 4 (by norm_num [fixture, bracket, area]))

theorem split062345 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 6) (x 2) (x 3) (x 4) (x 5)) ∨ Sgn false (bracket (x 0) (x 6) (x 2) (x 3) (x 4) (x 5)) :=
  signs (bracket_ne hg 0 6 2 3 4 5 (by norm_num [fixture, bracket, area]))

theorem split062435 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 6) (x 2) (x 4) (x 3) (x 5)) ∨ Sgn false (bracket (x 0) (x 6) (x 2) (x 4) (x 3) (x 5)) :=
  signs (bracket_ne hg 0 6 2 4 3 5 (by norm_num [fixture, bracket, area]))

theorem split062534 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 0) (x 6) (x 2) (x 5) (x 3) (x 4)) ∨ Sgn false (bracket (x 0) (x 6) (x 2) (x 5) (x 3) (x 4)) :=
  signs (bracket_ne hg 0 6 2 5 3 4 (by norm_num [fixture, bracket, area]))

theorem split123456 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)) ∨ Sgn false (bracket (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)) :=
  signs (bracket_ne hg 1 2 3 4 5 6 (by norm_num [fixture, bracket, area]))

theorem split123546 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 1) (x 2) (x 3) (x 5) (x 4) (x 6)) ∨ Sgn false (bracket (x 1) (x 2) (x 3) (x 5) (x 4) (x 6)) :=
  signs (bracket_ne hg 1 2 3 5 4 6 (by norm_num [fixture, bracket, area]))

theorem split123645 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 1) (x 2) (x 3) (x 6) (x 4) (x 5)) ∨ Sgn false (bracket (x 1) (x 2) (x 3) (x 6) (x 4) (x 5)) :=
  signs (bracket_ne hg 1 2 3 6 4 5 (by norm_num [fixture, bracket, area]))

theorem split132456 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 1) (x 3) (x 2) (x 4) (x 5) (x 6)) ∨ Sgn false (bracket (x 1) (x 3) (x 2) (x 4) (x 5) (x 6)) :=
  signs (bracket_ne hg 1 3 2 4 5 6 (by norm_num [fixture, bracket, area]))

theorem split132546 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 1) (x 3) (x 2) (x 5) (x 4) (x 6)) ∨ Sgn false (bracket (x 1) (x 3) (x 2) (x 5) (x 4) (x 6)) :=
  signs (bracket_ne hg 1 3 2 5 4 6 (by norm_num [fixture, bracket, area]))

theorem split132645 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 1) (x 3) (x 2) (x 6) (x 4) (x 5)) ∨ Sgn false (bracket (x 1) (x 3) (x 2) (x 6) (x 4) (x 5)) :=
  signs (bracket_ne hg 1 3 2 6 4 5 (by norm_num [fixture, bracket, area]))

theorem split142356 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 1) (x 4) (x 2) (x 3) (x 5) (x 6)) ∨ Sgn false (bracket (x 1) (x 4) (x 2) (x 3) (x 5) (x 6)) :=
  signs (bracket_ne hg 1 4 2 3 5 6 (by norm_num [fixture, bracket, area]))

theorem split142536 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 1) (x 4) (x 2) (x 5) (x 3) (x 6)) ∨ Sgn false (bracket (x 1) (x 4) (x 2) (x 5) (x 3) (x 6)) :=
  signs (bracket_ne hg 1 4 2 5 3 6 (by norm_num [fixture, bracket, area]))

theorem split142635 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 1) (x 4) (x 2) (x 6) (x 3) (x 5)) ∨ Sgn false (bracket (x 1) (x 4) (x 2) (x 6) (x 3) (x 5)) :=
  signs (bracket_ne hg 1 4 2 6 3 5 (by norm_num [fixture, bracket, area]))

theorem split152346 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 1) (x 5) (x 2) (x 3) (x 4) (x 6)) ∨ Sgn false (bracket (x 1) (x 5) (x 2) (x 3) (x 4) (x 6)) :=
  signs (bracket_ne hg 1 5 2 3 4 6 (by norm_num [fixture, bracket, area]))

theorem split152436 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 1) (x 5) (x 2) (x 4) (x 3) (x 6)) ∨ Sgn false (bracket (x 1) (x 5) (x 2) (x 4) (x 3) (x 6)) :=
  signs (bracket_ne hg 1 5 2 4 3 6 (by norm_num [fixture, bracket, area]))

theorem split152634 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 1) (x 5) (x 2) (x 6) (x 3) (x 4)) ∨ Sgn false (bracket (x 1) (x 5) (x 2) (x 6) (x 3) (x 4)) :=
  signs (bracket_ne hg 1 5 2 6 3 4 (by norm_num [fixture, bracket, area]))

theorem split162345 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 1) (x 6) (x 2) (x 3) (x 4) (x 5)) ∨ Sgn false (bracket (x 1) (x 6) (x 2) (x 3) (x 4) (x 5)) :=
  signs (bracket_ne hg 1 6 2 3 4 5 (by norm_num [fixture, bracket, area]))

theorem split162435 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 1) (x 6) (x 2) (x 4) (x 3) (x 5)) ∨ Sgn false (bracket (x 1) (x 6) (x 2) (x 4) (x 3) (x 5)) :=
  signs (bracket_ne hg 1 6 2 4 3 5 (by norm_num [fixture, bracket, area]))

theorem split162534 {x : Fin 7 → Point} (hg : Generic x) :
    Sgn true (bracket (x 1) (x 6) (x 2) (x 5) (x 3) (x 4)) ∨ Sgn false (bracket (x 1) (x 6) (x 2) (x 5) (x 3) (x 4)) :=
  signs (bracket_ne hg 1 6 2 5 3 4 (by norm_num [fixture, bracket, area]))

end SierksmaSevenPoints.Cases
