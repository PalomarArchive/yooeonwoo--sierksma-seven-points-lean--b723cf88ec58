module

public import SierksmaSevenPoints.Cases.Representatives
public import SierksmaSevenPoints.Cases.Impossible

@[expose] public section

namespace SierksmaSevenPoints.Cases

set_option maxHeartbeats 800000 in
theorem nodeppppppp {x : Fin 7 → Point} (hg : Generic x) (hr : RadialOrder x)
    (h123 : Sgn true (area (x 1) (x 2) (x 3)))
    (h124 : Sgn true (area (x 1) (x 2) (x 4)))
    (h125 : Sgn true (area (x 1) (x 2) (x 5)))
    (h126 : Sgn true (area (x 1) (x 2) (x 6)))
    (h134 : Sgn true (area (x 1) (x 3) (x 4)))
    (h135 : Sgn true (area (x 1) (x 3) (x 5)))
    (h136 : Sgn true (area (x 1) (x 3) (x 6))) :
    4 ≤ (tverbergPartitions x).card := by
  have h012 : Sgn true (area (x 0) (x 1) (x 2)) := hr 1 2 (by decide) (by decide)
  have h013 : Sgn true (area (x 0) (x 1) (x 3)) := hr 1 3 (by decide) (by decide)
  have h014 : Sgn true (area (x 0) (x 1) (x 4)) := hr 1 4 (by decide) (by decide)
  have h015 : Sgn true (area (x 0) (x 1) (x 5)) := hr 1 5 (by decide) (by decide)
  have h016 : Sgn true (area (x 0) (x 1) (x 6)) := hr 1 6 (by decide) (by decide)
  have h023 : Sgn true (area (x 0) (x 2) (x 3)) := hr 2 3 (by decide) (by decide)
  have h024 : Sgn true (area (x 0) (x 2) (x 4)) := hr 2 4 (by decide) (by decide)
  have h025 : Sgn true (area (x 0) (x 2) (x 5)) := hr 2 5 (by decide) (by decide)
  have h026 : Sgn true (area (x 0) (x 2) (x 6)) := hr 2 6 (by decide) (by decide)
  have h034 : Sgn true (area (x 0) (x 3) (x 4)) := hr 3 4 (by decide) (by decide)
  have h035 : Sgn true (area (x 0) (x 3) (x 5)) := hr 3 5 (by decide) (by decide)
  have h036 : Sgn true (area (x 0) (x 3) (x 6)) := hr 3 6 (by decide) (by decide)
  have h045 : Sgn true (area (x 0) (x 4) (x 5)) := hr 4 5 (by decide) (by decide)
  have h046 : Sgn true (area (x 0) (x 4) (x 6)) := hr 4 6 (by decide) (by decide)
  have h056 : Sgn true (area (x 0) (x 5) (x 6)) := hr 5 6 (by decide) (by decide)
  rcases signs (hg.area_ne (i := 1) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h145 | h145
  · rcases signs (hg.area_ne (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h146 | h146
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case0 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356
                          · exact case1 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h345 h056 h356 h045 h456 h035)
                          · exact case2 hg h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible012true h345 h036 h346 h035 h356 h034)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h345 h046 h346 h045 h456 h034)
                          · exact case3 hg h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case1 (x := x ∘ e) (hg.comp e) (pa201 h016) (pa201 h026) (pa201 h036) (pa201 h046) (pa201 h056) (pa201 h126) (pa201 h136) (pa201 h146) (pa201 h156) (pa201 h236) (pa201 h246) (pa201 h256) (pa201 h346) (pa201 h356) (pa201 h456) h013 h014 h015 h023 h024 h025 h034 h035 h045 h123 h124 h125 h134 h135 h145 h234 h235 h245).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h345 h046 h346 h045 h456 h034)
                        · exact False.elim (impossible012false h345 h036 h346 h035 h356 h034)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case5 hg h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h456
                          · exact False.elim (impossible023false h345 h056 h356 h045 h456 h035)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case6 hg h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h456
                          · exact case7 hg h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h235 h056 h256 h035 h356 h025)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h245 h056 h256 h045 h456 h025)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![2,3,4,6,5,0,1] : Fin 7 → Fin 7) (by decide)
                            exact (case5 (x := x ∘ e) (hg.comp e) h236 h235 (pa120 h023) (pa120 h123) h246 h245 (pa120 h024) (pa120 h124) (pa021 h256) (pa120 h026) (pa120 h126) (pa120 h025) (pa120 h125) h345 (pa120 h034) (pa120 h134) (pa021 h356) (pa120 h036) (pa120 h136) (pa120 h035) (pa120 h135) (pa201 h013) (pa021 h456) (pa120 h046) (pa120 h146) (pa120 h045) (pa120 h145) (pa201 h014) (pa210 h056) (pa210 h156) (pa201 h015)).trans (count_comp_le x e)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h235 h056 h256 h035 h356 h025)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h245 h056 h256 h045 h456 h025)
                          · exact case9 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h124 h125 h126 h134 h135 h136 h145 h146 h156 h235 h236 h245 h246 h256 h345 h346 h356 h456
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h235 h056 h256 h035 h356 h025)
                        · exact False.elim (impossible012false h345 h036 h346 h035 h356 h034)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h235 h056 h256 h035 h356 h025)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h245 h056 h256 h045 h456 h025)
                          · exact case10 hg h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h124 h125 h126 h134 h135 h136 h145 h146 h156 h235 h236 h245 h246 h256 h345 h346 h456
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h245 h026 h246 h025 h256 h024)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h234 h046 h246 h034 h346 h024)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h235 h056 h256 h035 h356 h025)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h245 h046 h246 h045 h456 h024)
                          · exact case11 hg h012 h013 h014 h023 h024 h025 h026 h034 h035 h036 h045 h046 h124 h125 h126 h134 h135 h136 h145 h146 h156 h235 h245 h246 h256 h345 h346 h356
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h234 h046 h246 h034 h346 h024)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h235 h056 h256 h035 h356 h025)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h245 h046 h246 h045 h456 h024)
                          · exact case12 hg h013 h014 h016 h023 h024 h025 h034 h035 h036 h045 h046 h124 h125 h126 h134 h136 h145 h146 h156 h235 h245 h246 h256 h345 h346
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h234 h045 h245 h034 h345 h024)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case2 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h036) (pa201 h046) (pa201 h056) (pa201 h126) (pa201 h136) (pa201 h146) (pa201 h156) (pa201 h236) (pa201 h246) (pa201 h256) (pa201 h346) (pa201 h356) (pa201 h456) h013 h014 h015 h023 h024 h025 h034 h035 h045 h123 h124 h125 h134 h135 h145 h234 h235 h245).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h245 h046 h246 h045 h456 h024)
                        · exact False.elim (impossible012false h345 h036 h346 h035 h356 h034)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case14 hg h013 h014 h015 h023 h024 h026 h034 h035 h036 h045 h046 h056 h124 h125 h126 h134 h135 h145 h146 h156 h234 h236 h245 h246 h256 h345 h346 h356
                          · exact False.elim (impossible013false h245 h046 h246 h045 h456 h024)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case15 hg h013 h014 h015 h023 h024 h026 h034 h035 h036 h045 h046 h124 h125 h126 h134 h135 h145 h146 h156 h234 h236 h245 h246 h256 h345 h346 h456
                          · exact False.elim (impossible013false h245 h046 h246 h045 h456 h024)
                  · exact False.elim (impossible012false h245 h026 h246 h025 h256 h024)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h234 h045 h245 h034 h345 h024)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h234 h046 h246 h034 h346 h024)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case16 h024 h034 h045 h046 h124 h134 h145 h146 h245 h246 h345 h346
                          · exact False.elim (impossible023false h245 h056 h256 h045 h456 h025)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case17 h024 h034 h045 h046 h124 h134 h145 h146 h245 h246 h345 h346
                          · exact False.elim (impossible023false h245 h056 h256 h045 h456 h025)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h234 h045 h245 h034 h345 h024)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h234 h046 h246 h034 h346 h024)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h235 h056 h256 h035 h356 h025)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case18 h024 h034 h045 h046 h124 h134 h145 h146 h245 h246 h345 h346
                          · exact case19 h024 h034 h045 h046 h124 h134 h145 h146 h245 h246 h345 h346
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible012true h234 h026 h236 h024 h246 h023)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h235 h026 h236 h025 h256 h023)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h234 h036 h236 h034 h346 h023)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h235 h036 h236 h035 h356 h023)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h245 h046 h246 h045 h456 h024)
                          · exact case20 hg h012 h013 h014 h015 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h234 h036 h236 h034 h346 h023)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h235 h036 h236 h035 h356 h023)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h245 h046 h246 h045 h456 h024)
                          · exact case21 hg h013 h014 h016 h023 h024 h025 h034 h035 h036 h045 h046 h124 h125 h126 h134 h136 h145 h146 h156 h235 h245 h246 h256 h345 h346
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible012true h234 h026 h236 h024 h246 h023)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h235 h026 h236 h025 h256 h023)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h234 h045 h245 h034 h345 h024)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h234 h036 h236 h034 h346 h023)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h235 h036 h236 h035 h356 h023)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case22 h024 h034 h045 h046 h124 h134 h145 h146 h245 h246 h345 h346
                          · exact case23 h024 h034 h045 h046 h124 h134 h145 h146 h245 h246 h345 h346
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible012true h234 h025 h235 h024 h245 h023)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h234 h035 h235 h034 h345 h023)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case3 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h036) (pa201 h046) (pa201 h056) (pa201 h126) (pa201 h136) (pa201 h146) (pa201 h156) (pa201 h236) (pa201 h246) (pa201 h256) (pa201 h346) (pa201 h356) (pa201 h456) h013 h014 h015 h023 h024 h025 h034 h035 h045 h123 h124 h125 h134 h135 h145 h234 h235 h245 h345).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h245 h046 h246 h045 h456 h024)
                        · exact False.elim (impossible013false h235 h036 h236 h035 h356 h023)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case25 hg h013 h014 h015 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h124 h125 h126 h134 h135 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356
                          · exact False.elim (impossible013false h245 h046 h246 h045 h456 h024)
                        · exact False.elim (impossible013false h235 h036 h236 h035 h356 h023)
                  · exact False.elim (impossible012false h235 h026 h236 h025 h256 h023)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h234 h035 h235 h034 h345 h023)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h234 h046 h246 h034 h346 h024)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case26 h024 h034 h045 h046 h124 h134 h145 h146 h245 h246 h345 h346
                          · exact False.elim (impossible023false h245 h056 h256 h045 h456 h025)
                        · exact False.elim (impossible013false h235 h036 h236 h035 h356 h023)
                  · exact False.elim (impossible012false h235 h026 h236 h025 h256 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible012true h234 h025 h235 h024 h245 h023)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible012true h234 h026 h236 h024 h246 h023)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h234 h035 h235 h034 h345 h023)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h234 h036 h236 h034 h346 h023)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,1,4,3,2] : Fin 7 → Fin 7) (by decide)
                            exact (case19 (x := x ∘ e) (pa201 h045) (pa201 h145) (pa210 h345) (pa210 h245) (pa201 h046) (pa201 h146) (pa210 h346) (pa210 h246) (pa021 h034) (pa021 h024) (pa021 h134) (pa021 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h245 h056 h256 h045 h456 h025)
                        · exact False.elim (impossible023false h235 h056 h256 h035 h356 h025)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h234 h035 h235 h034 h345 h023)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h234 h036 h236 h034 h346 h023)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case28 h024 h034 h045 h046 h124 h134 h145 h146 h245 h246 h345 h346
                          · exact False.elim (impossible023false h345 h056 h356 h045 h456 h035)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case29 h024 h034 h045 h046 h124 h134 h145 h146 h245 h246 h345 h346
                          · exact case30 h024 h034 h045 h046 h124 h134 h145 h146 h245 h246 h345 h346
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,1,2,3,4] : Fin 7 → Fin 7) (by decide)
                            exact (case1 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h156) (pa120 h256) (pa120 h356) (pa120 h456) (pa201 h015) (pa201 h025) (pa201 h035) (pa201 h045) (pa201 h125) (pa201 h135) (pa201 h145) (pa201 h235) (pa201 h245) (pa201 h345) (pa201 h026) (pa201 h036) (pa201 h046) (pa201 h126) (pa201 h136) (pa201 h146) (pa201 h236) (pa201 h246) (pa201 h346) h012 h013 h014 h023 h024 h034 h123 h124 h134).trans (count_comp_le x e)
                          · exact case32 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h345 h056 h356 h045 h456 h035)
                          · exact case33 hg h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356
                      · exact False.elim (impossible013false h234 h036 h236 h034 h346 h023)
                    · exact False.elim (impossible013false h234 h035 h235 h034 h345 h023)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h235 h056 h256 h035 h356 h025)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h245 h056 h256 h045 h456 h025)
                          · exact case34 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                      · exact False.elim (impossible013false h234 h036 h236 h034 h346 h023)
                    · exact False.elim (impossible013false h234 h035 h235 h034 h345 h023)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
              · exact False.elim (impossible012false h234 h025 h235 h024 h245 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h235 h026 h236 h025 h256 h023)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h235 h036 h236 h035 h356 h023)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h245 h056 h256 h045 h456 h025)
                          · exact case35 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356
                      · exact False.elim (impossible023false h234 h046 h246 h034 h346 h024)
                    · exact False.elim (impossible013false h234 h035 h235 h034 h345 h023)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h235 h026 h236 h025 h256 h023)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h235 h036 h236 h035 h356 h023)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h245 h046 h246 h045 h456 h024)
                          · exact case36 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h045 h046 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h245 h246 h256 h345 h346 h356
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h235 h036 h236 h035 h356 h023)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h245 h046 h246 h045 h456 h024)
                          · exact case37 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h245 h246 h256 h345 h346 h356
                    · exact False.elim (impossible013false h234 h035 h235 h034 h345 h023)
              · exact False.elim (impossible012false h234 h025 h235 h024 h245 h023)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case5 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h036) (pa201 h046) (pa201 h056) (pa201 h126) (pa201 h136) (pa201 h146) (pa201 h156) (pa201 h236) (pa201 h246) (pa201 h256) (pa201 h346) (pa201 h356) h013 h014 h015 h023 h024 h025 h034 h035 h045 h123 h124 h125 h134 h135 h145 h234 h235 h345).trans (count_comp_le x e)
                          · exact case39 hg h012 h013 h014 h015 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356
                        · exact False.elim (impossible013false h235 h036 h236 h035 h356 h023)
                      · exact False.elim (impossible013false h234 h036 h236 h034 h346 h023)
                    · exact False.elim (impossible023false h234 h045 h245 h034 h345 h024)
                  · exact False.elim (impossible012false h235 h026 h236 h025 h256 h023)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case6 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h036) (pa201 h046) (pa201 h056) (pa201 h126) (pa201 h136) (pa201 h146) (pa201 h156) (pa201 h236) (pa201 h246) (pa201 h256) (pa201 h346) (pa201 h356) h013 h014 h015 h023 h024 h025 h034 h035 h045 h123 h124 h125 h134 h135 h145 h234 h235 h345).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h245 h046 h246 h045 h456 h024)
                        · exact False.elim (impossible013false h235 h036 h236 h035 h356 h023)
                      · exact False.elim (impossible013false h234 h036 h236 h034 h346 h023)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case7 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h036) (pa201 h046) (pa201 h056) (pa201 h126) (pa201 h136) (pa201 h146) (pa201 h156) (pa201 h236) (pa201 h246) (pa201 h256) (pa201 h346) (pa201 h356) (pa201 h456) h012 h013 h014 h015 h023 h024 h025 h034 h035 h045 h123 h124 h125 h134 h135 h145 h234 h235 h245 h345).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h245 h046 h246 h045 h456 h024)
                        · exact False.elim (impossible013false h235 h036 h236 h035 h356 h023)
                      · exact False.elim (impossible013false h234 h036 h236 h034 h346 h023)
                  · exact False.elim (impossible012false h235 h026 h236 h025 h256 h023)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![4,5,6,0,1,3,2] : Fin 7 → Fin 7) (by decide)
                            exact (case2 (x := x ∘ e) (hg.comp e) (pa120 h045) (pa120 h145) (pa120 h345) (pa120 h245) (pa120 h046) (pa120 h146) (pa120 h346) (pa120 h246) (pa201 h014) (pa201 h034) (pa201 h024) (pa201 h134) (pa201 h124) (pa210 h234) (pa120 h156) (pa120 h356) (pa120 h256) (pa201 h015) (pa201 h035) (pa201 h025) (pa201 h135) (pa201 h125) (pa210 h235) (pa201 h016) (pa201 h036) (pa201 h026) (pa201 h136) (pa201 h126) (pa210 h236) h013 h012 (pa021 h023)).trans (count_comp_le x e)
                          · exact case43 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                        · exact False.elim (impossible023false h235 h056 h256 h035 h356 h025)
                      · exact False.elim (impossible023false h234 h046 h246 h034 h346 h024)
                    · exact False.elim (impossible023false h234 h045 h245 h034 h345 h024)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h245 h056 h256 h045 h456 h025)
                          · exact case44 hg h012 h013 h014 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h123 h124 h134 h135 h136 h145 h146 h156 h236 h245 h246 h256 h345 h346 h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h245 h056 h256 h045 h456 h025)
                          · exact case45 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h235 h236 h245 h246 h256 h345 h346 h356
                      · exact False.elim (impossible023false h234 h046 h246 h034 h346 h024)
                    · exact False.elim (impossible023false h234 h045 h245 h034 h345 h024)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h245 h026 h246 h025 h256 h024)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h245 h046 h246 h045 h456 h024)
                          · exact case46 hg h012 h013 h014 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h123 h124 h126 h134 h135 h136 h145 h146 h156 h236 h245 h246 h256 h345 h346 h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h245 h046 h246 h045 h456 h024)
                          · exact case47 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h235 h236 h245 h246 h256 h345 h346 h356
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible012true h345 h036 h346 h035 h356 h034)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h245 h046 h246 h045 h456 h024)
                          · exact case48 h012 h013 h014 h023 h024 h025 h026 h034 h035 h036 h045 h124 h125 h126 h134 h135 h136 h145 h146 h156 h235 h245 h246 h256 h345 h346 h356
                    · exact False.elim (impossible023false h234 h045 h245 h034 h345 h024)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case49 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356
                          · exact False.elim (impossible013false h245 h046 h246 h045 h456 h024)
                        · exact False.elim (impossible023false h235 h056 h256 h035 h356 h025)
                      · exact False.elim (impossible023false h234 h046 h246 h034 h346 h024)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case50 hg h012 h013 h014 h015 h023 h024 h025 h026 h034 h035 h036 h046 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h236 h245 h246 h256 h345 h346 h356
                          · exact False.elim (impossible013false h245 h046 h246 h045 h456 h024)
                        · exact False.elim (impossible023false h235 h056 h256 h035 h356 h025)
                      · exact False.elim (impossible023false h234 h046 h246 h034 h346 h024)
                  · exact False.elim (impossible012false h245 h026 h246 h025 h256 h024)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,1,3,4,2] : Fin 7 → Fin 7) (by decide)
                            exact (case11 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h156) (pa120 h356) (pa201 h015) (pa201 h035) (pa201 h045) (pa201 h025) (pa201 h135) (pa201 h145) (pa201 h125) (pa201 h345) (pa210 h235) (pa201 h036) (pa201 h046) (pa201 h026) (pa201 h136) (pa201 h146) (pa201 h126) (pa201 h346) (pa210 h236) (pa210 h246) h014 h034 (pa021 h023) (pa021 h024) h134 (pa021 h123) (pa021 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h245 h056 h256 h045 h456 h025)
                        · exact False.elim (impossible023false h235 h056 h256 h035 h356 h025)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible012true h345 h036 h346 h035 h356 h034)
                        · exact False.elim (impossible023false h235 h056 h256 h035 h356 h025)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case52 hg h012 h013 h014 h015 h023 h024 h025 h026 h034 h036 h045 h046 h123 h124 h125 h134 h135 h136 h145 h146 h156 h234 h245 h246 h345 h346 h356
                          · exact False.elim (impossible023false h245 h056 h256 h045 h456 h025)
                        · exact False.elim (impossible023false h235 h056 h256 h035 h356 h025)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,1,4,3,2] : Fin 7 → Fin 7) (by decide)
                            exact (case18 (x := x ∘ e) (pa201 h045) (pa201 h145) (pa210 h345) (pa210 h245) (pa201 h046) (pa201 h146) (pa210 h346) (pa210 h246) (pa021 h034) (pa021 h024) (pa021 h134) (pa021 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h245 h056 h256 h045 h456 h025)
                        · exact False.elim (impossible023false h235 h056 h256 h035 h356 h025)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case54 hg h012 h014 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h245 h246 h256 h345 h346 h356 h456
                          · exact case55 hg h012 h013 h014 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h245 h246 h256 h345 h346 h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h345 h056 h356 h045 h456 h035)
                          · exact case56 h012 h014 h015 h023 h025 h026 h034 h035 h036 h045 h046 h124 h125 h126 h134 h135 h136 h145 h146 h156 h245 h246 h345 h346 h356
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible012true h345 h036 h346 h035 h356 h034)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h345 h046 h346 h045 h456 h034)
                          · exact case57 h012 h014 h023 h024 h025 h026 h034 h035 h045 h046 h124 h126 h134 h135 h136 h145 h146 h156 h245 h246 h345 h346 h356
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case58 hg h012 h013 h014 h015 h023 h024 h025 h026 h034 h036 h045 h046 h123 h124 h125 h134 h135 h136 h145 h146 h156 h234 h245 h246 h345 h346 h356
                          · exact False.elim (impossible013false h345 h046 h346 h045 h456 h034)
                        · exact False.elim (impossible012false h345 h036 h346 h035 h356 h034)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case59 h024 h034 h045 h046 h124 h134 h145 h146 h245 h246 h345 h346
                          · exact False.elim (impossible023false h345 h056 h356 h045 h456 h035)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case60 h024 h034 h045 h046 h124 h134 h145 h146 h245 h246 h345 h346
                          · exact case61 h024 h034 h045 h046 h124 h134 h145 h146 h245 h246 h345 h346
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,3,4,6,5,0] : Fin 7 → Fin 7) (by decide)
                            exact (case1 (x := x ∘ e) (hg.comp e) h123 h124 h126 h125 (pa120 h012) h134 h136 h135 (pa120 h013) h146 h145 (pa120 h014) (pa021 h156) (pa120 h016) (pa120 h015) h236 h235 (pa120 h023) h246 h245 (pa120 h024) (pa021 h256) (pa120 h026) (pa120 h025) h346 h345 (pa120 h034) (pa021 h356) (pa120 h036) (pa120 h035) (pa021 h456) (pa120 h046) (pa120 h045)).trans (count_comp_le x e)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,3,4,6,5,0] : Fin 7 → Fin 7) (by decide)
                            exact (case32 (x := x ∘ e) (hg.comp e) h123 h124 h126 h125 (pa120 h012) h134 h136 h135 (pa120 h013) h146 h145 (pa120 h014) (pa021 h156) (pa120 h016) (pa120 h015) h234 h236 h235 (pa120 h023) h246 h245 (pa120 h024) (pa021 h256) (pa120 h026) (pa120 h025) h346 h345 (pa120 h034) (pa021 h356) (pa120 h036) (pa120 h035) (pa021 h456) (pa120 h046) (pa120 h045)).trans (count_comp_le x e)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · exact False.elim (impossible012false h345 h036 h346 h035 h356 h034)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,3,4,6,5,0] : Fin 7 → Fin 7) (by decide)
                            exact (case39 (x := x ∘ e) (hg.comp e) h123 h124 h126 h125 h134 h136 h135 (pa120 h013) h146 h145 (pa120 h014) (pa021 h156) (pa120 h016) (pa120 h015) h236 h235 (pa120 h023) h246 h245 (pa120 h024) (pa021 h256) (pa120 h026) (pa120 h025) h346 h345 (pa120 h034) (pa021 h356) (pa120 h036) (pa120 h035) (pa021 h456) (pa120 h046) (pa120 h045)).trans (count_comp_le x e)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h234 h046 h246 h034 h346 h024)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![2,3,6,4,5,0,1] : Fin 7 → Fin 7) (by decide)
                            exact (case49 (x := x ∘ e) (hg.comp e) h236 h234 h235 (pa120 h023) (pa120 h123) (pa021 h246) (pa021 h256) (pa120 h026) (pa120 h126) h245 (pa120 h024) (pa120 h124) (pa120 h025) (pa120 h125) (pa021 h356) (pa120 h036) (pa120 h136) h345 (pa120 h034) (pa120 h134) (pa120 h035) (pa120 h135) (pa201 h013) (pa201 h456) (pa210 h046) (pa210 h146) (pa210 h056) (pa210 h156) (pa201 h016) (pa120 h045) (pa120 h145) (pa201 h014)).trans (count_comp_le x e)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h234 h046 h246 h034 h346 h024)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · exact case66 hg h013 h014 h016 h023 h024 h025 h034 h035 h036 h045 h046 h124 h125 h126 h134 h136 h145 h146 h156 h234 h235 h245 h246 h256 h345 h346 h456
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · exact False.elim (impossible012false h245 h026 h246 h025 h256 h024)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h234 h045 h245 h034 h345 h024)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h234 h046 h246 h034 h346 h024)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![2,3,6,5,4,0,1] : Fin 7 → Fin 7) (by decide)
                            exact (case26 (x := x ∘ e) (pa021 h246) (pa021 h245) (pa120 h024) (pa120 h124) (pa021 h346) (pa021 h345) (pa120 h034) (pa120 h134) (pa210 h046) (pa210 h146) (pa210 h045) (pa210 h145)).trans (count_comp_le x e)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible012true h234 h026 h236 h024 h246 h023)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h234 h036 h236 h034 h346 h023)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · exact case68 hg h012 h013 h014 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h234 h036 h236 h034 h346 h023)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · exact case69 hg h013 h014 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h124 h125 h126 h134 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h456
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible012true h234 h026 h236 h024 h246 h023)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h234 h045 h245 h034 h345 h024)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h234 h036 h236 h034 h346 h023)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · exact case70 h024 h034 h045 h046 h124 h134 h145 h146 h245 h246 h345 h346
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible012true h234 h025 h235 h024 h245 h023)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · exact False.elim (impossible012false h235 h026 h236 h025 h256 h023)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · exact False.elim (impossible012false h235 h026 h236 h025 h256 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible012true h234 h025 h235 h024 h245 h023)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible012true h234 h026 h236 h024 h246 h023)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h234 h035 h235 h034 h345 h023)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h234 h036 h236 h034 h346 h023)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · exact case71 h024 h034 h045 h046 h124 h134 h145 h146 h245 h246 h345 h346
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · exact case72 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                      · exact False.elim (impossible013false h234 h036 h236 h034 h346 h023)
                    · exact False.elim (impossible013false h234 h035 h235 h034 h345 h023)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
              · exact False.elim (impossible012false h234 h025 h235 h024 h245 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · exact case73 hg h012 h013 h014 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                      · exact False.elim (impossible023false h234 h046 h246 h034 h346 h024)
                    · exact False.elim (impossible013false h234 h035 h235 h034 h345 h023)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · exact case74 hg h012 h013 h014 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · exact case75 hg h012 h013 h014 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                    · exact False.elim (impossible013false h234 h035 h235 h034 h345 h023)
              · exact False.elim (impossible012false h234 h025 h235 h024 h245 h023)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · exact False.elim (impossible012false h235 h026 h236 h025 h256 h023)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · exact False.elim (impossible012false h235 h026 h236 h025 h256 h023)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · exact case76 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356
                      · exact False.elim (impossible023false h234 h046 h246 h034 h346 h024)
                    · exact False.elim (impossible023false h234 h045 h245 h034 h345 h024)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · exact case77 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · exact case78 hg h012 h013 h014 h016 h023 h024 h025 h026 h034 h035 h036 h045 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h245 h246 h256 h345 h346 h356
                    · exact False.elim (impossible023false h234 h045 h245 h034 h345 h024)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · exact False.elim (impossible012false h245 h026 h246 h025 h256 h024)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · exact case79 hg h012 h013 h014 h015 h016 h023 h025 h026 h034 h035 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h245 h246 h256 h345 h346 h356
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · exact case80 hg h012 h013 h014 h016 h023 h024 h025 h026 h034 h035 h045 h046 h123 h124 h126 h134 h135 h136 h145 h146 h234 h235 h245 h246 h345 h346 h356
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · exact False.elim (impossible012false h345 h036 h346 h035 h356 h034)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · exact case81 h024 h034 h045 h046 h124 h134 h145 h146 h245 h246 h345 h346
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · exact False.elim (impossible012true h145 h016 h146 h015 h156 h014)
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,3,6,4,5,0] : Fin 7 → Fin 7) (by decide)
                            exact (case6 (x := x ∘ e) (hg.comp e) h126 h124 h125 (pa120 h012) h136 h134 h135 (pa120 h013) (pa021 h146) (pa021 h156) (pa120 h016) h145 (pa120 h014) h234 h235 (pa120 h023) (pa021 h246) (pa021 h256) (pa120 h026) h245 (pa120 h024) (pa120 h025) (pa021 h346) (pa021 h356) (pa120 h036) h345 (pa120 h034) (pa120 h035) (pa201 h456) (pa210 h046) (pa120 h045)).trans (count_comp_le x e)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,3,6,4,5,0] : Fin 7 → Fin 7) (by decide)
                            exact (case15 (x := x ∘ e) (hg.comp e) h126 h124 h125 h136 h134 (pa120 h013) (pa021 h146) (pa021 h156) (pa120 h016) h145 (pa120 h014) h234 h235 (pa120 h023) (pa021 h246) (pa021 h256) h245 (pa120 h024) (pa120 h025) (pa021 h346) (pa120 h036) h345 (pa120 h034) (pa120 h035) (pa201 h456) (pa210 h046) (pa120 h045)).trans (count_comp_le x e)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h234 h045 h245 h034 h345 h024)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![2,3,6,5,4,0,1] : Fin 7 → Fin 7) (by decide)
                            exact (case25 (x := x ∘ e) (hg.comp e) h235 h234 (pa120 h023) (pa021 h256) (pa021 h246) (pa120 h026) (pa120 h126) (pa021 h245) (pa120 h025) (pa120 h125) (pa120 h024) (pa120 h124) (pa201 h012) (pa021 h346) (pa120 h036) (pa120 h136) (pa021 h345) (pa120 h035) (pa120 h034) (pa120 h134) (pa201 h013) (pa210 h456) (pa210 h056) (pa210 h156) (pa210 h046) (pa210 h146) (pa201 h016) (pa210 h045) (pa210 h145) (pa201 h015)).trans (count_comp_le x e)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case85 hg h012 h013 h014 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case86 hg h013 h014 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h124 h125 h126 h134 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h456
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h234 h045 h245 h034 h345 h024)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case87 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h046 h056 h123 h124 h125 h126 h134 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible012true h234 h025 h235 h024 h245 h023)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · exact False.elim (impossible012false h235 h026 h236 h025 h256 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible012true h234 h025 h235 h024 h245 h023)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h234 h035 h235 h034 h345 h023)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case88 hg h014 h015 h016 h023 h024 h034 h046 h056 h123 h124 h125 h126 h134 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h456
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
              · exact False.elim (impossible012false h234 h025 h235 h024 h245 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case89 hg h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                    · exact False.elim (impossible013false h234 h035 h235 h034 h345 h023)
              · exact False.elim (impossible012false h234 h025 h235 h024 h245 h023)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case90 hg h012 h014 h015 h016 h023 h024 h025 h026 h035 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                    · exact False.elim (impossible023false h234 h045 h245 h034 h345 h024)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case91 h014 h016 h023 h024 h025 h034 h035 h045 h046 h124 h126 h134 h135 h136 h145 h146 h156 h234 h235 h245 h345 h346 h356
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case92 hg h012 h013 h014 h015 h016 h023 h024 h026 h034 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
  · rcases signs (hg.area_ne (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h146 | h146
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,3,5,4,6,0] : Fin 7 → Fin 7) (by decide)
                            exact (case5 (x := x ∘ e) (hg.comp e) h125 h124 h126 (pa120 h012) h135 h134 h136 (pa120 h013) (pa021 h145) h156 (pa120 h015) h146 (pa120 h014) h234 h236 (pa120 h023) (pa021 h245) h256 (pa120 h025) h246 (pa120 h024) (pa120 h026) (pa021 h345) h356 (pa120 h035) h346 (pa120 h034) (pa120 h036) (pa102 h456) (pa210 h045) (pa120 h046)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible012false h345 h036 h346 h035 h356 h034)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,3,5,4,6,0] : Fin 7 → Fin 7) (by decide)
                            exact (case14 (x := x ∘ e) (hg.comp e) h125 h124 h126 h135 h134 (pa120 h013) (pa021 h145) h156 (pa120 h015) h146 (pa120 h014) (pa120 h016) h234 h236 (pa120 h023) (pa021 h245) h256 h246 (pa120 h024) (pa120 h026) (pa021 h345) (pa120 h035) h346 (pa120 h034) (pa120 h036) (pa102 h456) (pa210 h045) (pa120 h056)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,3,5,4,6,0] : Fin 7 → Fin 7) (by decide)
                            exact (case25 (x := x ∘ e) (hg.comp e) h125 h124 h126 h135 h134 h136 (pa120 h013) (pa021 h145) h156 (pa120 h015) h146 (pa120 h014) (pa120 h016) h234 h236 (pa120 h023) (pa021 h245) h256 h246 (pa120 h024) (pa120 h026) (pa021 h345) h356 (pa120 h035) h346 (pa120 h034) (pa120 h036) (pa102 h456) (pa210 h045) (pa120 h056)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                  · exact False.elim (impossible012false h245 h026 h246 h025 h256 h024)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h234 h046 h246 h034 h346 h024)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![2,3,5,6,4,0,1] : Fin 7 → Fin 7) (by decide)
                            exact (case14 (x := x ∘ e) (hg.comp e) h236 h234 (pa120 h023) h256 (pa021 h245) (pa120 h125) (pa021 h246) (pa120 h026) (pa120 h126) (pa120 h024) (pa120 h124) (pa201 h012) (pa021 h345) (pa120 h035) (pa120 h135) (pa021 h346) (pa120 h036) (pa120 h034) (pa120 h134) (pa201 h013) (pa120 h456) (pa120 h156) (pa210 h045) (pa210 h145) (pa201 h015) (pa210 h046) (pa210 h146) (pa201 h016)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case97 hg h012 h013 h014 h015 h016 h023 h024 h026 h034 h035 h036 h045 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h236 h245 h246 h256 h345 h346 h356 h456
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h234 h046 h246 h034 h346 h024)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h235 h056 h256 h035 h356 h025)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![2,3,6,5,4,0,1] : Fin 7 → Fin 7) (by decide)
                            exact (case52 (x := x ∘ e) (hg.comp e) h236 h235 h234 (pa120 h023) (pa021 h256) (pa021 h246) (pa120 h026) (pa120 h126) (pa021 h245) (pa120 h125) (pa120 h024) (pa120 h124) (pa021 h356) (pa021 h346) (pa120 h036) (pa021 h345) (pa120 h035) (pa120 h135) (pa120 h034) (pa120 h134) (pa201 h013) (pa210 h456) (pa210 h046) (pa210 h146) (pa210 h045) (pa210 h145) (pa201 h015)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible012true h234 h026 h236 h024 h246 h023)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h235 h026 h236 h025 h256 h023)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h234 h036 h236 h034 h346 h023)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h235 h036 h236 h035 h356 h023)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case99 hg h014 h015 h016 h023 h024 h026 h034 h035 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case9 (x := x ∘ e) (hg.comp e) (pa201 h016) (pa201 h026) (pa201 h036) (pa201 h046) (pa201 h056) (pa201 h126) (pa201 h136) (pa201 h146) (pa201 h156) (pa201 h236) (pa201 h246) (pa201 h256) (pa201 h346) (pa201 h356) (pa201 h456) h013 h014 h015 h023 h024 h025 h034 h035 h045 h124 h125 h134 h135 h145 h234 h235 h245 h345).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h235 h036 h236 h035 h356 h023)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,4,3,5] : Fin 7 → Fin 7) (by decide)
                            exact (case97 (x := x ∘ e) (hg.comp e) (pa201 h016) (pa201 h026) (pa201 h046) (pa201 h036) (pa201 h056) (pa201 h126) (pa201 h146) (pa201 h156) (pa201 h246) (pa201 h236) (pa201 h256) (pa210 h346) h014 h013 h015 h024 h023 h025 (pa021 h034) h045 h035 h124 h125 (pa021 h134) h145 h135 (pa021 h234) h245 h235 (pa102 h345)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h235 h036 h236 h035 h356 h023)
                  · exact False.elim (impossible012false h235 h026 h236 h025 h256 h023)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h234 h046 h246 h034 h346 h024)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case102 hg h012 h013 h014 h015 h016 h023 h024 h026 h034 h035 h036 h045 h056 h123 h124 h125 h126 h134 h135 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h235 h036 h236 h035 h356 h023)
                  · exact False.elim (impossible012false h235 h026 h236 h025 h256 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible012true h234 h026 h236 h024 h246 h023)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h234 h036 h236 h034 h346 h023)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case103 hg h015 h023 h024 h025 h026 h034 h035 h045 h056 h124 h125 h126 h134 h135 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible023false h235 h056 h256 h035 h356 h025)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h234 h036 h236 h034 h346 h023)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case104 hg h015 h023 h024 h034 h045 h056 h124 h125 h126 h134 h135 h145 h146 h156 h234 h245 h246 h256 h345 h346 h356
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case105 hg h012 h013 h015 h016 h023 h024 h034 h035 h045 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h245 h246 h256 h345 h346 h356
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · exact False.elim (impossible012false h234 h025 h235 h024 h245 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · exact False.elim (impossible012false h234 h025 h235 h024 h245 h023)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case10 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h036) (pa201 h046) (pa201 h056) (pa201 h126) (pa201 h136) (pa201 h146) (pa201 h156) (pa201 h236) (pa201 h246) (pa201 h256) (pa201 h346) (pa201 h356) h013 h014 h015 h023 h024 h025 h034 h035 h045 h124 h125 h134 h135 h145 h234 h235 h345).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h235 h036 h236 h035 h356 h023)
                      · exact False.elim (impossible013false h234 h036 h236 h034 h346 h023)
                  · exact False.elim (impossible012false h235 h026 h236 h025 h256 h023)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case107 hg h012 h014 h015 h016 h023 h024 h026 h035 h036 h045 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible023false h235 h056 h256 h035 h356 h025)
                      · exact False.elim (impossible023false h234 h046 h246 h034 h346 h024)
                  · exact False.elim (impossible012false h245 h026 h246 h025 h256 h024)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case108 h014 h015 h023 h026 h034 h036 h045 h124 h125 h134 h135 h136 h145 h146 h156 h234 h236 h245 h246 h345 h346 h356
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible023false h235 h056 h256 h035 h356 h025)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case109 hg h012 h013 h014 h015 h016 h023 h024 h025 h034 h045 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h236 h245 h246 h345 h346
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible023false h235 h056 h256 h035 h356 h025)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case110 h014 h015 h023 h026 h034 h036 h045 h124 h125 h134 h135 h136 h145 h146 h156 h234 h236 h245 h246 h345 h346 h356
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible012false h345 h036 h346 h035 h356 h034)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case111 hg h012 h013 h014 h015 h016 h023 h024 h025 h034 h045 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h236 h245 h246 h256 h345 h346
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case112 h015 h023 h024 h034 h045 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h245 h246 h256 h345 h346 h356
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
      · exact False.elim (impossible012false h145 h016 h146 h015 h156 h014)
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,3,5,6,4,0] : Fin 7 → Fin 7) (by decide)
                            exact (case2 (x := x ∘ e) (hg.comp e) h125 h126 h124 (pa120 h012) h135 h136 h134 (pa120 h013) h156 (pa021 h145) (pa120 h015) (pa021 h146) (pa120 h016) (pa120 h014) h236 h234 (pa120 h023) h256 (pa021 h245) (pa120 h025) (pa021 h246) (pa120 h026) (pa120 h024) h356 (pa021 h345) (pa120 h035) (pa021 h346) (pa120 h036) (pa120 h034) (pa120 h456) (pa120 h056) (pa210 h045)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,3,5,6,4,0] : Fin 7 → Fin 7) (by decide)
                            exact (case33 (x := x ∘ e) (hg.comp e) h125 h126 h124 (pa120 h012) h135 h136 h134 (pa120 h013) h156 (pa021 h145) (pa120 h015) (pa021 h146) (pa120 h016) h235 h236 h234 (pa120 h023) h256 (pa021 h245) (pa120 h025) (pa021 h246) (pa120 h026) (pa120 h024) h356 (pa021 h345) (pa120 h035) (pa021 h346) (pa120 h036) (pa120 h034) (pa120 h456) (pa120 h056) (pa210 h045)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h235 h056 h256 h035 h356 h025)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![2,3,6,5,4,0,1] : Fin 7 → Fin 7) (by decide)
                            exact (case50 (x := x ∘ e) (hg.comp e) h236 h235 h234 (pa120 h023) (pa021 h256) (pa021 h246) (pa120 h026) (pa120 h126) (pa021 h245) (pa120 h025) (pa120 h125) (pa120 h124) (pa021 h356) (pa021 h346) (pa120 h036) (pa120 h136) (pa021 h345) (pa120 h035) (pa120 h135) (pa120 h034) (pa120 h134) (pa201 h013) (pa210 h456) (pa210 h156) (pa210 h046) (pa210 h146) (pa201 h016) (pa210 h045) (pa210 h145) (pa201 h015)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h235 h026 h236 h025 h256 h023)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h235 h036 h236 h035 h356 h023)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case116 hg h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,1,3,2] : Fin 7 → Fin 7) (by decide)
                            exact (case76 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h456) (pa120 h156) (pa120 h356) (pa120 h256) (pa201 h045) (pa201 h015) (pa201 h035) (pa201 h025) (pa210 h145) (pa210 h345) (pa210 h245) (pa201 h135) (pa201 h125) (pa210 h235) (pa201 h046) (pa201 h016) (pa201 h036) (pa201 h026) (pa210 h146) (pa210 h346) (pa210 h246) (pa201 h136) (pa201 h126) (pa210 h236) (pa021 h014) (pa021 h034) (pa021 h024) h013 h012 (pa021 h023) (pa201 h134) (pa201 h124) (pa210 h234)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible013false h235 h036 h236 h035 h356 h023)
                  · exact False.elim (impossible012false h235 h026 h236 h025 h256 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,1,3,2] : Fin 7 → Fin 7) (by decide)
                            exact (case45 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h456) (pa120 h156) (pa120 h356) (pa120 h256) (pa201 h045) (pa201 h015) (pa201 h035) (pa201 h025) (pa210 h145) (pa210 h345) (pa210 h245) (pa201 h135) (pa201 h125) (pa210 h235) (pa201 h046) (pa201 h016) (pa201 h036) (pa201 h026) (pa210 h146) (pa210 h346) (pa210 h246) (pa201 h136) (pa201 h126) (pa210 h236) (pa021 h034) (pa021 h024) h013 h012 (pa021 h023) (pa201 h134) (pa201 h124) (pa210 h234)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h235 h056 h256 h035 h356 h025)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case119 hg h012 h013 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case120 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · exact False.elim (impossible012false h234 h025 h235 h024 h245 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · exact False.elim (impossible012false h234 h025 h235 h024 h245 h023)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,1,3,2] : Fin 7 → Fin 7) (by decide)
                            exact (case44 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h456) (pa120 h156) (pa120 h256) (pa201 h045) (pa201 h015) (pa201 h035) (pa201 h025) (pa210 h145) (pa210 h345) (pa210 h245) (pa201 h135) (pa201 h125) (pa210 h235) (pa201 h046) (pa201 h016) (pa210 h146) (pa210 h346) (pa210 h246) (pa201 h136) (pa201 h126) (pa210 h236) (pa021 h024) h013 h012 (pa021 h023) (pa201 h134) (pa201 h124) (pa210 h234)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h235 h056 h256 h035 h356 h025)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case122 hg h012 h013 h014 h015 h016 h023 h024 h025 h034 h035 h045 h046 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case123 h015 h016 h023 h024 h025 h034 h035 h045 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h245 h246 h256 h345 h346 h356
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,3,6,5,4,0] : Fin 7 → Fin 7) (by decide)
                            exact (case7 (x := x ∘ e) (hg.comp e) h126 h125 h124 (pa120 h012) h136 h135 h134 (pa120 h013) (pa021 h156) (pa021 h146) (pa120 h016) (pa021 h145) (pa120 h015) (pa120 h014) h236 h235 h234 (pa120 h023) (pa021 h256) (pa021 h246) (pa120 h026) (pa021 h245) (pa120 h025) (pa120 h024) (pa021 h356) (pa021 h346) (pa120 h036) (pa021 h345) (pa120 h035) (pa120 h034) (pa210 h456) (pa210 h056) (pa210 h046) (pa210 h045)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,3,6,5,4,0] : Fin 7 → Fin 7) (by decide)
                            exact (case3 (x := x ∘ e) (hg.comp e) h126 h125 h124 (pa120 h012) h136 h135 h134 (pa120 h013) (pa021 h156) (pa021 h146) (pa120 h016) (pa021 h145) (pa120 h015) (pa120 h014) h235 h234 (pa120 h023) (pa021 h256) (pa021 h246) (pa120 h026) (pa021 h245) (pa120 h025) (pa120 h024) (pa021 h356) (pa021 h346) (pa120 h036) (pa021 h345) (pa120 h035) (pa120 h034) (pa210 h456) (pa210 h056) (pa210 h046) (pa210 h045)).trans (count_comp_le x e)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case126 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                          · exact case127 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · exact False.elim (impossible012false h235 h026 h236 h025 h256 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case128 hg h012 h013 h014 h015 h016 h024 h025 h026 h034 h035 h036 h045 h056 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                          · exact case129 hg h012 h013 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · exact False.elim (impossible012false h234 h025 h235 h024 h245 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · exact False.elim (impossible012false h234 h025 h235 h024 h245 h023)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case130 hg h012 h013 h014 h015 h016 h023 h024 h026 h034 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                          · exact case131 hg h012 h013 h014 h015 h016 h023 h024 h026 h034 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456

set_option maxHeartbeats 800000 in
theorem nodeppppppn {x : Fin 7 → Point} (hg : Generic x) (hr : RadialOrder x)
    (h123 : Sgn true (area (x 1) (x 2) (x 3)))
    (h124 : Sgn true (area (x 1) (x 2) (x 4)))
    (h125 : Sgn true (area (x 1) (x 2) (x 5)))
    (h126 : Sgn true (area (x 1) (x 2) (x 6)))
    (h134 : Sgn true (area (x 1) (x 3) (x 4)))
    (h135 : Sgn true (area (x 1) (x 3) (x 5)))
    (h136 : Sgn false (area (x 1) (x 3) (x 6))) :
    4 ≤ (tverbergPartitions x).card := by
  have h012 : Sgn true (area (x 0) (x 1) (x 2)) := hr 1 2 (by decide) (by decide)
  have h013 : Sgn true (area (x 0) (x 1) (x 3)) := hr 1 3 (by decide) (by decide)
  have h014 : Sgn true (area (x 0) (x 1) (x 4)) := hr 1 4 (by decide) (by decide)
  have h015 : Sgn true (area (x 0) (x 1) (x 5)) := hr 1 5 (by decide) (by decide)
  have h016 : Sgn true (area (x 0) (x 1) (x 6)) := hr 1 6 (by decide) (by decide)
  have h023 : Sgn true (area (x 0) (x 2) (x 3)) := hr 2 3 (by decide) (by decide)
  have h024 : Sgn true (area (x 0) (x 2) (x 4)) := hr 2 4 (by decide) (by decide)
  have h025 : Sgn true (area (x 0) (x 2) (x 5)) := hr 2 5 (by decide) (by decide)
  have h026 : Sgn true (area (x 0) (x 2) (x 6)) := hr 2 6 (by decide) (by decide)
  have h034 : Sgn true (area (x 0) (x 3) (x 4)) := hr 3 4 (by decide) (by decide)
  have h035 : Sgn true (area (x 0) (x 3) (x 5)) := hr 3 5 (by decide) (by decide)
  have h036 : Sgn true (area (x 0) (x 3) (x 6)) := hr 3 6 (by decide) (by decide)
  have h045 : Sgn true (area (x 0) (x 4) (x 5)) := hr 4 5 (by decide) (by decide)
  have h046 : Sgn true (area (x 0) (x 4) (x 6)) := hr 4 6 (by decide) (by decide)
  have h056 : Sgn true (area (x 0) (x 5) (x 6)) := hr 5 6 (by decide) (by decide)
  rcases signs (hg.area_ne (i := 1) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h145 | h145
  · rcases signs (hg.area_ne (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h146 | h146
    · exact False.elim (impossible012true h134 h016 h136 h014 h146 h013)
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · exact False.elim (impossible012true h135 h016 h136 h015 h156 h013)
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible023true h123 h036 h136 h023 h236 h013)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,6,3,4,5,0] : Fin 7 → Fin 7) (by decide)
                            exact (case54 (x := x ∘ e) (hg.comp e) h126 h124 (pa120 h012) (pa021 h136) (pa021 h146) (pa021 h156) (pa120 h016) h134 h135 (pa120 h013) h145 (pa120 h014) (pa120 h015) (pa021 h236) (pa021 h246) (pa021 h256) (pa120 h026) h234 h235 (pa120 h023) h245 (pa120 h024) (pa120 h025) (pa201 h346) (pa201 h356) (pa201 h456) (pa210 h046) (pa210 h056) h345 (pa120 h034) (pa120 h035) (pa120 h045)).trans (count_comp_le x e)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,6,3,4,5,0] : Fin 7 → Fin 7) (by decide)
                            exact (case58 (x := x ∘ e) (hg.comp e) h126 h123 h124 h125 (pa021 h136) (pa021 h146) (pa021 h156) (pa120 h016) h134 (pa120 h013) h145 (pa120 h014) (pa021 h236) (pa021 h246) (pa021 h256) h234 h235 (pa120 h023) h245 (pa120 h024) (pa120 h025) (pa201 h346) (pa201 h456) (pa210 h046) h345 (pa120 h034) (pa120 h035)).trans (count_comp_le x e)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h234 h045 h245 h034 h345 h024)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,6,3,4,5,0] : Fin 7 → Fin 7) (by decide)
                            exact (case110 (x := x ∘ e) h124 h125 (pa021 h136) (pa120 h016) h134 (pa120 h013) h145 (pa021 h246) (pa021 h256) h234 h235 (pa120 h023) h245 (pa120 h024) (pa120 h025) (pa201 h346) (pa210 h036) (pa201 h456) (pa210 h046) h345 (pa120 h034) (pa120 h035)).trans (count_comp_le x e)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible023true h123 h036 h136 h023 h236 h013)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible012true h234 h025 h235 h024 h245 h023)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h234 h035 h235 h034 h345 h023)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case135 h013 h023 h024 h034 h035 h036 h046 h124 h134 h136 h145 h234 h235 h245 h246 h345 h346
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible023true h123 h036 h136 h023 h236 h013)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case136 hg h013 h014 h015 h016 h023 h026 h034 h035 h036 h045 h046 h056 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h345 h346 h356 h456
                    · exact False.elim (impossible013false h234 h035 h235 h034 h345 h023)
              · exact False.elim (impossible012false h234 h025 h235 h024 h245 h023)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible023true h123 h036 h136 h023 h236 h013)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case137 h012 h015 h016 h023 h025 h026 h034 h035 h046 h056 h126 h134 h135 h136 h145 h146 h234 h235 h245 h246 h345 h346 h356
                    · exact False.elim (impossible023false h234 h045 h245 h034 h345 h024)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case138 h014 h023 h034 h035 h046 h124 h134 h135 h136 h145 h146 h234 h235 h245 h345 h346 h356
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case139 h023 h024 h034 h035 h046 h124 h134 h135 h136 h145 h234 h235 h245 h246 h345 h346 h356
  · rcases signs (hg.area_ne (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h146 | h146
    · exact False.elim (impossible012true h134 h016 h136 h014 h146 h013)
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · exact False.elim (impossible012true h135 h016 h136 h015 h156 h013)
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible023true h123 h036 h136 h023 h236 h013)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,6,3,5,4,0] : Fin 7 → Fin 7) (by decide)
                            exact (case55 (x := x ∘ e) (hg.comp e) h126 h123 h125 (pa120 h012) (pa021 h136) (pa021 h156) (pa021 h146) (pa120 h016) h135 h134 (pa120 h013) (pa021 h145) (pa120 h015) (pa120 h014) (pa021 h236) (pa021 h256) (pa021 h246) (pa120 h026) h235 h234 (pa120 h023) (pa021 h245) (pa120 h025) (pa120 h024) (pa210 h456) (pa210 h056) (pa210 h046) (pa021 h345) (pa120 h035) (pa120 h034)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,6,3,5,4,0] : Fin 7 → Fin 7) (by decide)
                            exact (case46 (x := x ∘ e) (hg.comp e) h126 h123 h125 (pa120 h012) (pa021 h136) (pa021 h156) (pa021 h146) (pa120 h016) h135 h134 (pa120 h013) (pa021 h145) (pa120 h015) (pa120 h014) (pa021 h236) (pa021 h256) (pa120 h026) h235 h234 (pa120 h023) (pa021 h245) (pa120 h025) (pa120 h024) (pa210 h036) (pa210 h456) (pa210 h056) (pa210 h046) (pa021 h345) (pa120 h035) (pa120 h034)).trans (count_comp_le x e)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible023true h123 h036 h136 h023 h236 h013)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case142 hg h012 h013 h015 h016 h023 h026 h034 h035 h036 h045 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h234 h235 h236 h245 h256 h345 h346 h356 h456
                          · exact case143 hg h013 h015 h016 h023 h024 h026 h034 h035 h036 h056 h125 h126 h134 h135 h136 h145 h156 h234 h235 h236 h256 h345 h346 h456
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible023true h123 h036 h136 h023 h236 h013)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · exact False.elim (impossible012false h234 h025 h235 h024 h245 h023)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible023true h123 h036 h136 h023 h236 h013)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case144 h012 h014 h016 h023 h024 h026 h034 h035 h046 h056 h126 h134 h135 h136 h145 h156 h234 h235 h245 h256 h345 h346 h356
                          · exact case145 h012 h014 h016 h023 h024 h026 h034 h035 h046 h056 h126 h134 h135 h136 h145 h156 h234 h235 h245 h256 h345 h346 h356

set_option maxHeartbeats 800000 in
theorem nodepppppnp {x : Fin 7 → Point} (hg : Generic x) (hr : RadialOrder x)
    (h123 : Sgn true (area (x 1) (x 2) (x 3)))
    (h124 : Sgn true (area (x 1) (x 2) (x 4)))
    (h125 : Sgn true (area (x 1) (x 2) (x 5)))
    (h126 : Sgn true (area (x 1) (x 2) (x 6)))
    (h134 : Sgn true (area (x 1) (x 3) (x 4)))
    (h135 : Sgn false (area (x 1) (x 3) (x 5)))
    (h136 : Sgn true (area (x 1) (x 3) (x 6))) :
    4 ≤ (tverbergPartitions x).card := by
  have h012 : Sgn true (area (x 0) (x 1) (x 2)) := hr 1 2 (by decide) (by decide)
  have h013 : Sgn true (area (x 0) (x 1) (x 3)) := hr 1 3 (by decide) (by decide)
  have h014 : Sgn true (area (x 0) (x 1) (x 4)) := hr 1 4 (by decide) (by decide)
  have h015 : Sgn true (area (x 0) (x 1) (x 5)) := hr 1 5 (by decide) (by decide)
  have h016 : Sgn true (area (x 0) (x 1) (x 6)) := hr 1 6 (by decide) (by decide)
  have h023 : Sgn true (area (x 0) (x 2) (x 3)) := hr 2 3 (by decide) (by decide)
  have h024 : Sgn true (area (x 0) (x 2) (x 4)) := hr 2 4 (by decide) (by decide)
  have h025 : Sgn true (area (x 0) (x 2) (x 5)) := hr 2 5 (by decide) (by decide)
  have h026 : Sgn true (area (x 0) (x 2) (x 6)) := hr 2 6 (by decide) (by decide)
  have h034 : Sgn true (area (x 0) (x 3) (x 4)) := hr 3 4 (by decide) (by decide)
  have h035 : Sgn true (area (x 0) (x 3) (x 5)) := hr 3 5 (by decide) (by decide)
  have h036 : Sgn true (area (x 0) (x 3) (x 6)) := hr 3 6 (by decide) (by decide)
  have h045 : Sgn true (area (x 0) (x 4) (x 5)) := hr 4 5 (by decide) (by decide)
  have h046 : Sgn true (area (x 0) (x 4) (x 6)) := hr 4 6 (by decide) (by decide)
  have h056 : Sgn true (area (x 0) (x 5) (x 6)) := hr 5 6 (by decide) (by decide)
  rcases signs (hg.area_ne (i := 1) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h145 | h145
  · exact False.elim (impossible012true h134 h015 h135 h014 h145 h013)
  · rcases signs (hg.area_ne (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h146 | h146
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · exact False.elim (impossible023true h123 h035 h135 h023 h235 h013)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case11 (x := x ∘ e) (hg.comp e) (pa201 h016) (pa201 h026) (pa201 h036) (pa201 h126) (pa201 h136) (pa201 h146) (pa201 h156) (pa201 h236) (pa201 h246) (pa201 h256) (pa201 h346) (pa201 h356) h013 h014 h015 h023 h024 h025 h034 h035 h045 h124 h134 h135 h145 h234 h235 h245).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,5,3,4,6,0] : Fin 7 → Fin 7) (by decide)
                            exact (case52 (x := x ∘ e) (hg.comp e) h125 h123 h124 h126 (pa021 h135) (pa021 h145) h156 (pa120 h015) h134 (pa120 h013) h146 (pa120 h014) (pa021 h235) (pa021 h245) h256 h234 h236 (pa120 h023) h246 (pa120 h024) (pa120 h026) (pa201 h345) (pa102 h456) (pa210 h045) h346 (pa120 h034) (pa120 h036)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                  · exact False.elim (impossible012false h235 h026 h236 h025 h256 h023)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h234 h046 h246 h034 h346 h024)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,5,3,4,6,0] : Fin 7 → Fin 7) (by decide)
                            exact (case108 (x := x ∘ e) h124 h126 (pa021 h135) (pa120 h015) h134 (pa120 h013) h146 (pa021 h245) h256 h234 h236 (pa120 h023) h246 (pa120 h024) (pa120 h026) (pa201 h345) (pa210 h035) (pa102 h456) (pa210 h045) h346 (pa120 h034) (pa120 h036)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                  · exact False.elim (impossible012false h235 h026 h236 h025 h256 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible012true h234 h026 h236 h024 h246 h023)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h234 h036 h236 h034 h346 h023)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case149 h013 h023 h024 h034 h035 h036 h045 h124 h134 h135 h146 h234 h236 h245 h246 h345 h346
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h234 h036 h236 h034 h346 h023)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case150 h013 h023 h024 h034 h035 h036 h045 h124 h134 h135 h146 h234 h236 h245 h246 h345 h346
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · exact False.elim (impossible023true h123 h035 h135 h023 h235 h013)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case12 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h036) (pa201 h056) (pa201 h126) (pa201 h136) (pa201 h146) (pa201 h236) (pa201 h246) (pa201 h256) (pa201 h346) (pa201 h356) h013 h014 h015 h023 h025 h034 h035 h045 h124 h134 h135 h145 h234 h235).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h234 h036 h236 h034 h346 h023)
                  · exact False.elim (impossible012false h235 h026 h236 h025 h256 h023)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case152 h012 h015 h016 h023 h026 h034 h035 h036 h045 h125 h134 h135 h136 h145 h146 h234 h236 h245 h246 h345 h346 h356
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible023false h234 h046 h246 h034 h346 h024)
                  · exact False.elim (impossible012false h245 h026 h246 h025 h256 h024)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,3,4,2,5] : Fin 7 → Fin 7) (by decide)
                            exact (case149 (x := x ∘ e) (pa201 h036) (pa201 h136) (pa201 h146) (pa201 h346) (pa210 h236) (pa201 h356) (pa210 h246) h014 h034 (pa021 h023) h045 h134 h135 (pa021 h124) h145 (pa120 h234) h345).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![2,5,6,4,3,0,1] : Fin 7 → Fin 7) (by decide)
                            exact (case149 (x := x ∘ e) (pa021 h245) (pa021 h246) (pa021 h236) (pa021 h234) (pa120 h024) (pa120 h124) (pa120 h023) (pa120 h356) (pa210 h345) (pa210 h045) (pa210 h135) (pa210 h346) (pa210 h146) (pa210 h036) (pa210 h136) (pa210 h034) (pa210 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,3,4,5,2] : Fin 7 → Fin 7) (by decide)
                            exact (case135 (x := x ∘ e) (pa201 h036) (pa201 h136) (pa201 h146) (pa201 h346) (pa201 h356) (pa210 h236) (pa210 h246) h014 h034 (pa021 h023) h045 h134 h135 h145 (pa021 h124) h345 (pa120 h234)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case156 h023 h024 h034 h036 h045 h124 h134 h135 h136 h146 h234 h236 h245 h246 h345 h346 h356
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
      · exact False.elim (impossible012false h135 h016 h136 h015 h156 h013)
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · exact False.elim (impossible023true h123 h035 h135 h023 h235 h013)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,5,3,6,4,0] : Fin 7 → Fin 7) (by decide)
                            exact (case44 (x := x ∘ e) (hg.comp e) h125 h123 h126 (pa120 h012) (pa021 h135) h156 (pa021 h145) (pa120 h015) h136 h134 (pa120 h013) (pa021 h146) (pa120 h016) (pa120 h014) (pa021 h235) h256 h236 h234 (pa120 h023) (pa021 h246) (pa120 h026) (pa120 h024) (pa210 h035) (pa120 h456) (pa120 h056) (pa210 h045) (pa021 h346) (pa120 h036) (pa120 h034)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                  · exact False.elim (impossible012false h235 h026 h236 h025 h256 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,3,1,2] : Fin 7 → Fin 7) (by decide)
                            exact (case109 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h456) (pa120 h356) (pa120 h156) (pa120 h256) (pa201 h045) (pa201 h035) (pa201 h015) (pa210 h345) (pa210 h135) (pa201 h046) (pa201 h036) (pa201 h016) (pa201 h026) (pa210 h346) (pa210 h146) (pa210 h246) (pa210 h136) (pa210 h236) (pa201 h126) (pa021 h034) (pa021 h024) (pa021 h013) (pa021 h023) (pa210 h134) (pa210 h234)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case159 hg h013 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h123 h126 h134 h135 h136 h146 h156 h234 h235 h236 h256 h345 h346 h356
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · exact False.elim (impossible023true h123 h035 h135 h023 h235 h013)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,3,1,2] : Fin 7 → Fin 7) (by decide)
                            exact (case108 (x := x ∘ e) (pa120 h356) (pa120 h156) (pa201 h045) (pa201 h025) (pa210 h345) (pa210 h245) (pa210 h135) (pa201 h036) (pa201 h016) (pa210 h346) (pa210 h146) (pa210 h246) (pa210 h136) (pa210 h236) (pa201 h126) (pa021 h034) (pa021 h024) (pa021 h013) (pa021 h023) (pa210 h134) (pa210 h234) (pa201 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case161 h012 h014 h023 h024 h025 h034 h035 h036 h045 h134 h135 h136 h146 h156 h234 h235 h236 h245 h246 h345 h346 h356
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
      · exact False.elim (impossible012false h135 h016 h136 h015 h156 h013)

set_option maxHeartbeats 800000 in
theorem nodepppppnn {x : Fin 7 → Point} (hg : Generic x) (hr : RadialOrder x)
    (h123 : Sgn true (area (x 1) (x 2) (x 3)))
    (h124 : Sgn true (area (x 1) (x 2) (x 4)))
    (h125 : Sgn true (area (x 1) (x 2) (x 5)))
    (h126 : Sgn true (area (x 1) (x 2) (x 6)))
    (h134 : Sgn true (area (x 1) (x 3) (x 4)))
    (h135 : Sgn false (area (x 1) (x 3) (x 5)))
    (h136 : Sgn false (area (x 1) (x 3) (x 6))) :
    4 ≤ (tverbergPartitions x).card := by
  have h012 : Sgn true (area (x 0) (x 1) (x 2)) := hr 1 2 (by decide) (by decide)
  have h013 : Sgn true (area (x 0) (x 1) (x 3)) := hr 1 3 (by decide) (by decide)
  have h014 : Sgn true (area (x 0) (x 1) (x 4)) := hr 1 4 (by decide) (by decide)
  have h015 : Sgn true (area (x 0) (x 1) (x 5)) := hr 1 5 (by decide) (by decide)
  have h016 : Sgn true (area (x 0) (x 1) (x 6)) := hr 1 6 (by decide) (by decide)
  have h023 : Sgn true (area (x 0) (x 2) (x 3)) := hr 2 3 (by decide) (by decide)
  have h024 : Sgn true (area (x 0) (x 2) (x 4)) := hr 2 4 (by decide) (by decide)
  have h025 : Sgn true (area (x 0) (x 2) (x 5)) := hr 2 5 (by decide) (by decide)
  have h026 : Sgn true (area (x 0) (x 2) (x 6)) := hr 2 6 (by decide) (by decide)
  have h034 : Sgn true (area (x 0) (x 3) (x 4)) := hr 3 4 (by decide) (by decide)
  have h035 : Sgn true (area (x 0) (x 3) (x 5)) := hr 3 5 (by decide) (by decide)
  have h036 : Sgn true (area (x 0) (x 3) (x 6)) := hr 3 6 (by decide) (by decide)
  have h045 : Sgn true (area (x 0) (x 4) (x 5)) := hr 4 5 (by decide) (by decide)
  have h046 : Sgn true (area (x 0) (x 4) (x 6)) := hr 4 6 (by decide) (by decide)
  have h056 : Sgn true (area (x 0) (x 5) (x 6)) := hr 5 6 (by decide) (by decide)
  rcases signs (hg.area_ne (i := 1) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h145 | h145
  · exact False.elim (impossible012true h134 h015 h135 h014 h145 h013)
  · rcases signs (hg.area_ne (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h146 | h146
    · exact False.elim (impossible012true h134 h016 h136 h014 h146 h013)
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · exact False.elim (impossible023true h123 h035 h135 h023 h235 h013)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible023true h123 h036 h136 h023 h236 h013)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,5,6,3,4,0] : Fin 7 → Fin 7) (by decide)
                            exact (case18 (x := x ∘ e) (pa021 h135) (pa021 h136) h134 (pa120 h013) (pa021 h235) (pa021 h236) h234 (pa120 h023) (pa201 h345) (pa210 h035) (pa201 h346) (pa210 h036)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case163 h013 h023 h035 h036 h134 h135 h136 h234 h235 h236 h345 h346
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · exact False.elim (impossible023true h123 h035 h135 h023 h235 h013)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible023true h123 h036 h136 h023 h236 h013)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,3,1,2] : Fin 7 → Fin 7) (by decide)
                            exact (case52 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h456) (pa120 h356) (pa120 h156) (pa201 h045) (pa201 h035) (pa201 h015) (pa201 h025) (pa210 h345) (pa210 h245) (pa210 h135) (pa210 h235) (pa201 h046) (pa201 h036) (pa201 h016) (pa210 h346) (pa210 h146) (pa210 h246) (pa210 h136) (pa210 h236) (pa201 h126) (pa021 h034) (pa021 h013) (pa021 h023) (pa210 h134) (pa210 h234) (pa201 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case165 hg h013 h015 h016 h023 h024 h025 h034 h035 h036 h045 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · exact False.elim (impossible023true h123 h035 h135 h023 h235 h013)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible023true h123 h036 h136 h023 h236 h013)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,6,5,3,4,0] : Fin 7 → Fin 7) (by decide)
                            exact (case60 (x := x ∘ e) (pa021 h136) (pa021 h135) h134 (pa120 h013) (pa021 h236) (pa021 h235) h234 (pa120 h023) (pa201 h346) (pa210 h036) (pa201 h345) (pa210 h035)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h345 h056 h356 h045 h456 h035)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,6,5,3,4,0] : Fin 7 → Fin 7) (by decide)
                            exact (case29 (x := x ∘ e) (pa021 h136) (pa021 h135) h134 (pa120 h013) (pa021 h236) (pa021 h235) h234 (pa120 h023) (pa201 h346) (pa210 h036) (pa201 h345) (pa210 h035)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,6,5,3,4,0] : Fin 7 → Fin 7) (by decide)
                            exact (case22 (x := x ∘ e) (pa021 h136) (pa021 h135) h134 (pa120 h013) (pa021 h236) (pa021 h235) h234 (pa120 h023) (pa201 h346) (pa210 h036) (pa201 h345) (pa210 h035)).trans (count_comp_le x e)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · exact False.elim (impossible023true h123 h035 h135 h023 h235 h013)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible023true h123 h036 h136 h023 h236 h013)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,6,5,3,4,0] : Fin 7 → Fin 7) (by decide)
                            exact (case112 (x := x ∘ e) h124 (pa021 h156) (pa021 h136) (pa021 h135) h134 (pa021 h236) (pa021 h246) (pa120 h026) (pa021 h235) (pa021 h245) (pa120 h025) h234 (pa120 h023) (pa120 h024) (pa210 h356) (pa201 h346) (pa210 h036) (pa210 h046) (pa201 h345) (pa210 h035) (pa210 h045)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h345 h056 h356 h045 h456 h035)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,6,5,3,4,0] : Fin 7 → Fin 7) (by decide)
                            exact (case105 (x := x ∘ e) (hg.comp e) h126 h125 h124 (pa120 h012) (pa021 h156) (pa021 h136) (pa021 h135) (pa021 h145) h134 (pa120 h014) (pa021 h256) (pa021 h236) (pa021 h246) (pa120 h026) (pa021 h235) (pa021 h245) (pa120 h025) h234 (pa120 h023) (pa120 h024) (pa210 h356) (pa210 h456) (pa201 h346) (pa210 h036) (pa210 h046) (pa201 h345) (pa210 h035) (pa210 h045)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,6,5,3,4,0] : Fin 7 → Fin 7) (by decide)
                            exact (case99 (x := x ∘ e) (hg.comp e) h123 h124 (pa120 h012) (pa021 h156) (pa021 h136) (pa120 h016) (pa021 h135) (pa021 h145) (pa120 h015) h134 (pa120 h013) (pa120 h014) (pa021 h256) (pa021 h236) (pa021 h246) (pa120 h026) (pa021 h235) (pa021 h245) (pa120 h025) h234 (pa120 h023) (pa120 h024) (pa210 h356) (pa210 h456) (pa210 h056) (pa201 h346) (pa210 h036) (pa210 h046) (pa201 h345) (pa210 h035) (pa210 h045) (pa120 h034)).trans (count_comp_le x e)

set_option maxHeartbeats 800000 in
theorem nodeppppnpp {x : Fin 7 → Point} (hg : Generic x) (hr : RadialOrder x)
    (h123 : Sgn true (area (x 1) (x 2) (x 3)))
    (h124 : Sgn true (area (x 1) (x 2) (x 4)))
    (h125 : Sgn true (area (x 1) (x 2) (x 5)))
    (h126 : Sgn true (area (x 1) (x 2) (x 6)))
    (h134 : Sgn false (area (x 1) (x 3) (x 4)))
    (h135 : Sgn true (area (x 1) (x 3) (x 5)))
    (h136 : Sgn true (area (x 1) (x 3) (x 6))) :
    4 ≤ (tverbergPartitions x).card := by
  have h012 : Sgn true (area (x 0) (x 1) (x 2)) := hr 1 2 (by decide) (by decide)
  have h013 : Sgn true (area (x 0) (x 1) (x 3)) := hr 1 3 (by decide) (by decide)
  have h014 : Sgn true (area (x 0) (x 1) (x 4)) := hr 1 4 (by decide) (by decide)
  have h015 : Sgn true (area (x 0) (x 1) (x 5)) := hr 1 5 (by decide) (by decide)
  have h016 : Sgn true (area (x 0) (x 1) (x 6)) := hr 1 6 (by decide) (by decide)
  have h023 : Sgn true (area (x 0) (x 2) (x 3)) := hr 2 3 (by decide) (by decide)
  have h024 : Sgn true (area (x 0) (x 2) (x 4)) := hr 2 4 (by decide) (by decide)
  have h025 : Sgn true (area (x 0) (x 2) (x 5)) := hr 2 5 (by decide) (by decide)
  have h026 : Sgn true (area (x 0) (x 2) (x 6)) := hr 2 6 (by decide) (by decide)
  have h034 : Sgn true (area (x 0) (x 3) (x 4)) := hr 3 4 (by decide) (by decide)
  have h035 : Sgn true (area (x 0) (x 3) (x 5)) := hr 3 5 (by decide) (by decide)
  have h036 : Sgn true (area (x 0) (x 3) (x 6)) := hr 3 6 (by decide) (by decide)
  have h045 : Sgn true (area (x 0) (x 4) (x 5)) := hr 4 5 (by decide) (by decide)
  have h046 : Sgn true (area (x 0) (x 4) (x 6)) := hr 4 6 (by decide) (by decide)
  have h056 : Sgn true (area (x 0) (x 5) (x 6)) := hr 5 6 (by decide) (by decide)
  rcases signs (hg.area_ne (i := 1) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h145 | h145
  · rcases signs (hg.area_ne (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h146 | h146
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · exact False.elim (impossible023true h123 h034 h134 h023 h234 h013)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,1,2,3,4] : Fin 7 → Fin 7) (by decide)
                            exact (case2 (x := x ∘ e) (hg.comp e) (pa120 h156) (pa120 h256) (pa120 h356) (pa120 h456) (pa201 h015) (pa201 h025) (pa201 h035) (pa201 h045) (pa201 h125) (pa201 h135) (pa201 h145) (pa201 h235) (pa201 h245) (pa201 h345) (pa201 h026) (pa201 h036) (pa201 h046) (pa201 h126) (pa201 h136) (pa201 h146) (pa201 h236) (pa201 h246) (pa201 h346) h012 h013 h014 h023 h024 h034 h123 h124 h134).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,4,3,5,6,0] : Fin 7 → Fin 7) (by decide)
                            exact (case49 (x := x ∘ e) (hg.comp e) h124 h123 h125 h126 (pa120 h012) (pa021 h134) h145 h146 (pa120 h014) h135 h136 (pa120 h013) h156 (pa120 h015) h245 h246 (pa120 h024) h235 h236 (pa120 h023) h256 (pa120 h025) (pa120 h026) (pa102 h345) (pa102 h346) (pa210 h034) h456 (pa120 h045) (pa120 h046) h356 (pa120 h035) (pa120 h036)).trans (count_comp_le x e)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h345 h056 h356 h045 h456 h035)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,4,3,5,6,0] : Fin 7 → Fin 7) (by decide)
                            exact (case50 (x := x ∘ e) (hg.comp e) h124 h123 h125 h126 (pa021 h134) h145 h146 (pa120 h014) h135 h136 (pa120 h013) (pa120 h015) (pa021 h234) h245 h246 (pa120 h024) h235 h236 (pa120 h023) h256 (pa120 h025) (pa120 h026) (pa102 h345) (pa210 h034) h456 (pa120 h045) (pa120 h046) h356 (pa120 h035) (pa120 h036)).trans (count_comp_le x e)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h235 h056 h256 h035 h356 h025)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h245 h056 h256 h045 h456 h025)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,4,3,5,6,0] : Fin 7 → Fin 7) (by decide)
                            exact (case107 (x := x ∘ e) (hg.comp e) h124 h125 h126 (pa120 h012) (pa021 h134) h145 (pa120 h014) h136 (pa120 h013) h156 (pa120 h016) (pa021 h234) h245 h246 (pa120 h024) h235 h236 (pa120 h023) h256 (pa120 h025) (pa120 h026) (pa102 h345) (pa102 h346) (pa210 h034) h456 (pa120 h045) (pa120 h046) h356 (pa120 h035) (pa120 h036) (pa120 h056)).trans (count_comp_le x e)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
              · exact False.elim (impossible012false h234 h025 h235 h024 h245 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h235 h026 h236 h025 h256 h023)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h235 h036 h236 h035 h356 h023)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h245 h056 h256 h045 h456 h025)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,4,3,5,6,0] : Fin 7 → Fin 7) (by decide)
                            exact (case152 (x := x ∘ e) h124 h126 (pa120 h012) (pa021 h134) (pa120 h014) h135 h136 (pa120 h013) h156 h246 h235 h236 (pa120 h023) h256 (pa120 h025) (pa102 h345) (pa210 h034) h456 (pa120 h045) h356 (pa120 h035) (pa120 h036)).trans (count_comp_le x e)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h235 h026 h236 h025 h256 h023)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h235 h036 h236 h035 h356 h023)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h245 h046 h246 h045 h456 h024)
                          · exact case177 h012 h013 h014 h023 h024 h025 h026 h034 h035 h036 h045 h046 h124 h125 h126 h134 h135 h136 h156 h235 h236 h245 h246 h256 h345 h356
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
              · exact False.elim (impossible012false h234 h025 h235 h024 h245 h023)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case14 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h036) (pa201 h046) (pa201 h126) (pa201 h136) (pa201 h156) (pa201 h236) (pa201 h246) (pa201 h256) (pa201 h346) (pa201 h356) (pa201 h456) h013 h014 h015 h023 h024 h034 h035 h045 h123 h125 h134 h135 h145 h234 h235 h245).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,5,4] : Fin 7 → Fin 7) (by decide)
                            exact (case66 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h036) (pa201 h046) (pa201 h126) (pa201 h136) (pa201 h156) (pa201 h236) (pa201 h256) (pa201 h246) (pa201 h356) (pa201 h346) h013 h015 h014 h023 h024 h035 h034 (pa021 h045) h123 h125 h135 h134 (pa021 h145) h235 h234 (pa021 h345)).trans (count_comp_le x e)
                        · exact False.elim (impossible013false h235 h036 h236 h035 h356 h023)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                  · exact False.elim (impossible012false h235 h026 h236 h025 h256 h023)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case15 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h036) (pa201 h046) (pa201 h126) (pa201 h136) (pa201 h156) (pa201 h236) (pa201 h246) (pa201 h256) (pa201 h346) (pa201 h356) h013 h014 h015 h023 h024 h034 h035 h045 h123 h125 h134 h135 h145 h234 h235 h345).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h245 h046 h246 h045 h456 h024)
                        · exact False.elim (impossible013false h235 h036 h236 h035 h356 h023)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                  · exact False.elim (impossible012false h235 h026 h236 h025 h256 h023)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,1,3,2,4] : Fin 7 → Fin 7) (by decide)
                            exact (case14 (x := x ∘ e) (hg.comp e) (pa120 h156) (pa120 h356) (pa120 h256) (pa201 h015) (pa201 h035) (pa201 h045) (pa201 h135) (pa201 h125) (pa201 h145) (pa210 h235) (pa201 h345) (pa201 h245) (pa201 h036) (pa201 h026) (pa201 h046) (pa201 h136) (pa201 h126) (pa210 h236) (pa201 h346) (pa201 h246) h013 h014 (pa021 h023) h034 h024 (pa021 h123) h134 h124).trans (count_comp_le x e)
                          · exact case182 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h124 h125 h126 h134 h135 h136 h145 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                        · exact False.elim (impossible023false h235 h056 h256 h035 h356 h025)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h245 h056 h256 h045 h456 h025)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![2,4,6,5,3,0,1] : Fin 7 → Fin 7) (by decide)
                            exact (case109 (x := x ∘ e) (hg.comp e) h246 h245 (pa021 h234) (pa120 h024) (pa120 h124) (pa021 h256) (pa021 h236) (pa120 h026) (pa021 h235) (pa120 h023) (pa021 h456) (pa120 h346) (pa120 h046) (pa120 h146) (pa120 h345) (pa120 h045) (pa120 h145) (pa210 h034) (pa210 h134) (pa201 h014) (pa210 h356) (pa210 h156) (pa210 h036) (pa210 h136) (pa210 h035) (pa210 h135)).trans (count_comp_le x e)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h245 h056 h256 h045 h456 h025)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![2,4,6,5,3,0,1] : Fin 7 → Fin 7) (by decide)
                            exact (case103 (x := x ∘ e) (hg.comp e) (pa120 h024) (pa021 h256) (pa021 h236) (pa120 h026) (pa120 h126) (pa021 h235) (pa120 h025) (pa120 h023) (pa201 h012) (pa120 h346) (pa120 h046) (pa120 h146) (pa120 h345) (pa120 h045) (pa210 h034) (pa210 h134) (pa201 h014) (pa210 h356) (pa210 h056) (pa210 h156) (pa210 h036) (pa210 h136) (pa201 h016) (pa210 h035) (pa210 h135) (pa201 h015)).trans (count_comp_le x e)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h245 h026 h246 h025 h256 h024)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h245 h046 h246 h045 h456 h024)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,3,5,4,2] : Fin 7 → Fin 7) (by decide)
                            exact (case143 (x := x ∘ e) (hg.comp e) (pa201 h036) (pa201 h046) (pa201 h026) (pa201 h136) (pa201 h156) (pa201 h126) (pa201 h356) (pa201 h346) (pa210 h236) (pa210 h246) h014 h012 h035 h034 (pa021 h023) (pa021 h045) (pa021 h024) h135 h134 (pa021 h123) (pa021 h124) (pa021 h345) (pa120 h235) (pa210 h245)).trans (count_comp_le x e)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h245 h046 h246 h045 h456 h024)
                          · exact case186 hg h012 h013 h014 h015 h016 h023 h026 h034 h035 h036 h045 h046 h123 h124 h126 h134 h135 h136 h146 h156 h235 h236 h246 h256 h345 h346 h356
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,1,3,4,2] : Fin 7 → Fin 7) (by decide)
                            exact (case66 (x := x ∘ e) (hg.comp e) (pa120 h156) (pa120 h356) (pa120 h256) (pa201 h015) (pa201 h035) (pa201 h045) (pa201 h135) (pa201 h145) (pa201 h125) (pa201 h345) (pa210 h235) (pa201 h036) (pa201 h046) (pa201 h026) (pa201 h136) (pa201 h126) (pa201 h346) (pa210 h236) (pa210 h246) h013 h014 h034 (pa021 h023) (pa021 h024) h134 (pa021 h123) (pa120 h234)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h245 h046 h246 h045 h456 h024)
                        · exact False.elim (impossible023false h235 h056 h256 h035 h356 h025)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                  · exact False.elim (impossible012false h245 h026 h246 h025 h256 h024)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,1,3,4,2] : Fin 7 → Fin 7) (by decide)
                            exact (case12 (x := x ∘ e) (hg.comp e) (pa120 h156) (pa120 h356) (pa120 h256) (pa201 h015) (pa201 h035) (pa201 h045) (pa201 h135) (pa201 h145) (pa201 h125) (pa201 h345) (pa210 h235) (pa201 h036) (pa201 h046) (pa201 h026) (pa201 h136) (pa201 h126) (pa201 h346) (pa210 h236) (pa210 h246) h014 h034 (pa021 h023) (pa021 h024) h134 (pa021 h123)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h245 h056 h256 h045 h456 h025)
                        · exact False.elim (impossible023false h235 h056 h256 h035 h356 h025)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,3,4,5,2] : Fin 7 → Fin 7) (by decide)
                            exact (case136 (x := x ∘ e) (hg.comp e) (pa201 h036) (pa201 h046) (pa201 h056) (pa201 h026) (pa201 h136) (pa201 h126) (pa201 h346) (pa201 h356) (pa210 h236) (pa201 h456) (pa210 h246) (pa210 h256) h014 h015 h012 h034 h035 (pa021 h023) h045 (pa021 h024) (pa021 h025) h134 h135 (pa021 h123) h145 (pa021 h124) h345 (pa120 h234) (pa120 h235) (pa120 h245)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,3,5,4,2] : Fin 7 → Fin 7) (by decide)
                            exact (case142 (x := x ∘ e) (hg.comp e) (pa201 h016) (pa201 h036) (pa201 h046) (pa201 h026) (pa201 h136) (pa201 h126) (pa201 h356) (pa201 h346) (pa210 h236) (pa210 h456) (pa210 h246) h013 h015 h014 h012 h035 h034 (pa021 h023) (pa021 h045) (pa021 h025) h135 h134 (pa021 h123) (pa021 h145) (pa021 h124) (pa021 h345) (pa120 h235) (pa120 h234) (pa210 h245)).trans (count_comp_le x e)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h345 h056 h356 h045 h456 h035)
                          · exact case191 h012 h014 h023 h025 h026 h034 h035 h036 h045 h046 h124 h134 h135 h136 h156 h235 h236 h245 h246 h345 h346 h356
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · exact False.elim (impossible023true h123 h034 h134 h023 h234 h013)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,4,3,6,5,0] : Fin 7 → Fin 7) (by decide)
                            exact (case43 (x := x ∘ e) (hg.comp e) h124 h123 h126 h125 (pa120 h012) (pa021 h134) h146 h145 (pa120 h014) h136 h135 (pa120 h013) (pa021 h156) (pa120 h016) (pa120 h015) (pa021 h234) h246 h245 (pa120 h024) h236 h235 (pa120 h023) (pa021 h256) (pa120 h026) (pa120 h025) (pa102 h346) (pa102 h345) (pa210 h034) (pa021 h456) (pa120 h046) (pa120 h045) (pa021 h356) (pa120 h036) (pa120 h035) (pa210 h056)).trans (count_comp_le x e)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
              · exact False.elim (impossible012false h234 h025 h235 h024 h245 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,4,3,6,5,0] : Fin 7 → Fin 7) (by decide)
                            exact (case182 (x := x ∘ e) (hg.comp e) h124 h123 h126 h125 (pa120 h012) (pa021 h134) h146 h145 (pa120 h014) h136 h135 (pa120 h013) (pa021 h156) (pa120 h016) (pa120 h015) h246 h245 (pa120 h024) h236 h235 (pa120 h023) (pa021 h256) (pa120 h025) (pa102 h346) (pa102 h345) (pa210 h034) (pa021 h456) (pa120 h046) (pa120 h045) (pa021 h356) (pa120 h036) (pa120 h035) (pa210 h056)).trans (count_comp_le x e)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · exact case194 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
              · exact False.elim (impossible012false h234 h025 h235 h024 h245 h023)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · exact False.elim (impossible012false h235 h026 h236 h025 h256 h023)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · exact False.elim (impossible012false h235 h026 h236 h025 h256 h023)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![2,4,6,5,3,0,1] : Fin 7 → Fin 7) (by decide)
                            exact (case102 (x := x ∘ e) (hg.comp e) h246 h245 (pa021 h234) (pa120 h024) (pa120 h124) (pa021 h256) (pa021 h236) (pa120 h126) (pa021 h235) (pa120 h025) (pa120 h125) (pa120 h023) (pa201 h012) (pa021 h456) (pa120 h346) (pa120 h046) (pa120 h146) (pa120 h345) (pa120 h045) (pa210 h034) (pa210 h134) (pa201 h014) (pa210 h356) (pa210 h056) (pa210 h156) (pa210 h036) (pa210 h136) (pa201 h016) (pa210 h035) (pa210 h135) (pa201 h015) (pa201 h013)).trans (count_comp_le x e)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · exact case196 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · exact False.elim (impossible012false h245 h026 h246 h025 h256 h024)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · exact case197 hg h012 h013 h014 h015 h016 h023 h025 h026 h034 h035 h036 h045 h046 h056 h124 h125 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
    · exact False.elim (impossible012false h134 h016 h136 h014 h146 h013)
  · exact False.elim (impossible012false h134 h015 h135 h014 h145 h013)

set_option maxHeartbeats 800000 in
theorem nodeppppnpn {x : Fin 7 → Point} (hg : Generic x) (hr : RadialOrder x)
    (h123 : Sgn true (area (x 1) (x 2) (x 3)))
    (h124 : Sgn true (area (x 1) (x 2) (x 4)))
    (h125 : Sgn true (area (x 1) (x 2) (x 5)))
    (h126 : Sgn true (area (x 1) (x 2) (x 6)))
    (h134 : Sgn false (area (x 1) (x 3) (x 4)))
    (h135 : Sgn true (area (x 1) (x 3) (x 5)))
    (h136 : Sgn false (area (x 1) (x 3) (x 6))) :
    4 ≤ (tverbergPartitions x).card := by
  have h012 : Sgn true (area (x 0) (x 1) (x 2)) := hr 1 2 (by decide) (by decide)
  have h013 : Sgn true (area (x 0) (x 1) (x 3)) := hr 1 3 (by decide) (by decide)
  have h014 : Sgn true (area (x 0) (x 1) (x 4)) := hr 1 4 (by decide) (by decide)
  have h015 : Sgn true (area (x 0) (x 1) (x 5)) := hr 1 5 (by decide) (by decide)
  have h016 : Sgn true (area (x 0) (x 1) (x 6)) := hr 1 6 (by decide) (by decide)
  have h023 : Sgn true (area (x 0) (x 2) (x 3)) := hr 2 3 (by decide) (by decide)
  have h024 : Sgn true (area (x 0) (x 2) (x 4)) := hr 2 4 (by decide) (by decide)
  have h025 : Sgn true (area (x 0) (x 2) (x 5)) := hr 2 5 (by decide) (by decide)
  have h026 : Sgn true (area (x 0) (x 2) (x 6)) := hr 2 6 (by decide) (by decide)
  have h034 : Sgn true (area (x 0) (x 3) (x 4)) := hr 3 4 (by decide) (by decide)
  have h035 : Sgn true (area (x 0) (x 3) (x 5)) := hr 3 5 (by decide) (by decide)
  have h036 : Sgn true (area (x 0) (x 3) (x 6)) := hr 3 6 (by decide) (by decide)
  have h045 : Sgn true (area (x 0) (x 4) (x 5)) := hr 4 5 (by decide) (by decide)
  have h046 : Sgn true (area (x 0) (x 4) (x 6)) := hr 4 6 (by decide) (by decide)
  have h056 : Sgn true (area (x 0) (x 5) (x 6)) := hr 5 6 (by decide) (by decide)
  rcases signs (hg.area_ne (i := 1) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h145 | h145
  · rcases signs (hg.area_ne (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h146 | h146
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · exact False.elim (impossible012true h135 h016 h136 h015 h156 h013)
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · exact False.elim (impossible023true h123 h034 h134 h023 h234 h013)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible023true h123 h036 h136 h023 h236 h013)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,4,6,3,5,0] : Fin 7 → Fin 7) (by decide)
                            exact (case17 (x := x ∘ e) (pa021 h134) (pa021 h136) h135 (pa120 h013) (pa021 h234) (pa021 h236) h235 (pa120 h023) (pa102 h345) (pa210 h034) (pa201 h356) (pa210 h036)).trans (count_comp_le x e)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · exact case199 h013 h023 h034 h036 h134 h135 h136 h234 h235 h236 h345 h356
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
              · exact False.elim (impossible012false h234 h025 h235 h024 h245 h023)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible023true h123 h036 h136 h023 h236 h013)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,4,6,3,5,0] : Fin 7 → Fin 7) (by decide)
                            exact (case97 (x := x ∘ e) (hg.comp e) h124 h126 h123 h125 (pa120 h012) h146 (pa021 h134) (pa120 h014) (pa021 h136) (pa021 h156) (pa120 h016) h135 (pa021 h234) h245 (pa120 h024) (pa021 h236) (pa021 h256) (pa120 h026) h235 (pa120 h023) (pa120 h025) (pa120 h346) (pa120 h046) (pa102 h345) (pa210 h034) (pa120 h045) (pa201 h356) (pa210 h036) (pa210 h056) (pa120 h035)).trans (count_comp_le x e)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · exact case201 hg h012 h013 h014 h016 h023 h024 h025 h034 h035 h036 h045 h046 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · exact False.elim (impossible012false h245 h026 h246 h025 h256 h024)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · exact case202 h012 h023 h024 h025 h034 h035 h036 h045 h046 h124 h134 h135 h136 h146 h156 h234 h235 h236 h245 h345 h346 h356
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · exact False.elim (impossible012true h135 h016 h136 h015 h156 h013)
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · exact False.elim (impossible023true h123 h034 h134 h023 h234 h013)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible023true h123 h036 h136 h023 h236 h013)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,6,4,3,5,0] : Fin 7 → Fin 7) (by decide)
                            exact (case59 (x := x ∘ e) (pa021 h136) (pa021 h134) h135 (pa120 h013) (pa021 h236) (pa021 h234) h235 (pa120 h023) (pa201 h356) (pa210 h036) (pa102 h345) (pa210 h034)).trans (count_comp_le x e)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,6,4,3,5,0] : Fin 7 → Fin 7) (by decide)
                            exact (case28 (x := x ∘ e) (pa021 h136) (pa021 h134) h135 (pa120 h013) (pa021 h236) (pa021 h234) h235 (pa120 h023) (pa201 h356) (pa210 h036) (pa102 h345) (pa210 h034)).trans (count_comp_le x e)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
              · exact False.elim (impossible012false h234 h025 h235 h024 h245 h023)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible023true h123 h036 h136 h023 h236 h013)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,6,4,3,5,0] : Fin 7 → Fin 7) (by decide)
                            exact (case111 (x := x ∘ e) (hg.comp e) h126 h124 h123 h125 (pa120 h012) (pa021 h146) (pa021 h136) (pa021 h156) (pa021 h134) h135 (pa021 h246) (pa021 h236) (pa021 h256) (pa120 h026) (pa021 h234) h245 (pa120 h024) h235 (pa120 h023) (pa120 h025) (pa210 h346) (pa210 h046) (pa201 h356) (pa210 h036) (pa210 h056) (pa102 h345) (pa210 h034)).trans (count_comp_le x e)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,6,4,3,5,0] : Fin 7 → Fin 7) (by decide)
                            exact (case104 (x := x ∘ e) (hg.comp e) h125 (pa021 h146) (pa021 h136) (pa021 h134) h135 (pa120 h015) (pa021 h236) (pa021 h256) (pa120 h026) (pa021 h234) h245 h235 (pa120 h023) (pa120 h025) (pa210 h346) (pa201 h356) (pa210 h036) (pa210 h056) (pa102 h345) (pa210 h034) (pa120 h045)).trans (count_comp_le x e)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,6,4,3,5,0] : Fin 7 → Fin 7) (by decide)
                            exact (case156 (x := x ∘ e) (pa021 h146) (pa021 h136) (pa021 h134) (pa120 h014) h135 (pa021 h236) (pa021 h234) h245 (pa120 h024) (pa120 h023) (pa210 h346) (pa210 h046) (pa201 h356) (pa210 h036) (pa102 h345) (pa210 h034) (pa120 h045)).trans (count_comp_le x e)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,6,4,3,5,0] : Fin 7 → Fin 7) (by decide)
                            exact (case150 (x := x ∘ e) h124 (pa021 h146) (pa021 h136) (pa021 h134) h145 (pa120 h014) h135 (pa021 h236) (pa021 h234) h245 (pa120 h023) (pa210 h346) (pa210 h046) (pa201 h356) (pa210 h036) (pa102 h345) (pa210 h034)).trans (count_comp_le x e)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
  · exact False.elim (impossible012false h134 h015 h135 h014 h145 h013)

set_option maxHeartbeats 800000 in
theorem nodeppppnnp {x : Fin 7 → Point} (hg : Generic x) (hr : RadialOrder x)
    (h123 : Sgn true (area (x 1) (x 2) (x 3)))
    (h124 : Sgn true (area (x 1) (x 2) (x 4)))
    (h125 : Sgn true (area (x 1) (x 2) (x 5)))
    (h126 : Sgn true (area (x 1) (x 2) (x 6)))
    (h134 : Sgn false (area (x 1) (x 3) (x 4)))
    (h135 : Sgn false (area (x 1) (x 3) (x 5)))
    (h136 : Sgn true (area (x 1) (x 3) (x 6))) :
    4 ≤ (tverbergPartitions x).card := by
  have h012 : Sgn true (area (x 0) (x 1) (x 2)) := hr 1 2 (by decide) (by decide)
  have h013 : Sgn true (area (x 0) (x 1) (x 3)) := hr 1 3 (by decide) (by decide)
  have h014 : Sgn true (area (x 0) (x 1) (x 4)) := hr 1 4 (by decide) (by decide)
  have h015 : Sgn true (area (x 0) (x 1) (x 5)) := hr 1 5 (by decide) (by decide)
  have h016 : Sgn true (area (x 0) (x 1) (x 6)) := hr 1 6 (by decide) (by decide)
  have h023 : Sgn true (area (x 0) (x 2) (x 3)) := hr 2 3 (by decide) (by decide)
  have h024 : Sgn true (area (x 0) (x 2) (x 4)) := hr 2 4 (by decide) (by decide)
  have h025 : Sgn true (area (x 0) (x 2) (x 5)) := hr 2 5 (by decide) (by decide)
  have h026 : Sgn true (area (x 0) (x 2) (x 6)) := hr 2 6 (by decide) (by decide)
  have h034 : Sgn true (area (x 0) (x 3) (x 4)) := hr 3 4 (by decide) (by decide)
  have h035 : Sgn true (area (x 0) (x 3) (x 5)) := hr 3 5 (by decide) (by decide)
  have h036 : Sgn true (area (x 0) (x 3) (x 6)) := hr 3 6 (by decide) (by decide)
  have h045 : Sgn true (area (x 0) (x 4) (x 5)) := hr 4 5 (by decide) (by decide)
  have h046 : Sgn true (area (x 0) (x 4) (x 6)) := hr 4 6 (by decide) (by decide)
  have h056 : Sgn true (area (x 0) (x 5) (x 6)) := hr 5 6 (by decide) (by decide)
  rcases signs (hg.area_ne (i := 1) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h145 | h145
  · rcases signs (hg.area_ne (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h146 | h146
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · exact False.elim (impossible023true h123 h034 h134 h023 h234 h013)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · exact False.elim (impossible023true h123 h035 h135 h023 h235 h013)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,4,5,3,6,0] : Fin 7 → Fin 7) (by decide)
                            exact (case16 (x := x ∘ e) (pa021 h134) (pa021 h135) h136 (pa120 h013) (pa021 h234) (pa021 h235) h236 (pa120 h023) (pa102 h346) (pa210 h034) (pa102 h356) (pa210 h035)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,4,5,3,6,0] : Fin 7 → Fin 7) (by decide)
                            exact (case26 (x := x ∘ e) (pa021 h134) (pa021 h135) h136 (pa120 h013) (pa021 h234) (pa021 h235) h236 (pa120 h023) (pa102 h346) (pa210 h034) (pa102 h356) (pa210 h035)).trans (count_comp_le x e)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                  · exact False.elim (impossible012false h235 h026 h236 h025 h256 h023)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case17 (x := x ∘ e) (pa201 h136) (pa201 h236) (pa201 h346) (pa201 h356) h013 h023 h034 h035 h134 h135 h234 h235).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h245 h046 h246 h045 h456 h024)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                  · exact False.elim (impossible012false h235 h026 h236 h025 h256 h023)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![4,5,6,0,3,1,2] : Fin 7 → Fin 7) (by decide)
                            exact (case14 (x := x ∘ e) (hg.comp e) (pa120 h045) (pa120 h345) (pa120 h145) (pa120 h046) (pa120 h346) (pa120 h246) (pa201 h034) (pa201 h014) (pa201 h024) (pa210 h134) (pa210 h234) (pa201 h124) (pa120 h356) (pa120 h156) (pa120 h256) (pa201 h035) (pa201 h015) (pa210 h135) (pa210 h235) (pa201 h125) (pa201 h036) (pa201 h026) (pa210 h136) (pa210 h236) (pa201 h126) (pa021 h013) (pa021 h023) h012).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,4,5,3,6,0] : Fin 7 → Fin 7) (by decide)
                            exact (case102 (x := x ∘ e) (hg.comp e) h124 h125 h123 h126 (pa120 h012) h145 (pa021 h134) (pa120 h014) (pa021 h135) h156 (pa120 h015) h136 (pa120 h016) h245 (pa021 h234) h246 (pa120 h024) (pa021 h235) h256 h236 (pa120 h023) (pa120 h026) (pa120 h345) h456 (pa120 h045) (pa102 h346) (pa210 h034) (pa120 h046) (pa102 h356) (pa210 h035) (pa120 h056) (pa120 h036)).trans (count_comp_le x e)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h245 h056 h256 h045 h456 h025)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![2,4,6,5,3,0,1] : Fin 7 → Fin 7) (by decide)
                            exact (case108 (x := x ∘ e) (pa021 h234) (pa120 h024) (pa021 h256) (pa120 h126) (pa021 h235) (pa120 h125) (pa120 h023) (pa120 h346) (pa120 h046) (pa120 h345) (pa120 h045) (pa120 h145) (pa210 h034) (pa210 h134) (pa201 h014) (pa210 h356) (pa210 h156) (pa210 h036) (pa210 h136) (pa210 h035) (pa210 h135) (pa201 h015)).trans (count_comp_le x e)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h245 h026 h246 h025 h256 h024)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h245 h046 h246 h045 h456 h024)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,3,5,4,2] : Fin 7 → Fin 7) (by decide)
                            exact (case145 (x := x ∘ e) (pa201 h016) (pa201 h056) (pa201 h026) (pa201 h136) (pa201 h156) (pa201 h126) (pa201 h356) (pa201 h346) (pa210 h256) (pa210 h246) h012 h035 h034 (pa021 h023) (pa021 h045) (pa021 h024) h135 h134 (pa021 h145) (pa021 h124) (pa021 h345) (pa120 h235) (pa120 h234)).trans (count_comp_le x e)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,3,2,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case182 (x := x ∘ e) (hg.comp e) (pa201 h016) (pa201 h036) (pa201 h026) (pa201 h046) (pa201 h056) (pa201 h136) (pa201 h126) (pa201 h146) (pa201 h156) (pa210 h236) (pa201 h346) (pa201 h356) (pa201 h246) (pa201 h256) (pa201 h456) h012 h014 h015 (pa021 h023) h034 h035 h024 h045 (pa021 h123) h134 h135 h124 h125 h145 (pa102 h234) (pa102 h235) h345 h245).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h245 h046 h246 h045 h456 h024)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                  · exact False.elim (impossible012false h245 h026 h246 h025 h256 h024)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,3,4,2,5] : Fin 7 → Fin 7) (by decide)
                            exact (case152 (x := x ∘ e) (pa201 h016) (pa201 h026) (pa201 h056) (pa201 h136) (pa201 h156) (pa201 h346) (pa210 h236) (pa201 h356) (pa210 h246) h012 h034 (pa021 h023) h035 (pa021 h024) h045 h134 h135 (pa021 h124) h145 (pa120 h234) h345 (pa102 h235)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h245 h056 h256 h045 h456 h025)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,3,4,5,2] : Fin 7 → Fin 7) (by decide)
                            exact (case137 (x := x ∘ e) (pa201 h016) (pa201 h056) (pa201 h026) (pa201 h136) (pa201 h156) (pa201 h126) (pa201 h346) (pa201 h356) (pa210 h246) (pa210 h256) h012 h034 h035 (pa021 h023) h045 (pa021 h024) h134 h135 h145 (pa021 h124) h345 (pa120 h234) (pa120 h235)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,3,5,4,2] : Fin 7 → Fin 7) (by decide)
                            exact (case144 (x := x ∘ e) (pa201 h016) (pa201 h056) (pa201 h026) (pa201 h136) (pa201 h156) (pa201 h126) (pa201 h356) (pa201 h346) (pa210 h256) (pa210 h246) h012 h035 h034 (pa021 h023) (pa021 h045) (pa021 h024) h135 h134 (pa021 h145) (pa021 h124) (pa021 h345) (pa120 h235) (pa120 h234)).trans (count_comp_le x e)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
      · exact False.elim (impossible012false h135 h016 h136 h015 h156 h013)
    · exact False.elim (impossible012false h134 h016 h136 h014 h146 h013)
  · rcases signs (hg.area_ne (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h146 | h146
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · exact False.elim (impossible023true h123 h034 h134 h023 h234 h013)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · exact False.elim (impossible023true h123 h035 h135 h023 h235 h013)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case18 (x := x ∘ e) (pa201 h136) (pa201 h236) (pa201 h346) (pa201 h356) h013 h023 h034 h035 h134 h135 h234 h235).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case19 (x := x ∘ e) (pa201 h136) (pa201 h236) (pa201 h346) (pa201 h356) h013 h023 h034 h035 h134 h135 h234 h235).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                  · exact False.elim (impossible012false h235 h026 h236 h025 h256 h023)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,5,4,3,6,0] : Fin 7 → Fin 7) (by decide)
                            exact (case109 (x := x ∘ e) (hg.comp e) h125 h124 h123 h126 (pa120 h012) (pa021 h145) (pa021 h135) h156 (pa021 h134) h136 (pa021 h245) (pa021 h235) h256 (pa120 h025) (pa021 h234) h246 (pa120 h024) h236 (pa120 h023) (pa120 h026) (pa210 h345) (pa210 h045) (pa102 h356) (pa210 h035) (pa102 h346) (pa210 h034)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,5,4,3,6,0] : Fin 7 → Fin 7) (by decide)
                            exact (case103 (x := x ∘ e) (hg.comp e) h126 (pa021 h145) (pa021 h135) h156 (pa120 h015) (pa021 h134) h146 h136 (pa120 h016) (pa021 h235) h256 (pa120 h025) (pa021 h234) h246 h236 (pa120 h023) (pa120 h026) (pa210 h345) (pa102 h456) (pa210 h045) (pa102 h356) (pa210 h035) (pa120 h056) (pa102 h346) (pa210 h034) (pa120 h046)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                  · exact False.elim (impossible012false h245 h026 h246 h025 h256 h024)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,3,4,1,2] : Fin 7 → Fin 7) (by decide)
                            exact (case149 (x := x ∘ e) (pa120 h356) (pa201 h035) (pa201 h045) (pa201 h345) (pa210 h135) (pa210 h235) (pa210 h145) (pa201 h046) (pa201 h346) (pa210 h136) (pa210 h246) h034 (pa021 h023) (pa021 h014) (pa021 h024) (pa120 h134) (pa120 h234)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,5,4,3,6,0] : Fin 7 → Fin 7) (by decide)
                            exact (case149 (x := x ∘ e) h124 (pa021 h145) (pa021 h135) (pa021 h134) h146 (pa120 h014) h136 (pa021 h235) (pa021 h234) h246 (pa120 h023) (pa210 h345) (pa210 h045) (pa102 h356) (pa210 h035) (pa102 h346) (pa210 h034)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,3,4,5,2] : Fin 7 → Fin 7) (by decide)
                            exact (case138 (x := x ∘ e) (pa201 h046) (pa201 h136) (pa201 h346) (pa201 h356) (pa210 h246) h014 h034 h035 (pa021 h023) h045 (pa021 h024) h134 h135 h145 h345 (pa120 h234) (pa120 h235)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,3,4,5,2] : Fin 7 → Fin 7) (by decide)
                            exact (case139 (x := x ∘ e) (pa201 h136) (pa201 h146) (pa201 h346) (pa201 h356) (pa210 h246) h014 h034 h035 (pa021 h023) h045 h134 h135 h145 (pa021 h124) h345 (pa120 h234) (pa120 h235)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
      · exact False.elim (impossible012false h135 h016 h136 h015 h156 h013)
    · exact False.elim (impossible012false h134 h016 h136 h014 h146 h013)

set_option maxHeartbeats 800000 in
theorem nodeppppnnn {x : Fin 7 → Point} (hg : Generic x) (hr : RadialOrder x)
    (h123 : Sgn true (area (x 1) (x 2) (x 3)))
    (h124 : Sgn true (area (x 1) (x 2) (x 4)))
    (h125 : Sgn true (area (x 1) (x 2) (x 5)))
    (h126 : Sgn true (area (x 1) (x 2) (x 6)))
    (h134 : Sgn false (area (x 1) (x 3) (x 4)))
    (h135 : Sgn false (area (x 1) (x 3) (x 5)))
    (h136 : Sgn false (area (x 1) (x 3) (x 6))) :
    4 ≤ (tverbergPartitions x).card := by
  have h012 : Sgn true (area (x 0) (x 1) (x 2)) := hr 1 2 (by decide) (by decide)
  have h013 : Sgn true (area (x 0) (x 1) (x 3)) := hr 1 3 (by decide) (by decide)
  have h014 : Sgn true (area (x 0) (x 1) (x 4)) := hr 1 4 (by decide) (by decide)
  have h015 : Sgn true (area (x 0) (x 1) (x 5)) := hr 1 5 (by decide) (by decide)
  have h016 : Sgn true (area (x 0) (x 1) (x 6)) := hr 1 6 (by decide) (by decide)
  have h023 : Sgn true (area (x 0) (x 2) (x 3)) := hr 2 3 (by decide) (by decide)
  have h024 : Sgn true (area (x 0) (x 2) (x 4)) := hr 2 4 (by decide) (by decide)
  have h025 : Sgn true (area (x 0) (x 2) (x 5)) := hr 2 5 (by decide) (by decide)
  have h026 : Sgn true (area (x 0) (x 2) (x 6)) := hr 2 6 (by decide) (by decide)
  have h034 : Sgn true (area (x 0) (x 3) (x 4)) := hr 3 4 (by decide) (by decide)
  have h035 : Sgn true (area (x 0) (x 3) (x 5)) := hr 3 5 (by decide) (by decide)
  have h036 : Sgn true (area (x 0) (x 3) (x 6)) := hr 3 6 (by decide) (by decide)
  have h045 : Sgn true (area (x 0) (x 4) (x 5)) := hr 4 5 (by decide) (by decide)
  have h046 : Sgn true (area (x 0) (x 4) (x 6)) := hr 4 6 (by decide) (by decide)
  have h056 : Sgn true (area (x 0) (x 5) (x 6)) := hr 5 6 (by decide) (by decide)
  rcases signs (hg.area_ne (i := 1) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h145 | h145
  · rcases signs (hg.area_ne (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h146 | h146
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · exact False.elim (impossible023true h123 h034 h134 h023 h234 h013)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · exact False.elim (impossible023true h123 h035 h135 h023 h235 h013)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible023true h123 h036 h136 h023 h236 h013)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![4,5,6,0,3,1,2] : Fin 7 → Fin 7) (by decide)
                            exact (case5 (x := x ∘ e) (hg.comp e) (pa120 h045) (pa120 h345) (pa120 h145) (pa120 h245) (pa120 h046) (pa120 h346) (pa120 h146) (pa120 h246) (pa201 h034) (pa201 h014) (pa201 h024) (pa210 h134) (pa210 h234) (pa120 h356) (pa120 h156) (pa120 h256) (pa201 h035) (pa201 h015) (pa201 h025) (pa210 h135) (pa210 h235) (pa201 h125) (pa201 h036) (pa201 h016) (pa201 h026) (pa210 h136) (pa210 h236) (pa201 h126) (pa021 h013) (pa021 h023) (pa201 h123)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,4,5,6,3,0] : Fin 7 → Fin 7) (by decide)
                            exact (case34 (x := x ∘ e) (hg.comp e) h124 h125 h126 h123 (pa120 h012) h145 h146 (pa021 h134) (pa120 h014) h156 (pa021 h135) (pa120 h015) (pa021 h136) (pa120 h016) (pa120 h013) h245 h246 (pa021 h234) (pa120 h024) h256 (pa021 h235) (pa120 h025) (pa021 h236) (pa120 h026) (pa120 h023) h456 (pa120 h345) (pa120 h045) (pa120 h346) (pa120 h046) (pa210 h034) (pa120 h356) (pa120 h056) (pa210 h035) (pa210 h036)).trans (count_comp_le x e)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h245 h056 h256 h045 h456 h025)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![2,4,6,5,3,0,1] : Fin 7 → Fin 7) (by decide)
                            exact (case107 (x := x ∘ e) (hg.comp e) h246 (pa021 h234) (pa120 h024) (pa120 h124) (pa021 h256) (pa021 h236) (pa120 h126) (pa120 h025) (pa120 h125) (pa120 h023) (pa201 h012) (pa021 h456) (pa120 h346) (pa120 h046) (pa120 h146) (pa120 h345) (pa120 h045) (pa120 h145) (pa210 h034) (pa210 h134) (pa201 h014) (pa210 h356) (pa210 h056) (pa210 h156) (pa210 h036) (pa210 h136) (pa201 h016) (pa210 h035) (pa210 h135) (pa201 h015) (pa201 h013)).trans (count_comp_le x e)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h245 h026 h246 h025 h256 h024)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h245 h046 h246 h045 h456 h024)
                          · exact case231 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h245 h246 h256 h345 h346 h356 h456
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,3,1,4,2] : Fin 7 → Fin 7) (by decide)
                            exact (case73 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h356) (pa120 h156) (pa120 h256) (pa201 h035) (pa201 h015) (pa201 h045) (pa201 h025) (pa210 h135) (pa201 h345) (pa210 h235) (pa201 h145) (pa201 h125) (pa210 h245) (pa201 h036) (pa201 h016) (pa201 h046) (pa201 h026) (pa210 h136) (pa201 h346) (pa210 h236) (pa201 h146) (pa201 h126) (pa210 h246) (pa021 h013) h034 (pa021 h023) h014 h012 (pa021 h024) (pa102 h134) (pa201 h123) (pa120 h234) (pa021 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h245 h046 h246 h045 h456 h024)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                  · exact False.elim (impossible012false h245 h026 h246 h025 h256 h024)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,3,1,4,2] : Fin 7 → Fin 7) (by decide)
                            exact (case35 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h356) (pa120 h156) (pa120 h456) (pa120 h256) (pa201 h035) (pa201 h015) (pa201 h045) (pa201 h025) (pa210 h135) (pa201 h345) (pa201 h145) (pa201 h125) (pa210 h245) (pa201 h036) (pa201 h016) (pa201 h046) (pa201 h026) (pa210 h136) (pa201 h346) (pa210 h236) (pa201 h146) (pa201 h126) (pa210 h246) (pa021 h013) h034 (pa021 h023) h014 h012 (pa021 h024) (pa102 h134) (pa201 h123) (pa120 h234)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h245 h056 h256 h045 h456 h025)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case234 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h236 h245 h246 h256 h345 h346 h356 h456
                          · exact case235 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h236 h245 h246 h256 h345 h346 h356 h456
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · exact False.elim (impossible023true h123 h034 h134 h023 h234 h013)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · exact False.elim (impossible023true h123 h035 h135 h023 h235 h013)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible023true h123 h036 h136 h023 h236 h013)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,4,6,5,3,0] : Fin 7 → Fin 7) (by decide)
                            exact (case10 (x := x ∘ e) (hg.comp e) h126 h125 h123 (pa120 h012) h146 h145 (pa021 h134) (pa120 h014) (pa021 h156) (pa021 h136) (pa120 h016) (pa021 h135) (pa120 h015) h245 (pa021 h234) (pa120 h024) (pa021 h256) (pa021 h236) (pa120 h026) (pa021 h235) (pa120 h025) (pa120 h023) (pa120 h346) (pa120 h046) (pa120 h345) (pa120 h045) (pa210 h034) (pa210 h356) (pa210 h056) (pa210 h035)).trans (count_comp_le x e)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,4,6,5,3,0] : Fin 7 → Fin 7) (by decide)
                            exact (case9 (x := x ∘ e) (hg.comp e) h124 h126 h125 h123 (pa120 h012) h146 h145 (pa021 h134) (pa120 h014) (pa021 h156) (pa021 h136) (pa120 h016) (pa021 h135) (pa120 h015) (pa120 h013) h245 (pa021 h234) (pa120 h024) (pa021 h256) (pa021 h236) (pa120 h026) (pa021 h235) (pa120 h025) (pa120 h023) (pa120 h346) (pa120 h046) (pa120 h345) (pa120 h045) (pa210 h034) (pa210 h356) (pa210 h056) (pa210 h036) (pa210 h035)).trans (count_comp_le x e)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · exact case238 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h123 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · exact case239 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · exact False.elim (impossible012false h245 h026 h246 h025 h256 h024)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · exact case240 h014 h015 h016 h023 h024 h025 h026 h034 h035 h045 h046 h125 h126 h134 h135 h136 h145 h146 h156 h235 h245 h246 h256 h345 h346 h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · exact case241 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h235 h245 h246 h256 h345 h346 h356
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · exact False.elim (impossible012true h145 h016 h146 h015 h156 h014)
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · exact False.elim (impossible023true h123 h034 h134 h023 h234 h013)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · exact False.elim (impossible023true h123 h035 h135 h023 h235 h013)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible023true h123 h036 h136 h023 h236 h013)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,6,4,5,3,0] : Fin 7 → Fin 7) (by decide)
                            exact (case56 (x := x ∘ e) h126 h125 h123 (pa021 h146) (pa021 h136) (pa120 h016) h145 (pa021 h134) (pa120 h014) (pa021 h135) (pa120 h015) (pa021 h256) (pa021 h236) (pa120 h026) h245 (pa021 h234) (pa120 h024) (pa021 h235) (pa120 h025) (pa120 h023) (pa210 h356) (pa210 h056) (pa120 h345) (pa120 h045) (pa210 h034)).trans (count_comp_le x e)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,6,4,5,3,0] : Fin 7 → Fin 7) (by decide)
                            exact (case47 (x := x ∘ e) (hg.comp e) h126 h124 h125 h123 (pa120 h012) (pa021 h146) (pa021 h156) (pa021 h136) (pa120 h016) h145 (pa021 h134) (pa120 h014) (pa021 h135) (pa120 h015) (pa021 h246) (pa021 h256) (pa021 h236) (pa120 h026) h245 (pa021 h234) (pa120 h024) (pa021 h235) (pa120 h025) (pa120 h023) (pa210 h346) (pa210 h046) (pa210 h356) (pa210 h056) (pa210 h036) (pa120 h345) (pa120 h045) (pa210 h034)).trans (count_comp_le x e)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible012true h345 h036 h346 h035 h356 h034)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,6,4,5,3,0] : Fin 7 → Fin 7) (by decide)
                            exact (case36 (x := x ∘ e) (hg.comp e) h126 h124 h125 h123 (pa120 h012) (pa021 h146) (pa021 h156) (pa021 h136) (pa120 h016) h145 (pa021 h134) (pa021 h135) (pa120 h015) (pa021 h246) (pa021 h256) (pa021 h236) (pa120 h026) h245 (pa021 h234) (pa120 h024) (pa021 h235) (pa120 h025) (pa120 h023) (pa201 h456) (pa210 h346) (pa210 h356) (pa210 h056) (pa210 h036) (pa120 h345) (pa120 h045) (pa210 h034)).trans (count_comp_le x e)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,6,4,5,3,0] : Fin 7 → Fin 7) (by decide)
                            exact (case191 (x := x ∘ e) h126 h125 (pa021 h146) (pa021 h136) (pa120 h016) h145 (pa021 h134) (pa120 h014) (pa021 h135) (pa120 h015) (pa021 h256) h245 (pa021 h234) (pa120 h024) (pa120 h023) (pa210 h346) (pa210 h046) (pa210 h356) (pa210 h056) (pa120 h345) (pa120 h045) (pa210 h034)).trans (count_comp_le x e)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,6,4,5,3,0] : Fin 7 → Fin 7) (by decide)
                            exact (case186 (x := x ∘ e) (hg.comp e) h126 h124 h125 h123 (pa120 h012) (pa021 h146) (pa120 h016) h145 (pa021 h134) (pa120 h014) (pa021 h135) (pa120 h015) (pa021 h246) (pa021 h256) (pa120 h026) h245 (pa021 h234) (pa120 h024) (pa120 h025) (pa120 h023) (pa210 h346) (pa210 h046) (pa210 h056) (pa210 h036) (pa120 h345) (pa120 h045) (pa210 h034)).trans (count_comp_le x e)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible012true h345 h036 h346 h035 h356 h034)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,6,4,5,3,0] : Fin 7 → Fin 7) (by decide)
                            exact (case177 (x := x ∘ e) h126 h124 h125 (pa021 h146) (pa021 h156) (pa021 h136) (pa120 h016) h145 (pa021 h134) (pa120 h014) (pa021 h135) (pa120 h015) (pa021 h256) (pa021 h236) (pa120 h026) h245 (pa021 h234) (pa120 h024) (pa120 h023) (pa210 h346) (pa210 h046) (pa210 h356) (pa210 h056) (pa210 h036) (pa120 h345) (pa210 h034)).trans (count_comp_le x e)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
  · rcases signs (hg.area_ne (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h146 | h146
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · exact False.elim (impossible023true h123 h034 h134 h023 h234 h013)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · exact False.elim (impossible023true h123 h035 h135 h023 h235 h013)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible023true h123 h036 h136 h023 h236 h013)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,5,4,6,3,0] : Fin 7 → Fin 7) (by decide)
                            exact (case45 (x := x ∘ e) (hg.comp e) h125 h124 h126 h123 (pa120 h012) (pa021 h145) h156 (pa021 h135) (pa120 h015) h146 (pa021 h134) (pa120 h014) (pa021 h136) (pa120 h016) (pa120 h013) (pa021 h245) h256 (pa021 h235) (pa120 h025) h246 (pa021 h234) (pa120 h024) (pa021 h236) (pa120 h026) (pa120 h023) (pa210 h345) (pa210 h045) (pa120 h356) (pa120 h056) (pa210 h035) (pa120 h346) (pa120 h046) (pa210 h034)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,5,4,6,3,0] : Fin 7 → Fin 7) (by decide)
                            exact (case35 (x := x ∘ e) (hg.comp e) h125 h124 h126 h123 (pa120 h012) (pa021 h145) h156 (pa021 h135) (pa120 h015) h146 (pa021 h134) (pa021 h136) (pa120 h016) (pa120 h013) (pa021 h245) h256 (pa021 h235) (pa120 h025) h246 (pa021 h234) (pa120 h024) (pa021 h236) (pa120 h026) (pa120 h023) (pa102 h456) (pa210 h345) (pa210 h045) (pa120 h356) (pa120 h056) (pa210 h035) (pa120 h346) (pa120 h046) (pa210 h034)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                  · exact False.elim (impossible012false h245 h026 h246 h025 h256 h024)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,3,4,1,2] : Fin 7 → Fin 7) (by decide)
                            exact (case103 (x := x ∘ e) (hg.comp e) (pa120 h156) (pa201 h035) (pa201 h045) (pa201 h015) (pa201 h025) (pa201 h345) (pa210 h135) (pa210 h145) (pa201 h125) (pa201 h046) (pa201 h016) (pa201 h026) (pa201 h346) (pa210 h136) (pa210 h146) (pa210 h246) (pa201 h126) h034 (pa021 h013) (pa021 h023) (pa021 h014) (pa021 h024) h012 (pa120 h134) (pa120 h234) (pa201 h123)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![2,5,6,4,3,0,1] : Fin 7 → Fin 7) (by decide)
                            exact (case152 (x := x ∘ e) h256 (pa120 h025) (pa120 h125) (pa021 h246) (pa120 h126) (pa021 h234) (pa120 h024) (pa120 h124) (pa120 h023) (pa120 h056) (pa210 h345) (pa210 h045) (pa210 h145) (pa210 h035) (pa210 h135) (pa210 h346) (pa210 h146) (pa210 h036) (pa210 h136) (pa210 h034) (pa210 h134) (pa201 h014)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case252 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h245 h246 h256 h345 h346 h356 h456
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case253 h014 h016 h023 h024 h025 h034 h035 h045 h124 h126 h134 h135 h136 h145 h146 h156 h234 h235 h245 h246 h345 h346 h356
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
      · exact False.elim (impossible012false h145 h016 h146 h015 h156 h014)
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · exact False.elim (impossible023true h123 h034 h134 h023 h234 h013)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · exact False.elim (impossible023true h123 h035 h135 h023 h235 h013)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible023true h123 h036 h136 h023 h236 h013)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,5,6,4,3,0] : Fin 7 → Fin 7) (by decide)
                            exact (case19 (x := x ∘ e) (pa021 h145) (pa021 h146) (pa021 h134) (pa120 h014) (pa021 h245) (pa021 h246) (pa021 h234) (pa120 h024) (pa210 h345) (pa210 h045) (pa210 h346) (pa210 h046)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible012true h345 h036 h346 h035 h356 h034)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,5,6,4,3,0] : Fin 7 → Fin 7) (by decide)
                            exact (case12 (x := x ∘ e) (hg.comp e) h126 h124 (pa120 h012) h156 (pa021 h145) (pa021 h135) (pa021 h146) (pa021 h136) (pa120 h016) (pa021 h134) (pa120 h014) (pa021 h245) (pa021 h235) (pa120 h025) (pa021 h246) (pa120 h026) (pa021 h234) (pa120 h024) (pa120 h023) (pa120 h356) (pa210 h345) (pa210 h045) (pa210 h035) (pa210 h346) (pa210 h046)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,5,6,4,3,0] : Fin 7 → Fin 7) (by decide)
                            exact (case11 (x := x ∘ e) (hg.comp e) h125 h126 h124 h156 (pa021 h145) (pa021 h135) (pa120 h015) (pa021 h146) (pa021 h136) (pa120 h016) (pa021 h134) (pa120 h014) (pa021 h245) (pa021 h235) (pa120 h025) (pa021 h246) (pa021 h236) (pa120 h026) (pa021 h234) (pa120 h024) (pa120 h023) (pa120 h356) (pa210 h345) (pa210 h045) (pa210 h035) (pa210 h346) (pa210 h046) (pa210 h036)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case257 h014 h024 h045 h046 h134 h145 h146 h234 h245 h246 h345 h346
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible012true h345 h036 h346 h035 h356 h034)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case258 hg h012 h013 h014 h016 h023 h024 h025 h034 h035 h036 h045 h123 h124 h126 h134 h135 h136 h145 h146 h234 h235 h245 h246 h345 h346 h356
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case259 hg h012 h013 h014 h015 h023 h024 h025 h026 h034 h035 h036 h045 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · exact False.elim (impossible023true h123 h034 h134 h023 h234 h013)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · exact False.elim (impossible023true h123 h035 h135 h023 h235 h013)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible023true h123 h036 h136 h023 h236 h013)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible023true h125 h056 h156 h025 h256 h015)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,6,5,4,3,0] : Fin 7 → Fin 7) (by decide)
                            exact (case61 (x := x ∘ e) (pa021 h146) (pa021 h145) (pa021 h134) (pa120 h014) (pa021 h246) (pa021 h245) (pa021 h234) (pa120 h024) (pa210 h346) (pa210 h046) (pa210 h345) (pa210 h045)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,6,5,4,3,0] : Fin 7 → Fin 7) (by decide)
                            exact (case30 (x := x ∘ e) (pa021 h146) (pa021 h145) (pa021 h134) (pa120 h014) (pa021 h246) (pa021 h245) (pa021 h234) (pa120 h024) (pa210 h346) (pa210 h046) (pa210 h345) (pa210 h045)).trans (count_comp_le x e)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h345 h056 h356 h045 h456 h035)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,6,5,4,3,0] : Fin 7 → Fin 7) (by decide)
                            exact (case23 (x := x ∘ e) (pa021 h146) (pa021 h145) (pa021 h134) (pa120 h014) (pa021 h246) (pa021 h245) (pa021 h234) (pa120 h024) (pa210 h346) (pa210 h046) (pa210 h345) (pa210 h045)).trans (count_comp_le x e)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible012true h345 h036 h346 h035 h356 h034)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h345 h046 h346 h045 h456 h034)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,6,5,4,3,0] : Fin 7 → Fin 7) (by decide)
                            exact (case21 (x := x ∘ e) (hg.comp e) h125 h124 (pa120 h012) (pa021 h156) (pa021 h146) (pa021 h136) (pa021 h145) (pa021 h135) (pa120 h015) (pa021 h134) (pa120 h014) (pa021 h246) (pa021 h236) (pa120 h026) (pa021 h245) (pa120 h025) (pa021 h234) (pa120 h024) (pa120 h023) (pa210 h356) (pa210 h346) (pa210 h046) (pa210 h036) (pa210 h345) (pa210 h045)).trans (count_comp_le x e)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,6,5,4,3,0] : Fin 7 → Fin 7) (by decide)
                            exact (case57 (x := x ∘ e) h126 h124 (pa021 h156) (pa021 h146) (pa021 h136) (pa120 h016) (pa021 h145) (pa021 h135) (pa021 h134) (pa120 h014) (pa021 h246) (pa120 h026) (pa021 h245) (pa021 h235) (pa120 h025) (pa021 h234) (pa120 h024) (pa120 h023) (pa210 h346) (pa210 h046) (pa210 h345) (pa210 h045) (pa210 h035)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h345 h046 h346 h045 h456 h034)
                        · exact False.elim (impossible012false h345 h036 h346 h035 h356 h034)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,6,5,4,3,0] : Fin 7 → Fin 7) (by decide)
                            exact (case48 (x := x ∘ e) h126 h125 h124 (pa021 h156) (pa021 h146) (pa021 h136) (pa120 h016) (pa021 h145) (pa021 h135) (pa120 h015) (pa021 h134) (pa021 h246) (pa021 h236) (pa120 h026) (pa021 h245) (pa021 h235) (pa120 h025) (pa021 h234) (pa120 h024) (pa120 h023) (pa210 h356) (pa210 h346) (pa210 h046) (pa210 h036) (pa210 h345) (pa210 h045) (pa210 h035)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h345 h056 h356 h045 h456 h035)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,6,5,4,3,0] : Fin 7 → Fin 7) (by decide)
                            exact (case37 (x := x ∘ e) (hg.comp e) h126 h125 h124 h123 (pa120 h012) (pa021 h156) (pa021 h146) (pa021 h136) (pa120 h016) (pa021 h145) (pa021 h135) (pa120 h015) (pa021 h134) (pa120 h014) (pa021 h256) (pa021 h246) (pa021 h236) (pa120 h026) (pa021 h245) (pa021 h235) (pa120 h025) (pa021 h234) (pa120 h024) (pa120 h023) (pa210 h456) (pa210 h356) (pa210 h346) (pa210 h046) (pa210 h036) (pa210 h345) (pa210 h045) (pa210 h035)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,2,6,5,4,3,0] : Fin 7 → Fin 7) (by decide)
                            exact (case20 (x := x ∘ e) (hg.comp e) h126 h125 h124 h123 (pa021 h156) (pa021 h146) (pa021 h136) (pa120 h016) (pa021 h145) (pa021 h135) (pa120 h015) (pa021 h134) (pa120 h014) (pa120 h013) (pa021 h256) (pa021 h246) (pa021 h236) (pa120 h026) (pa021 h245) (pa021 h235) (pa120 h025) (pa021 h234) (pa120 h024) (pa120 h023) (pa210 h456) (pa210 h356) (pa210 h056) (pa210 h346) (pa210 h046) (pa210 h036) (pa210 h345) (pa210 h045) (pa210 h035) (pa210 h034)).trans (count_comp_le x e)

end SierksmaSevenPoints.Cases
