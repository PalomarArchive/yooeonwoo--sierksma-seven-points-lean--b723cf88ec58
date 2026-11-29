module

public import SierksmaSevenPoints.Cases.Representatives
public import SierksmaSevenPoints.Cases.Impossible

@[expose] public section

namespace SierksmaSevenPoints.Cases

set_option maxHeartbeats 800000 in
theorem nodepppnppn {x : Fin 7 → Point} (hg : Generic x) (hr : RadialOrder x)
    (h123 : Sgn true (area (x 1) (x 2) (x 3)))
    (h124 : Sgn true (area (x 1) (x 2) (x 4)))
    (h125 : Sgn true (area (x 1) (x 2) (x 5)))
    (h126 : Sgn false (area (x 1) (x 2) (x 6)))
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
    · exact False.elim (impossible012true h124 h016 h126 h014 h146 h012)
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · exact False.elim (impossible012true h125 h016 h126 h015 h156 h012)
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible013true h123 h026 h126 h023 h236 h012)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible013true h124 h026 h126 h024 h246 h012)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible013true h125 h026 h126 h025 h256 h012)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case268 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case269 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h236 h245 h246 h256 h345 h346 h356 h456
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible013true h124 h026 h126 h024 h246 h012)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible013true h125 h026 h126 h025 h256 h012)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h234 h045 h245 h034 h345 h024)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case270 h012 h013 h015 h016 h023 h024 h025 h026 h034 h035 h036 h046 h056 h124 h125 h126 h134 h136 h145 h156 h234 h235 h245 h246 h256 h345 h346
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible013true h123 h026 h126 h023 h236 h012)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible012true h234 h025 h235 h024 h245 h023)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible013true h124 h026 h126 h024 h246 h012)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible013true h125 h026 h126 h025 h256 h012)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h234 h035 h235 h034 h345 h023)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case271 h013 h023 h024 h034 h035 h036 h046 h124 h134 h136 h145 h234 h235 h245 h246 h345 h346
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible013true h123 h026 h126 h023 h236 h012)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible013true h124 h026 h126 h024 h246 h012)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible013true h125 h026 h126 h025 h256 h012)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case272 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h345 h346 h356 h456
                    · exact False.elim (impossible013false h234 h035 h235 h034 h345 h023)
              · exact False.elim (impossible012false h234 h025 h235 h024 h245 h023)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible013true h123 h026 h126 h023 h236 h012)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible013true h124 h026 h126 h024 h246 h012)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible013true h125 h026 h126 h025 h256 h012)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case273 h012 h015 h016 h023 h025 h026 h034 h035 h046 h056 h126 h134 h135 h136 h145 h156 h234 h235 h236 h245 h256 h345 h346 h356
                    · exact False.elim (impossible023false h234 h045 h245 h034 h345 h024)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible013true h124 h026 h126 h024 h246 h012)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible013true h125 h026 h126 h025 h256 h012)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case274 h014 h023 h034 h035 h046 h124 h134 h135 h136 h145 h146 h234 h235 h245 h345 h346 h356
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case275 h023 h024 h034 h035 h046 h124 h134 h135 h136 h145 h234 h235 h245 h246 h345 h346 h356
  · rcases signs (hg.area_ne (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h146 | h146
    · exact False.elim (impossible012true h124 h016 h126 h014 h146 h012)
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · exact False.elim (impossible012true h125 h016 h126 h015 h156 h012)
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible013true h123 h026 h126 h023 h236 h012)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible013true h124 h026 h126 h024 h246 h012)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible013true h125 h026 h126 h025 h256 h012)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case276 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h345 h346 h356 h456
                          · exact case277 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h046 h056 h123 h125 h126 h134 h135 h136 h145 h156 h234 h235 h236 h245 h256 h345 h346 h356 h456
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible013true h123 h026 h126 h023 h236 h012)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible013true h124 h026 h126 h024 h246 h012)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible013true h125 h026 h126 h025 h256 h012)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case278 hg h012 h013 h014 h015 h016 h023 h024 h026 h034 h035 h036 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h345 h346 h356 h456
                          · exact case279 hg h012 h013 h014 h015 h016 h023 h024 h026 h034 h035 h036 h046 h056 h123 h125 h126 h134 h135 h136 h145 h156 h234 h235 h236 h256 h345 h346 h456
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible013true h123 h026 h126 h023 h236 h012)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · exact False.elim (impossible012false h234 h025 h235 h024 h245 h023)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible013true h123 h026 h126 h023 h236 h012)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible013true h124 h026 h126 h024 h246 h012)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible013true h125 h026 h126 h025 h256 h012)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case280 h012 h014 h016 h023 h024 h026 h034 h035 h046 h056 h126 h134 h135 h136 h145 h146 h234 h235 h236 h245 h246 h345 h346 h356
                          · exact case281 h012 h014 h016 h023 h024 h026 h034 h035 h046 h056 h126 h134 h135 h136 h145 h146 h234 h235 h236 h245 h246 h345 h346 h356

set_option maxHeartbeats 800000 in
theorem nodepppnpnn {x : Fin 7 → Point} (hg : Generic x) (hr : RadialOrder x)
    (h123 : Sgn true (area (x 1) (x 2) (x 3)))
    (h124 : Sgn true (area (x 1) (x 2) (x 4)))
    (h125 : Sgn true (area (x 1) (x 2) (x 5)))
    (h126 : Sgn false (area (x 1) (x 2) (x 6)))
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
    · exact False.elim (impossible012true h124 h016 h126 h014 h146 h012)
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · exact False.elim (impossible012true h125 h016 h126 h015 h156 h012)
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · exact False.elim (impossible023true h123 h035 h135 h023 h235 h013)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible013true h123 h026 h126 h023 h236 h012)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible013true h124 h026 h126 h024 h246 h012)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible013true h125 h026 h126 h025 h256 h012)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case282 h013 h023 h035 h036 h134 h135 h136 h234 h235 h236 h345 h346
                          · exact False.elim (impossible023false h345 h056 h356 h045 h456 h035)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case283 h013 h023 h035 h036 h134 h135 h136 h234 h235 h236 h345 h346
                          · exact case284 h013 h023 h035 h036 h134 h135 h136 h234 h235 h236 h345 h346
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · exact False.elim (impossible023true h123 h035 h135 h023 h235 h013)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible013true h123 h026 h126 h023 h236 h012)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible013true h124 h026 h126 h024 h246 h012)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible013true h125 h026 h126 h025 h256 h012)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case285 h023 h024 h025 h035 h036 h045 h124 h126 h134 h135 h136 h146 h234 h235 h236 h245 h246 h345 h346 h356
                          · exact False.elim (impossible023false h345 h056 h356 h045 h456 h035)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case286 hg h012 h014 h016 h023 h024 h026 h035 h036 h045 h046 h123 h124 h126 h134 h135 h136 h145 h156 h234 h235 h236 h245 h246 h345 h346 h356 h456
                          · exact case287 hg h012 h013 h014 h023 h024 h026 h034 h035 h036 h045 h046 h056 h123 h124 h134 h135 h136 h145 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456

set_option maxHeartbeats 800000 in
theorem nodepppnnpn {x : Fin 7 → Point} (hg : Generic x) (hr : RadialOrder x)
    (h123 : Sgn true (area (x 1) (x 2) (x 3)))
    (h124 : Sgn true (area (x 1) (x 2) (x 4)))
    (h125 : Sgn true (area (x 1) (x 2) (x 5)))
    (h126 : Sgn false (area (x 1) (x 2) (x 6)))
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
    · exact False.elim (impossible012true h124 h016 h126 h014 h146 h012)
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · exact False.elim (impossible012true h125 h016 h126 h015 h156 h012)
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · exact False.elim (impossible023true h123 h034 h134 h023 h234 h013)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible013true h123 h026 h126 h023 h236 h012)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible013true h124 h026 h126 h024 h246 h012)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible013true h125 h026 h126 h025 h256 h012)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case288 h013 h023 h034 h036 h134 h135 h136 h234 h235 h236 h345 h356
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case289 h013 h023 h034 h036 h134 h135 h136 h234 h235 h236 h345 h356
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
              · exact False.elim (impossible012false h234 h025 h235 h024 h245 h023)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible013true h123 h026 h126 h023 h236 h012)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible013true h124 h026 h126 h024 h246 h012)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible013true h125 h026 h126 h025 h256 h012)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case290 hg h012 h013 h015 h016 h023 h024 h025 h026 h034 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case291 hg h012 h013 h015 h016 h023 h024 h025 h026 h034 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h146 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible013true h124 h026 h126 h024 h246 h012)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible013true h125 h026 h126 h025 h256 h012)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case292 h014 h023 h024 h034 h036 h045 h046 h134 h135 h136 h146 h234 h236 h245 h345 h346 h356
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case293 h014 h023 h034 h036 h046 h124 h134 h135 h136 h145 h146 h234 h236 h245 h345 h346 h356
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
  · exact False.elim (impossible012false h134 h015 h135 h014 h145 h013)

set_option maxHeartbeats 800000 in
theorem nodepppnnnn {x : Fin 7 → Point} (hg : Generic x) (hr : RadialOrder x)
    (h123 : Sgn true (area (x 1) (x 2) (x 3)))
    (h124 : Sgn true (area (x 1) (x 2) (x 4)))
    (h125 : Sgn true (area (x 1) (x 2) (x 5)))
    (h126 : Sgn false (area (x 1) (x 2) (x 6)))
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
    · exact False.elim (impossible012true h124 h016 h126 h014 h146 h012)
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · exact False.elim (impossible012true h125 h016 h126 h015 h156 h012)
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · exact False.elim (impossible023true h123 h034 h134 h023 h234 h013)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · exact False.elim (impossible023true h123 h035 h135 h023 h235 h013)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible013true h123 h026 h126 h023 h236 h012)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible013true h124 h026 h126 h024 h246 h012)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible013true h125 h026 h126 h025 h256 h012)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case294 h014 h015 h016 h023 h024 h025 h026 h034 h045 h123 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case295 hg h012 h014 h015 h016 h023 h024 h025 h026 h034 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible012true h345 h036 h346 h035 h356 h034)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case296 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible013true h124 h026 h126 h024 h246 h012)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible013true h125 h026 h126 h025 h256 h012)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case297 h014 h015 h023 h024 h026 h034 h045 h046 h125 h134 h135 h136 h145 h146 h156 h234 h245 h246 h345 h346 h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case298 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h036 h045 h046 h124 h125 h126 h134 h135 h145 h146 h156 h234 h245 h246 h345 h346 h456
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible012true h345 h036 h346 h035 h356 h034)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case299 h014 h015 h023 h026 h034 h036 h045 h046 h124 h125 h134 h135 h136 h145 h146 h156 h234 h236 h245 h345 h346 h356
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
  · rcases signs (hg.area_ne (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h146 | h146
    · exact False.elim (impossible012true h124 h016 h126 h014 h146 h012)
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · exact False.elim (impossible012true h125 h016 h126 h015 h156 h012)
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · exact False.elim (impossible023true h123 h034 h134 h023 h234 h013)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · exact False.elim (impossible023true h123 h035 h135 h023 h235 h013)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible013true h123 h026 h126 h023 h236 h012)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible023true h124 h045 h145 h024 h245 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible013true h124 h026 h126 h024 h246 h012)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible013true h125 h026 h126 h025 h256 h012)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case300 h014 h024 h045 h046 h134 h145 h146 h234 h245 h246 h345 h346
                          · exact case301 h014 h024 h045 h046 h134 h145 h146 h234 h245 h246 h345 h346
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h345 h056 h356 h045 h456 h035)
                          · exact case302 h014 h024 h045 h046 h134 h145 h146 h234 h245 h246 h345 h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible012true h345 h036 h346 h035 h356 h034)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h345 h046 h346 h045 h456 h034)
                          · exact case303 hg h012 h013 h014 h015 h023 h024 h025 h026 h034 h036 h045 h046 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h236 h245 h246 h256 h345 h346 h356 h456
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case304 h014 h023 h024 h025 h035 h045 h124 h126 h134 h135 h145 h146 h234 h235 h245 h246 h345 h346 h356
                          · exact False.elim (impossible013false h345 h046 h346 h045 h456 h034)
                        · exact False.elim (impossible012false h345 h036 h346 h035 h356 h034)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case305 h014 h015 h023 h024 h025 h026 h035 h036 h045 h124 h125 h126 h134 h135 h136 h145 h146 h234 h235 h236 h245 h246 h345 h346 h356
                          · exact False.elim (impossible023false h345 h056 h356 h045 h456 h035)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact case306 hg h012 h013 h014 h016 h023 h024 h025 h026 h035 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                          · exact case307 hg h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h123 h124 h125 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456

set_option maxHeartbeats 800000 in
theorem nodeppnppnp {x : Fin 7 → Point} (hg : Generic x) (hr : RadialOrder x)
    (h123 : Sgn true (area (x 1) (x 2) (x 3)))
    (h124 : Sgn true (area (x 1) (x 2) (x 4)))
    (h125 : Sgn false (area (x 1) (x 2) (x 5)))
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
  · exact False.elim (impossible012true h124 h015 h125 h014 h145 h012)
  · rcases signs (hg.area_ne (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h146 | h146
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · exact False.elim (impossible013true h123 h025 h125 h023 h235 h012)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible013true h124 h025 h125 h024 h245 h012)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case20 (x := x ∘ e) (hg.comp e) (pa201 h016) (pa201 h026) (pa201 h036) (pa201 h046) (pa201 h126) (pa201 h136) (pa201 h146) (pa201 h156) (pa201 h236) (pa201 h246) (pa201 h256) (pa201 h346) (pa201 h356) (pa201 h456) h012 h013 h014 h015 h023 h024 h025 h034 h035 h045 h123 h124 h125 h134 h135 h145 h234 h235 h245 h345).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,4,3,5] : Fin 7 → Fin 7) (by decide)
                            exact (case99 (x := x ∘ e) (hg.comp e) (pa201 h046) (pa201 h036) (pa201 h056) (pa201 h126) (pa201 h146) (pa201 h156) (pa201 h246) (pa201 h236) (pa201 h256) (pa210 h346) (pa201 h456) (pa201 h356) h012 h014 h013 h015 h024 h023 h025 (pa021 h034) h045 h035 h124 h123 h125 (pa021 h134) h145 h135 (pa021 h234) h245 h235 (pa102 h345)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h234 h046 h246 h034 h346 h024)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case145 (x := x ∘ e) (pa120 h056) (pa120 h356) (pa120 h156) (pa201 h045) (pa201 h035) (pa201 h015) (pa210 h345) (pa210 h245) (pa210 h135) (pa210 h125) (pa201 h016) (pa210 h346) (pa210 h246) (pa210 h146) (pa210 h236) (pa210 h126) (pa021 h034) (pa021 h024) (pa021 h023) (pa021 h012) (pa210 h234) (pa210 h134) (pa210 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible013true h124 h025 h125 h024 h245 h012)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible012true h234 h026 h236 h024 h246 h023)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h234 h036 h236 h034 h346 h023)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case139 (x := x ∘ e) (pa201 h045) (pa201 h035) (pa210 h345) (pa210 h245) (pa210 h135) (pa201 h036) (pa210 h346) (pa210 h246) (pa210 h146) (pa210 h236) (pa021 h034) (pa021 h024) (pa021 h023) (pa021 h013) (pa210 h234) (pa210 h134) (pa210 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · exact False.elim (impossible013true h123 h025 h125 h023 h235 h012)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible013true h124 h025 h125 h024 h245 h012)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case21 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h036) (pa201 h056) (pa201 h126) (pa201 h136) (pa201 h146) (pa201 h236) (pa201 h246) (pa201 h256) (pa201 h346) (pa201 h356) h013 h014 h015 h023 h025 h034 h035 h045 h124 h134 h135 h145 h234 h235).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h234 h036 h236 h034 h346 h023)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible013true h124 h025 h125 h024 h245 h012)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,3,2,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case177 (x := x ∘ e) (pa201 h016) (pa201 h036) (pa201 h026) (pa201 h136) (pa201 h126) (pa201 h146) (pa201 h156) (pa210 h236) (pa201 h346) (pa201 h356) (pa201 h246) (pa201 h256) h012 h014 h015 (pa021 h023) h034 h035 h045 h134 h135 h124 h125 h145 (pa102 h234) h345).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible023false h234 h046 h246 h034 h346 h024)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,3,4,2,5] : Fin 7 → Fin 7) (by decide)
                            exact (case150 (x := x ∘ e) (pa201 h036) (pa201 h136) (pa201 h146) (pa201 h346) (pa210 h236) (pa201 h356) (pa210 h246) h014 h034 (pa021 h023) h045 h134 h135 (pa021 h124) h145 (pa120 h234) h345).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case138 (x := x ∘ e) (pa120 h356) (pa201 h045) (pa210 h345) (pa210 h245) (pa210 h135) (pa201 h036) (pa210 h346) (pa210 h246) (pa210 h146) (pa210 h236) (pa210 h136) (pa021 h034) (pa021 h024) (pa021 h023) (pa210 h234) (pa210 h134) (pa210 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
      · exact False.elim (impossible012false h125 h016 h126 h015 h156 h012)
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · exact False.elim (impossible013true h123 h025 h125 h023 h235 h012)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible013true h124 h025 h125 h024 h245 h012)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case131 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h456) (pa120 h356) (pa120 h256) (pa120 h156) (pa201 h045) (pa201 h035) (pa201 h015) (pa210 h345) (pa210 h145) (pa210 h235) (pa210 h135) (pa210 h125) (pa201 h046) (pa201 h036) (pa201 h026) (pa201 h016) (pa210 h346) (pa210 h246) (pa210 h146) (pa210 h236) (pa210 h136) (pa210 h126) (pa021 h034) (pa021 h024) (pa021 h014) (pa021 h023) (pa021 h013) (pa021 h012) (pa210 h234) (pa210 h134) (pa210 h124) (pa210 h123)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible013true h124 h025 h125 h024 h245 h012)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case92 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h456) (pa120 h356) (pa120 h256) (pa120 h156) (pa201 h045) (pa201 h035) (pa201 h015) (pa210 h345) (pa210 h235) (pa210 h135) (pa210 h125) (pa201 h046) (pa201 h036) (pa201 h026) (pa201 h016) (pa210 h346) (pa210 h246) (pa210 h146) (pa210 h236) (pa210 h136) (pa210 h126) (pa021 h034) (pa021 h024) (pa021 h014) (pa021 h023) (pa021 h013) (pa021 h012) (pa210 h234) (pa210 h134) (pa210 h124) (pa210 h123)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · exact False.elim (impossible013true h123 h025 h125 h023 h235 h012)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible013true h124 h025 h125 h024 h245 h012)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible013true h124 h025 h125 h024 h245 h012)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case91 (x := x ∘ e) (pa120 h356) (pa120 h156) (pa201 h045) (pa201 h035) (pa201 h025) (pa210 h345) (pa210 h245) (pa210 h235) (pa210 h135) (pa201 h036) (pa201 h016) (pa210 h346) (pa210 h246) (pa210 h146) (pa210 h236) (pa210 h136) (pa210 h126) (pa021 h034) (pa021 h024) (pa021 h023) (pa210 h234) (pa210 h134) (pa210 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
      · exact False.elim (impossible012false h125 h016 h126 h015 h156 h012)

set_option maxHeartbeats 800000 in
theorem nodeppnppnn {x : Fin 7 → Point} (hg : Generic x) (hr : RadialOrder x)
    (h123 : Sgn true (area (x 1) (x 2) (x 3)))
    (h124 : Sgn true (area (x 1) (x 2) (x 4)))
    (h125 : Sgn false (area (x 1) (x 2) (x 5)))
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
  · exact False.elim (impossible012true h124 h015 h125 h014 h145 h012)
  · rcases signs (hg.area_ne (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h146 | h146
    · exact False.elim (impossible012true h134 h016 h136 h014 h146 h013)
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · exact False.elim (impossible013true h123 h025 h125 h023 h235 h012)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible023true h123 h036 h136 h023 h236 h013)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible013true h124 h025 h125 h024 h245 h012)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case81 (x := x ∘ e) (pa201 h035) (pa210 h345) (pa210 h235) (pa210 h135) (pa201 h036) (pa210 h346) (pa210 h236) (pa210 h136) (pa021 h023) (pa021 h013) (pa210 h234) (pa210 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · exact False.elim (impossible013true h123 h025 h125 h023 h235 h012)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible023true h123 h036 h136 h023 h236 h013)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible013true h124 h025 h125 h024 h245 h012)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case80 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h456) (pa120 h356) (pa120 h156) (pa201 h045) (pa201 h035) (pa201 h025) (pa201 h015) (pa210 h345) (pa210 h245) (pa210 h235) (pa210 h135) (pa201 h046) (pa201 h036) (pa201 h016) (pa210 h346) (pa210 h246) (pa210 h146) (pa210 h236) (pa210 h136) (pa021 h034) (pa021 h024) (pa021 h023) (pa021 h013) (pa210 h234) (pa210 h134) (pa210 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
      · exact False.elim (impossible012false h125 h016 h126 h015 h156 h012)

set_option maxHeartbeats 800000 in
theorem nodeppnpnnp {x : Fin 7 → Point} (hg : Generic x) (hr : RadialOrder x)
    (h123 : Sgn true (area (x 1) (x 2) (x 3)))
    (h124 : Sgn true (area (x 1) (x 2) (x 4)))
    (h125 : Sgn false (area (x 1) (x 2) (x 5)))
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
  · exact False.elim (impossible012true h124 h015 h125 h014 h145 h012)
  · rcases signs (hg.area_ne (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h146 | h146
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · exact False.elim (impossible023true h123 h034 h134 h023 h234 h013)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · exact False.elim (impossible013true h123 h025 h125 h023 h235 h012)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible013true h124 h025 h125 h024 h245 h012)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case22 (x := x ∘ e) (pa201 h136) (pa201 h236) (pa201 h346) (pa201 h356) h013 h023 h034 h035 h134 h135 h234 h235).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case23 (x := x ∘ e) (pa201 h136) (pa201 h236) (pa201 h346) (pa201 h356) h013 h023 h034 h035 h134 h135 h234 h235).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible013true h124 h025 h125 h024 h245 h012)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,3,4,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case143 (x := x ∘ e) (hg.comp e) (pa120 h356) (pa120 h256) (pa120 h156) (pa201 h035) (pa201 h045) (pa201 h015) (pa201 h345) (pa210 h235) (pa210 h135) (pa210 h125) (pa201 h026) (pa201 h016) (pa201 h346) (pa210 h236) (pa210 h136) (pa210 h246) (pa210 h126) h034 (pa021 h023) (pa021 h013) (pa021 h012) (pa120 h234) (pa120 h134) (pa210 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,3,2,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case186 (x := x ∘ e) (hg.comp e) (pa201 h016) (pa201 h036) (pa201 h026) (pa201 h046) (pa201 h056) (pa201 h136) (pa201 h156) (pa210 h236) (pa201 h346) (pa201 h356) (pa201 h246) (pa201 h256) h013 h012 h015 (pa021 h023) h034 h035 h025 h045 h134 h135 h125 h145 (pa102 h234) (pa102 h235) h345).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,3,4,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case135 (x := x ∘ e) (pa120 h356) (pa201 h035) (pa201 h045) (pa201 h345) (pa210 h235) (pa210 h135) (pa210 h145) (pa201 h046) (pa201 h346) (pa210 h136) (pa210 h246) h034 (pa021 h023) (pa021 h024) (pa021 h014) (pa120 h234) (pa120 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,3,4,2,5] : Fin 7 → Fin 7) (by decide)
                            exact (case156 (x := x ∘ e) (pa201 h136) (pa201 h146) (pa201 h346) (pa201 h356) (pa210 h246) h014 h034 (pa021 h023) h035 h045 h134 h135 (pa021 h124) h145 (pa120 h234) h345 (pa102 h235)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
      · exact False.elim (impossible012false h125 h016 h126 h015 h156 h012)
    · exact False.elim (impossible012false h134 h016 h136 h014 h146 h013)

set_option maxHeartbeats 800000 in
theorem nodeppnpnnn {x : Fin 7 → Point} (hg : Generic x) (hr : RadialOrder x)
    (h123 : Sgn true (area (x 1) (x 2) (x 3)))
    (h124 : Sgn true (area (x 1) (x 2) (x 4)))
    (h125 : Sgn false (area (x 1) (x 2) (x 5)))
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
  · exact False.elim (impossible012true h124 h015 h125 h014 h145 h012)
  · rcases signs (hg.area_ne (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h146 | h146
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · exact False.elim (impossible023true h123 h034 h134 h023 h234 h013)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · exact False.elim (impossible013true h123 h025 h125 h023 h235 h012)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible023true h123 h036 h136 h023 h236 h013)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible013true h124 h025 h125 h024 h245 h012)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,3,4,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case129 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h356) (pa120 h256) (pa120 h156) (pa201 h035) (pa201 h045) (pa201 h025) (pa201 h015) (pa201 h345) (pa210 h235) (pa210 h135) (pa210 h245) (pa210 h125) (pa201 h036) (pa201 h046) (pa201 h026) (pa201 h016) (pa201 h346) (pa210 h236) (pa210 h136) (pa210 h246) (pa210 h146) (pa210 h126) h034 (pa021 h023) (pa021 h013) (pa021 h024) (pa021 h014) (pa021 h012) (pa120 h234) (pa120 h134) (pa210 h123) (pa210 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case241 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h456) (pa120 h356) (pa120 h256) (pa120 h156) (pa201 h045) (pa201 h035) (pa201 h025) (pa201 h015) (pa210 h345) (pa210 h245) (pa210 h145) (pa210 h235) (pa210 h135) (pa201 h046) (pa201 h036) (pa201 h026) (pa201 h016) (pa210 h346) (pa210 h246) (pa210 h146) (pa210 h236) (pa210 h136) (pa210 h126) (pa021 h024) (pa021 h023) (pa021 h013) (pa021 h012) (pa210 h234) (pa210 h134) (pa210 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,3,4,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case88 (x := x ∘ e) (hg.comp e) (pa120 h456) (pa120 h256) (pa120 h156) (pa201 h035) (pa201 h045) (pa201 h345) (pa210 h145) (pa210 h125) (pa201 h036) (pa201 h046) (pa201 h026) (pa201 h016) (pa201 h346) (pa210 h136) (pa210 h246) (pa210 h146) (pa210 h126) h034 (pa021 h023) (pa021 h013) (pa021 h024) (pa021 h014) (pa021 h012) (pa120 h234) (pa120 h134) (pa210 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case202 (x := x ∘ e) (pa120 h056) (pa201 h045) (pa201 h035) (pa201 h025) (pa210 h345) (pa210 h245) (pa210 h145) (pa210 h235) (pa210 h135) (pa201 h036) (pa210 h346) (pa210 h246) (pa210 h146) (pa210 h136) (pa210 h126) (pa021 h034) (pa021 h024) (pa021 h014) (pa021 h023) (pa210 h234) (pa210 h134) (pa210 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
      · exact False.elim (impossible012false h125 h016 h126 h015 h156 h012)
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · exact False.elim (impossible023true h123 h034 h134 h023 h234 h013)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · exact False.elim (impossible013true h123 h025 h125 h023 h235 h012)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · exact False.elim (impossible023true h123 h036 h136 h023 h236 h013)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible013true h124 h025 h125 h024 h245 h012)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible023true h124 h046 h146 h024 h246 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,3,4,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case71 (x := x ∘ e) (pa201 h045) (pa201 h345) (pa210 h245) (pa210 h145) (pa201 h046) (pa201 h346) (pa210 h246) (pa210 h146) (pa021 h024) (pa021 h014) (pa120 h234) (pa120 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible012true h345 h036 h346 h035 h356 h034)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case197 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h456) (pa120 h356) (pa120 h256) (pa120 h156) (pa201 h045) (pa201 h025) (pa201 h015) (pa210 h345) (pa210 h245) (pa210 h145) (pa210 h235) (pa210 h135) (pa210 h125) (pa201 h036) (pa201 h026) (pa210 h346) (pa210 h246) (pa210 h146) (pa210 h236) (pa210 h136) (pa210 h126) (pa021 h034) (pa021 h024) (pa021 h014) (pa021 h023) (pa021 h013) (pa021 h012) (pa210 h234) (pa210 h134) (pa210 h124) (pa210 h123)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case79 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h456) (pa120 h356) (pa120 h256) (pa120 h156) (pa201 h045) (pa201 h025) (pa201 h015) (pa210 h345) (pa210 h245) (pa210 h145) (pa210 h235) (pa210 h135) (pa210 h125) (pa201 h046) (pa201 h036) (pa201 h026) (pa201 h016) (pa210 h346) (pa210 h246) (pa210 h146) (pa210 h236) (pa210 h136) (pa210 h126) (pa021 h034) (pa021 h024) (pa021 h023) (pa021 h013) (pa021 h012) (pa210 h234) (pa210 h134) (pa210 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
      · exact False.elim (impossible012false h125 h016 h126 h015 h156 h012)

end SierksmaSevenPoints.Cases
