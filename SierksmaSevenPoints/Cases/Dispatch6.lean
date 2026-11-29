module

public import SierksmaSevenPoints.Cases.Representatives
public import SierksmaSevenPoints.Cases.Impossible

@[expose] public section

namespace SierksmaSevenPoints.Cases

set_option maxHeartbeats 800000 in
theorem nodennnnpnp {x : Fin 7 → Point} (hg : Generic x) (hr : RadialOrder x)
    (h123 : Sgn false (area (x 1) (x 2) (x 3)))
    (h124 : Sgn false (area (x 1) (x 2) (x 4)))
    (h125 : Sgn false (area (x 1) (x 2) (x 5)))
    (h126 : Sgn false (area (x 1) (x 2) (x 6)))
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
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,2,4,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case127 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h256) (pa120 h456) (pa120 h356) (pa120 h156) (pa201 h025) (pa201 h045) (pa201 h035) (pa201 h015) (pa201 h245) (pa201 h235) (pa210 h125) (pa210 h345) (pa210 h145) (pa210 h135) (pa201 h026) (pa201 h046) (pa201 h036) (pa201 h016) (pa201 h246) (pa201 h236) (pa210 h126) (pa210 h346) (pa210 h146) (pa210 h136) h024 h023 (pa021 h012) (pa021 h034) (pa021 h014) (pa021 h013) (pa021 h234) (pa120 h124) (pa120 h123) (pa210 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,2,4,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case87 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h256) (pa120 h456) (pa120 h356) (pa120 h156) (pa201 h025) (pa201 h045) (pa201 h035) (pa201 h015) (pa201 h245) (pa201 h235) (pa210 h125) (pa210 h145) (pa210 h135) (pa201 h026) (pa201 h046) (pa201 h036) (pa201 h016) (pa201 h246) (pa210 h126) (pa210 h346) (pa210 h146) (pa210 h136) h024 h023 (pa021 h012) (pa021 h034) (pa021 h014) (pa021 h013) (pa021 h234) (pa120 h124) (pa120 h123) (pa210 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,2,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case239 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h456) (pa120 h256) (pa120 h356) (pa120 h156) (pa201 h045) (pa201 h025) (pa201 h035) (pa201 h015) (pa210 h245) (pa210 h345) (pa210 h145) (pa201 h235) (pa210 h125) (pa201 h046) (pa201 h026) (pa201 h036) (pa201 h016) (pa210 h246) (pa210 h346) (pa210 h146) (pa201 h236) (pa210 h126) (pa210 h136) (pa021 h024) (pa021 h034) (pa021 h014) h023 (pa021 h012) (pa021 h013) (pa201 h234) (pa210 h124) (pa210 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,2,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case201 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h456) (pa120 h256) (pa120 h156) (pa201 h045) (pa201 h025) (pa201 h035) (pa210 h245) (pa210 h345) (pa210 h145) (pa201 h235) (pa210 h125) (pa201 h046) (pa201 h026) (pa201 h036) (pa201 h016) (pa210 h246) (pa210 h346) (pa210 h146) (pa201 h236) (pa210 h126) (pa210 h136) (pa021 h024) (pa021 h034) (pa021 h014) h023 (pa021 h012) (pa021 h013) (pa201 h234) (pa210 h124) (pa210 h134) (pa120 h123)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
            · exact False.elim (impossible023false h123 h036 h136 h023 h236 h013)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible012true h234 h025 h235 h024 h245 h023)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case259 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h456) (pa120 h356) (pa120 h256) (pa201 h045) (pa201 h035) (pa201 h025) (pa201 h015) (pa210 h345) (pa210 h245) (pa210 h145) (pa210 h235) (pa210 h125) (pa201 h046) (pa201 h036) (pa201 h026) (pa201 h016) (pa210 h346) (pa210 h246) (pa210 h146) (pa210 h236) (pa210 h136) (pa210 h126) (pa021 h034) (pa021 h024) (pa021 h014) (pa021 h023) (pa021 h013) (pa021 h012) (pa210 h234) (pa210 h134) (pa210 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case165 (x := x ∘ e) (hg.comp e) (pa120 h456) (pa120 h256) (pa120 h156) (pa201 h045) (pa201 h035) (pa201 h025) (pa210 h345) (pa210 h245) (pa210 h145) (pa210 h235) (pa201 h046) (pa201 h036) (pa201 h026) (pa201 h016) (pa210 h346) (pa210 h246) (pa210 h146) (pa210 h236) (pa210 h136) (pa210 h126) (pa021 h034) (pa021 h024) (pa021 h014) (pa021 h023) (pa021 h013) (pa021 h012) (pa210 h234) (pa210 h134) (pa210 h124) (pa210 h123)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
            · exact False.elim (impossible023false h123 h036 h136 h023 h236 h013)
        · exact False.elim (impossible023false h123 h034 h134 h023 h234 h013)
      · exact False.elim (impossible012false h135 h016 h136 h015 h156 h013)
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,2,4,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case70 (x := x ∘ e) (pa201 h045) (pa201 h245) (pa210 h345) (pa210 h145) (pa201 h046) (pa201 h246) (pa210 h346) (pa210 h146) (pa021 h034) (pa021 h014) (pa021 h234) (pa120 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h245 h026 h246 h025 h256 h024)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,2,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case196 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h456) (pa120 h256) (pa120 h356) (pa120 h156) (pa201 h045) (pa201 h025) (pa201 h035) (pa201 h015) (pa210 h245) (pa210 h345) (pa210 h145) (pa201 h235) (pa210 h125) (pa210 h135) (pa201 h026) (pa201 h036) (pa201 h016) (pa210 h246) (pa210 h346) (pa210 h146) (pa201 h236) (pa210 h126) (pa210 h136) (pa021 h024) (pa021 h034) (pa021 h014) h023 (pa021 h012) (pa021 h013) (pa201 h234) (pa210 h124) (pa210 h134) (pa120 h123)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,2,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case77 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h456) (pa120 h256) (pa120 h356) (pa120 h156) (pa201 h045) (pa201 h025) (pa201 h035) (pa201 h015) (pa210 h245) (pa210 h345) (pa210 h145) (pa201 h235) (pa210 h125) (pa210 h135) (pa201 h046) (pa201 h026) (pa201 h036) (pa201 h016) (pa210 h246) (pa210 h346) (pa210 h146) (pa201 h236) (pa210 h126) (pa210 h136) (pa021 h024) (pa021 h034) (pa021 h014) h023 (pa021 h012) (pa021 h013) (pa201 h234) (pa210 h124) (pa210 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
            · exact False.elim (impossible023false h123 h036 h136 h023 h236 h013)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible012true h234 h025 h235 h024 h245 h023)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case161 (x := x ∘ e) (pa120 h056) (pa120 h356) (pa201 h045) (pa201 h035) (pa201 h025) (pa210 h345) (pa210 h245) (pa210 h145) (pa210 h235) (pa210 h346) (pa210 h246) (pa210 h146) (pa210 h136) (pa210 h126) (pa021 h034) (pa021 h024) (pa021 h014) (pa021 h023) (pa021 h013) (pa210 h234) (pa210 h134) (pa210 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case122 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h456) (pa120 h356) (pa120 h256) (pa120 h156) (pa201 h045) (pa201 h035) (pa201 h025) (pa210 h345) (pa210 h245) (pa210 h235) (pa210 h135) (pa201 h046) (pa201 h036) (pa201 h026) (pa201 h016) (pa210 h346) (pa210 h246) (pa210 h146) (pa210 h236) (pa210 h136) (pa210 h126) (pa021 h034) (pa021 h024) (pa021 h014) (pa021 h023) (pa021 h013) (pa021 h012) (pa210 h234) (pa210 h134) (pa210 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
            · exact False.elim (impossible023false h123 h036 h136 h023 h236 h013)
        · exact False.elim (impossible023false h123 h034 h134 h023 h234 h013)
      · exact False.elim (impossible012false h135 h016 h136 h015 h156 h013)

set_option maxHeartbeats 800000 in
theorem nodennnnpnn {x : Fin 7 → Point} (hg : Generic x) (hr : RadialOrder x)
    (h123 : Sgn false (area (x 1) (x 2) (x 3)))
    (h124 : Sgn false (area (x 1) (x 2) (x 4)))
    (h125 : Sgn false (area (x 1) (x 2) (x 5)))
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
    · exact False.elim (impossible012true h134 h016 h136 h014 h146 h013)
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,2,4,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case23 (x := x ∘ e) (pa201 h045) (pa201 h245) (pa210 h345) (pa210 h145) (pa201 h046) (pa201 h246) (pa210 h346) (pa210 h146) (pa021 h034) (pa021 h014) (pa021 h234) (pa120 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h245 h026 h246 h025 h256 h024)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,2,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case186 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h456) (pa120 h256) (pa120 h356) (pa120 h156) (pa201 h045) (pa201 h015) (pa210 h245) (pa210 h345) (pa210 h145) (pa201 h235) (pa210 h125) (pa201 h046) (pa201 h026) (pa201 h016) (pa210 h246) (pa210 h346) (pa210 h146) (pa210 h126) (pa210 h136) (pa021 h034) (pa021 h014) (pa021 h012) (pa021 h013) (pa201 h234) (pa210 h124) (pa210 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,2,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case47 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h456) (pa120 h256) (pa120 h356) (pa120 h156) (pa201 h045) (pa201 h025) (pa201 h035) (pa201 h015) (pa210 h245) (pa210 h345) (pa210 h145) (pa201 h235) (pa210 h125) (pa201 h046) (pa201 h026) (pa201 h036) (pa201 h016) (pa210 h246) (pa210 h346) (pa210 h146) (pa201 h236) (pa210 h126) (pa210 h136) (pa021 h034) (pa021 h014) h023 (pa021 h012) (pa021 h013) (pa201 h234) (pa210 h124) (pa210 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible012true h234 h026 h236 h024 h246 h023)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h235 h026 h236 h025 h256 h023)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible012true h234 h026 h236 h024 h246 h023)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h235 h026 h236 h025 h256 h023)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible012true h234 h025 h235 h024 h245 h023)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case156 (x := x ∘ e) (pa201 h045) (pa201 h035) (pa210 h345) (pa210 h145) (pa210 h235) (pa201 h036) (pa210 h346) (pa210 h246) (pa210 h146) (pa210 h136) (pa021 h034) (pa021 h014) (pa021 h023) (pa021 h013) (pa210 h234) (pa210 h134) (pa210 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case111 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h456) (pa120 h356) (pa120 h256) (pa120 h156) (pa201 h045) (pa201 h035) (pa201 h025) (pa210 h345) (pa210 h235) (pa201 h046) (pa201 h036) (pa201 h026) (pa201 h016) (pa210 h346) (pa210 h246) (pa210 h146) (pa210 h236) (pa210 h136) (pa210 h126) (pa021 h034) (pa021 h014) (pa021 h023) (pa021 h013) (pa021 h012) (pa210 h234) (pa210 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible012true h234 h025 h235 h024 h245 h023)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible012true h234 h026 h236 h024 h246 h023)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case59 (x := x ∘ e) (pa201 h035) (pa210 h345) (pa210 h235) (pa210 h135) (pa201 h036) (pa210 h346) (pa210 h236) (pa210 h136) (pa021 h023) (pa021 h013) (pa210 h234) (pa210 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
        · exact False.elim (impossible023false h123 h034 h134 h023 h234 h013)
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,4,3,5,1] : Fin 7 → Fin 7) (by decide)
                            exact (case289 (x := x ∘ e) (pa201 h046) (pa201 h246) (pa210 h346) (pa210 h146) (pa021 h034) h045 (pa021 h014) (pa021 h234) h245 (pa120 h124) (pa102 h345) (pa120 h145)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h345 h056 h356 h045 h456 h035)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,4,5,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case283 (x := x ∘ e) (pa201 h046) (pa201 h246) (pa210 h346) (pa210 h146) h045 (pa021 h034) (pa021 h014) h245 (pa021 h234) (pa120 h124) (pa120 h345) (pa120 h145)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,5,4,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case301 (x := x ∘ e) (pa201 h046) (pa201 h246) (pa210 h346) (pa210 h146) (pa021 h045) (pa021 h034) (pa021 h014) (pa021 h245) (pa021 h234) (pa120 h124) (pa210 h345) (pa210 h145)).trans (count_comp_le x e)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h235 h056 h256 h035 h356 h025)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h245 h056 h256 h045 h456 h025)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,5,3,4,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case302 (x := x ∘ e) (pa021 h146) (pa021 h145) (pa021 h124) (pa120 h014) (pa201 h346) (pa210 h246) (pa210 h046) (pa201 h345) (pa210 h245) (pa210 h045) (pa120 h234) (pa120 h034)).trans (count_comp_le x e)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h245 h026 h246 h025 h256 h024)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h235 h056 h256 h035 h356 h025)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h245 h046 h246 h045 h456 h024)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,5,3,4,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case298 (x := x ∘ e) (hg.comp e) (pa021 h156) (pa021 h136) (pa021 h146) (pa021 h126) (pa120 h016) (pa021 h135) (pa021 h145) (pa021 h125) (pa120 h015) h134 (pa120 h013) (pa021 h124) (pa120 h014) (pa210 h456) (pa210 h256) (pa210 h056) (pa201 h346) (pa210 h236) (pa210 h246) (pa210 h046) (pa210 h026) (pa201 h345) (pa210 h245) (pa210 h045) (pa120 h234) (pa120 h034) (pa210 h024)).trans (count_comp_le x e)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,4,3,5,1] : Fin 7 → Fin 7) (by decide)
                            exact (case291 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h046) (pa201 h056) (pa201 h016) (pa201 h246) (pa201 h236) (pa201 h256) (pa210 h126) (pa210 h346) (pa210 h146) (pa201 h356) (pa210 h136) (pa210 h156) h024 h023 h025 (pa021 h012) (pa021 h034) h045 (pa021 h014) (pa021 h013) (pa021 h234) h245 (pa120 h124) h235 (pa120 h123) (pa120 h125) (pa102 h345) (pa210 h134) (pa120 h145) (pa120 h135)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h245 h046 h246 h045 h456 h024)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,4,5,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case286 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h056) (pa201 h016) (pa201 h246) (pa201 h256) (pa210 h126) (pa210 h346) (pa210 h146) (pa210 h356) (pa210 h156) h024 h025 (pa021 h012) h045 (pa021 h034) (pa021 h014) (pa021 h035) (pa021 h013) h245 (pa021 h234) (pa120 h124) (pa021 h235) (pa120 h125) (pa120 h345) (pa120 h145) (pa210 h134) (pa210 h135)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h245 h046 h246 h045 h456 h024)
                  · exact False.elim (impossible012false h245 h026 h246 h025 h256 h024)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,4,2,3,5,1] : Fin 7 → Fin 7) (by decide)
                            exact (case583 (x := x ∘ e) (hg.comp e) (pa201 h046) (pa201 h026) (pa201 h036) (pa201 h056) (pa201 h016) (pa210 h246) (pa210 h346) (pa201 h456) (pa210 h146) (pa201 h236) (pa201 h256) (pa210 h126) (pa201 h356) (pa210 h136) (pa210 h156) (pa021 h024) (pa021 h034) h045 (pa021 h014) h023 h025 (pa021 h012) h035 (pa021 h013) (pa021 h015) (pa201 h234) (pa102 h245) (pa210 h124) (pa102 h345) (pa210 h134) (pa120 h145) h235 (pa120 h123) (pa120 h125) (pa120 h135)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h245 h056 h256 h045 h456 h025)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,5,3,4,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case423 (x := x ∘ e) (hg.comp e) (pa021 h156) (pa021 h146) (pa021 h126) (pa120 h016) (pa021 h135) (pa021 h145) (pa021 h125) (pa120 h015) h134 (pa120 h013) (pa021 h124) (pa120 h014) (pa210 h356) (pa210 h456) (pa210 h256) (pa201 h346) (pa210 h236) (pa210 h036) (pa210 h246) (pa210 h046) (pa210 h026) (pa201 h345) (pa210 h235) (pa210 h035) (pa210 h245) (pa210 h045) (pa210 h025) (pa120 h234) (pa120 h034) (pa210 h023)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h245 h056 h256 h045 h456 h025)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h235 h056 h256 h035 h356 h025)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,5,3,4,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case397 (x := x ∘ e) (hg.comp e) (pa021 h156) (pa021 h146) (pa021 h126) (pa120 h016) (pa021 h135) (pa021 h145) (pa021 h125) (pa120 h015) h134 (pa120 h013) (pa021 h124) (pa120 h014) (pa210 h356) (pa210 h456) (pa210 h256) (pa210 h056) (pa201 h346) (pa210 h236) (pa210 h036) (pa210 h246) (pa210 h046) (pa210 h026) (pa201 h345) (pa210 h235) (pa210 h035) (pa210 h245) (pa210 h045) (pa210 h025) (pa120 h234) (pa120 h034) (pa210 h023)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,5,3,4,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case295 (x := x ∘ e) (hg.comp e) (pa021 h156) (pa021 h146) (pa021 h126) (pa120 h016) (pa021 h135) (pa021 h145) (pa021 h125) (pa120 h015) h134 (pa120 h013) (pa021 h124) (pa120 h014) (pa120 h012) (pa210 h356) (pa210 h456) (pa210 h256) (pa210 h056) (pa201 h346) (pa210 h236) (pa210 h036) (pa210 h246) (pa210 h046) (pa210 h026) (pa201 h345) (pa210 h235) (pa210 h035) (pa210 h245) (pa210 h045) (pa210 h025) (pa120 h234) (pa120 h034) (pa210 h023) (pa210 h024)).trans (count_comp_le x e)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible012true h234 h026 h236 h024 h246 h023)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h235 h026 h236 h025 h256 h023)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h235 h036 h236 h035 h356 h023)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h245 h046 h246 h045 h456 h024)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,5,3,4,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case292 (x := x ∘ e) (pa021 h146) (pa021 h135) (pa021 h145) h134 (pa120 h013) (pa021 h124) (pa120 h014) (pa201 h346) (pa210 h236) (pa210 h036) (pa210 h046) (pa201 h345) (pa210 h035) (pa210 h245) (pa120 h234) (pa120 h034) (pa210 h023)).trans (count_comp_le x e)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible012true h234 h026 h236 h024 h246 h023)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h235 h026 h236 h025 h256 h023)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h235 h036 h236 h035 h356 h023)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,5,3,4,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case390 (x := x ∘ e) (hg.comp e) (pa021 h156) (pa120 h016) (pa021 h135) (pa021 h145) (pa021 h125) (pa120 h015) h134 (pa021 h123) (pa120 h013) (pa120 h014) (pa210 h456) (pa210 h256) (pa210 h056) (pa201 h346) (pa210 h236) (pa210 h036) (pa210 h026) (pa201 h345) (pa210 h235) (pa210 h035) (pa210 h245) (pa210 h045) (pa210 h025) (pa120 h234) (pa120 h034) (pa210 h023)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,5,3,4,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case290 (x := x ∘ e) (hg.comp e) (pa021 h156) (pa021 h136) (pa021 h126) (pa120 h016) (pa021 h135) (pa021 h145) (pa021 h125) (pa120 h015) h134 (pa120 h013) (pa021 h124) (pa120 h014) (pa120 h012) (pa210 h356) (pa210 h456) (pa210 h256) (pa210 h056) (pa201 h346) (pa210 h236) (pa210 h036) (pa210 h026) (pa201 h345) (pa210 h235) (pa210 h035) (pa210 h245) (pa210 h045) (pa210 h025) (pa120 h234) (pa120 h034) (pa210 h023) (pa210 h024)).trans (count_comp_le x e)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible012true h234 h025 h235 h024 h245 h023)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,4,3,5,1] : Fin 7 → Fin 7) (by decide)
                            exact (case293 (x := x ∘ e) (pa201 h036) (pa201 h246) (pa210 h346) (pa210 h146) (pa210 h136) h023 (pa021 h034) h045 (pa021 h014) h035 (pa021 h013) (pa021 h234) (pa120 h124) h235 (pa102 h345) (pa210 h134) (pa120 h145)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h245 h046 h246 h045 h456 h024)
                        · exact False.elim (impossible013false h235 h036 h236 h035 h356 h023)
                  · exact False.elim (impossible012false h235 h026 h236 h025 h256 h023)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,4,2,3,5,1] : Fin 7 → Fin 7) (by decide)
                            exact (case584 (x := x ∘ e) (hg.comp e) (pa201 h046) (pa201 h026) (pa201 h036) (pa201 h056) (pa201 h016) (pa210 h246) (pa210 h346) (pa201 h236) (pa201 h256) (pa201 h356) (pa210 h136) (pa210 h156) (pa021 h034) h045 (pa021 h014) h023 h025 (pa021 h012) h035 (pa021 h013) (pa021 h015) (pa201 h234) (pa102 h345) (pa210 h134) (pa120 h145) h235 (pa120 h123) (pa120 h135)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h245 h056 h256 h045 h456 h025)
                        · exact False.elim (impossible013false h235 h036 h236 h035 h356 h023)
                  · exact False.elim (impossible012false h235 h026 h236 h025 h256 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible012true h234 h025 h235 h024 h245 h023)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible012true h234 h026 h236 h024 h246 h023)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,4,3,2,5,1] : Fin 7 → Fin 7) (by decide)
                            exact (case597 (x := x ∘ e) (pa201 h036) (pa210 h346) (pa210 h236) (pa210 h136) (pa021 h023) h035 (pa021 h013) (pa210 h234) (pa102 h345) (pa210 h134) (pa102 h235) (pa120 h135)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h245 h056 h256 h045 h456 h025)
                        · exact False.elim (impossible023false h235 h056 h256 h035 h356 h025)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,4,3,5,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case546 (x := x ∘ e) (pa201 h036) (pa210 h346) (pa210 h236) (pa210 h136) h035 (pa021 h023) (pa021 h013) (pa102 h345) (pa210 h234) (pa210 h134) (pa120 h235) (pa120 h135)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h345 h056 h356 h045 h456 h035)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,5,3,4,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case387 (x := x ∘ e) (pa021 h136) (pa021 h135) h134 (pa120 h013) (pa201 h346) (pa210 h236) (pa210 h036) (pa201 h345) (pa210 h235) (pa210 h035) (pa120 h234) (pa210 h023)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,5,3,4,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case288 (x := x ∘ e) (pa021 h136) (pa021 h135) h134 (pa120 h013) (pa201 h346) (pa210 h236) (pa210 h036) (pa201 h345) (pa210 h235) (pa210 h035) (pa120 h234) (pa210 h023)).trans (count_comp_le x e)
        · exact False.elim (impossible023false h123 h034 h134 h023 h234 h013)

set_option maxHeartbeats 800000 in
theorem nodennnnnpp {x : Fin 7 → Point} (hg : Generic x) (hr : RadialOrder x)
    (h123 : Sgn false (area (x 1) (x 2) (x 3)))
    (h124 : Sgn false (area (x 1) (x 2) (x 4)))
    (h125 : Sgn false (area (x 1) (x 2) (x 5)))
    (h126 : Sgn false (area (x 1) (x 2) (x 6)))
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
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,2,1,3,4] : Fin 7 → Fin 7) (by decide)
                            exact (case32 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h256) (pa120 h156) (pa120 h356) (pa120 h456) (pa201 h025) (pa201 h015) (pa201 h035) (pa201 h045) (pa210 h125) (pa201 h235) (pa201 h245) (pa201 h135) (pa201 h145) (pa201 h345) (pa201 h026) (pa201 h016) (pa201 h036) (pa201 h046) (pa210 h126) (pa201 h236) (pa201 h246) (pa201 h136) (pa201 h146) (pa201 h346) (pa021 h012) h023 h024 h013 h014 h034 (pa102 h123) (pa102 h124) h234).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,1,3,5,4] : Fin 7 → Fin 7) (by decide)
                            exact (case475 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h016) (pa201 h036) (pa201 h056) (pa201 h046) (pa210 h126) (pa201 h236) (pa201 h256) (pa201 h246) (pa201 h136) (pa201 h156) (pa201 h146) (pa201 h356) (pa201 h346) (pa210 h456) (pa021 h012) h023 h025 h024 h013 h015 h014 h035 h034 (pa021 h045) (pa102 h123) (pa102 h125) (pa102 h124) h235 h234 (pa021 h245) h135 h134 (pa021 h145) (pa021 h345)).trans (count_comp_le x e)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h345 h056 h356 h045 h456 h035)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,1,5,3,4] : Fin 7 → Fin 7) (by decide)
                            exact (case490 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h016) (pa201 h056) (pa201 h036) (pa201 h046) (pa210 h126) (pa201 h256) (pa201 h236) (pa201 h246) (pa201 h156) (pa201 h136) (pa201 h146) (pa210 h356) (pa210 h456) (pa021 h012) h025 h023 h024 h015 h013 h014 (pa021 h035) (pa021 h045) h034 (pa102 h125) (pa102 h123) (pa102 h124) (pa021 h235) (pa021 h245) h234 (pa021 h135) (pa021 h145) h134 (pa201 h345)).trans (count_comp_le x e)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · exact False.elim (impossible023false h123 h036 h136 h023 h236 h013)
          · exact False.elim (impossible023false h123 h035 h135 h023 h235 h013)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,2,1,3,4] : Fin 7 → Fin 7) (by decide)
                            exact (case33 (x := x ∘ e) (hg.comp e) (pa120 h256) (pa120 h156) (pa120 h356) (pa120 h456) (pa201 h025) (pa201 h015) (pa201 h035) (pa201 h045) (pa210 h125) (pa201 h235) (pa201 h245) (pa201 h135) (pa201 h145) (pa201 h026) (pa201 h016) (pa201 h036) (pa201 h046) (pa210 h126) (pa201 h236) (pa201 h246) (pa201 h136) (pa201 h146) (pa201 h346) (pa021 h012) h023 h024 h013 h014 h034 (pa102 h123) (pa102 h124) h234).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,1,3,5,4] : Fin 7 → Fin 7) (by decide)
                            exact (case477 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h016) (pa201 h036) (pa201 h056) (pa201 h046) (pa210 h126) (pa201 h236) (pa201 h256) (pa201 h246) (pa201 h136) (pa201 h156) (pa201 h146) (pa201 h356) (pa201 h346) (pa210 h456) (pa021 h012) h023 h025 h024 h013 h015 h014 h035 h034 (pa021 h045) (pa102 h123) (pa102 h125) (pa102 h124) h235 h234 (pa021 h245) h135 h134 (pa021 h145) (pa021 h345)).trans (count_comp_le x e)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h345 h056 h356 h045 h456 h035)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,1,5,3,4] : Fin 7 → Fin 7) (by decide)
                            exact (case491 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h016) (pa201 h056) (pa201 h036) (pa201 h046) (pa210 h126) (pa201 h256) (pa201 h236) (pa201 h246) (pa201 h156) (pa201 h136) (pa201 h146) (pa210 h356) (pa210 h456) (pa021 h012) h025 h023 h024 h015 h013 h014 (pa021 h035) (pa021 h045) h034 (pa102 h125) (pa102 h123) (pa102 h124) (pa021 h235) (pa021 h245) h234 (pa021 h135) (pa021 h145) h134 (pa201 h345)).trans (count_comp_le x e)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · exact False.elim (impossible023false h123 h036 h136 h023 h236 h013)
          · exact False.elim (impossible023false h123 h035 h135 h023 h235 h013)
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,5,1,3,4] : Fin 7 → Fin 7) (by decide)
                            exact (case380 (x := x ∘ e) (hg.comp e) (pa201 h056) (pa201 h016) (pa201 h036) (pa201 h046) (pa201 h256) (pa210 h126) (pa201 h236) (pa201 h246) (pa210 h156) (pa210 h356) (pa210 h456) (pa201 h136) (pa201 h146) (pa201 h346) h025 h023 h024 (pa021 h015) (pa021 h035) (pa021 h045) h013 h014 h034 (pa120 h125) (pa021 h235) (pa021 h245) (pa102 h123) (pa102 h124) h234 (pa201 h135) (pa201 h145) (pa201 h345) h134).trans (count_comp_le x e)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![4,6,5,0,2,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case475 (x := x ∘ e) (hg.comp e) (pa021 h456) (pa120 h046) (pa120 h246) (pa120 h346) (pa120 h146) (pa120 h045) (pa120 h245) (pa120 h345) (pa120 h145) (pa201 h024) (pa201 h034) (pa201 h014) (pa201 h234) (pa210 h124) (pa210 h134) (pa210 h056) (pa210 h256) (pa210 h356) (pa210 h156) (pa201 h026) (pa201 h036) (pa201 h016) (pa201 h236) (pa210 h126) (pa210 h136) (pa201 h025) (pa201 h035) (pa201 h015) (pa201 h235) (pa210 h125) (pa210 h135) h023 (pa021 h012) (pa021 h013) (pa120 h123)).trans (count_comp_le x e)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · exact False.elim (impossible023false h123 h036 h136 h023 h236 h013)
          · exact False.elim (impossible023false h123 h035 h135 h023 h235 h013)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,5,1,3,4] : Fin 7 → Fin 7) (by decide)
                            exact (case381 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h056) (pa201 h016) (pa201 h036) (pa201 h046) (pa201 h256) (pa210 h126) (pa201 h236) (pa210 h156) (pa210 h356) (pa210 h456) (pa201 h136) (pa201 h146) (pa201 h346) h025 (pa021 h012) h023 h024 (pa021 h015) (pa021 h035) (pa021 h045) h013 h014 h034 (pa120 h125) (pa021 h245) (pa102 h123) h234 (pa201 h135) (pa201 h145) (pa201 h345) h134).trans (count_comp_le x e)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![4,6,5,0,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case490 (x := x ∘ e) (hg.comp e) (pa021 h456) (pa120 h046) (pa120 h346) (pa120 h246) (pa120 h146) (pa120 h045) (pa120 h345) (pa120 h245) (pa120 h145) (pa201 h034) (pa201 h024) (pa201 h014) (pa210 h234) (pa210 h134) (pa210 h056) (pa210 h356) (pa210 h256) (pa210 h156) (pa201 h036) (pa201 h026) (pa201 h016) (pa210 h236) (pa210 h136) (pa210 h126) (pa201 h035) (pa201 h025) (pa201 h015) (pa210 h235) (pa210 h135) (pa210 h125) (pa021 h023) (pa021 h013) (pa021 h012) (pa210 h123)).trans (count_comp_le x e)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · exact False.elim (impossible023false h123 h036 h136 h023 h236 h013)
          · exact False.elim (impossible023false h123 h035 h135 h023 h235 h013)
    · exact False.elim (impossible012false h134 h016 h136 h014 h146 h013)
  · exact False.elim (impossible012false h134 h015 h135 h014 h145 h013)

set_option maxHeartbeats 800000 in
theorem nodennnnnpn {x : Fin 7 → Point} (hg : Generic x) (hr : RadialOrder x)
    (h123 : Sgn false (area (x 1) (x 2) (x 3)))
    (h124 : Sgn false (area (x 1) (x 2) (x 4)))
    (h125 : Sgn false (area (x 1) (x 2) (x 5)))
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
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · exact False.elim (impossible012true h135 h016 h136 h015 h156 h013)
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,4,6,3,5,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case241 (x := x ∘ e) (hg.comp e) h146 (pa021 h134) h145 (pa021 h124) (pa120 h014) (pa021 h136) (pa021 h156) (pa021 h126) (pa120 h016) h135 (pa021 h123) (pa120 h013) (pa021 h125) (pa120 h015) (pa120 h346) (pa021 h456) (pa120 h246) (pa120 h046) (pa102 h345) (pa210 h234) (pa210 h034) (pa120 h245) (pa120 h045) (pa210 h024) (pa210 h236) (pa210 h256) (pa210 h056) (pa210 h026) (pa120 h235) (pa120 h035) (pa210 h023)).trans (count_comp_le x e)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,4,6,3,5,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case239 (x := x ∘ e) (hg.comp e) h146 (pa021 h134) h145 (pa021 h124) (pa120 h014) (pa021 h136) (pa021 h156) (pa021 h126) (pa120 h016) h135 (pa021 h123) (pa120 h013) (pa021 h125) (pa120 h015) (pa120 h346) (pa021 h456) (pa120 h246) (pa120 h046) (pa102 h345) (pa210 h234) (pa210 h034) (pa120 h245) (pa120 h045) (pa210 h024) (pa201 h356) (pa210 h236) (pa210 h036) (pa210 h256) (pa210 h056) (pa210 h026) (pa120 h235) (pa120 h035) (pa210 h023)).trans (count_comp_le x e)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible012true h234 h026 h236 h024 h246 h023)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
          · exact False.elim (impossible023false h123 h035 h135 h023 h235 h013)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,4,6,3,5,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case202 (x := x ∘ e) h146 (pa021 h136) (pa021 h156) (pa021 h126) h135 (pa021 h123) (pa120 h013) (pa021 h125) (pa120 h015) (pa021 h456) (pa102 h345) (pa210 h234) (pa210 h034) (pa120 h045) (pa210 h024) (pa201 h356) (pa210 h236) (pa210 h036) (pa210 h256) (pa120 h235) (pa120 h035) (pa210 h023)).trans (count_comp_le x e)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,4,6,3,5,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case201 (x := x ∘ e) (hg.comp e) h146 (pa021 h134) h145 (pa120 h014) (pa021 h136) (pa021 h156) (pa021 h126) h135 (pa021 h123) (pa120 h013) (pa021 h125) (pa120 h015) (pa120 h346) (pa021 h456) (pa120 h246) (pa120 h046) (pa102 h345) (pa210 h234) (pa210 h034) (pa120 h245) (pa120 h045) (pa210 h024) (pa201 h356) (pa210 h236) (pa210 h036) (pa210 h256) (pa210 h056) (pa210 h026) (pa120 h235) (pa120 h035) (pa210 h023) (pa210 h025)).trans (count_comp_le x e)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h235 h026 h236 h025 h256 h023)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,4,6,3,5,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case199 (x := x ∘ e) (pa021 h134) (pa021 h136) h135 (pa120 h013) (pa102 h345) (pa210 h234) (pa210 h034) (pa201 h356) (pa210 h236) (pa210 h036) (pa120 h235) (pa210 h023)).trans (count_comp_le x e)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
          · exact False.elim (impossible023false h123 h035 h135 h023 h235 h013)
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · exact False.elim (impossible012true h135 h016 h136 h015 h156 h013)
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,5,3,4,1] : Fin 7 → Fin 7) (by decide)
                            exact (case296 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h056) (pa201 h036) (pa201 h046) (pa201 h016) (pa201 h256) (pa201 h236) (pa201 h246) (pa210 h126) (pa210 h356) (pa210 h156) (pa201 h346) (pa210 h136) (pa210 h146) h025 h023 h024 (pa021 h012) (pa021 h035) (pa021 h045) (pa021 h015) h034 (pa021 h013) (pa021 h014) (pa021 h235) (pa021 h245) (pa120 h125) h234 (pa120 h123) (pa120 h124) (pa201 h345) (pa210 h135) (pa210 h145) (pa120 h134)).trans (count_comp_le x e)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,5,4,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case306 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h056) (pa201 h046) (pa201 h016) (pa201 h256) (pa201 h246) (pa201 h236) (pa210 h126) (pa210 h356) (pa210 h156) (pa210 h346) (pa210 h146) (pa210 h136) h025 h024 h023 (pa021 h012) (pa021 h045) (pa021 h035) (pa021 h015) (pa021 h034) (pa021 h014) (pa021 h013) (pa021 h245) (pa021 h235) (pa120 h125) (pa021 h234) (pa120 h124) (pa120 h123) (pa210 h345) (pa210 h145) (pa210 h135) (pa210 h134)).trans (count_comp_le x e)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,5,2,3,4,1] : Fin 7 → Fin 7) (by decide)
                            exact (case684 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h036) (pa201 h046) (pa201 h016) (pa210 h256) (pa210 h356) (pa210 h456) (pa210 h156) (pa201 h236) (pa201 h246) (pa210 h126) (pa201 h346) (pa210 h136) (pa210 h146) (pa021 h035) (pa021 h045) (pa021 h015) h023 h024 (pa021 h012) h034 (pa021 h013) (pa021 h014) (pa201 h235) (pa201 h245) (pa210 h125) (pa201 h345) (pa210 h135) (pa210 h145) h234 (pa120 h123) (pa120 h124) (pa120 h134)).trans (count_comp_le x e)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,4,3,5,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case421 (x := x ∘ e) (hg.comp e) (pa021 h146) (pa021 h136) (pa021 h156) (pa021 h126) (pa120 h016) (pa021 h134) h145 (pa021 h124) (pa120 h014) h135 (pa021 h123) (pa120 h013) (pa021 h125) (pa120 h015) (pa210 h346) (pa201 h456) (pa210 h246) (pa210 h046) (pa201 h356) (pa210 h236) (pa210 h036) (pa210 h256) (pa210 h056) (pa210 h026) (pa102 h345) (pa210 h234) (pa210 h034) (pa120 h245) (pa120 h045) (pa210 h024) (pa120 h235) (pa120 h035) (pa210 h023)).trans (count_comp_le x e)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h245 h026 h246 h025 h256 h024)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h234 h046 h246 h034 h346 h024)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,4,3,5,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case395 (x := x ∘ e) (hg.comp e) (pa021 h146) (pa021 h136) (pa021 h156) (pa021 h126) (pa120 h016) (pa021 h134) h145 (pa021 h124) (pa120 h014) h135 (pa021 h123) (pa120 h013) (pa021 h125) (pa120 h015) (pa210 h346) (pa201 h456) (pa210 h246) (pa210 h046) (pa201 h356) (pa210 h236) (pa210 h036) (pa210 h256) (pa210 h056) (pa210 h026) (pa102 h345) (pa210 h234) (pa210 h034) (pa120 h245) (pa120 h045) (pa210 h024) (pa120 h235) (pa120 h035) (pa210 h023) (pa210 h025)).trans (count_comp_le x e)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible012true h234 h026 h236 h024 h246 h023)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h235 h026 h236 h025 h256 h023)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h234 h036 h236 h034 h346 h023)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,4,3,5,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case389 (x := x ∘ e) (hg.comp e) (pa021 h146) (pa021 h126) (pa120 h016) (pa021 h134) h145 (pa021 h124) (pa120 h014) h135 (pa021 h123) (pa120 h013) (pa120 h015) (pa210 h346) (pa201 h456) (pa210 h246) (pa210 h046) (pa201 h356) (pa210 h236) (pa210 h036) (pa210 h056) (pa210 h026) (pa102 h345) (pa210 h234) (pa210 h034) (pa120 h245) (pa120 h045) (pa210 h024) (pa120 h235) (pa120 h035) (pa210 h023) (pa210 h025)).trans (count_comp_le x e)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
          · exact False.elim (impossible023false h123 h035 h135 h023 h235 h013)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,5,3,4,1] : Fin 7 → Fin 7) (by decide)
                            exact (case299 (x := x ∘ e) (pa201 h036) (pa201 h046) (pa201 h256) (pa210 h126) (pa210 h356) (pa210 h156) (pa201 h346) (pa210 h136) h023 h024 (pa021 h035) (pa021 h045) (pa021 h015) h034 (pa021 h013) (pa021 h014) (pa021 h235) (pa120 h125) h234 (pa201 h345) (pa210 h135) (pa210 h145)).trans (count_comp_le x e)
                      · exact False.elim (impossible013false h234 h036 h236 h034 h346 h023)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,5,2,3,4,1] : Fin 7 → Fin 7) (by decide)
                            exact (case685 (x := x ∘ e) (hg.comp e) (pa201 h056) (pa201 h026) (pa201 h036) (pa201 h046) (pa201 h016) (pa210 h256) (pa210 h356) (pa210 h456) (pa210 h156) (pa201 h236) (pa201 h246) (pa210 h126) (pa201 h346) (pa210 h136) (pa210 h146) (pa021 h025) (pa021 h035) (pa021 h045) (pa021 h015) h023 h024 (pa021 h012) h034 (pa021 h013) (pa021 h014) (pa201 h235) (pa210 h125) (pa201 h345) (pa210 h135) (pa210 h145) h234 (pa120 h123) (pa120 h134)).trans (count_comp_le x e)
                      · exact False.elim (impossible013false h234 h036 h236 h034 h346 h023)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h235 h026 h236 h025 h256 h023)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case759 h013 h023 h034 h036 h134 h135 h136 h234 h235 h236 h345 h356
                      · exact False.elim (impossible023false h234 h046 h246 h034 h346 h024)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h235 h026 h236 h025 h256 h023)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,4,3,5,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case597 (x := x ∘ e) (pa021 h136) (pa021 h134) h135 (pa120 h013) (pa201 h356) (pa210 h236) (pa210 h036) (pa102 h345) (pa210 h234) (pa210 h034) (pa120 h235) (pa210 h023)).trans (count_comp_le x e)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,4,3,5,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case386 (x := x ∘ e) (pa021 h136) (pa021 h134) h135 (pa120 h013) (pa201 h356) (pa210 h236) (pa210 h036) (pa102 h345) (pa210 h234) (pa210 h034) (pa120 h235) (pa210 h023)).trans (count_comp_le x e)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
          · exact False.elim (impossible023false h123 h035 h135 h023 h235 h013)
  · exact False.elim (impossible012false h134 h015 h135 h014 h145 h013)

set_option maxHeartbeats 800000 in
theorem nodennnnnnp {x : Fin 7 → Point} (hg : Generic x) (hr : RadialOrder x)
    (h123 : Sgn false (area (x 1) (x 2) (x 3)))
    (h124 : Sgn false (area (x 1) (x 2) (x 4)))
    (h125 : Sgn false (area (x 1) (x 2) (x 5)))
    (h126 : Sgn false (area (x 1) (x 2) (x 6)))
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
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![4,5,6,0,2,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case9 (x := x ∘ e) (hg.comp e) h456 (pa120 h045) (pa120 h245) (pa120 h345) (pa120 h145) (pa120 h046) (pa120 h246) (pa120 h346) (pa120 h146) (pa201 h024) (pa201 h034) (pa201 h014) (pa201 h234) (pa210 h124) (pa210 h134) (pa120 h256) (pa120 h356) (pa120 h156) (pa201 h025) (pa201 h035) (pa201 h015) (pa201 h235) (pa210 h125) (pa210 h135) (pa201 h036) (pa201 h016) (pa201 h236) (pa210 h126) (pa210 h136) h023 (pa021 h012) (pa021 h013) (pa120 h123)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,4,5,3,6,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case383 (x := x ∘ e) (hg.comp e) h145 h146 (pa021 h124) (pa120 h014) (pa021 h135) h156 (pa021 h125) (pa120 h015) h136 (pa021 h123) (pa120 h013) (pa021 h126) (pa120 h016) (pa120 h012) (pa120 h345) h456 (pa120 h245) (pa120 h045) (pa102 h346) (pa210 h234) (pa210 h034) (pa120 h246) (pa120 h046) (pa210 h024) (pa102 h356) (pa210 h235) (pa210 h035) (pa120 h256) (pa120 h056) (pa210 h025) (pa120 h236) (pa120 h036) (pa210 h023) (pa210 h026)).trans (count_comp_le x e)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · exact False.elim (impossible023false h123 h036 h136 h023 h236 h013)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible012true h234 h025 h235 h024 h245 h023)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · exact False.elim (impossible023false h123 h036 h136 h023 h236 h013)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![4,5,6,0,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case97 (x := x ∘ e) (hg.comp e) h456 (pa120 h045) (pa120 h345) (pa120 h245) (pa120 h145) (pa120 h046) (pa120 h346) (pa120 h146) (pa201 h034) (pa201 h024) (pa201 h014) (pa210 h234) (pa120 h356) (pa120 h256) (pa120 h156) (pa201 h035) (pa201 h025) (pa201 h015) (pa210 h235) (pa210 h135) (pa210 h125) (pa201 h036) (pa201 h016) (pa210 h236) (pa210 h136) (pa210 h126) (pa021 h023) (pa021 h013) (pa021 h012) (pa210 h123)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,4,5,3,6,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case373 (x := x ∘ e) (hg.comp e) h145 (pa021 h134) h146 (pa021 h124) (pa120 h014) (pa021 h135) h156 (pa021 h125) (pa120 h015) h136 (pa021 h123) (pa120 h013) (pa021 h126) (pa120 h016) (pa120 h012) (pa120 h345) h456 (pa120 h245) (pa120 h045) (pa102 h346) (pa210 h234) (pa210 h034) (pa120 h046) (pa210 h024) (pa102 h356) (pa210 h235) (pa210 h035) (pa120 h256) (pa120 h056) (pa210 h025) (pa120 h236) (pa120 h036) (pa210 h023) (pa210 h026)).trans (count_comp_le x e)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · exact False.elim (impossible023false h123 h036 h136 h023 h236 h013)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![4,5,6,0,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case17 (x := x ∘ e) (pa120 h346) (pa201 h034) (pa210 h234) (pa210 h134) (pa120 h356) (pa201 h035) (pa210 h235) (pa210 h135) (pa210 h236) (pa210 h136) (pa021 h023) (pa021 h013)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,4,5,3,6,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case372 (x := x ∘ e) (pa021 h134) (pa021 h135) h136 (pa120 h013) (pa102 h346) (pa210 h234) (pa210 h034) (pa102 h356) (pa210 h235) (pa210 h035) (pa120 h236) (pa210 h023)).trans (count_comp_le x e)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · exact False.elim (impossible023false h123 h036 h136 h023 h236 h013)
      · exact False.elim (impossible012false h135 h016 h136 h015 h156 h013)
    · exact False.elim (impossible012false h134 h016 h136 h014 h146 h013)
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
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,2,3,4,1] : Fin 7 → Fin 7) (by decide)
                            exact (case85 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h256) (pa120 h356) (pa120 h156) (pa201 h025) (pa201 h035) (pa201 h045) (pa201 h015) (pa201 h235) (pa201 h245) (pa210 h125) (pa201 h345) (pa210 h135) (pa210 h145) (pa201 h036) (pa201 h046) (pa201 h016) (pa201 h236) (pa201 h246) (pa210 h126) (pa201 h346) (pa210 h136) (pa210 h146) h023 h024 (pa021 h012) h034 (pa021 h013) (pa021 h014) h234 (pa120 h123) (pa120 h124) (pa120 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,2,4,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case126 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h256) (pa120 h456) (pa120 h356) (pa120 h156) (pa201 h025) (pa201 h045) (pa201 h035) (pa201 h015) (pa201 h245) (pa201 h235) (pa210 h125) (pa210 h345) (pa210 h145) (pa210 h135) (pa201 h046) (pa201 h036) (pa201 h016) (pa201 h246) (pa201 h236) (pa210 h126) (pa210 h346) (pa210 h146) (pa210 h136) h024 h023 (pa021 h012) (pa021 h034) (pa021 h014) (pa021 h013) (pa021 h234) (pa120 h124) (pa120 h123) (pa210 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h234 h045 h245 h034 h345 h024)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,2,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case238 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h456) (pa120 h256) (pa120 h356) (pa120 h156) (pa201 h045) (pa201 h025) (pa201 h035) (pa201 h015) (pa210 h245) (pa210 h345) (pa210 h145) (pa201 h235) (pa210 h125) (pa201 h046) (pa201 h036) (pa201 h016) (pa210 h246) (pa210 h346) (pa210 h146) (pa201 h236) (pa210 h126) (pa210 h136) (pa021 h024) (pa021 h034) (pa021 h014) h023 (pa021 h012) (pa021 h013) (pa201 h234) (pa210 h124) (pa210 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
            · exact False.elim (impossible023false h123 h036 h136 h023 h236 h013)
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
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case258 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h456) (pa120 h356) (pa120 h156) (pa201 h045) (pa201 h035) (pa201 h025) (pa210 h345) (pa210 h245) (pa210 h145) (pa210 h235) (pa201 h046) (pa201 h036) (pa201 h016) (pa210 h346) (pa210 h246) (pa210 h146) (pa210 h236) (pa210 h136) (pa021 h034) (pa021 h024) (pa021 h023) (pa021 h013) (pa210 h234) (pa210 h134) (pa210 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
            · exact False.elim (impossible023false h123 h036 h136 h023 h236 h013)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,2,3,4,1] : Fin 7 → Fin 7) (by decide)
                            exact (case86 (x := x ∘ e) (hg.comp e) (pa120 h256) (pa120 h356) (pa120 h156) (pa201 h025) (pa201 h035) (pa201 h045) (pa201 h015) (pa201 h235) (pa201 h245) (pa210 h125) (pa201 h345) (pa210 h135) (pa201 h036) (pa201 h046) (pa201 h016) (pa201 h236) (pa210 h126) (pa201 h346) (pa210 h136) (pa210 h146) h023 h024 (pa021 h012) h034 (pa021 h013) (pa021 h014) h234 (pa120 h123) (pa120 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible013false h234 h035 h235 h034 h345 h023)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible012false h234 h025 h235 h024 h245 h023)
            · exact False.elim (impossible023false h123 h036 h136 h023 h236 h013)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,3,2,4,1] : Fin 7 → Fin 7) (by decide)
                            exact (case199 (x := x ∘ e) (pa120 h356) (pa201 h035) (pa210 h235) (pa210 h135) (pa210 h236) (pa201 h346) (pa210 h136) (pa021 h023) h034 (pa021 h013) (pa102 h234) (pa120 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible023false h234 h045 h245 h034 h345 h024)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,3,4,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case163 (x := x ∘ e) (pa120 h356) (pa201 h035) (pa210 h235) (pa210 h135) (pa201 h346) (pa210 h236) (pa210 h136) h034 (pa021 h023) (pa021 h013) (pa120 h234) (pa120 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case257 (x := x ∘ e) (pa120 h356) (pa201 h035) (pa210 h235) (pa210 h135) (pa210 h346) (pa210 h236) (pa210 h136) (pa021 h034) (pa021 h023) (pa021 h013) (pa210 h234) (pa210 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
            · exact False.elim (impossible023false h123 h036 h136 h023 h236 h013)
      · exact False.elim (impossible012false h135 h016 h136 h015 h156 h013)
    · exact False.elim (impossible012false h134 h016 h136 h014 h146 h013)

set_option maxHeartbeats 800000 in
theorem nodennnnnnn {x : Fin 7 → Point} (hg : Generic x) (hr : RadialOrder x)
    (h123 : Sgn false (area (x 1) (x 2) (x 3)))
    (h124 : Sgn false (area (x 1) (x 2) (x 4)))
    (h125 : Sgn false (area (x 1) (x 2) (x 5)))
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
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![4,5,6,0,2,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case3 (x := x ∘ e) (hg.comp e) (pa120 h045) (pa120 h245) (pa120 h345) (pa120 h145) (pa120 h046) (pa120 h246) (pa120 h346) (pa120 h146) (pa201 h024) (pa201 h034) (pa201 h014) (pa201 h234) (pa210 h124) (pa210 h134) (pa120 h256) (pa120 h356) (pa120 h156) (pa201 h025) (pa201 h035) (pa201 h015) (pa201 h235) (pa210 h125) (pa210 h135) (pa201 h026) (pa201 h036) (pa201 h016) (pa201 h236) (pa210 h126) (pa210 h136) h023 (pa021 h012) (pa021 h013) (pa120 h123)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,3,1,5,4] : Fin 7 → Fin 7) (by decide)
                            exact (case369 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h036) (pa201 h016) (pa201 h056) (pa201 h046) (pa201 h236) (pa210 h126) (pa201 h256) (pa201 h246) (pa210 h136) (pa201 h356) (pa201 h346) (pa201 h156) (pa201 h146) (pa210 h456) h023 (pa021 h012) h025 h024 (pa021 h013) h035 h034 h015 h014 (pa021 h045) (pa120 h123) h235 h234 (pa102 h125) (pa102 h124) (pa021 h245) (pa102 h135) (pa102 h134) (pa021 h345) (pa021 h145)).trans (count_comp_le x e)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible012true h234 h026 h236 h024 h246 h023)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible012true h234 h025 h235 h024 h245 h023)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible012true h234 h025 h235 h024 h245 h023)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,2,3,1,4] : Fin 7 → Fin 7) (by decide)
                            exact (case25 (x := x ∘ e) (hg.comp e) (pa120 h256) (pa120 h356) (pa120 h156) (pa201 h025) (pa201 h035) (pa201 h015) (pa201 h045) (pa201 h235) (pa210 h125) (pa201 h245) (pa210 h135) (pa201 h345) (pa201 h145) (pa201 h036) (pa201 h016) (pa201 h046) (pa201 h236) (pa210 h126) (pa210 h136) (pa201 h346) (pa201 h146) h023 (pa021 h012) h024 (pa021 h013) h034 h014 (pa120 h123) h234 (pa102 h124)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,3,1,5,4] : Fin 7 → Fin 7) (by decide)
                            exact (case370 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h036) (pa201 h016) (pa201 h056) (pa201 h046) (pa201 h236) (pa210 h126) (pa201 h256) (pa201 h246) (pa210 h136) (pa201 h356) (pa201 h346) (pa201 h156) (pa201 h146) (pa210 h456) h023 (pa021 h012) h025 h024 (pa021 h013) h035 h034 h015 h014 (pa021 h045) (pa120 h123) h235 h234 (pa102 h125) (pa102 h124) (pa021 h245) (pa102 h135) (pa102 h134) (pa021 h345) (pa021 h145)).trans (count_comp_le x e)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h235 h026 h236 h025 h256 h023)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![4,5,6,0,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case15 (x := x ∘ e) (hg.comp e) (pa120 h045) (pa120 h345) (pa120 h245) (pa120 h046) (pa120 h346) (pa120 h146) (pa201 h034) (pa201 h024) (pa201 h014) (pa210 h234) (pa210 h134) (pa120 h356) (pa120 h256) (pa120 h156) (pa201 h035) (pa201 h025) (pa210 h235) (pa210 h135) (pa210 h125) (pa201 h036) (pa201 h016) (pa210 h236) (pa210 h136) (pa210 h126) (pa021 h023) (pa021 h013) (pa210 h123)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,3,1,5,4] : Fin 7 → Fin 7) (by decide)
                            exact (case371 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h036) (pa201 h016) (pa201 h056) (pa201 h046) (pa201 h236) (pa210 h126) (pa201 h256) (pa201 h246) (pa210 h136) (pa201 h356) (pa201 h346) (pa201 h156) (pa201 h146) (pa210 h456) (pa021 h012) h025 h024 (pa021 h013) h035 h034 h015 h014 (pa021 h045) (pa120 h123) h235 h234 (pa102 h125) (pa102 h124) (pa021 h245) (pa102 h135) (pa102 h134) (pa021 h345) (pa021 h145)).trans (count_comp_le x e)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![4,5,6,0,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case6 (x := x ∘ e) (hg.comp e) (pa120 h045) (pa120 h345) (pa120 h245) (pa120 h145) (pa120 h046) (pa120 h346) (pa120 h246) (pa120 h146) (pa201 h034) (pa201 h024) (pa201 h014) (pa210 h234) (pa210 h134) (pa120 h356) (pa120 h256) (pa120 h156) (pa201 h035) (pa201 h025) (pa201 h015) (pa210 h235) (pa210 h135) (pa210 h125) (pa201 h036) (pa201 h026) (pa201 h016) (pa210 h236) (pa210 h136) (pa210 h126) (pa021 h023) (pa021 h013) (pa210 h123)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,4,5,6,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case480 (x := x ∘ e) (hg.comp e) h145 h146 (pa021 h134) (pa021 h124) (pa120 h014) h156 (pa021 h135) (pa021 h125) (pa120 h015) (pa021 h136) (pa021 h126) (pa120 h016) (pa021 h123) (pa120 h013) (pa120 h012) h456 (pa120 h345) (pa120 h245) (pa120 h045) (pa120 h346) (pa120 h246) (pa120 h046) (pa210 h234) (pa210 h034) (pa210 h024) (pa120 h356) (pa120 h256) (pa120 h056) (pa210 h235) (pa210 h035) (pa210 h025) (pa210 h236) (pa210 h036) (pa210 h026) (pa210 h023)).trans (count_comp_le x e)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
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
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,4,6,5,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case131 (x := x ∘ e) (hg.comp e) h146 h145 (pa021 h134) (pa021 h124) (pa120 h014) (pa021 h156) (pa021 h136) (pa120 h016) (pa021 h135) (pa120 h015) (pa021 h123) (pa120 h013) (pa120 h012) (pa021 h456) (pa120 h346) (pa120 h246) (pa120 h046) (pa120 h345) (pa120 h245) (pa120 h045) (pa210 h234) (pa210 h034) (pa210 h024) (pa210 h356) (pa210 h256) (pa210 h056) (pa210 h236) (pa210 h036) (pa210 h026) (pa210 h235) (pa210 h035) (pa210 h025) (pa210 h023)).trans (count_comp_le x e)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,4,6,5,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case129 (x := x ∘ e) (hg.comp e) h146 h145 (pa021 h124) (pa120 h014) (pa021 h156) (pa021 h136) (pa021 h126) (pa120 h016) (pa021 h135) (pa021 h125) (pa120 h015) (pa021 h123) (pa120 h012) (pa021 h456) (pa120 h346) (pa120 h246) (pa120 h046) (pa120 h345) (pa120 h245) (pa120 h045) (pa210 h234) (pa210 h034) (pa210 h024) (pa210 h356) (pa210 h256) (pa210 h056) (pa210 h236) (pa210 h036) (pa210 h026) (pa210 h235) (pa210 h035) (pa210 h025) (pa210 h023)).trans (count_comp_le x e)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h235 h056 h256 h035 h356 h025)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,4,6,5,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case127 (x := x ∘ e) (hg.comp e) h146 h145 (pa021 h134) (pa021 h124) (pa120 h014) (pa021 h156) (pa021 h136) (pa021 h126) (pa120 h016) (pa021 h135) (pa021 h125) (pa120 h015) (pa021 h123) (pa120 h013) (pa120 h012) (pa021 h456) (pa120 h346) (pa120 h246) (pa120 h046) (pa120 h345) (pa120 h245) (pa120 h045) (pa210 h234) (pa210 h034) (pa210 h024) (pa210 h356) (pa210 h256) (pa210 h056) (pa210 h236) (pa210 h036) (pa210 h026) (pa210 h235) (pa210 h035) (pa210 h025) (pa210 h023)).trans (count_comp_le x e)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible012true h234 h026 h236 h024 h246 h023)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible012true h234 h025 h235 h024 h245 h023)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible012true h234 h025 h235 h024 h245 h023)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,4,6,5,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case92 (x := x ∘ e) (hg.comp e) h146 h145 (pa021 h134) (pa021 h124) (pa120 h014) (pa021 h156) (pa021 h136) (pa120 h016) (pa021 h135) (pa021 h123) (pa120 h013) (pa120 h012) (pa021 h456) (pa120 h346) (pa120 h246) (pa120 h046) (pa120 h345) (pa120 h245) (pa120 h045) (pa210 h234) (pa210 h034) (pa210 h024) (pa210 h356) (pa210 h256) (pa210 h056) (pa210 h236) (pa210 h036) (pa210 h026) (pa210 h235) (pa210 h035) (pa210 h025) (pa210 h023)).trans (count_comp_le x e)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,4,6,5,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case88 (x := x ∘ e) (hg.comp e) (pa021 h134) (pa021 h124) (pa120 h014) (pa021 h156) (pa021 h136) (pa021 h135) (pa120 h013) (pa120 h012) (pa021 h456) (pa120 h346) (pa120 h246) (pa120 h046) (pa120 h345) (pa120 h045) (pa210 h234) (pa210 h034) (pa210 h024) (pa210 h356) (pa210 h256) (pa210 h056) (pa210 h236) (pa210 h036) (pa210 h026) (pa210 h235) (pa210 h035) (pa210 h023)).trans (count_comp_le x e)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h235 h056 h256 h035 h356 h025)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,4,6,5,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case87 (x := x ∘ e) (hg.comp e) h146 h145 (pa021 h134) (pa021 h124) (pa120 h014) (pa021 h156) (pa021 h136) (pa021 h126) (pa120 h016) (pa021 h135) (pa021 h125) (pa120 h015) (pa120 h013) (pa120 h012) (pa021 h456) (pa120 h346) (pa120 h246) (pa120 h046) (pa120 h345) (pa120 h045) (pa210 h234) (pa210 h034) (pa210 h024) (pa210 h356) (pa210 h256) (pa210 h056) (pa210 h236) (pa210 h036) (pa210 h026) (pa210 h235) (pa210 h035) (pa210 h025) (pa210 h023)).trans (count_comp_le x e)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h235 h026 h236 h025 h256 h023)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h235 h036 h236 h035 h356 h023)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,4,6,5,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case86 (x := x ∘ e) (hg.comp e) h145 (pa021 h134) (pa120 h014) (pa021 h156) (pa021 h136) (pa021 h126) (pa120 h016) (pa021 h135) (pa021 h125) (pa120 h015) (pa021 h123) (pa120 h013) (pa120 h346) (pa120 h246) (pa120 h046) (pa120 h345) (pa120 h045) (pa210 h234) (pa210 h034) (pa210 h024) (pa210 h356) (pa210 h256) (pa210 h056) (pa210 h236) (pa210 h036) (pa210 h026) (pa210 h235) (pa210 h035) (pa210 h023)).trans (count_comp_le x e)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,4,6,5,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case91 (x := x ∘ e) (pa021 h134) (pa120 h014) (pa021 h156) (pa021 h136) (pa021 h126) (pa021 h135) (pa021 h125) (pa021 h123) (pa120 h013) (pa120 h346) (pa120 h046) (pa120 h345) (pa120 h245) (pa120 h045) (pa210 h234) (pa210 h034) (pa210 h024) (pa210 h356) (pa210 h256) (pa210 h236) (pa210 h235) (pa210 h035) (pa210 h025)).trans (count_comp_le x e)
                        · exact False.elim (impossible013false h235 h036 h236 h035 h356 h023)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                  · exact False.elim (impossible012false h235 h026 h236 h025 h256 h023)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,4,6,5,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case90 (x := x ∘ e) (hg.comp e) h146 (pa021 h134) (pa021 h124) (pa120 h014) (pa021 h156) (pa021 h136) (pa021 h126) (pa120 h016) (pa021 h125) (pa021 h123) (pa120 h013) (pa120 h012) (pa021 h456) (pa120 h346) (pa120 h246) (pa120 h046) (pa120 h345) (pa120 h245) (pa120 h045) (pa210 h234) (pa210 h034) (pa210 h024) (pa210 h356) (pa210 h256) (pa210 h056) (pa210 h236) (pa210 h036) (pa210 h026) (pa210 h235) (pa210 h035) (pa210 h025) (pa210 h023)).trans (count_comp_le x e)
                        · exact False.elim (impossible023false h235 h056 h256 h035 h356 h025)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,4,6,5,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case89 (x := x ∘ e) (hg.comp e) h145 (pa021 h134) (pa021 h124) (pa120 h014) (pa021 h156) (pa021 h136) (pa021 h126) (pa120 h016) (pa021 h135) (pa021 h125) (pa120 h015) (pa021 h123) (pa120 h013) (pa120 h012) (pa021 h456) (pa120 h346) (pa120 h246) (pa120 h046) (pa120 h345) (pa120 h245) (pa120 h045) (pa210 h234) (pa210 h034) (pa210 h024) (pa210 h356) (pa210 h256) (pa210 h056) (pa210 h236) (pa210 h036) (pa210 h026) (pa210 h235) (pa210 h035) (pa210 h025) (pa210 h023)).trans (count_comp_le x e)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,4,6,5,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case85 (x := x ∘ e) (hg.comp e) h146 h145 (pa021 h134) (pa120 h014) (pa021 h156) (pa021 h136) (pa021 h126) (pa120 h016) (pa021 h135) (pa021 h125) (pa120 h015) (pa021 h123) (pa120 h013) (pa120 h012) (pa120 h346) (pa120 h246) (pa120 h046) (pa120 h345) (pa120 h245) (pa120 h045) (pa210 h234) (pa210 h034) (pa210 h024) (pa210 h356) (pa210 h256) (pa210 h056) (pa210 h236) (pa210 h036) (pa210 h026) (pa210 h235) (pa210 h035) (pa210 h025) (pa210 h023)).trans (count_comp_le x e)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · exact False.elim (impossible012true h145 h016 h146 h015 h156 h014)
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
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,3,5,4,1] : Fin 7 → Fin 7) (by decide)
                            exact (case277 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h036) (pa201 h056) (pa201 h046) (pa201 h016) (pa201 h236) (pa201 h256) (pa201 h246) (pa210 h126) (pa201 h356) (pa201 h346) (pa210 h136) (pa210 h156) (pa210 h146) h023 h024 (pa021 h012) h035 h034 (pa021 h013) (pa021 h045) (pa021 h014) h235 h234 (pa120 h123) (pa021 h245) (pa120 h124) (pa021 h345) (pa120 h135) (pa120 h134) (pa210 h145)).trans (count_comp_le x e)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,5,3,4,1] : Fin 7 → Fin 7) (by decide)
                            exact (case295 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h036) (pa201 h046) (pa201 h016) (pa201 h256) (pa201 h236) (pa201 h246) (pa210 h126) (pa210 h356) (pa210 h156) (pa201 h346) (pa210 h136) (pa210 h146) h025 h023 h024 (pa021 h012) (pa021 h035) (pa021 h045) (pa021 h015) h034 (pa021 h013) (pa021 h014) (pa021 h235) (pa021 h245) (pa120 h125) h234 (pa120 h123) (pa120 h124) (pa201 h345) (pa210 h135) (pa210 h145) (pa120 h134)).trans (count_comp_le x e)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible012true h345 h036 h346 h035 h356 h034)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,5,4,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case305 (x := x ∘ e) (pa201 h046) (pa201 h036) (pa201 h256) (pa201 h246) (pa201 h236) (pa210 h126) (pa210 h356) (pa210 h156) (pa210 h346) h024 h023 (pa021 h012) (pa021 h045) (pa021 h035) (pa021 h015) (pa021 h034) (pa021 h014) (pa021 h245) (pa021 h235) (pa120 h125) (pa021 h234) (pa120 h124) (pa210 h345) (pa210 h145) (pa210 h135)).trans (count_comp_le x e)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h235 h056 h256 h035 h356 h025)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,5,2,3,4,1] : Fin 7 → Fin 7) (by decide)
                            exact (case682 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h036) (pa201 h046) (pa201 h016) (pa210 h256) (pa210 h356) (pa210 h156) (pa201 h236) (pa201 h246) (pa210 h126) (pa201 h346) (pa210 h136) (pa210 h146) (pa021 h025) (pa021 h035) (pa021 h045) (pa021 h015) h023 h024 (pa021 h012) h034 (pa021 h013) (pa021 h014) (pa201 h235) (pa201 h245) (pa210 h125) (pa201 h345) (pa210 h135) (pa210 h145) h234 (pa120 h123) (pa120 h124) (pa120 h134)).trans (count_comp_le x e)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h235 h056 h256 h035 h356 h025)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,4,5,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case531 (x := x ∘ e) (hg.comp e) (pa021 h146) (pa021 h156) (pa021 h136) (pa021 h126) (pa120 h016) h145 (pa021 h134) (pa021 h124) (pa120 h014) (pa021 h135) (pa021 h125) (pa120 h015) (pa021 h123) (pa120 h012) (pa201 h456) (pa210 h346) (pa210 h246) (pa210 h046) (pa210 h356) (pa210 h256) (pa210 h056) (pa210 h236) (pa210 h036) (pa210 h026) (pa120 h345) (pa120 h245) (pa120 h045) (pa210 h234) (pa210 h034) (pa210 h024) (pa210 h235) (pa210 h035) (pa210 h025) (pa210 h023)).trans (count_comp_le x e)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h245 h026 h246 h025 h256 h024)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h234 h046 h246 h034 h346 h024)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h235 h056 h256 h035 h356 h025)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,4,5,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case506 (x := x ∘ e) (hg.comp e) (pa021 h146) (pa021 h156) (pa021 h136) (pa021 h126) (pa120 h016) h145 (pa021 h134) (pa021 h124) (pa120 h014) (pa021 h135) (pa021 h125) (pa120 h015) (pa021 h123) (pa120 h012) (pa201 h456) (pa210 h346) (pa210 h246) (pa210 h046) (pa210 h356) (pa210 h256) (pa210 h056) (pa210 h236) (pa210 h026) (pa120 h345) (pa120 h245) (pa120 h045) (pa210 h234) (pa210 h024) (pa210 h235) (pa210 h035)).trans (count_comp_le x e)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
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
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,4,5,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case501 (x := x ∘ e) (pa021 h146) (pa021 h156) (pa021 h126) (pa120 h016) h145 (pa021 h134) (pa021 h124) (pa120 h014) (pa021 h135) (pa021 h125) (pa120 h015) (pa120 h013) (pa120 h012) (pa210 h346) (pa210 h246) (pa210 h046) (pa210 h356) (pa210 h056) (pa210 h236) (pa210 h026) (pa120 h345) (pa120 h245) (pa210 h234) (pa210 h034) (pa210 h024) (pa210 h235) (pa210 h035)).trans (count_comp_le x e)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible012true h234 h025 h235 h024 h245 h023)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible012true h234 h025 h235 h024 h245 h023)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,3,5,4,1] : Fin 7 → Fin 7) (by decide)
                            exact (case279 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h036) (pa201 h056) (pa201 h046) (pa201 h016) (pa201 h236) (pa201 h256) (pa210 h126) (pa201 h356) (pa201 h346) (pa210 h136) (pa210 h156) (pa210 h146) h023 h024 (pa021 h012) h035 h034 (pa021 h013) (pa021 h045) (pa021 h014) h235 h234 (pa120 h123) (pa120 h124) (pa021 h345) (pa120 h135) (pa210 h145)).trans (count_comp_le x e)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,5,3,4,1] : Fin 7 → Fin 7) (by decide)
                            exact (case298 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h056) (pa201 h036) (pa201 h046) (pa201 h016) (pa201 h256) (pa201 h236) (pa201 h246) (pa210 h126) (pa210 h356) (pa210 h156) (pa201 h346) (pa210 h136) h023 h024 (pa021 h012) (pa021 h035) (pa021 h045) h034 (pa021 h013) (pa021 h014) (pa021 h235) h234 (pa120 h123) (pa201 h345) (pa210 h135) (pa120 h134)).trans (count_comp_le x e)
                      · exact False.elim (impossible013false h234 h036 h236 h034 h346 h023)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h235 h056 h256 h035 h356 h025)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,5,2,3,4,1] : Fin 7 → Fin 7) (by decide)
                            exact (case683 (x := x ∘ e) (hg.comp e) (pa201 h056) (pa201 h026) (pa201 h036) (pa201 h046) (pa201 h016) (pa210 h256) (pa210 h356) (pa210 h456) (pa210 h156) (pa201 h236) (pa201 h246) (pa210 h126) (pa201 h346) (pa210 h136) (pa021 h025) (pa021 h035) (pa021 h045) (pa021 h015) h023 h024 (pa021 h012) h034 (pa021 h013) (pa021 h014) (pa201 h235) (pa210 h125) (pa201 h345) (pa210 h135) (pa210 h145) h234 (pa120 h123) (pa120 h134)).trans (count_comp_le x e)
                      · exact False.elim (impossible013false h234 h036 h236 h034 h346 h023)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h235 h026 h236 h025 h256 h023)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h235 h036 h236 h035 h356 h023)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,4,5,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case685 (x := x ∘ e) (hg.comp e) (pa021 h146) (pa021 h156) (pa021 h136) (pa021 h126) (pa120 h016) h145 (pa021 h134) (pa021 h124) (pa120 h014) (pa021 h135) (pa021 h125) (pa120 h015) (pa021 h123) (pa120 h013) (pa120 h012) (pa201 h456) (pa210 h346) (pa210 h246) (pa210 h046) (pa210 h356) (pa210 h256) (pa210 h056) (pa210 h236) (pa210 h036) (pa210 h026) (pa120 h345) (pa120 h045) (pa210 h234) (pa210 h034) (pa210 h024) (pa210 h235) (pa210 h035) (pa210 h023)).trans (count_comp_le x e)
                      · exact False.elim (impossible023false h234 h046 h246 h034 h346 h024)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h235 h026 h236 h025 h256 h023)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h235 h036 h236 h035 h356 h023)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,4,5,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case584 (x := x ∘ e) (hg.comp e) (pa021 h146) (pa021 h156) (pa021 h136) (pa021 h126) (pa120 h016) h145 (pa021 h134) (pa021 h135) (pa021 h125) (pa021 h123) (pa120 h013) (pa120 h012) (pa210 h346) (pa210 h246) (pa210 h046) (pa210 h356) (pa210 h256) (pa210 h056) (pa210 h236) (pa210 h036) (pa210 h026) (pa120 h345) (pa210 h234) (pa210 h034) (pa210 h024) (pa210 h235) (pa210 h035) (pa210 h023)).trans (count_comp_le x e)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h235 h036 h236 h035 h356 h023)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,4,5,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case500 (x := x ∘ e) (hg.comp e) (pa021 h146) (pa021 h156) (pa021 h136) (pa021 h126) (pa120 h016) h145 (pa021 h134) (pa021 h124) (pa120 h014) (pa021 h135) (pa021 h125) (pa120 h015) (pa021 h123) (pa120 h013) (pa120 h012) (pa210 h346) (pa210 h246) (pa210 h046) (pa210 h356) (pa210 h056) (pa210 h236) (pa210 h036) (pa210 h026) (pa120 h345) (pa120 h045) (pa210 h234) (pa210 h034) (pa210 h024) (pa210 h235) (pa210 h025) (pa210 h023)).trans (count_comp_le x e)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,3,5,4,1] : Fin 7 → Fin 7) (by decide)
                            exact (case281 (x := x ∘ e) (pa201 h026) (pa201 h056) (pa201 h016) (pa201 h236) (pa201 h256) (pa210 h126) (pa201 h356) (pa201 h346) (pa210 h156) (pa210 h146) (pa021 h012) h035 h034 (pa021 h013) (pa021 h045) (pa021 h015) h235 h234 (pa120 h123) (pa021 h245) (pa120 h125) (pa021 h345) (pa120 h135) (pa120 h134)).trans (count_comp_le x e)
                        · exact False.elim (impossible013false h235 h036 h236 h035 h356 h023)
                      · exact False.elim (impossible013false h234 h036 h236 h034 h346 h023)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                  · exact False.elim (impossible012false h235 h026 h236 h025 h256 h023)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,3,2,5,4,1] : Fin 7 → Fin 7) (by decide)
                            exact (case506 (x := x ∘ e) (hg.comp e) (pa201 h036) (pa201 h026) (pa201 h056) (pa201 h046) (pa201 h016) (pa210 h236) (pa201 h356) (pa201 h346) (pa210 h136) (pa201 h256) (pa201 h246) (pa210 h126) (pa210 h456) (pa210 h146) (pa021 h023) h035 h034 (pa021 h013) h025 h024 (pa021 h012) (pa021 h045) (pa021 h014) (pa102 h235) (pa102 h234) (pa210 h123) (pa021 h345) (pa120 h134) (pa021 h245) (pa120 h125)).trans (count_comp_le x e)
                        · exact False.elim (impossible023false h235 h056 h256 h035 h356 h025)
                      · exact False.elim (impossible023false h234 h046 h246 h034 h346 h024)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,3,5,2,4,1] : Fin 7 → Fin 7) (by decide)
                            exact (case395 (x := x ∘ e) (hg.comp e) (pa201 h036) (pa201 h056) (pa201 h026) (pa201 h046) (pa201 h016) (pa201 h356) (pa210 h236) (pa201 h346) (pa210 h136) (pa210 h256) (pa210 h456) (pa210 h156) (pa201 h246) (pa210 h126) h035 (pa021 h023) h034 (pa021 h013) (pa021 h025) (pa021 h045) (pa021 h015) h024 (pa021 h012) (pa021 h014) (pa120 h235) (pa021 h345) (pa120 h135) (pa102 h234) (pa210 h123) (pa120 h134) (pa201 h245) (pa210 h125) (pa210 h145) (pa120 h124)).trans (count_comp_le x e)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,4,5,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case684 (x := x ∘ e) (hg.comp e) (pa021 h156) (pa021 h136) (pa021 h126) (pa120 h016) h145 (pa021 h134) (pa021 h124) (pa120 h014) (pa021 h135) (pa021 h125) (pa120 h015) (pa021 h123) (pa120 h013) (pa120 h012) (pa210 h346) (pa210 h246) (pa210 h046) (pa210 h356) (pa210 h256) (pa210 h056) (pa210 h236) (pa210 h036) (pa210 h026) (pa120 h345) (pa120 h245) (pa120 h045) (pa210 h234) (pa210 h034) (pa210 h024) (pa210 h235) (pa210 h035) (pa210 h025) (pa210 h023)).trans (count_comp_le x e)
                      · exact False.elim (impossible023false h234 h046 h246 h034 h346 h024)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h245 h026 h246 h025 h256 h024)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,3,5,4,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case349 (x := x ∘ e) (pa201 h046) (pa201 h026) (pa201 h356) (pa201 h346) (pa210 h236) (pa210 h136) (pa210 h256) (pa210 h156) (pa210 h246) h034 (pa021 h013) (pa021 h045) (pa021 h025) (pa021 h015) (pa021 h024) (pa021 h014) (pa021 h345) (pa120 h235) (pa120 h135) (pa120 h234) (pa120 h134) (pa210 h123) (pa210 h245) (pa210 h145) (pa210 h125)).trans (count_comp_le x e)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,4,5,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case583 (x := x ∘ e) (hg.comp e) (pa021 h146) (pa021 h156) (pa021 h136) (pa021 h126) (pa120 h016) h145 (pa021 h134) (pa021 h124) (pa120 h014) (pa021 h135) (pa021 h125) (pa120 h015) (pa021 h123) (pa120 h013) (pa120 h012) (pa201 h456) (pa210 h346) (pa210 h246) (pa210 h046) (pa210 h356) (pa210 h256) (pa210 h056) (pa210 h236) (pa210 h036) (pa210 h026) (pa120 h345) (pa120 h245) (pa120 h045) (pa210 h234) (pa210 h034) (pa210 h024) (pa210 h235) (pa210 h035) (pa210 h025) (pa210 h023)).trans (count_comp_le x e)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible012true h345 h036 h346 h035 h356 h034)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,4,5,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case499 (x := x ∘ e) (hg.comp e) (pa021 h146) (pa021 h156) (pa021 h136) (pa021 h126) (pa120 h016) h145 (pa021 h134) (pa021 h124) (pa120 h014) (pa021 h135) (pa021 h125) (pa120 h015) (pa021 h123) (pa120 h013) (pa120 h012) (pa210 h346) (pa210 h246) (pa210 h046) (pa210 h356) (pa210 h256) (pa210 h056) (pa210 h236) (pa210 h036) (pa210 h026) (pa120 h345) (pa120 h245) (pa120 h045) (pa210 h234) (pa210 h034) (pa210 h024) (pa210 h235) (pa210 h035) (pa210 h025) (pa210 h023)).trans (count_comp_le x e)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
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
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,2,3,4,1] : Fin 7 → Fin 7) (by decide)
                            exact (case68 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h256) (pa120 h356) (pa120 h156) (pa201 h025) (pa201 h035) (pa201 h045) (pa201 h015) (pa201 h235) (pa201 h245) (pa210 h125) (pa201 h345) (pa210 h135) (pa210 h145) (pa201 h036) (pa201 h046) (pa201 h016) (pa201 h236) (pa201 h246) (pa210 h126) (pa201 h346) (pa210 h136) (pa210 h146) h023 h024 (pa021 h012) h034 (pa021 h013) (pa021 h014) h234 (pa120 h123) (pa120 h124) (pa120 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,2,4,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case116 (x := x ∘ e) (hg.comp e) (pa120 h256) (pa120 h456) (pa120 h356) (pa120 h156) (pa201 h025) (pa201 h045) (pa201 h035) (pa201 h015) (pa201 h245) (pa201 h235) (pa210 h125) (pa210 h345) (pa210 h145) (pa210 h135) (pa201 h026) (pa201 h046) (pa201 h036) (pa201 h016) (pa201 h246) (pa201 h236) (pa210 h126) (pa210 h346) (pa210 h146) (pa210 h136) h024 h023 (pa021 h012) (pa021 h034) (pa021 h014) (pa021 h013) (pa021 h234) (pa120 h124) (pa120 h123) (pa210 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h234 h045 h245 h034 h345 h024)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,2,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case231 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h456) (pa120 h256) (pa120 h356) (pa120 h156) (pa201 h045) (pa201 h025) (pa201 h035) (pa201 h015) (pa210 h245) (pa210 h345) (pa210 h145) (pa201 h235) (pa210 h125) (pa210 h135) (pa201 h026) (pa201 h036) (pa201 h016) (pa210 h246) (pa210 h346) (pa210 h146) (pa201 h236) (pa210 h126) (pa210 h136) (pa021 h024) h023 (pa021 h012) (pa021 h013) (pa201 h234) (pa210 h124) (pa210 h134) (pa120 h123)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible012true h234 h026 h236 h024 h246 h023)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible012true h234 h026 h236 h024 h246 h023)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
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
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case253 (x := x ∘ e) (pa120 h356) (pa120 h156) (pa201 h045) (pa201 h035) (pa201 h025) (pa210 h345) (pa210 h245) (pa210 h235) (pa201 h036) (pa201 h016) (pa210 h346) (pa210 h246) (pa210 h146) (pa210 h236) (pa210 h136) (pa210 h126) (pa021 h034) (pa021 h024) (pa021 h023) (pa021 h013) (pa210 h234) (pa210 h134) (pa210 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible012true h234 h025 h235 h024 h245 h023)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible012true h234 h026 h236 h024 h246 h023)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,2,3,4,1] : Fin 7 → Fin 7) (by decide)
                            exact (case69 (x := x ∘ e) (hg.comp e) (pa120 h256) (pa120 h356) (pa120 h156) (pa201 h025) (pa201 h035) (pa201 h045) (pa201 h015) (pa201 h235) (pa201 h245) (pa210 h125) (pa201 h345) (pa210 h135) (pa201 h036) (pa201 h046) (pa201 h016) (pa201 h236) (pa210 h126) (pa201 h346) (pa210 h136) (pa210 h146) h023 h024 (pa021 h012) h034 (pa021 h013) (pa021 h014) h234 (pa120 h123) (pa120 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible013false h234 h035 h235 h034 h345 h023)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible012false h234 h025 h235 h024 h245 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h235 h026 h236 h025 h256 h023)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible012false h234 h025 h235 h024 h245 h023)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,3,2,4,1] : Fin 7 → Fin 7) (by decide)
                            exact (case194 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h356) (pa120 h256) (pa120 h456) (pa120 h156) (pa201 h035) (pa201 h025) (pa201 h045) (pa201 h015) (pa210 h235) (pa201 h345) (pa210 h135) (pa201 h245) (pa210 h125) (pa210 h145) (pa201 h026) (pa201 h046) (pa201 h016) (pa210 h236) (pa201 h346) (pa210 h136) (pa201 h246) (pa210 h126) (pa210 h146) (pa021 h023) h034 (pa021 h013) h024 (pa021 h012) (pa021 h014) (pa102 h234) (pa210 h123) (pa120 h134) (pa120 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible023false h234 h045 h245 h034 h345 h024)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,3,4,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case159 (x := x ∘ e) (hg.comp e) (pa120 h356) (pa120 h256) (pa120 h156) (pa201 h035) (pa201 h045) (pa201 h025) (pa201 h015) (pa201 h345) (pa210 h235) (pa210 h135) (pa210 h245) (pa210 h145) (pa210 h125) (pa201 h036) (pa201 h016) (pa201 h346) (pa210 h236) (pa210 h136) (pa210 h146) (pa210 h126) h034 (pa021 h023) (pa021 h013) (pa021 h012) (pa120 h234) (pa120 h134) (pa210 h123)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case252 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h456) (pa120 h356) (pa120 h256) (pa120 h156) (pa201 h045) (pa201 h035) (pa201 h025) (pa201 h015) (pa210 h345) (pa210 h245) (pa210 h145) (pa210 h235) (pa210 h135) (pa210 h125) (pa201 h046) (pa201 h036) (pa201 h026) (pa201 h016) (pa210 h346) (pa210 h246) (pa210 h146) (pa210 h236) (pa210 h136) (pa210 h126) (pa021 h034) (pa021 h023) (pa021 h013) (pa021 h012) (pa210 h234) (pa210 h134) (pa210 h124) (pa210 h123)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,3,2,4,1] : Fin 7 → Fin 7) (by decide)
                            exact (case74 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h356) (pa120 h256) (pa120 h156) (pa201 h035) (pa201 h025) (pa201 h045) (pa201 h015) (pa210 h235) (pa201 h345) (pa210 h135) (pa201 h245) (pa210 h125) (pa210 h145) (pa201 h036) (pa201 h026) (pa201 h046) (pa201 h016) (pa210 h236) (pa201 h346) (pa210 h136) (pa201 h246) (pa210 h126) (pa210 h146) (pa021 h023) h034 (pa021 h013) h024 (pa021 h012) (pa021 h014) (pa102 h234) (pa210 h123) (pa120 h134) (pa120 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible023false h234 h045 h245 h034 h345 h024)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,3,4,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case119 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h356) (pa120 h256) (pa120 h156) (pa201 h035) (pa201 h045) (pa201 h025) (pa201 h015) (pa201 h345) (pa210 h235) (pa210 h135) (pa210 h245) (pa210 h145) (pa210 h125) (pa201 h036) (pa201 h046) (pa201 h026) (pa201 h016) (pa201 h346) (pa210 h236) (pa210 h136) (pa210 h246) (pa210 h146) (pa210 h126) h034 (pa021 h023) (pa021 h013) (pa021 h024) (pa021 h014) (pa021 h012) (pa120 h234) (pa120 h134) (pa210 h123) (pa210 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case234 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h456) (pa120 h356) (pa120 h256) (pa120 h156) (pa201 h045) (pa201 h035) (pa201 h025) (pa201 h015) (pa210 h345) (pa210 h245) (pa210 h145) (pa210 h235) (pa210 h135) (pa210 h125) (pa201 h046) (pa201 h036) (pa201 h026) (pa201 h016) (pa210 h346) (pa210 h246) (pa210 h146) (pa210 h236) (pa210 h136) (pa210 h126) (pa021 h034) (pa021 h014) (pa021 h023) (pa021 h013) (pa021 h012) (pa210 h234) (pa210 h134) (pa210 h124) (pa210 h123)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
      · exact False.elim (impossible012false h145 h016 h146 h015 h156 h014)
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
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,2,3,4,1] : Fin 7 → Fin 7) (by decide)
                            exact (case20 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h256) (pa120 h356) (pa120 h456) (pa201 h025) (pa201 h035) (pa201 h045) (pa201 h015) (pa201 h235) (pa201 h245) (pa210 h125) (pa201 h345) (pa210 h135) (pa210 h145) (pa201 h026) (pa201 h036) (pa201 h046) (pa201 h016) (pa201 h236) (pa201 h246) (pa210 h126) (pa201 h346) (pa210 h136) (pa210 h146) h023 h024 (pa021 h012) h034 (pa021 h013) (pa021 h014) h234 (pa120 h123) (pa120 h124) (pa120 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible012true h345 h036 h346 h035 h356 h034)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,2,4,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case99 (x := x ∘ e) (hg.comp e) (pa120 h456) (pa120 h356) (pa120 h156) (pa201 h025) (pa201 h045) (pa201 h015) (pa201 h245) (pa201 h235) (pa210 h125) (pa210 h345) (pa210 h145) (pa210 h135) (pa201 h026) (pa201 h046) (pa201 h036) (pa201 h016) (pa201 h246) (pa201 h236) (pa210 h126) (pa210 h346) (pa210 h146) (pa210 h136) h024 h023 (pa021 h012) (pa021 h034) (pa021 h014) (pa021 h013) (pa021 h234) (pa120 h124) (pa120 h123) (pa210 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,2,4,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case22 (x := x ∘ e) (pa201 h045) (pa201 h245) (pa210 h345) (pa210 h145) (pa201 h046) (pa201 h246) (pa210 h346) (pa210 h146) (pa021 h034) (pa021 h014) (pa021 h234) (pa120 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h245 h026 h246 h025 h256 h024)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h234 h045 h245 h034 h345 h024)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,5,6,4,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case145 (x := x ∘ e) h156 (pa021 h135) (pa120 h015) (pa021 h146) (pa021 h136) (pa120 h016) (pa021 h134) (pa021 h124) (pa120 h013) (pa120 h012) (pa120 h056) (pa210 h345) (pa210 h245) (pa210 h045) (pa210 h235) (pa210 h025) (pa210 h346) (pa210 h246) (pa210 h236) (pa210 h026) (pa210 h234) (pa210 h034) (pa210 h024)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,5,6,4,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case143 (x := x ∘ e) (hg.comp e) (pa021 h145) (pa021 h125) (pa120 h015) (pa021 h146) (pa021 h136) (pa120 h016) (pa021 h134) (pa021 h124) (pa120 h014) (pa120 h012) (pa120 h256) (pa120 h056) (pa210 h345) (pa210 h245) (pa210 h045) (pa210 h235) (pa210 h025) (pa210 h346) (pa210 h246) (pa210 h046) (pa210 h026) (pa210 h234) (pa210 h034) (pa210 h023)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h234 h045 h245 h034 h345 h024)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h234 h046 h246 h034 h346 h024)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,2,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case46 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h456) (pa120 h256) (pa120 h156) (pa201 h045) (pa201 h025) (pa201 h035) (pa201 h015) (pa210 h245) (pa210 h345) (pa210 h145) (pa201 h235) (pa210 h125) (pa210 h135) (pa201 h046) (pa201 h026) (pa201 h016) (pa210 h246) (pa210 h346) (pa210 h146) (pa201 h236) (pa210 h126) (pa210 h136) (pa021 h014) h023 (pa021 h012) (pa021 h013) (pa201 h234) (pa210 h124) (pa210 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible012true h234 h026 h236 h024 h246 h023)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h235 h026 h236 h025 h256 h023)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible012true h234 h026 h236 h024 h246 h023)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h235 h026 h236 h025 h256 h023)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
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
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,5,6,4,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case139 (x := x ∘ e) (pa021 h146) (pa021 h136) (pa021 h134) (pa021 h124) (pa120 h013) (pa120 h356) (pa210 h345) (pa210 h245) (pa210 h045) (pa210 h235) (pa210 h346) (pa210 h246) (pa210 h236) (pa210 h036) (pa210 h234) (pa210 h034) (pa210 h024)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,5,6,4,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case135 (x := x ∘ e) (pa021 h145) (pa021 h146) (pa021 h136) (pa021 h134) (pa021 h124) (pa120 h014) (pa120 h013) (pa120 h356) (pa210 h345) (pa210 h045) (pa210 h235) (pa210 h346) (pa210 h246) (pa210 h236) (pa210 h036) (pa210 h234) (pa210 h034)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h234 h035 h235 h034 h345 h023)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h234 h046 h246 h034 h346 h024)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case110 (x := x ∘ e) (pa120 h356) (pa120 h256) (pa201 h045) (pa201 h015) (pa210 h345) (pa210 h145) (pa210 h235) (pa201 h036) (pa201 h026) (pa210 h346) (pa210 h246) (pa210 h146) (pa210 h236) (pa210 h136) (pa210 h126) (pa021 h034) (pa021 h014) (pa021 h023) (pa021 h013) (pa210 h234) (pa210 h134) (pa210 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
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
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case58 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h456) (pa120 h356) (pa120 h256) (pa201 h045) (pa201 h035) (pa201 h025) (pa201 h015) (pa210 h345) (pa210 h145) (pa210 h235) (pa210 h135) (pa201 h046) (pa201 h036) (pa201 h026) (pa210 h346) (pa210 h246) (pa210 h146) (pa210 h236) (pa210 h136) (pa210 h126) (pa021 h034) (pa021 h023) (pa021 h013) (pa210 h234) (pa210 h134) (pa210 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,2,3,4,1] : Fin 7 → Fin 7) (by decide)
                            exact (case21 (x := x ∘ e) (hg.comp e) (pa120 h256) (pa120 h356) (pa120 h156) (pa201 h025) (pa201 h035) (pa201 h045) (pa201 h235) (pa201 h245) (pa210 h125) (pa201 h345) (pa210 h135) (pa201 h036) (pa201 h046) (pa201 h016) (pa201 h236) (pa210 h126) (pa201 h346) (pa210 h136) (pa210 h146) h024 h034 (pa021 h013) (pa021 h014) h234 (pa120 h123)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible013false h234 h036 h236 h034 h346 h023)
                    · exact False.elim (impossible013false h234 h035 h235 h034 h345 h023)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
              · exact False.elim (impossible012false h234 h025 h235 h024 h245 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h235 h026 h236 h025 h256 h023)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h235 h026 h236 h025 h256 h023)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
              · exact False.elim (impossible012false h234 h025 h235 h024 h245 h023)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,3,2,4,1] : Fin 7 → Fin 7) (by decide)
                            exact (case177 (x := x ∘ e) (pa120 h056) (pa120 h356) (pa120 h256) (pa201 h035) (pa201 h025) (pa201 h045) (pa201 h015) (pa210 h235) (pa201 h345) (pa210 h135) (pa201 h245) (pa210 h125) (pa201 h026) (pa201 h046) (pa201 h016) (pa210 h236) (pa201 h346) (pa210 h136) (pa210 h146) h034 (pa021 h013) h024 (pa021 h012) (pa021 h014) (pa102 h234) (pa120 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible013false h234 h036 h236 h034 h346 h023)
                    · exact False.elim (impossible023false h234 h045 h245 h034 h345 h024)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,3,4,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case150 (x := x ∘ e) (pa120 h356) (pa201 h035) (pa201 h045) (pa201 h345) (pa210 h235) (pa210 h135) (pa210 h245) (pa201 h046) (pa201 h346) (pa210 h236) (pa210 h146) h034 (pa021 h013) (pa021 h024) (pa021 h014) (pa120 h234) (pa120 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible013false h234 h036 h236 h034 h346 h023)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,5,6,4,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case138 (x := x ∘ e) (pa021 h135) (pa021 h146) (pa021 h134) (pa021 h124) (pa120 h013) (pa120 h356) (pa210 h345) (pa210 h245) (pa210 h045) (pa210 h235) (pa210 h035) (pa210 h346) (pa210 h246) (pa210 h236) (pa210 h234) (pa210 h034) (pa210 h024)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible013false h234 h036 h236 h034 h346 h023)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,3,2,4,1] : Fin 7 → Fin 7) (by decide)
                            exact (case36 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h356) (pa120 h256) (pa120 h456) (pa120 h156) (pa201 h035) (pa201 h025) (pa201 h045) (pa201 h015) (pa210 h235) (pa201 h345) (pa201 h245) (pa210 h125) (pa201 h036) (pa201 h026) (pa201 h046) (pa201 h016) (pa210 h236) (pa201 h346) (pa210 h136) (pa201 h246) (pa210 h126) (pa210 h146) (pa021 h023) h034 h024 (pa021 h012) (pa021 h014) (pa102 h234) (pa210 h123) (pa120 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h234 h046 h246 h034 h346 h024)
                    · exact False.elim (impossible023false h234 h045 h245 h034 h345 h024)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h245 h026 h246 h025 h256 h024)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,3,4,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case104 (x := x ∘ e) (hg.comp e) (pa120 h256) (pa201 h035) (pa201 h045) (pa201 h345) (pa210 h245) (pa210 h125) (pa201 h046) (pa201 h026) (pa201 h016) (pa201 h346) (pa210 h236) (pa210 h246) (pa210 h146) (pa210 h126) h034 (pa021 h024) (pa021 h014) (pa021 h012) (pa120 h234) (pa120 h134) (pa210 h123)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h234 h046 h246 h034 h346 h024)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,5,6,4,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case137 (x := x ∘ e) h156 (pa021 h125) (pa120 h015) (pa021 h146) (pa021 h126) (pa120 h016) (pa021 h134) (pa021 h124) (pa120 h013) (pa120 h012) (pa120 h056) (pa210 h345) (pa210 h245) (pa210 h045) (pa210 h235) (pa210 h035) (pa210 h346) (pa210 h246) (pa210 h236) (pa210 h036) (pa210 h234) (pa210 h034) (pa210 h024)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · exact False.elim (impossible023false h234 h046 h246 h034 h346 h024)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,3,4,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case28 (x := x ∘ e) (pa201 h045) (pa201 h345) (pa210 h245) (pa210 h145) (pa201 h046) (pa201 h346) (pa210 h246) (pa210 h146) (pa021 h024) (pa021 h014) (pa120 h234) (pa120 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible012true h345 h036 h346 h035 h356 h034)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,5,6,4,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case136 (x := x ∘ e) (hg.comp e) (pa021 h145) (pa021 h135) (pa021 h125) (pa120 h015) (pa021 h146) (pa120 h016) (pa021 h134) (pa021 h124) (pa120 h014) (pa021 h123) (pa120 h013) (pa120 h012) (pa120 h356) (pa120 h256) (pa120 h056) (pa210 h345) (pa210 h245) (pa210 h045) (pa210 h235) (pa210 h035) (pa210 h025) (pa210 h346) (pa210 h246) (pa210 h046) (pa210 h236) (pa210 h036) (pa210 h234) (pa210 h034) (pa210 h024) (pa210 h023)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case54 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h356) (pa120 h156) (pa201 h045) (pa201 h035) (pa201 h025) (pa201 h015) (pa210 h345) (pa210 h245) (pa210 h145) (pa210 h235) (pa210 h135) (pa210 h125) (pa201 h046) (pa201 h036) (pa201 h026) (pa201 h016) (pa210 h346) (pa210 h246) (pa210 h146) (pa210 h236) (pa210 h136) (pa210 h126) (pa021 h034) (pa021 h024) (pa021 h023) (pa021 h013) (pa021 h012) (pa210 h234) (pa210 h134) (pa210 h124) (pa210 h123)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · exact False.elim (impossible023false h135 h056 h156 h035 h356 h015)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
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
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,3,4,5,1] : Fin 7 → Fin 7) (by decide)
                            exact (case268 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h036) (pa201 h046) (pa201 h056) (pa201 h016) (pa201 h236) (pa201 h246) (pa201 h256) (pa210 h126) (pa201 h346) (pa201 h356) (pa210 h136) (pa201 h456) (pa210 h146) (pa210 h156) h023 h024 h025 (pa021 h012) h034 h035 (pa021 h013) h045 (pa021 h014) (pa021 h015) h234 h235 (pa120 h123) h245 (pa120 h124) (pa120 h125) h345 (pa120 h134) (pa120 h135) (pa120 h145)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,3,5,4,1] : Fin 7 → Fin 7) (by decide)
                            exact (case276 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h036) (pa201 h056) (pa201 h046) (pa201 h016) (pa201 h236) (pa201 h256) (pa201 h246) (pa210 h126) (pa201 h356) (pa201 h346) (pa210 h136) (pa210 h456) (pa210 h156) (pa210 h146) h023 h025 h024 (pa021 h012) h035 h034 (pa021 h013) (pa021 h045) (pa021 h015) (pa021 h014) h235 h234 (pa120 h123) (pa021 h245) (pa120 h125) (pa021 h345) (pa120 h135) (pa120 h134) (pa210 h145)).trans (count_comp_le x e)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h345 h056 h356 h045 h456 h035)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,5,3,4,1] : Fin 7 → Fin 7) (by decide)
                            exact (case294 (x := x ∘ e) (pa201 h036) (pa201 h046) (pa201 h016) (pa201 h256) (pa201 h236) (pa201 h246) (pa210 h126) (pa210 h356) (pa201 h346) h025 h024 (pa021 h012) (pa021 h035) (pa021 h045) (pa021 h015) h034 (pa021 h013) (pa021 h014) (pa021 h235) (pa021 h245) (pa120 h125) h234 (pa120 h123) (pa120 h124) (pa201 h345) (pa210 h135) (pa210 h145)).trans (count_comp_le x e)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible012true h345 h036 h346 h035 h356 h034)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h345 h046 h346 h045 h456 h034)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,5,4,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case304 (x := x ∘ e) (pa201 h046) (pa201 h256) (pa201 h246) (pa201 h236) (pa210 h356) (pa210 h346) h024 (pa021 h012) (pa021 h045) (pa021 h035) (pa021 h034) (pa021 h014) (pa021 h245) (pa021 h235) (pa021 h234) (pa120 h124) (pa210 h345) (pa210 h145) (pa210 h135)).trans (count_comp_le x e)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,3,4,5,1] : Fin 7 → Fin 7) (by decide)
                            exact (case269 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h036) (pa201 h046) (pa201 h056) (pa201 h016) (pa201 h236) (pa201 h246) (pa201 h256) (pa210 h126) (pa201 h346) (pa201 h356) (pa210 h136) (pa201 h456) (pa210 h146) (pa210 h156) h023 h024 h025 (pa021 h012) h034 h035 (pa021 h013) h045 (pa021 h014) (pa021 h015) h234 (pa120 h123) h245 (pa120 h124) (pa120 h125) h345 (pa120 h134) (pa120 h135) (pa120 h145)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h345 h046 h346 h045 h456 h034)
                        · exact False.elim (impossible012false h345 h036 h346 h035 h356 h034)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,4,3,5,1] : Fin 7 → Fin 7) (by decide)
                            exact (case288 (x := x ∘ e) (pa201 h046) (pa201 h246) (pa210 h346) (pa210 h146) (pa021 h034) h045 (pa021 h014) (pa021 h234) h245 (pa120 h124) (pa102 h345) (pa120 h145)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h345 h056 h356 h045 h456 h035)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,4,5,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case282 (x := x ∘ e) (pa201 h046) (pa201 h246) (pa210 h346) (pa210 h146) h045 (pa021 h034) (pa021 h014) h245 (pa021 h234) (pa120 h124) (pa120 h345) (pa120 h145)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,5,4,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case300 (x := x ∘ e) (pa201 h046) (pa201 h246) (pa210 h346) (pa210 h146) (pa021 h045) (pa021 h034) (pa021 h014) (pa021 h245) (pa021 h234) (pa120 h124) (pa210 h345) (pa210 h145)).trans (count_comp_le x e)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h235 h056 h256 h035 h356 h025)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h245 h056 h256 h045 h456 h025)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,5,4,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case307 (x := x ∘ e) (hg.comp e) (pa021 h146) (pa021 h136) (pa021 h126) (pa120 h016) (pa021 h145) (pa021 h135) (pa021 h125) (pa120 h015) (pa021 h134) (pa021 h124) (pa120 h014) (pa021 h123) (pa120 h013) (pa120 h012) (pa210 h456) (pa210 h356) (pa210 h256) (pa210 h346) (pa210 h246) (pa210 h046) (pa210 h236) (pa210 h036) (pa210 h026) (pa210 h345) (pa210 h245) (pa210 h045) (pa210 h235) (pa210 h035) (pa210 h025) (pa210 h234) (pa210 h034) (pa210 h024) (pa210 h023)).trans (count_comp_le x e)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h235 h056 h256 h035 h356 h025)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h245 h056 h256 h045 h456 h025)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,5,4,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case287 (x := x ∘ e) (hg.comp e) (pa021 h156) (pa021 h146) (pa021 h136) (pa021 h145) (pa021 h135) (pa120 h015) (pa021 h134) (pa021 h124) (pa120 h014) (pa021 h123) (pa120 h013) (pa120 h012) (pa210 h456) (pa210 h356) (pa210 h346) (pa210 h246) (pa210 h046) (pa210 h236) (pa210 h026) (pa210 h345) (pa210 h245) (pa210 h045) (pa210 h235) (pa210 h035) (pa210 h025) (pa210 h234) (pa210 h034) (pa210 h024) (pa210 h023)).trans (count_comp_le x e)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h235 h056 h256 h035 h356 h025)
                        · exact False.elim (impossible012false h345 h036 h346 h035 h356 h034)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h235 h056 h256 h035 h356 h025)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h245 h056 h256 h045 h456 h025)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,5,4,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case284 (x := x ∘ e) (pa021 h146) (pa021 h145) (pa021 h124) (pa120 h014) (pa210 h346) (pa210 h246) (pa210 h046) (pa210 h345) (pa210 h245) (pa210 h045) (pa210 h234) (pa210 h034)).trans (count_comp_le x e)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h245 h026 h246 h025 h256 h024)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h234 h046 h246 h034 h346 h024)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h235 h056 h256 h035 h356 h025)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h245 h046 h246 h045 h456 h024)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,5,4,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case281 (x := x ∘ e) (pa021 h156) (pa021 h136) (pa120 h016) (pa021 h145) (pa021 h135) (pa120 h015) (pa021 h134) (pa021 h124) (pa120 h013) (pa120 h012) (pa210 h056) (pa210 h346) (pa210 h246) (pa210 h046) (pa210 h236) (pa210 h036) (pa210 h345) (pa210 h245) (pa210 h045) (pa210 h235) (pa210 h035) (pa210 h234) (pa210 h034) (pa210 h024)).trans (count_comp_le x e)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h234 h046 h246 h034 h346 h024)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h235 h056 h256 h035 h356 h025)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h245 h046 h246 h045 h456 h024)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,5,4,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case279 (x := x ∘ e) (hg.comp e) (pa021 h156) (pa021 h146) (pa021 h136) (pa021 h126) (pa120 h016) (pa021 h145) (pa021 h135) (pa120 h015) (pa021 h134) (pa021 h124) (pa120 h014) (pa120 h013) (pa120 h012) (pa210 h456) (pa210 h256) (pa210 h056) (pa210 h346) (pa210 h246) (pa210 h046) (pa210 h236) (pa210 h026) (pa210 h345) (pa210 h245) (pa210 h045) (pa210 h025) (pa210 h234) (pa210 h034) (pa210 h023)).trans (count_comp_le x e)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h234 h045 h245 h034 h345 h024)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,3,4,5,1] : Fin 7 → Fin 7) (by decide)
                            exact (case270 (x := x ∘ e) (pa201 h026) (pa201 h036) (pa201 h056) (pa201 h016) (pa201 h236) (pa201 h246) (pa201 h256) (pa210 h126) (pa201 h346) (pa201 h356) (pa210 h136) (pa210 h146) (pa210 h156) h024 h025 (pa021 h012) h034 (pa021 h013) h045 (pa021 h015) h234 h235 h245 (pa120 h124) (pa120 h125) h345 (pa120 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h245 h046 h246 h045 h456 h024)
                        · exact False.elim (impossible012false h345 h036 h346 h035 h356 h034)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,4,3,5,1] : Fin 7 → Fin 7) (by decide)
                            exact (case290 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h046) (pa201 h056) (pa201 h016) (pa201 h246) (pa201 h236) (pa201 h256) (pa210 h126) (pa210 h346) (pa210 h146) (pa201 h356) (pa210 h136) (pa210 h156) h024 h023 h025 (pa021 h012) (pa021 h034) h045 (pa021 h014) (pa021 h015) (pa021 h234) h245 (pa120 h124) h235 (pa120 h123) (pa120 h125) (pa102 h345) (pa210 h134) (pa120 h145) (pa120 h135)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h245 h046 h246 h045 h456 h024)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,4,5,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case285 (x := x ∘ e) (pa201 h246) (pa201 h256) (pa201 h236) (pa210 h346) (pa210 h146) (pa210 h356) h025 (pa021 h012) h045 (pa021 h034) (pa021 h014) (pa021 h015) h245 (pa021 h234) (pa120 h124) (pa021 h235) (pa120 h125) (pa120 h345) (pa120 h145) (pa210 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h245 h046 h246 h045 h456 h024)
                  · exact False.elim (impossible012false h245 h026 h246 h025 h256 h024)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h234 h045 h245 h034 h345 h024)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h234 h046 h246 h034 h346 h024)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,4,2,3,5,1] : Fin 7 → Fin 7) (by decide)
                            exact (case581 (x := x ∘ e) (hg.comp e) (pa201 h046) (pa201 h026) (pa201 h056) (pa201 h016) (pa210 h246) (pa210 h346) (pa210 h146) (pa201 h236) (pa201 h256) (pa210 h126) (pa201 h356) (pa210 h136) (pa210 h156) (pa021 h024) (pa021 h034) h045 (pa021 h014) h023 h025 (pa021 h012) h035 (pa021 h013) (pa021 h015) (pa201 h234) (pa102 h245) (pa210 h124) (pa102 h345) (pa210 h134) (pa120 h145) h235 (pa120 h123) (pa120 h125) (pa120 h135)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h245 h056 h256 h045 h456 h025)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,4,2,5,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case529 (x := x ∘ e) (pa201 h026) (pa201 h016) (pa210 h246) (pa210 h346) (pa210 h146) (pa201 h256) (pa201 h236) (pa210 h126) (pa210 h356) h045 (pa021 h034) (pa021 h014) h025 (pa021 h012) (pa021 h035) (pa021 h015) (pa021 h013) (pa102 h245) (pa201 h234) (pa210 h124) (pa120 h345) (pa120 h145) (pa210 h134) (pa021 h235) (pa120 h125) (pa210 h135)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h245 h056 h256 h045 h456 h025)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h234 h045 h245 h034 h345 h024)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h234 h046 h246 h034 h346 h024)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h235 h056 h256 h035 h356 h025)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,4,5,2,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case419 (x := x ∘ e) (hg.comp e) (pa201 h046) (pa201 h026) (pa201 h036) (pa201 h016) (pa201 h456) (pa210 h246) (pa210 h346) (pa210 h146) (pa210 h256) (pa210 h156) (pa201 h236) (pa210 h126) (pa210 h136) h045 (pa021 h024) (pa021 h034) (pa021 h014) (pa021 h025) h023 (pa021 h012) (pa021 h013) (pa120 h245) (pa120 h345) (pa120 h145) (pa201 h234) (pa210 h124) (pa210 h134) (pa201 h235) (pa210 h125) (pa210 h135) (pa120 h123)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,5,4,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case277 (x := x ∘ e) (hg.comp e) (pa021 h156) (pa021 h146) (pa021 h136) (pa021 h126) (pa120 h016) (pa021 h145) (pa021 h135) (pa021 h125) (pa120 h015) (pa021 h134) (pa021 h124) (pa120 h014) (pa120 h013) (pa120 h012) (pa210 h456) (pa210 h256) (pa210 h056) (pa210 h346) (pa210 h246) (pa210 h046) (pa210 h236) (pa210 h026) (pa210 h345) (pa210 h245) (pa210 h045) (pa210 h235) (pa210 h025) (pa210 h234) (pa210 h034) (pa210 h024) (pa210 h023)).trans (count_comp_le x e)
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
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,5,4,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case275 (x := x ∘ e) (pa021 h145) (pa021 h135) (pa021 h134) (pa021 h124) (pa120 h013) (pa210 h356) (pa210 h346) (pa210 h246) (pa210 h046) (pa210 h236) (pa210 h345) (pa210 h245) (pa210 h235) (pa210 h035) (pa210 h234) (pa210 h034) (pa210 h024)).trans (count_comp_le x e)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h234 h036 h236 h034 h346 h023)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h235 h036 h236 h035 h356 h023)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h245 h046 h246 h045 h456 h024)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,5,4,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case271 (x := x ∘ e) (pa021 h146) (pa021 h145) (pa021 h135) (pa021 h134) (pa021 h124) (pa120 h014) (pa120 h013) (pa210 h356) (pa210 h346) (pa210 h046) (pa210 h236) (pa210 h345) (pa210 h245) (pa210 h235) (pa210 h035) (pa210 h234) (pa210 h034)).trans (count_comp_le x e)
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
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,4,5,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case442 (x := x ∘ e) (pa201 h046) (pa201 h016) (pa210 h346) (pa210 h146) (pa210 h356) (pa210 h256) (pa210 h236) (pa021 h034) (pa021 h014) (pa021 h035) (pa021 h025) (pa021 h023) (pa021 h013) (pa120 h345) (pa120 h245) (pa120 h145) (pa210 h234) (pa210 h134) (pa210 h124) (pa210 h235) (pa210 h135) (pa210 h125)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,5,4,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case270 (x := x ∘ e) (pa021 h156) (pa021 h146) (pa021 h126) (pa120 h016) (pa021 h145) (pa021 h135) (pa021 h125) (pa120 h015) (pa021 h134) (pa021 h124) (pa120 h014) (pa120 h013) (pa120 h012) (pa210 h356) (pa210 h256) (pa210 h056) (pa210 h346) (pa210 h046) (pa210 h236) (pa210 h026) (pa210 h345) (pa210 h245) (pa210 h235) (pa210 h035) (pa210 h025) (pa210 h234) (pa210 h034)).trans (count_comp_le x e)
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
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,3,4,5,1] : Fin 7 → Fin 7) (by decide)
                            exact (case271 (x := x ∘ e) (pa201 h036) (pa201 h236) (pa201 h246) (pa201 h346) (pa201 h356) (pa210 h136) (pa210 h146) h024 h034 (pa021 h013) h045 h234 h235 h245 (pa120 h124) h345 (pa120 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h245 h046 h246 h045 h456 h024)
                        · exact False.elim (impossible013false h235 h036 h236 h035 h356 h023)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,4,3,5,1] : Fin 7 → Fin 7) (by decide)
                            exact (case292 (x := x ∘ e) (pa201 h036) (pa201 h246) (pa201 h236) (pa210 h346) (pa210 h146) (pa201 h356) (pa210 h136) (pa021 h034) h045 (pa021 h014) (pa021 h013) (pa021 h234) (pa120 h124) h235 (pa102 h345) (pa210 h134) (pa120 h145)).trans (count_comp_le x e)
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
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,4,2,3,5,1] : Fin 7 → Fin 7) (by decide)
                            exact (case582 (x := x ∘ e) (pa201 h026) (pa201 h036) (pa210 h246) (pa210 h346) (pa210 h146) (pa201 h236) (pa201 h256) (pa210 h126) (pa201 h356) (pa210 h136) (pa021 h034) h045 (pa021 h014) h023 (pa021 h013) (pa021 h015) (pa201 h234) (pa210 h124) (pa102 h345) (pa210 h134) (pa120 h145) h235).trans (count_comp_le x e)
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
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,4,3,2,5,1] : Fin 7 → Fin 7) (by decide)
                            exact (case596 (x := x ∘ e) (hg.comp e) (pa201 h046) (pa201 h036) (pa201 h026) (pa201 h056) (pa210 h346) (pa210 h246) (pa201 h456) (pa210 h146) (pa210 h236) (pa201 h356) (pa210 h136) (pa201 h256) (pa210 h126) (pa210 h156) (pa021 h034) (pa021 h024) h045 (pa021 h014) (pa021 h023) h035 (pa021 h013) h025 (pa021 h015) (pa210 h234) (pa102 h345) (pa210 h134) (pa210 h124) (pa120 h145) (pa102 h235) (pa210 h123) (pa120 h135) (pa120 h125)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h245 h056 h256 h045 h456 h025)
                        · exact False.elim (impossible023false h235 h056 h256 h035 h356 h025)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h234 h035 h235 h034 h345 h023)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h234 h036 h236 h034 h346 h023)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,4,3,5,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case545 (x := x ∘ e) (pa201 h036) (pa201 h026) (pa210 h346) (pa210 h146) (pa201 h356) (pa210 h236) (pa210 h136) (pa210 h256) h045 (pa021 h014) h035 (pa021 h023) (pa021 h013) (pa021 h015) (pa102 h345) (pa210 h234) (pa210 h134) (pa120 h145) (pa210 h124) (pa120 h235) (pa120 h135)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h345 h056 h356 h045 h456 h035)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,4,5,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case441 (x := x ∘ e) (hg.comp e) (pa201 h046) (pa201 h056) (pa201 h036) (pa201 h026) (pa201 h016) (pa210 h346) (pa210 h146) (pa210 h356) (pa210 h156) (pa210 h236) (pa210 h136) (pa210 h126) (pa021 h034) (pa021 h014) (pa021 h035) (pa021 h023) (pa021 h013) (pa021 h012) (pa120 h345) (pa120 h245) (pa120 h145) (pa210 h234) (pa210 h134) (pa210 h124) (pa210 h235) (pa210 h135) (pa210 h125) (pa210 h123)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,5,4,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case269 (x := x ∘ e) (hg.comp e) (pa021 h156) (pa021 h146) (pa021 h136) (pa021 h126) (pa120 h016) (pa021 h145) (pa021 h135) (pa021 h125) (pa120 h015) (pa021 h134) (pa021 h124) (pa120 h014) (pa021 h123) (pa120 h013) (pa120 h012) (pa210 h456) (pa210 h356) (pa210 h256) (pa210 h056) (pa210 h346) (pa210 h246) (pa210 h046) (pa210 h236) (pa210 h036) (pa210 h026) (pa210 h345) (pa210 h045) (pa210 h235) (pa210 h035) (pa210 h025) (pa210 h234) (pa210 h034) (pa210 h024) (pa210 h023)).trans (count_comp_le x e)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,3,4,5,1] : Fin 7 → Fin 7) (by decide)
                            exact (case272 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h036) (pa201 h046) (pa201 h056) (pa201 h016) (pa201 h236) (pa201 h246) (pa201 h256) (pa210 h126) (pa201 h346) (pa201 h356) (pa210 h136) (pa201 h456) (pa210 h146) (pa210 h156) h023 h024 h025 (pa021 h012) h034 h035 (pa021 h013) h045 (pa021 h014) (pa021 h015) h234 h235 (pa120 h123) h245 (pa120 h124) h345 (pa120 h134) (pa120 h135) (pa120 h145)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,3,5,4,1] : Fin 7 → Fin 7) (by decide)
                            exact (case278 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h036) (pa201 h056) (pa201 h046) (pa201 h016) (pa201 h236) (pa201 h256) (pa210 h126) (pa201 h356) (pa201 h346) (pa210 h136) (pa210 h156) (pa210 h146) h023 h025 h024 (pa021 h012) h035 h034 (pa021 h013) (pa021 h045) (pa021 h015) (pa021 h014) h235 h234 (pa120 h123) (pa021 h245) (pa021 h345) (pa120 h135) (pa120 h134) (pa210 h145)).trans (count_comp_le x e)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h345 h056 h356 h045 h456 h035)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,5,3,4,1] : Fin 7 → Fin 7) (by decide)
                            exact (case297 (x := x ∘ e) (pa201 h036) (pa201 h046) (pa201 h256) (pa201 h236) (pa210 h126) (pa210 h356) (pa201 h346) (pa210 h136) h024 (pa021 h035) (pa021 h045) (pa021 h015) h034 (pa021 h013) (pa021 h014) (pa021 h235) h234 (pa120 h123) (pa201 h345) (pa210 h135) (pa210 h145)).trans (count_comp_le x e)
                      · exact False.elim (impossible013false h234 h036 h236 h034 h346 h023)
                    · exact False.elim (impossible013false h234 h035 h235 h034 h345 h023)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h235 h056 h256 h035 h356 h025)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h245 h056 h256 h045 h456 h025)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,5,4,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case303 (x := x ∘ e) (hg.comp e) (pa021 h156) (pa021 h146) (pa021 h136) (pa021 h126) (pa021 h145) (pa021 h135) (pa021 h125) (pa120 h015) (pa021 h134) (pa120 h014) (pa021 h123) (pa120 h013) (pa210 h456) (pa210 h356) (pa210 h256) (pa210 h056) (pa210 h346) (pa210 h246) (pa210 h046) (pa210 h236) (pa210 h036) (pa210 h026) (pa210 h345) (pa210 h045) (pa210 h235) (pa210 h035) (pa210 h025) (pa210 h234) (pa210 h034) (pa210 h024) (pa210 h023)).trans (count_comp_le x e)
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
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,5,4,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case299 (x := x ∘ e) (pa021 h136) (pa021 h126) (pa021 h145) (pa120 h015) (pa021 h134) (pa120 h014) (pa021 h123) (pa120 h013) (pa210 h356) (pa210 h256) (pa210 h346) (pa210 h246) (pa210 h046) (pa210 h236) (pa210 h036) (pa210 h026) (pa210 h345) (pa210 h045) (pa210 h235) (pa210 h234) (pa210 h034) (pa210 h024)).trans (count_comp_le x e)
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
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,5,4,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case293 (x := x ∘ e) (pa021 h136) (pa021 h145) (pa021 h134) (pa120 h014) (pa120 h013) (pa210 h356) (pa210 h346) (pa210 h246) (pa210 h046) (pa210 h236) (pa210 h036) (pa210 h345) (pa210 h045) (pa210 h235) (pa210 h234) (pa210 h034) (pa210 h024)).trans (count_comp_le x e)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h235 h036 h236 h035 h356 h023)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h245 h046 h246 h045 h456 h024)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,5,4,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case274 (x := x ∘ e) (pa021 h136) (pa021 h145) (pa021 h134) (pa021 h124) (pa120 h013) (pa210 h356) (pa210 h346) (pa210 h246) (pa210 h046) (pa210 h236) (pa210 h036) (pa210 h345) (pa210 h245) (pa210 h235) (pa210 h234) (pa210 h034) (pa210 h024)).trans (count_comp_le x e)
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
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,3,4,5,1] : Fin 7 → Fin 7) (by decide)
                            exact (case273 (x := x ∘ e) (pa201 h026) (pa201 h056) (pa201 h016) (pa201 h236) (pa201 h256) (pa210 h126) (pa201 h346) (pa201 h356) (pa210 h146) (pa210 h156) (pa021 h012) h034 h035 (pa021 h013) h045 (pa021 h015) h234 h235 (pa120 h123) h245 (pa120 h125) h345 (pa120 h134) (pa120 h135)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,3,5,4,1] : Fin 7 → Fin 7) (by decide)
                            exact (case280 (x := x ∘ e) (pa201 h026) (pa201 h056) (pa201 h016) (pa201 h236) (pa201 h256) (pa210 h126) (pa201 h356) (pa201 h346) (pa210 h156) (pa210 h146) (pa021 h012) h035 h034 (pa021 h013) (pa021 h045) (pa021 h015) h235 h234 (pa120 h123) (pa021 h245) (pa120 h125) (pa021 h345) (pa120 h135) (pa120 h134)).trans (count_comp_le x e)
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
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,3,4,5,1] : Fin 7 → Fin 7) (by decide)
                            exact (case274 (x := x ∘ e) (pa201 h046) (pa201 h236) (pa201 h346) (pa201 h356) (pa210 h146) h024 h034 h035 (pa021 h013) h045 (pa021 h014) h234 h235 h245 h345 (pa120 h134) (pa120 h135)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h245 h046 h246 h045 h456 h024)
                        · exact False.elim (impossible013false h235 h036 h236 h035 h356 h023)
                      · exact False.elim (impossible013false h234 h036 h236 h034 h346 h023)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,3,4,5,1] : Fin 7 → Fin 7) (by decide)
                            exact (case275 (x := x ∘ e) (pa201 h236) (pa201 h246) (pa201 h346) (pa201 h356) (pa210 h146) h024 h034 h035 (pa021 h013) h045 h234 h235 h245 (pa120 h124) h345 (pa120 h134) (pa120 h135)).trans (count_comp_le x e)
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
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,3,2,4,5,1] : Fin 7 → Fin 7) (by decide)
                            exact (case499 (x := x ∘ e) (hg.comp e) (pa201 h036) (pa201 h026) (pa201 h046) (pa201 h056) (pa201 h016) (pa210 h236) (pa201 h346) (pa201 h356) (pa210 h136) (pa201 h246) (pa201 h256) (pa210 h126) (pa201 h456) (pa210 h146) (pa210 h156) h034 h035 (pa021 h013) h024 h025 (pa021 h012) h045 (pa021 h014) (pa021 h015) (pa102 h234) (pa102 h235) (pa210 h123) h345 (pa120 h134) (pa120 h135) h245 (pa120 h124) (pa120 h125) (pa120 h145)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,5,4,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case424 (x := x ∘ e) (hg.comp e) (pa021 h156) (pa021 h136) (pa021 h126) (pa120 h016) (pa021 h145) (pa021 h135) (pa021 h125) (pa120 h015) (pa021 h134) (pa120 h014) (pa021 h123) (pa120 h013) (pa120 h012) (pa210 h456) (pa210 h356) (pa210 h256) (pa210 h056) (pa210 h346) (pa210 h246) (pa210 h046) (pa210 h236) (pa210 h036) (pa210 h026) (pa210 h345) (pa210 h245) (pa210 h045) (pa210 h235) (pa210 h035) (pa210 h025) (pa210 h234) (pa210 h034) (pa210 h024) (pa210 h023)).trans (count_comp_le x e)
                        · exact False.elim (impossible023false h235 h056 h256 h035 h356 h025)
                      · exact False.elim (impossible023false h234 h046 h246 h034 h346 h024)
                    · exact False.elim (impossible023false h234 h045 h245 h034 h345 h024)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h245 h056 h256 h045 h456 h025)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,3,5,2,4,1] : Fin 7 → Fin 7) (by decide)
                            exact (case394 (x := x ∘ e) (pa201 h026) (pa201 h046) (pa201 h016) (pa201 h356) (pa210 h236) (pa201 h346) (pa210 h256) (pa201 h246) (pa210 h126) h035 h034 (pa021 h013) (pa021 h025) (pa021 h045) (pa021 h015) h024 (pa021 h012) (pa021 h014) (pa120 h235) (pa021 h345) (pa120 h135) (pa102 h234) (pa120 h134) (pa201 h245) (pa210 h125) (pa210 h145)).trans (count_comp_le x e)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h245 h056 h256 h045 h456 h025)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,5,4,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case296 (x := x ∘ e) (hg.comp e) (pa021 h156) (pa021 h146) (pa021 h136) (pa021 h126) (pa120 h016) (pa021 h145) (pa021 h135) (pa021 h125) (pa120 h015) (pa021 h134) (pa120 h014) (pa021 h123) (pa120 h013) (pa120 h012) (pa210 h456) (pa210 h356) (pa210 h256) (pa210 h056) (pa210 h346) (pa210 h246) (pa210 h046) (pa210 h236) (pa210 h036) (pa210 h026) (pa210 h345) (pa210 h245) (pa210 h045) (pa210 h235) (pa210 h035) (pa210 h025) (pa210 h234) (pa210 h034) (pa210 h024) (pa210 h023)).trans (count_comp_le x e)
                      · exact False.elim (impossible023false h234 h046 h246 h034 h346 h024)
                    · exact False.elim (impossible023false h234 h045 h245 h034 h345 h024)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h245 h026 h246 h025 h256 h024)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h245 h046 h246 h045 h456 h024)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,3,5,4,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case348 (x := x ∘ e) (pa201 h046) (pa201 h356) (pa201 h346) (pa210 h236) (pa210 h256) (pa210 h246) h034 (pa021 h013) (pa021 h045) (pa021 h025) (pa021 h024) (pa021 h014) (pa021 h345) (pa120 h235) (pa120 h234) (pa120 h134) (pa210 h245) (pa210 h145) (pa210 h125)).trans (count_comp_le x e)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h245 h046 h246 h045 h456 h024)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,5,4,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case291 (x := x ∘ e) (hg.comp e) (pa021 h156) (pa021 h146) (pa021 h126) (pa120 h016) (pa021 h145) (pa021 h135) (pa021 h125) (pa120 h015) (pa021 h134) (pa120 h014) (pa021 h123) (pa120 h013) (pa120 h012) (pa210 h456) (pa210 h356) (pa210 h256) (pa210 h056) (pa210 h346) (pa210 h246) (pa210 h046) (pa210 h036) (pa210 h345) (pa210 h245) (pa210 h045) (pa210 h235) (pa210 h035) (pa210 h025) (pa210 h234) (pa210 h034) (pa210 h024) (pa210 h023)).trans (count_comp_le x e)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible012true h345 h036 h346 h035 h356 h034)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h245 h046 h246 h045 h456 h024)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,5,4,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case273 (x := x ∘ e) (pa021 h156) (pa021 h126) (pa120 h016) (pa021 h145) (pa021 h125) (pa120 h015) (pa021 h134) (pa021 h124) (pa120 h013) (pa120 h012) (pa210 h056) (pa210 h346) (pa210 h246) (pa210 h046) (pa210 h236) (pa210 h026) (pa210 h345) (pa210 h245) (pa210 h045) (pa210 h235) (pa210 h025) (pa210 h234) (pa210 h034) (pa210 h024)).trans (count_comp_le x e)
                    · exact False.elim (impossible023false h234 h045 h245 h034 h345 h024)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,3,2,4,5,1] : Fin 7 → Fin 7) (by decide)
                            exact (case500 (x := x ∘ e) (hg.comp e) (pa201 h036) (pa201 h026) (pa201 h046) (pa201 h056) (pa201 h016) (pa210 h236) (pa201 h346) (pa201 h356) (pa210 h136) (pa201 h246) (pa201 h256) (pa210 h126) (pa201 h456) (pa210 h146) (pa210 h156) h034 h035 (pa021 h013) h024 (pa021 h012) h045 (pa021 h014) (pa021 h015) (pa102 h234) (pa210 h123) h345 (pa120 h134) (pa120 h135) h245 (pa120 h125) (pa120 h145)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h245 h046 h246 h045 h456 h024)
                        · exact False.elim (impossible023false h235 h056 h256 h035 h356 h025)
                      · exact False.elim (impossible023false h234 h046 h246 h034 h346 h024)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,3,2,4,5,1] : Fin 7 → Fin 7) (by decide)
                            exact (case501 (x := x ∘ e) (pa201 h036) (pa201 h026) (pa201 h056) (pa201 h016) (pa210 h236) (pa201 h346) (pa201 h356) (pa210 h136) (pa201 h246) (pa201 h256) (pa210 h126) (pa210 h146) (pa210 h156) h034 h035 (pa021 h013) h024 (pa021 h012) h045 (pa021 h015) (pa102 h234) (pa102 h235) h345 (pa120 h134) (pa120 h135) h245 (pa120 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h245 h046 h246 h045 h456 h024)
                        · exact False.elim (impossible023false h235 h056 h256 h035 h356 h025)
                      · exact False.elim (impossible023false h234 h046 h246 h034 h346 h024)
                  · exact False.elim (impossible012false h245 h026 h246 h025 h256 h024)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,3,4,2,5,1] : Fin 7 → Fin 7) (by decide)
                            exact (case386 (x := x ∘ e) (pa201 h046) (pa201 h346) (pa210 h246) (pa210 h146) (pa021 h024) h045 (pa021 h014) (pa120 h234) h345 (pa120 h134) (pa102 h245) (pa120 h145)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h245 h056 h256 h045 h456 h025)
                        · exact False.elim (impossible023false h235 h056 h256 h035 h356 h025)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible012true h345 h036 h346 h035 h356 h034)
                        · exact False.elim (impossible023false h235 h056 h256 h035 h356 h025)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,3,4,2,5,1] : Fin 7 → Fin 7) (by decide)
                            exact (case389 (x := x ∘ e) (hg.comp e) (pa201 h036) (pa201 h056) (pa201 h016) (pa201 h346) (pa210 h236) (pa201 h356) (pa210 h136) (pa210 h246) (pa201 h456) (pa210 h146) (pa210 h126) h034 (pa021 h023) h035 (pa021 h013) (pa021 h024) h045 (pa021 h014) (pa021 h012) (pa021 h015) (pa120 h234) h345 (pa120 h134) (pa102 h235) (pa210 h123) (pa120 h135) (pa102 h245) (pa210 h124) (pa120 h145) (pa120 h125)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h245 h056 h256 h045 h456 h025)
                        · exact False.elim (impossible023false h235 h056 h256 h035 h356 h025)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,4,3,2,5,1] : Fin 7 → Fin 7) (by decide)
                            exact (case592 (x := x ∘ e) (hg.comp e) (pa201 h046) (pa201 h036) (pa201 h026) (pa201 h016) (pa210 h346) (pa210 h246) (pa201 h456) (pa210 h146) (pa210 h236) (pa201 h356) (pa210 h136) (pa201 h256) (pa210 h126) (pa021 h034) (pa021 h024) h045 (pa021 h014) (pa021 h023) h035 (pa021 h013) h025 (pa021 h012) (pa021 h015) (pa210 h234) (pa102 h345) (pa210 h134) (pa102 h245) (pa210 h124) (pa120 h145) (pa102 h235) (pa210 h123) (pa120 h135) (pa120 h125)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h245 h056 h256 h045 h456 h025)
                        · exact False.elim (impossible023false h235 h056 h256 h035 h356 h025)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,3,4,5,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case336 (x := x ∘ e) (pa201 h046) (pa201 h346) (pa210 h246) (pa210 h146) h045 (pa021 h024) (pa021 h014) h345 (pa120 h234) (pa120 h134) (pa120 h245) (pa120 h145)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,3,5,4,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case347 (x := x ∘ e) (pa201 h046) (pa201 h346) (pa210 h246) (pa210 h146) (pa021 h045) (pa021 h024) (pa021 h014) (pa021 h345) (pa120 h234) (pa120 h134) (pa210 h245) (pa210 h145)).trans (count_comp_le x e)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h345 h056 h356 h045 h456 h035)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,5,4,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case289 (x := x ∘ e) (pa021 h146) (pa021 h145) (pa021 h134) (pa120 h014) (pa210 h346) (pa210 h246) (pa210 h046) (pa210 h345) (pa210 h245) (pa210 h045) (pa210 h234) (pa210 h024)).trans (count_comp_le x e)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible012true h345 h036 h346 h035 h356 h034)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h345 h046 h346 h045 h456 h034)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,5,4,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case272 (x := x ∘ e) (hg.comp e) (pa021 h156) (pa021 h146) (pa021 h136) (pa021 h126) (pa120 h016) (pa021 h145) (pa021 h135) (pa021 h125) (pa120 h015) (pa021 h134) (pa021 h124) (pa120 h014) (pa021 h123) (pa120 h013) (pa120 h012) (pa210 h456) (pa210 h356) (pa210 h256) (pa210 h056) (pa210 h346) (pa210 h246) (pa210 h046) (pa210 h236) (pa210 h036) (pa210 h026) (pa210 h345) (pa210 h245) (pa210 h045) (pa210 h235) (pa210 h035) (pa210 h234) (pa210 h034) (pa210 h024) (pa210 h023)).trans (count_comp_le x e)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,3,4,5,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case340 (x := x ∘ e) (pa201 h346) (pa201 h356) (pa210 h236) (pa210 h246) (pa210 h146) (pa210 h256) h035 (pa021 h013) h045 (pa021 h024) (pa021 h014) (pa021 h015) h345 (pa120 h234) (pa120 h134) (pa120 h235) (pa120 h135) (pa120 h245) (pa120 h145) (pa210 h124)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h345 h046 h346 h045 h456 h034)
                        · exact False.elim (impossible012false h345 h036 h346 h035 h356 h034)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,4,3,5,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case539 (x := x ∘ e) (pa201 h026) (pa201 h016) (pa210 h346) (pa210 h246) (pa210 h146) (pa201 h356) (pa210 h236) (pa210 h136) (pa210 h256) h045 (pa021 h024) (pa021 h014) h035 (pa021 h023) (pa021 h013) (pa021 h025) (pa021 h015) (pa021 h012) (pa102 h345) (pa210 h234) (pa210 h134) (pa120 h245) (pa120 h145) (pa210 h124) (pa120 h235) (pa120 h135) (pa210 h125)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h345 h056 h356 h045 h456 h035)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,4,5,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case434 (x := x ∘ e) (hg.comp e) (pa201 h046) (pa201 h056) (pa201 h036) (pa201 h026) (pa201 h016) (pa201 h456) (pa210 h346) (pa210 h246) (pa210 h146) (pa210 h356) (pa210 h156) (pa210 h236) (pa210 h136) (pa210 h126) h045 (pa021 h034) (pa021 h024) (pa021 h014) (pa021 h035) (pa021 h025) (pa021 h023) (pa021 h013) (pa021 h012) (pa120 h345) (pa120 h245) (pa120 h145) (pa210 h234) (pa210 h134) (pa210 h124) (pa210 h235) (pa210 h135) (pa210 h125) (pa210 h123)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,5,4,3,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case268 (x := x ∘ e) (hg.comp e) (pa021 h156) (pa021 h146) (pa021 h136) (pa021 h126) (pa120 h016) (pa021 h145) (pa021 h135) (pa021 h125) (pa120 h015) (pa021 h134) (pa021 h124) (pa120 h014) (pa021 h123) (pa120 h013) (pa120 h012) (pa210 h456) (pa210 h356) (pa210 h256) (pa210 h056) (pa210 h346) (pa210 h246) (pa210 h046) (pa210 h236) (pa210 h036) (pa210 h026) (pa210 h345) (pa210 h245) (pa210 h045) (pa210 h235) (pa210 h035) (pa210 h025) (pa210 h234) (pa210 h034) (pa210 h024) (pa210 h023)).trans (count_comp_le x e)

end SierksmaSevenPoints.Cases
