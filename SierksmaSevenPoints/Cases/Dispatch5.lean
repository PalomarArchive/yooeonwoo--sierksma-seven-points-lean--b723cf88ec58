module

public import SierksmaSevenPoints.Cases.Representatives
public import SierksmaSevenPoints.Cases.Impossible

@[expose] public section

namespace SierksmaSevenPoints.Cases

set_option maxHeartbeats 800000 in
theorem nodennpnnpp {x : Fin 7 → Point} (hg : Generic x) (hr : RadialOrder x)
    (h123 : Sgn false (area (x 1) (x 2) (x 3)))
    (h124 : Sgn false (area (x 1) (x 2) (x 4)))
    (h125 : Sgn true (area (x 1) (x 2) (x 5)))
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
      · exact False.elim (impossible012true h125 h016 h126 h015 h156 h012)
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible013true h125 h026 h126 h025 h256 h012)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![4,6,5,0,2,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case477 (x := x ∘ e) (hg.comp e) (pa021 h456) (pa120 h046) (pa120 h246) (pa120 h346) (pa120 h146) (pa120 h045) (pa120 h245) (pa120 h345) (pa120 h145) (pa201 h024) (pa201 h034) (pa201 h014) (pa201 h234) (pa210 h124) (pa210 h134) (pa210 h056) (pa210 h256) (pa210 h356) (pa210 h156) (pa201 h026) (pa201 h036) (pa201 h016) (pa201 h236) (pa210 h126) (pa210 h136) (pa201 h025) (pa201 h035) (pa201 h015) (pa201 h235) (pa210 h125) (pa210 h135) h023 (pa021 h012) (pa021 h013) (pa120 h123)).trans (count_comp_le x e)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible013false h124 h025 h125 h024 h245 h012)
            · exact False.elim (impossible023false h123 h036 h136 h023 h236 h013)
          · exact False.elim (impossible013false h123 h025 h125 h023 h235 h012)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible013true h125 h026 h126 h025 h256 h012)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![4,6,5,0,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case491 (x := x ∘ e) (hg.comp e) (pa021 h456) (pa120 h046) (pa120 h346) (pa120 h246) (pa120 h146) (pa120 h045) (pa120 h345) (pa120 h245) (pa120 h145) (pa201 h034) (pa201 h024) (pa201 h014) (pa210 h234) (pa210 h134) (pa210 h056) (pa210 h356) (pa210 h256) (pa210 h156) (pa201 h036) (pa201 h026) (pa201 h016) (pa210 h236) (pa210 h136) (pa210 h126) (pa201 h035) (pa201 h025) (pa201 h015) (pa210 h235) (pa210 h135) (pa210 h125) (pa021 h023) (pa021 h013) (pa021 h012) (pa210 h123)).trans (count_comp_le x e)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible013false h124 h025 h125 h024 h245 h012)
            · exact False.elim (impossible023false h123 h036 h136 h023 h236 h013)
          · exact False.elim (impossible013false h123 h025 h125 h023 h235 h012)
    · exact False.elim (impossible012false h134 h016 h136 h014 h146 h013)
  · exact False.elim (impossible012false h124 h015 h125 h014 h145 h012)

set_option maxHeartbeats 800000 in
theorem nodennpnnpn {x : Fin 7 → Point} (hg : Generic x) (hr : RadialOrder x)
    (h123 : Sgn false (area (x 1) (x 2) (x 3)))
    (h124 : Sgn false (area (x 1) (x 2) (x 4)))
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
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · exact False.elim (impossible012true h125 h016 h126 h015 h156 h012)
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible013true h125 h026 h126 h025 h256 h012)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,4,6,3,2,5,0] : Fin 7 → Fin 7) (by decide)
                            exact (case259 (x := x ∘ e) (hg.comp e) h146 (pa021 h134) (pa021 h124) h145 (pa021 h136) (pa021 h126) (pa021 h156) (pa120 h016) (pa021 h123) h135 (pa120 h013) h125 (pa120 h015) (pa120 h346) (pa120 h246) (pa021 h456) (pa120 h046) (pa210 h234) (pa102 h345) (pa210 h034) (pa102 h245) (pa210 h024) (pa120 h045) (pa210 h236) (pa201 h356) (pa210 h036) (pa201 h256) (pa210 h026) (pa210 h056) (pa102 h235) (pa210 h023) (pa120 h035)).trans (count_comp_le x e)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible013false h124 h025 h125 h024 h245 h012)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible012true h234 h026 h236 h024 h246 h023)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible013false h124 h025 h125 h024 h245 h012)
          · exact False.elim (impossible013false h123 h025 h125 h023 h235 h012)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible013true h125 h026 h126 h025 h256 h012)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,4,6,3,2,5,0] : Fin 7 → Fin 7) (by decide)
                            exact (case165 (x := x ∘ e) (hg.comp e) (pa021 h134) h145 (pa120 h014) (pa021 h136) (pa021 h126) (pa021 h156) (pa021 h123) h135 (pa120 h013) h125 (pa120 h346) (pa120 h246) (pa021 h456) (pa120 h046) (pa210 h234) (pa102 h345) (pa210 h034) (pa102 h245) (pa210 h024) (pa120 h045) (pa210 h236) (pa201 h356) (pa210 h036) (pa201 h256) (pa210 h026) (pa210 h056) (pa102 h235) (pa210 h023) (pa120 h035) (pa120 h025)).trans (count_comp_le x e)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible013false h124 h025 h125 h024 h245 h012)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible013true h125 h026 h126 h025 h256 h012)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,4,6,3,2,5,0] : Fin 7 → Fin 7) (by decide)
                            exact (case163 (x := x ∘ e) (pa021 h134) (pa021 h136) h135 (pa120 h013) (pa210 h234) (pa102 h345) (pa210 h034) (pa210 h236) (pa201 h356) (pa210 h036) (pa102 h235) (pa210 h023)).trans (count_comp_le x e)
                      · exact False.elim (impossible023false h134 h046 h146 h034 h346 h014)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible013false h124 h025 h125 h024 h245 h012)
          · exact False.elim (impossible013false h123 h025 h125 h023 h235 h012)
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · exact False.elim (impossible012true h125 h016 h126 h015 h156 h012)
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible013true h125 h026 h126 h025 h256 h012)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case592 hg h012 h013 h014 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,4,3,2,5,0] : Fin 7 → Fin 7) (by decide)
                            exact (case445 (x := x ∘ e) (hg.comp e) (pa021 h146) (pa021 h136) (pa021 h126) (pa021 h156) (pa120 h016) (pa021 h134) (pa021 h124) h145 (pa120 h014) (pa021 h123) h135 (pa120 h013) h125 (pa210 h346) (pa210 h246) (pa201 h456) (pa210 h046) (pa210 h236) (pa201 h356) (pa210 h036) (pa201 h256) (pa210 h026) (pa210 h234) (pa102 h345) (pa210 h034) (pa102 h245) (pa210 h024) (pa102 h235) (pa210 h023) (pa120 h035) (pa120 h025)).trans (count_comp_le x e)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible013true h125 h026 h126 h025 h256 h012)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h234 h046 h246 h034 h346 h024)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,4,3,2,5,0] : Fin 7 → Fin 7) (by decide)
                            exact (case349 (x := x ∘ e) (pa021 h126) (pa021 h156) (pa021 h134) (pa021 h124) h145 (pa120 h014) h135 (pa120 h013) h125 (pa210 h246) (pa210 h046) (pa210 h236) (pa201 h356) (pa210 h036) (pa201 h256) (pa210 h026) (pa210 h234) (pa102 h345) (pa210 h034) (pa102 h245) (pa210 h024) (pa120 h045) (pa102 h235) (pa210 h023) (pa120 h035)).trans (count_comp_le x e)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
              · exact False.elim (impossible013false h124 h025 h125 h024 h245 h012)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible012true h234 h026 h236 h024 h246 h023)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible013true h125 h026 h126 h025 h256 h012)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h234 h036 h236 h034 h346 h023)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,4,3,2,5,0] : Fin 7 → Fin 7) (by decide)
                            exact (case340 (x := x ∘ e) (pa021 h134) (pa021 h124) h145 h135 (pa120 h013) h125 (pa210 h246) (pa210 h046) (pa210 h236) (pa201 h356) (pa210 h036) (pa210 h026) (pa210 h234) (pa102 h345) (pa210 h034) (pa102 h245) (pa210 h024) (pa102 h235) (pa210 h023) (pa120 h035)).trans (count_comp_le x e)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
              · exact False.elim (impossible013false h124 h025 h125 h024 h245 h012)
          · exact False.elim (impossible013false h123 h025 h125 h023 h235 h012)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible013true h125 h026 h126 h025 h256 h012)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case596 hg h012 h013 h014 h015 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h156 h234 h235 h236 h246 h256 h345 h346 h356 h456
                      · exact False.elim (impossible013false h234 h036 h236 h034 h346 h023)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                · exact False.elim (impossible012false h234 h026 h236 h024 h246 h023)
              · exact False.elim (impossible013false h124 h025 h125 h024 h245 h012)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible013true h125 h026 h126 h025 h256 h012)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case597 h013 h023 h034 h036 h134 h135 h136 h234 h235 h236 h345 h356
                      · exact False.elim (impossible023false h234 h046 h246 h034 h346 h024)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible013true h125 h026 h126 h025 h256 h012)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,4,3,2,5,0] : Fin 7 → Fin 7) (by decide)
                            exact (case546 (x := x ∘ e) (pa021 h136) (pa021 h134) h135 (pa120 h013) (pa210 h236) (pa201 h356) (pa210 h036) (pa210 h234) (pa102 h345) (pa210 h034) (pa102 h235) (pa210 h023)).trans (count_comp_le x e)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,4,3,2,5,0] : Fin 7 → Fin 7) (by decide)
                            exact (case336 (x := x ∘ e) (pa021 h136) (pa021 h134) h135 (pa120 h013) (pa210 h236) (pa201 h356) (pa210 h036) (pa210 h234) (pa102 h345) (pa210 h034) (pa102 h235) (pa210 h023)).trans (count_comp_le x e)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
              · exact False.elim (impossible013false h124 h025 h125 h024 h245 h012)
          · exact False.elim (impossible013false h123 h025 h125 h023 h235 h012)
  · exact False.elim (impossible012false h124 h015 h125 h014 h145 h012)

set_option maxHeartbeats 800000 in
theorem nodennnpppp {x : Fin 7 → Point} (hg : Generic x) (hr : RadialOrder x)
    (h123 : Sgn false (area (x 1) (x 2) (x 3)))
    (h124 : Sgn false (area (x 1) (x 2) (x 4)))
    (h125 : Sgn false (area (x 1) (x 2) (x 5)))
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
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![3,4,5,6,0,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case2 (x := x ∘ e) (hg.comp e) h346 (pa120 h034) (pa120 h234) (pa120 h134) h356 (pa120 h035) (pa120 h235) (pa120 h135) (pa120 h036) (pa120 h236) (pa120 h136) (pa201 h023) (pa201 h013) (pa210 h123) (pa120 h045) (pa120 h245) (pa120 h145) (pa120 h046) (pa120 h246) (pa120 h146) (pa201 h024) (pa201 h014) (pa210 h124) (pa120 h056) (pa120 h256) (pa120 h156) (pa201 h025) (pa201 h015) (pa210 h125) (pa201 h026) (pa201 h016) (pa210 h126)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,5,4] : Fin 7 → Fin 7) (by decide)
                            exact (case76 (x := x ∘ e) (hg.comp e) (pa201 h016) (pa201 h026) (pa201 h036) (pa201 h056) (pa201 h046) (pa201 h126) (pa201 h136) (pa201 h156) (pa201 h146) (pa201 h236) (pa201 h256) (pa201 h246) (pa201 h356) (pa201 h346) (pa210 h456) h012 h013 h015 h014 h023 h025 h024 h035 h034 (pa021 h045) h123 h125 h124 h135 h134 (pa021 h145) h235 h234 (pa021 h245)).trans (count_comp_le x e)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h345 h056 h356 h045 h456 h035)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![3,4,6,5,0,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case44 (x := x ∘ e) (hg.comp e) h346 h345 (pa120 h034) (pa120 h134) (pa021 h356) (pa120 h036) (pa120 h236) (pa120 h136) (pa120 h035) (pa120 h235) (pa120 h135) (pa201 h023) (pa201 h013) (pa210 h123) (pa021 h456) (pa120 h046) (pa120 h045) (pa120 h245) (pa120 h145) (pa201 h024) (pa201 h014) (pa210 h124) (pa210 h156) (pa201 h026) (pa201 h016) (pa210 h126) (pa201 h025) (pa201 h015) (pa210 h125)).trans (count_comp_le x e)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible012true h345 h036 h346 h035 h356 h034)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h345 h046 h346 h045 h456 h034)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,5,4,3] : Fin 7 → Fin 7) (by decide)
                            exact (case131 (x := x ∘ e) (hg.comp e) (pa201 h016) (pa201 h026) (pa201 h056) (pa201 h046) (pa201 h036) (pa201 h126) (pa201 h156) (pa201 h136) (pa201 h256) (pa201 h236) (pa210 h456) (pa210 h356) (pa210 h346) h012 h015 h014 h013 h025 h024 h023 (pa021 h045) (pa021 h035) (pa021 h034) h125 h124 h123 (pa021 h145) (pa021 h135) (pa021 h134) (pa021 h245) (pa021 h235) (pa021 h234) (pa210 h345)).trans (count_comp_le x e)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case43 (x := x ∘ e) (hg.comp e) (pa201 h016) (pa201 h026) (pa201 h036) (pa201 h046) (pa201 h056) (pa201 h126) (pa201 h136) (pa201 h146) (pa201 h156) (pa201 h236) (pa201 h246) (pa201 h256) (pa201 h346) (pa201 h356) (pa201 h456) h012 h013 h014 h015 h023 h024 h025 h034 h035 h045 h123 h124 h125 h134 h135 h145 h234 h235 h245 h345).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h345 h046 h346 h045 h456 h034)
                        · exact False.elim (impossible012false h345 h036 h346 h035 h356 h034)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,4,3,5] : Fin 7 → Fin 7) (by decide)
                            exact (case107 (x := x ∘ e) (hg.comp e) (pa201 h016) (pa201 h046) (pa201 h036) (pa201 h056) (pa201 h126) (pa201 h146) (pa201 h156) (pa201 h236) (pa201 h256) (pa210 h346) (pa201 h356) h012 h014 h013 h015 h024 h023 h025 (pa021 h034) h045 h035 h124 h123 h125 (pa021 h134) h145 h135 (pa021 h234) h245 h235 (pa102 h345)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h345 h056 h356 h045 h456 h035)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,4,5,3] : Fin 7 → Fin 7) (by decide)
                            exact (case90 (x := x ∘ e) (hg.comp e) (pa201 h016) (pa201 h046) (pa201 h056) (pa201 h036) (pa201 h126) (pa201 h146) (pa201 h156) (pa201 h136) (pa201 h256) (pa201 h456) (pa210 h346) (pa210 h356) h012 h014 h015 h013 h024 h025 h023 h045 (pa021 h034) (pa021 h035) h124 h125 h123 h145 (pa021 h134) (pa021 h135) h245 (pa021 h234) (pa021 h235) (pa120 h345)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,5,4,3] : Fin 7 → Fin 7) (by decide)
                            exact (case130 (x := x ∘ e) (hg.comp e) (pa201 h016) (pa201 h026) (pa201 h056) (pa201 h046) (pa201 h036) (pa201 h126) (pa201 h156) (pa201 h136) (pa201 h256) (pa210 h456) (pa210 h356) (pa210 h346) h012 h015 h014 h013 h025 h024 h023 (pa021 h045) (pa021 h035) (pa021 h034) h125 h124 h123 (pa021 h145) (pa021 h135) (pa021 h134) (pa021 h245) (pa021 h235) (pa021 h234) (pa210 h345)).trans (count_comp_le x e)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
                · exact False.elim (impossible013false h124 h026 h126 h024 h246 h012)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · exact False.elim (impossible013false h123 h026 h126 h023 h236 h012)
          · exact False.elim (impossible023false h123 h035 h135 h023 h235 h013)
        · exact False.elim (impossible023false h123 h034 h134 h023 h234 h013)
      · exact False.elim (impossible012false h125 h016 h126 h015 h156 h012)
    · exact False.elim (impossible012false h124 h016 h126 h014 h146 h012)
  · rcases signs (hg.area_ne (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h146 | h146
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case44 (x := x ∘ e) (hg.comp e) (pa201 h016) (pa201 h026) (pa201 h036) (pa201 h056) (pa201 h126) (pa201 h136) (pa201 h146) (pa201 h156) (pa201 h236) (pa201 h246) (pa201 h256) (pa201 h346) (pa201 h356) (pa201 h456) h012 h013 h023 h024 h025 h034 h035 h045 h125 h134 h135 h145 h234 h235 h245).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible012false h345 h036 h346 h035 h356 h034)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,4,3,5] : Fin 7 → Fin 7) (by decide)
                            exact (case108 (x := x ∘ e) (pa201 h046) (pa201 h036) (pa201 h126) (pa201 h156) (pa201 h246) (pa201 h256) (pa210 h346) h014 h013 h024 h023 h025 (pa021 h034) h045 h035 h124 h125 (pa021 h134) h145 (pa021 h234) h245 h235).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,4,5,3] : Fin 7 → Fin 7) (by decide)
                            exact (case91 (x := x ∘ e) (pa201 h046) (pa201 h036) (pa201 h126) (pa201 h146) (pa201 h156) (pa201 h246) (pa201 h256) (pa201 h456) (pa210 h346) h014 h013 h024 h025 h023 h045 (pa021 h034) (pa021 h035) h124 h125 h145 h245 (pa021 h234) (pa021 h235)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
                · exact False.elim (impossible013false h124 h026 h126 h024 h246 h012)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case45 (x := x ∘ e) (hg.comp e) (pa201 h016) (pa201 h026) (pa201 h036) (pa201 h046) (pa201 h056) (pa201 h126) (pa201 h136) (pa201 h146) (pa201 h156) (pa201 h236) (pa201 h246) (pa201 h256) (pa201 h346) (pa201 h356) (pa201 h456) h012 h013 h014 h015 h023 h024 h025 h034 h035 h045 h124 h125 h134 h135 h145 h234 h235 h245).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible012false h345 h036 h346 h035 h356 h034)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,4,3,5] : Fin 7 → Fin 7) (by decide)
                            exact (case109 (x := x ∘ e) (hg.comp e) (pa201 h016) (pa201 h026) (pa201 h046) (pa201 h036) (pa201 h056) (pa201 h126) (pa201 h146) (pa201 h136) (pa201 h246) (pa210 h346) h012 h014 h013 h015 h024 h023 h025 (pa021 h034) h045 h035 h124 h125 (pa021 h134) h145 (pa021 h234) h245).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,4,5,3] : Fin 7 → Fin 7) (by decide)
                            exact (case92 (x := x ∘ e) (hg.comp e) (pa201 h016) (pa201 h026) (pa201 h046) (pa201 h056) (pa201 h036) (pa201 h126) (pa201 h146) (pa201 h136) (pa201 h246) (pa201 h456) (pa210 h346) (pa210 h356) h012 h014 h015 h013 h024 h025 h023 h045 (pa021 h034) (pa021 h035) h124 h125 h123 h145 (pa021 h134) (pa021 h135) h245 (pa021 h234) (pa021 h235) (pa120 h345)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
                · exact False.elim (impossible013false h124 h026 h126 h024 h246 h012)
            · exact False.elim (impossible013false h123 h026 h126 h023 h236 h012)
          · exact False.elim (impossible023false h123 h035 h135 h023 h235 h013)
        · exact False.elim (impossible023false h123 h034 h134 h023 h234 h013)
      · exact False.elim (impossible012false h125 h016 h126 h015 h156 h012)
    · exact False.elim (impossible012false h124 h016 h126 h014 h146 h012)

set_option maxHeartbeats 800000 in
theorem nodennnppnp {x : Fin 7 → Point} (hg : Generic x) (hr : RadialOrder x)
    (h123 : Sgn false (area (x 1) (x 2) (x 3)))
    (h124 : Sgn false (area (x 1) (x 2) (x 4)))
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
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case46 (x := x ∘ e) (hg.comp e) (pa201 h016) (pa201 h026) (pa201 h036) (pa201 h056) (pa201 h126) (pa201 h136) (pa201 h146) (pa201 h156) (pa201 h236) (pa201 h246) (pa201 h256) (pa201 h346) (pa201 h356) (pa201 h456) h012 h013 h015 h023 h024 h025 h034 h035 h045 h125 h134 h135 h145 h234 h235 h245).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,4,3,5] : Fin 7 → Fin 7) (by decide)
                            exact (case110 (x := x ∘ e) (pa201 h046) (pa201 h036) (pa201 h126) (pa201 h156) (pa201 h246) (pa201 h256) (pa210 h346) h014 h013 h024 h023 h025 (pa021 h034) h045 h035 h124 h125 (pa021 h134) h145 (pa021 h234) h245 h235).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
                · exact False.elim (impossible013false h124 h026 h126 h024 h246 h012)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible013true h134 h035 h135 h034 h345 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case47 (x := x ∘ e) (hg.comp e) (pa201 h016) (pa201 h026) (pa201 h036) (pa201 h046) (pa201 h056) (pa201 h126) (pa201 h136) (pa201 h146) (pa201 h156) (pa201 h236) (pa201 h246) (pa201 h256) (pa201 h346) (pa201 h356) h012 h013 h014 h015 h023 h024 h025 h034 h035 h045 h124 h125 h134 h135 h145 h234 h235 h245).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,4,3,5] : Fin 7 → Fin 7) (by decide)
                            exact (case111 (x := x ∘ e) (hg.comp e) (pa201 h016) (pa201 h026) (pa201 h046) (pa201 h036) (pa201 h056) (pa201 h126) (pa201 h146) (pa201 h136) (pa201 h246) (pa210 h346) h012 h014 h013 h015 h024 h023 h025 (pa021 h034) h045 h035 h124 h125 (pa021 h134) h145 h135 (pa021 h234) h245).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
                · exact False.elim (impossible013false h124 h026 h126 h024 h246 h012)
            · exact False.elim (impossible013false h123 h026 h126 h023 h236 h012)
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
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case48 (x := x ∘ e) (pa201 h016) (pa201 h026) (pa201 h036) (pa201 h126) (pa201 h136) (pa201 h146) (pa201 h156) (pa201 h236) (pa201 h246) (pa201 h256) (pa201 h346) h013 h014 h015 h023 h024 h025 h034 h035 h045 h124 h134 h135 h145 h234 h235 h245).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,4,3,5] : Fin 7 → Fin 7) (by decide)
                            exact (case112 (x := x ∘ e) (pa201 h036) (pa201 h126) (pa201 h146) (pa201 h246) (pa210 h346) h014 h013 h015 h024 h023 h025 (pa021 h034) h045 h035 h124 (pa021 h134) h145 h135 (pa021 h234) h245 h235).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
                · exact False.elim (impossible013false h124 h026 h126 h024 h246 h012)
            · exact False.elim (impossible013false h123 h026 h126 h023 h236 h012)
        · exact False.elim (impossible023false h123 h034 h134 h023 h234 h013)
      · exact False.elim (impossible012false h125 h016 h126 h015 h156 h012)
    · exact False.elim (impossible012false h124 h016 h126 h014 h146 h012)

set_option maxHeartbeats 800000 in
theorem nodennnpnpp {x : Fin 7 → Point} (hg : Generic x) (hr : RadialOrder x)
    (h123 : Sgn false (area (x 1) (x 2) (x 3)))
    (h124 : Sgn false (area (x 1) (x 2) (x 4)))
    (h125 : Sgn false (area (x 1) (x 2) (x 5)))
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
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case49 (x := x ∘ e) (hg.comp e) (pa201 h016) (pa201 h026) (pa201 h036) (pa201 h046) (pa201 h056) (pa201 h126) (pa201 h136) (pa201 h146) (pa201 h156) (pa201 h236) (pa201 h246) (pa201 h256) (pa201 h346) (pa201 h356) h013 h014 h015 h023 h024 h025 h034 h035 h045 h123 h124 h125 h134 h135 h145 h234 h235 h245).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,5,4] : Fin 7 → Fin 7) (by decide)
                            exact (case77 (x := x ∘ e) (hg.comp e) (pa201 h016) (pa201 h026) (pa201 h036) (pa201 h056) (pa201 h046) (pa201 h126) (pa201 h136) (pa201 h156) (pa201 h146) (pa201 h236) (pa201 h256) (pa201 h246) (pa201 h356) (pa201 h346) (pa210 h456) h012 h013 h015 h014 h023 h025 h024 h035 h034 (pa021 h045) h123 h125 h124 h135 h134 (pa021 h145) h235 h234 (pa021 h245)).trans (count_comp_le x e)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h345 h056 h356 h045 h456 h035)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,5,3,4] : Fin 7 → Fin 7) (by decide)
                            exact (case122 (x := x ∘ e) (hg.comp e) (pa201 h016) (pa201 h026) (pa201 h056) (pa201 h036) (pa201 h046) (pa201 h126) (pa201 h156) (pa201 h136) (pa201 h256) (pa201 h236) (pa210 h356) (pa210 h456) h012 h015 h013 h014 h025 h023 h024 (pa021 h035) (pa021 h045) h034 h125 h123 h124 (pa021 h135) (pa021 h145) h134 (pa021 h235) (pa021 h245) h234).trans (count_comp_le x e)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
                · exact False.elim (impossible013false h124 h026 h126 h024 h246 h012)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · exact False.elim (impossible013false h123 h026 h126 h023 h236 h012)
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
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case50 (x := x ∘ e) (hg.comp e) (pa201 h016) (pa201 h026) (pa201 h036) (pa201 h046) (pa201 h126) (pa201 h136) (pa201 h146) (pa201 h156) (pa201 h236) (pa201 h246) (pa201 h256) (pa201 h356) h012 h013 h014 h015 h023 h024 h025 h034 h035 h045 h123 h125 h134 h135 h145 h234 h235 h245).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,5,4] : Fin 7 → Fin 7) (by decide)
                            exact (case78 (x := x ∘ e) (hg.comp e) (pa201 h016) (pa201 h026) (pa201 h036) (pa201 h046) (pa201 h126) (pa201 h136) (pa201 h156) (pa201 h146) (pa201 h236) (pa201 h256) (pa201 h246) (pa201 h356) h012 h013 h015 h014 h023 h025 h024 h035 h034 (pa021 h045) h123 h125 h135 h134 (pa021 h145) h235 h234 (pa021 h245)).trans (count_comp_le x e)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h345 h056 h356 h045 h456 h035)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,5,3,4] : Fin 7 → Fin 7) (by decide)
                            exact (case123 (x := x ∘ e) (pa201 h036) (pa201 h046) (pa201 h126) (pa201 h156) (pa201 h136) (pa201 h256) (pa201 h236) (pa210 h356) h015 h013 h014 h025 h023 h024 (pa021 h035) (pa021 h045) h034 h125 h123 (pa021 h135) (pa021 h145) h134 (pa021 h235) (pa021 h245) h234).trans (count_comp_le x e)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible013false h134 h035 h135 h034 h345 h013)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
                · exact False.elim (impossible013false h124 h026 h126 h024 h246 h012)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · exact False.elim (impossible013false h123 h026 h126 h023 h236 h012)
          · exact False.elim (impossible023false h123 h035 h135 h023 h235 h013)
      · exact False.elim (impossible012false h125 h016 h126 h015 h156 h012)
    · exact False.elim (impossible012false h124 h016 h126 h014 h146 h012)
  · exact False.elim (impossible012false h134 h015 h135 h014 h145 h013)

set_option maxHeartbeats 800000 in
theorem nodennnpnnp {x : Fin 7 → Point} (hg : Generic x) (hr : RadialOrder x)
    (h123 : Sgn false (area (x 1) (x 2) (x 3)))
    (h124 : Sgn false (area (x 1) (x 2) (x 4)))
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
                            exact (case11 (x := x ∘ e) (hg.comp e) h456 (pa120 h045) (pa120 h245) (pa120 h046) (pa120 h246) (pa120 h346) (pa120 h146) (pa201 h024) (pa201 h034) (pa201 h014) (pa201 h234) (pa210 h124) (pa120 h256) (pa120 h356) (pa120 h156) (pa201 h025) (pa201 h035) (pa201 h015) (pa201 h235) (pa210 h125) (pa210 h135) (pa201 h036) (pa201 h236) (pa210 h126) (pa210 h136) h023 (pa021 h012) (pa021 h013)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,5,4] : Fin 7 → Fin 7) (by decide)
                            exact (case79 (x := x ∘ e) (hg.comp e) (pa201 h016) (pa201 h026) (pa201 h036) (pa201 h056) (pa201 h046) (pa201 h126) (pa201 h156) (pa201 h146) (pa201 h236) (pa201 h256) (pa201 h246) (pa201 h356) (pa201 h346) (pa210 h456) h012 h013 h015 h014 h023 h025 h024 h035 h034 (pa021 h045) h123 h125 h135 h134 (pa021 h145) h235 h234 (pa021 h245)).trans (count_comp_le x e)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
                · exact False.elim (impossible013false h124 h026 h126 h024 h246 h012)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · exact False.elim (impossible013false h123 h026 h126 h023 h236 h012)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · exact False.elim (impossible012true h234 h025 h235 h024 h245 h023)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · exact False.elim (impossible013false h123 h026 h126 h023 h236 h012)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case52 (x := x ∘ e) (hg.comp e) (pa201 h016) (pa201 h026) (pa201 h036) (pa201 h046) (pa201 h126) (pa201 h136) (pa201 h146) (pa201 h156) (pa201 h236) (pa201 h256) (pa201 h346) (pa201 h356) h012 h013 h014 h023 h024 h025 h034 h035 h045 h123 h134 h135 h234 h235 h245).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,5,4] : Fin 7 → Fin 7) (by decide)
                            exact (case80 (x := x ∘ e) (hg.comp e) (pa201 h016) (pa201 h026) (pa201 h036) (pa201 h046) (pa201 h126) (pa201 h136) (pa201 h156) (pa201 h146) (pa201 h236) (pa201 h256) (pa201 h356) (pa201 h346) h012 h013 h014 h023 h025 h024 h035 h034 h123 h125 h135 h134 h235 h234 (pa021 h245)).trans (count_comp_le x e)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
                · exact False.elim (impossible013false h124 h026 h126 h024 h246 h012)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · exact False.elim (impossible013false h123 h026 h126 h023 h236 h012)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![4,5,6,0,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case18 (x := x ∘ e) (pa120 h346) (pa201 h034) (pa210 h234) (pa210 h134) (pa120 h356) (pa201 h035) (pa210 h235) (pa210 h135) (pa210 h236) (pa210 h136) (pa021 h023) (pa021 h013)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,5,4] : Fin 7 → Fin 7) (by decide)
                            exact (case81 (x := x ∘ e) (pa201 h136) (pa201 h236) (pa201 h356) (pa201 h346) h013 h023 h035 h034 h135 h134 h235 h234).trans (count_comp_le x e)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible023false h134 h045 h145 h034 h345 h014)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
                · exact False.elim (impossible013false h124 h026 h126 h024 h246 h012)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · exact False.elim (impossible013false h123 h026 h126 h023 h236 h012)
      · exact False.elim (impossible012false h125 h016 h126 h015 h156 h012)
    · exact False.elim (impossible012false h124 h016 h126 h014 h146 h012)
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
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case54 (x := x ∘ e) (hg.comp e) (pa201 h016) (pa201 h036) (pa201 h056) (pa201 h126) (pa201 h136) (pa201 h146) (pa201 h156) (pa201 h236) (pa201 h246) (pa201 h256) (pa201 h346) (pa201 h356) (pa201 h456) h012 h013 h014 h015 h023 h024 h025 h034 h035 h045 h123 h124 h134 h135 h145 h234 h235 h245 h345).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case55 (x := x ∘ e) (hg.comp e) (pa201 h016) (pa201 h026) (pa201 h036) (pa201 h056) (pa201 h126) (pa201 h136) (pa201 h146) (pa201 h156) (pa201 h236) (pa201 h246) (pa201 h256) (pa201 h346) (pa201 h356) (pa201 h456) h012 h013 h014 h015 h023 h024 h025 h034 h035 h045 h134 h135 h145 h234 h235 h245).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
                · exact False.elim (impossible013false h124 h026 h126 h024 h246 h012)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h234 h045 h245 h034 h345 h024)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case56 (x := x ∘ e) (pa201 h016) (pa201 h036) (pa201 h046) (pa201 h126) (pa201 h146) (pa201 h156) (pa201 h236) (pa201 h246) (pa201 h256) (pa201 h346) (pa201 h356) h013 h014 h015 h023 h024 h025 h034 h035 h045 h134 h135 h234 h235 h245).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
                · exact False.elim (impossible013false h124 h026 h126 h024 h246 h012)
            · exact False.elim (impossible013false h123 h026 h126 h023 h236 h012)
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
                            exact (case57 (x := x ∘ e) (pa201 h016) (pa201 h036) (pa201 h126) (pa201 h136) (pa201 h146) (pa201 h156) (pa201 h236) (pa201 h246) (pa201 h346) (pa201 h356) h013 h015 h023 h024 h025 h034 h035 h045 h134 h135 h234 h235 h245).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
                · exact False.elim (impossible013false h124 h026 h126 h024 h246 h012)
            · exact False.elim (impossible013false h123 h026 h126 h023 h236 h012)
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case58 (x := x ∘ e) (hg.comp e) (pa201 h016) (pa201 h026) (pa201 h036) (pa201 h046) (pa201 h126) (pa201 h136) (pa201 h146) (pa201 h156) (pa201 h236) (pa201 h256) (pa201 h346) (pa201 h356) h012 h013 h014 h023 h024 h025 h034 h035 h045 h123 h134 h135 h234 h235 h245).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible013false h234 h035 h235 h034 h345 h023)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
                · exact False.elim (impossible013false h124 h026 h126 h024 h246 h012)
              · exact False.elim (impossible012false h234 h025 h235 h024 h245 h023)
            · exact False.elim (impossible013false h123 h026 h126 h023 h236 h012)
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case59 (x := x ∘ e) (pa201 h136) (pa201 h236) (pa201 h346) (pa201 h356) h013 h023 h034 h035 h134 h135 h234 h235).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · exact False.elim (impossible023false h234 h045 h245 h034 h345 h024)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
                · exact False.elim (impossible013false h124 h026 h126 h024 h246 h012)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case60 (x := x ∘ e) (pa201 h136) (pa201 h236) (pa201 h346) (pa201 h356) h013 h023 h034 h035 h134 h135 h234 h235).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,1,2,3,4,5] : Fin 7 → Fin 7) (by decide)
                            exact (case61 (x := x ∘ e) (pa201 h136) (pa201 h236) (pa201 h346) (pa201 h356) h013 h023 h034 h035 h134 h135 h234 h235).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible013false h135 h036 h136 h035 h356 h013)
                      · exact False.elim (impossible013false h134 h036 h136 h034 h346 h013)
                  · exact False.elim (impossible013false h125 h026 h126 h025 h256 h012)
                · exact False.elim (impossible013false h124 h026 h126 h024 h246 h012)
            · exact False.elim (impossible013false h123 h026 h126 h023 h236 h012)
      · exact False.elim (impossible012false h125 h016 h126 h015 h156 h012)
    · exact False.elim (impossible012false h124 h016 h126 h014 h146 h012)

set_option maxHeartbeats 800000 in
theorem nodennnnppp {x : Fin 7 → Point} (hg : Generic x) (hr : RadialOrder x)
    (h123 : Sgn false (area (x 1) (x 2) (x 3)))
    (h124 : Sgn false (area (x 1) (x 2) (x 4)))
    (h125 : Sgn false (area (x 1) (x 2) (x 5)))
    (h126 : Sgn false (area (x 1) (x 2) (x 6)))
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
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![3,4,5,6,0,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case1 (x := x ∘ e) (hg.comp e) h345 h346 (pa120 h034) (pa120 h234) (pa120 h134) h356 (pa120 h035) (pa120 h235) (pa120 h135) (pa120 h036) (pa120 h236) (pa120 h136) (pa201 h023) (pa201 h013) (pa210 h123) (pa120 h045) (pa120 h245) (pa120 h145) (pa120 h046) (pa120 h246) (pa120 h146) (pa201 h024) (pa201 h014) (pa210 h124) (pa120 h056) (pa120 h256) (pa120 h156) (pa201 h025) (pa201 h015) (pa210 h125) (pa201 h026) (pa201 h016) (pa210 h126)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,3,4,5,6,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case72 (x := x ∘ e) (hg.comp e) h134 h135 h136 (pa021 h123) (pa120 h013) h145 h146 (pa021 h124) (pa120 h014) h156 (pa021 h125) (pa120 h015) (pa021 h126) (pa120 h016) (pa120 h012) h345 h346 (pa120 h234) (pa120 h034) h356 (pa120 h235) (pa120 h035) (pa120 h236) (pa120 h036) (pa210 h023) h456 (pa120 h245) (pa120 h045) (pa120 h246) (pa120 h046) (pa210 h024) (pa120 h256) (pa120 h056) (pa210 h025) (pa210 h026)).trans (count_comp_le x e)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h345 h056 h356 h045 h456 h035)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![3,4,6,5,0,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case43 (x := x ∘ e) (hg.comp e) h346 h345 (pa120 h034) (pa120 h234) (pa120 h134) (pa021 h356) (pa120 h036) (pa120 h236) (pa120 h136) (pa120 h035) (pa120 h235) (pa120 h135) (pa201 h023) (pa201 h013) (pa210 h123) (pa021 h456) (pa120 h046) (pa120 h246) (pa120 h146) (pa120 h045) (pa120 h245) (pa120 h145) (pa201 h024) (pa201 h014) (pa210 h124) (pa210 h056) (pa210 h256) (pa210 h156) (pa201 h026) (pa201 h016) (pa210 h126) (pa201 h025) (pa201 h015) (pa210 h125) (pa021 h012)).trans (count_comp_le x e)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible012true h345 h036 h346 h035 h356 h034)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h345 h046 h346 h045 h456 h034)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,3,4,5,6,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case369 (x := x ∘ e) (hg.comp e) h134 h135 h136 (pa021 h123) (pa120 h013) h145 h146 (pa021 h124) (pa120 h014) h156 (pa021 h125) (pa120 h015) (pa021 h126) (pa120 h016) (pa120 h012) h345 h346 (pa120 h234) (pa120 h034) h356 (pa120 h235) (pa120 h035) (pa120 h236) (pa120 h036) (pa210 h023) h456 (pa120 h245) (pa120 h045) (pa120 h246) (pa120 h046) (pa210 h024) (pa120 h256) (pa120 h056) (pa210 h025) (pa210 h026)).trans (count_comp_le x e)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,2,1,4,3] : Fin 7 → Fin 7) (by decide)
                            exact (case72 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h256) (pa120 h156) (pa120 h456) (pa120 h356) (pa201 h025) (pa201 h015) (pa201 h045) (pa201 h035) (pa210 h125) (pa201 h245) (pa201 h235) (pa201 h145) (pa201 h135) (pa210 h345) (pa201 h026) (pa201 h016) (pa201 h046) (pa201 h036) (pa210 h126) (pa201 h246) (pa201 h236) (pa201 h146) (pa201 h136) (pa210 h346) (pa021 h012) h024 h023 h014 h013 (pa021 h034) (pa102 h124) (pa102 h123) (pa021 h234) (pa021 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h345 h046 h346 h045 h456 h034)
                        · exact False.elim (impossible012false h345 h036 h346 h035 h356 h034)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,2,1,4,3] : Fin 7 → Fin 7) (by decide)
                            exact (case34 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h256) (pa120 h156) (pa120 h456) (pa120 h356) (pa201 h025) (pa201 h015) (pa201 h045) (pa201 h035) (pa210 h125) (pa201 h245) (pa201 h235) (pa201 h145) (pa201 h135) (pa210 h345) (pa201 h026) (pa201 h016) (pa201 h046) (pa201 h036) (pa210 h126) (pa201 h246) (pa201 h236) (pa201 h146) (pa201 h136) (pa210 h346) (pa021 h012) h024 h023 h014 h013 (pa021 h034) (pa102 h124) (pa102 h123) (pa021 h234) (pa021 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h345 h056 h356 h045 h456 h035)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,1,4,5,3] : Fin 7 → Fin 7) (by decide)
                            exact (case480 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h016) (pa201 h046) (pa201 h056) (pa201 h036) (pa210 h126) (pa201 h246) (pa201 h256) (pa201 h236) (pa201 h146) (pa201 h156) (pa201 h136) (pa201 h456) (pa210 h346) (pa210 h356) (pa021 h012) h024 h025 h023 h014 h015 h013 h045 (pa021 h034) (pa021 h035) (pa102 h124) (pa102 h125) (pa102 h123) h245 (pa021 h234) (pa021 h235) h145 (pa021 h134) (pa021 h135) (pa120 h345)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![3,6,5,4,0,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case415 (x := x ∘ e) (hg.comp e) (pa021 h356) (pa021 h346) (pa120 h036) (pa120 h236) (pa120 h136) (pa021 h345) (pa120 h035) (pa120 h235) (pa120 h135) (pa120 h034) (pa120 h234) (pa120 h134) (pa201 h023) (pa201 h013) (pa210 h123) (pa210 h456) (pa210 h056) (pa210 h256) (pa210 h156) (pa210 h046) (pa210 h246) (pa210 h146) (pa201 h026) (pa201 h016) (pa210 h126) (pa210 h045) (pa210 h245) (pa210 h145) (pa201 h025) (pa201 h015) (pa210 h125) (pa201 h024) (pa201 h014) (pa210 h124) (pa021 h012)).trans (count_comp_le x e)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · exact False.elim (impossible023false h123 h036 h136 h023 h236 h013)
          · exact False.elim (impossible023false h123 h035 h135 h023 h235 h013)
        · exact False.elim (impossible023false h123 h034 h134 h023 h234 h013)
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
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![3,4,6,5,0,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case39 (x := x ∘ e) (hg.comp e) h346 h345 (pa120 h034) (pa120 h234) (pa021 h356) (pa120 h036) (pa120 h236) (pa120 h136) (pa120 h035) (pa120 h235) (pa120 h135) (pa201 h023) (pa201 h013) (pa210 h123) (pa120 h046) (pa120 h246) (pa120 h146) (pa120 h045) (pa120 h245) (pa120 h145) (pa201 h024) (pa201 h014) (pa210 h124) (pa210 h056) (pa210 h256) (pa210 h156) (pa201 h026) (pa201 h016) (pa210 h126) (pa201 h025) (pa201 h015) (pa210 h125)).trans (count_comp_le x e)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,5,1,4,3] : Fin 7 → Fin 7) (by decide)
                            exact (case383 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h016) (pa201 h046) (pa201 h036) (pa201 h256) (pa210 h126) (pa201 h246) (pa201 h236) (pa210 h156) (pa210 h456) (pa210 h356) (pa201 h146) (pa201 h136) (pa210 h346) h025 (pa021 h012) h024 h023 (pa021 h015) (pa021 h045) (pa021 h035) h014 h013 (pa021 h034) (pa120 h125) (pa021 h245) (pa021 h235) (pa102 h124) (pa102 h123) (pa021 h234) (pa201 h145) (pa201 h135) (pa210 h345) (pa021 h134)).trans (count_comp_le x e)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · exact False.elim (impossible012false h345 h036 h346 h035 h356 h034)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,5,1,4,3] : Fin 7 → Fin 7) (by decide)
                            exact (case382 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h056) (pa201 h016) (pa201 h046) (pa201 h036) (pa201 h256) (pa210 h126) (pa201 h246) (pa201 h236) (pa210 h156) (pa210 h456) (pa201 h146) (pa201 h136) (pa210 h346) h025 (pa021 h012) h024 h023 (pa021 h015) (pa021 h045) (pa021 h035) h014 h013 (pa021 h034) (pa120 h125) (pa021 h245) (pa021 h235) (pa102 h124) (pa102 h123) (pa021 h234) (pa201 h145) (pa201 h135) (pa210 h345) (pa021 h134)).trans (count_comp_le x e)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![3,4,6,5,0,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case32 (x := x ∘ e) (hg.comp e) h346 h345 (pa120 h034) (pa120 h234) (pa120 h134) (pa021 h356) (pa120 h036) (pa120 h236) (pa120 h136) (pa120 h035) (pa120 h235) (pa120 h135) (pa201 h023) (pa201 h013) (pa210 h123) (pa021 h456) (pa120 h046) (pa120 h246) (pa120 h146) (pa120 h045) (pa120 h245) (pa120 h145) (pa201 h024) (pa201 h014) (pa210 h124) (pa210 h056) (pa210 h256) (pa210 h156) (pa201 h026) (pa201 h016) (pa210 h126) (pa201 h025) (pa201 h015) (pa210 h125)).trans (count_comp_le x e)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,3,4,6,5,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case475 (x := x ∘ e) (hg.comp e) h134 h136 h135 (pa021 h123) (pa120 h013) h146 h145 (pa021 h124) (pa120 h014) (pa021 h156) (pa021 h126) (pa120 h016) (pa021 h125) (pa120 h015) (pa120 h012) h346 h345 (pa120 h234) (pa120 h034) (pa021 h356) (pa120 h236) (pa120 h036) (pa120 h235) (pa120 h035) (pa210 h023) (pa021 h456) (pa120 h246) (pa120 h046) (pa120 h245) (pa120 h045) (pa210 h024) (pa210 h256) (pa210 h056) (pa210 h026) (pa210 h025)).trans (count_comp_le x e)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · exact False.elim (impossible012false h345 h036 h346 h035 h356 h034)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h145 h056 h156 h045 h456 h015)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![3,6,5,4,0,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case380 (x := x ∘ e) (hg.comp e) (pa021 h346) (pa120 h036) (pa120 h236) (pa120 h136) (pa021 h345) (pa120 h035) (pa120 h235) (pa120 h135) (pa120 h034) (pa120 h234) (pa120 h134) (pa201 h023) (pa201 h013) (pa210 h123) (pa210 h456) (pa210 h256) (pa210 h156) (pa210 h046) (pa210 h246) (pa210 h146) (pa201 h026) (pa201 h016) (pa210 h126) (pa210 h045) (pa210 h245) (pa210 h145) (pa201 h025) (pa201 h015) (pa210 h125) (pa201 h024) (pa201 h014) (pa210 h124) (pa021 h012)).trans (count_comp_le x e)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · exact False.elim (impossible023false h123 h036 h136 h023 h236 h013)
          · exact False.elim (impossible023false h123 h035 h135 h023 h235 h013)
        · exact False.elim (impossible023false h123 h034 h134 h023 h234 h013)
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
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,3,6,4,5,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case79 (x := x ∘ e) (hg.comp e) h136 h134 h135 (pa021 h123) (pa120 h013) (pa021 h146) (pa021 h126) (pa120 h016) h145 (pa021 h124) (pa120 h014) (pa021 h125) (pa120 h015) (pa120 h012) (pa021 h346) (pa021 h356) (pa120 h236) (pa120 h036) h345 (pa120 h234) (pa120 h034) (pa120 h235) (pa120 h035) (pa210 h023) (pa201 h456) (pa210 h246) (pa210 h256) (pa210 h056) (pa210 h026) (pa120 h245) (pa120 h045) (pa210 h024)).trans (count_comp_le x e)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,3,6,4,5,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case197 (x := x ∘ e) (hg.comp e) h136 h134 h135 (pa021 h123) (pa120 h013) (pa021 h146) (pa021 h126) (pa120 h016) h145 (pa021 h124) (pa120 h014) (pa021 h125) (pa120 h015) (pa120 h012) (pa021 h356) (pa120 h236) h345 (pa120 h234) (pa120 h034) (pa120 h235) (pa120 h035) (pa210 h023) (pa201 h456) (pa210 h246) (pa210 h046) (pa210 h256) (pa210 h056) (pa210 h026) (pa120 h245) (pa120 h045) (pa210 h024) (pa210 h025)).trans (count_comp_le x e)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,3,6,4,5,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case77 (x := x ∘ e) (hg.comp e) h136 h134 h135 (pa021 h123) (pa120 h013) (pa021 h146) (pa021 h156) (pa021 h126) (pa120 h016) h145 (pa021 h124) (pa120 h014) (pa021 h125) (pa120 h015) (pa120 h012) (pa021 h346) (pa021 h356) (pa120 h236) (pa120 h036) h345 (pa120 h234) (pa120 h034) (pa120 h235) (pa120 h035) (pa210 h023) (pa201 h456) (pa210 h246) (pa210 h046) (pa210 h256) (pa210 h056) (pa210 h026) (pa120 h245) (pa120 h045) (pa210 h024)).trans (count_comp_le x e)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,3,6,4,5,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case196 (x := x ∘ e) (hg.comp e) h136 h134 h135 (pa021 h123) (pa120 h013) (pa021 h146) (pa021 h156) (pa021 h126) (pa120 h016) h145 (pa021 h124) (pa120 h014) (pa021 h125) (pa120 h015) (pa120 h012) (pa021 h356) (pa120 h236) (pa120 h036) h345 (pa120 h234) (pa120 h034) (pa120 h235) (pa120 h035) (pa210 h023) (pa201 h456) (pa210 h246) (pa210 h046) (pa210 h256) (pa210 h056) (pa210 h026) (pa120 h245) (pa120 h045) (pa210 h024) (pa210 h025)).trans (count_comp_le x e)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h245 h026 h246 h025 h256 h024)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,3,6,4,5,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case74 (x := x ∘ e) (hg.comp e) h136 h134 h135 (pa120 h013) (pa021 h146) (pa021 h156) (pa021 h126) (pa120 h016) h145 (pa021 h124) (pa120 h014) (pa021 h125) (pa120 h015) (pa120 h012) (pa021 h346) (pa021 h356) (pa120 h236) (pa120 h036) h345 (pa120 h234) (pa120 h034) (pa120 h235) (pa120 h035) (pa210 h023) (pa201 h456) (pa210 h246) (pa210 h046) (pa210 h256) (pa210 h056) (pa210 h026) (pa120 h245) (pa120 h045) (pa210 h024) (pa210 h025)).trans (count_comp_le x e)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,3,6,4,5,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case194 (x := x ∘ e) (hg.comp e) h136 h134 h135 (pa021 h123) (pa120 h013) (pa021 h146) (pa021 h156) (pa021 h126) (pa120 h016) h145 (pa021 h124) (pa120 h014) (pa021 h125) (pa120 h015) (pa120 h012) (pa021 h356) (pa120 h236) (pa120 h036) h345 (pa120 h234) (pa120 h034) (pa120 h235) (pa120 h035) (pa210 h023) (pa201 h456) (pa210 h246) (pa210 h046) (pa210 h256) (pa210 h056) (pa210 h026) (pa120 h245) (pa120 h045) (pa210 h024) (pa210 h025)).trans (count_comp_le x e)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · exact False.elim (impossible023false h123 h036 h136 h023 h236 h013)
          · exact False.elim (impossible023false h123 h035 h135 h023 h235 h013)
        · exact False.elim (impossible023false h123 h034 h134 h023 h234 h013)
  · rcases signs (hg.area_ne (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h146 | h146
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,3,5,4,6,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case76 (x := x ∘ e) (hg.comp e) h135 h134 h136 (pa021 h123) (pa120 h013) (pa021 h145) h156 (pa021 h125) (pa120 h015) h146 (pa021 h124) (pa120 h014) (pa021 h126) (pa120 h016) (pa120 h012) (pa021 h345) h356 (pa120 h235) (pa120 h035) h346 (pa120 h234) (pa120 h034) (pa120 h236) (pa120 h036) (pa210 h023) (pa102 h456) (pa210 h245) (pa210 h045) (pa120 h256) (pa120 h056) (pa210 h025) (pa120 h246) (pa120 h046) (pa210 h024)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible012false h345 h036 h346 h035 h356 h034)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,2,4,1,3] : Fin 7 → Fin 7) (by decide)
                            exact (case102 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h256) (pa120 h456) (pa120 h156) (pa120 h356) (pa201 h025) (pa201 h045) (pa201 h035) (pa201 h245) (pa210 h125) (pa201 h235) (pa210 h145) (pa201 h135) (pa201 h026) (pa201 h046) (pa201 h016) (pa201 h036) (pa201 h246) (pa210 h126) (pa210 h146) (pa210 h346) (pa201 h136) h024 (pa021 h012) h023 (pa021 h014) (pa021 h034) h013 (pa120 h124) (pa021 h234) (pa102 h123) (pa201 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,3,5,4,6,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case371 (x := x ∘ e) (hg.comp e) h135 h134 h136 (pa021 h123) (pa120 h013) (pa021 h145) h156 (pa021 h125) (pa120 h015) h146 (pa021 h124) (pa120 h014) (pa021 h126) (pa120 h016) (pa120 h012) h356 (pa120 h235) (pa120 h035) h346 (pa120 h234) (pa120 h034) (pa120 h236) (pa120 h036) (pa210 h023) (pa102 h456) (pa210 h245) (pa210 h045) (pa120 h256) (pa120 h056) (pa210 h025) (pa120 h246) (pa120 h046) (pa210 h024) (pa210 h026)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,3,5,4,6,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case73 (x := x ∘ e) (hg.comp e) h135 h134 h136 (pa120 h013) (pa021 h145) h156 (pa021 h125) (pa120 h015) h146 (pa021 h124) (pa120 h014) (pa021 h126) (pa120 h016) (pa120 h012) (pa021 h345) h356 (pa120 h235) (pa120 h035) h346 (pa120 h234) (pa120 h034) (pa120 h236) (pa120 h036) (pa210 h023) (pa102 h456) (pa210 h245) (pa210 h045) (pa120 h256) (pa120 h056) (pa210 h025) (pa120 h246) (pa120 h046) (pa210 h024) (pa210 h026)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · exact False.elim (impossible012false h345 h036 h346 h035 h356 h034)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![3,5,6,4,0,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case182 (x := x ∘ e) (hg.comp e) h356 (pa021 h345) (pa120 h035) (pa120 h235) (pa120 h135) (pa021 h346) (pa120 h036) (pa120 h236) (pa120 h136) (pa120 h034) (pa120 h234) (pa120 h134) (pa201 h023) (pa201 h013) (pa210 h123) (pa120 h056) (pa120 h256) (pa120 h156) (pa210 h045) (pa210 h245) (pa210 h145) (pa201 h025) (pa210 h125) (pa210 h046) (pa210 h246) (pa210 h146) (pa201 h026) (pa201 h016) (pa210 h126) (pa201 h024) (pa201 h014) (pa210 h124) (pa021 h012)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,3,5,4,6,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case370 (x := x ∘ e) (hg.comp e) h135 h134 h136 (pa021 h123) (pa120 h013) (pa021 h145) h156 (pa021 h125) (pa120 h015) h146 (pa021 h124) (pa120 h014) (pa021 h126) (pa120 h016) (pa120 h012) (pa021 h345) h356 (pa120 h235) (pa120 h035) h346 (pa120 h234) (pa120 h034) (pa120 h236) (pa120 h036) (pa210 h023) (pa102 h456) (pa210 h245) (pa210 h045) (pa120 h256) (pa120 h056) (pa210 h025) (pa120 h246) (pa120 h046) (pa210 h024) (pa210 h026)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h145 h046 h146 h045 h456 h014)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · exact False.elim (impossible023false h124 h046 h146 h024 h246 h014)
            · exact False.elim (impossible023false h123 h036 h136 h023 h236 h013)
          · exact False.elim (impossible023false h123 h035 h135 h023 h235 h013)
        · exact False.elim (impossible023false h123 h034 h134 h023 h234 h013)
      · exact False.elim (impossible012false h145 h016 h146 h015 h156 h014)
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,2,4,1,3] : Fin 7 → Fin 7) (by decide)
                            exact (case26 (x := x ∘ e) (pa201 h045) (pa201 h245) (pa210 h145) (pa210 h345) (pa201 h046) (pa201 h246) (pa210 h146) (pa210 h346) (pa021 h014) (pa021 h034) (pa120 h124) (pa021 h234)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,4,1,5,3] : Fin 7 → Fin 7) (by decide)
                            exact (case372 (x := x ∘ e) (pa201 h046) (pa201 h246) (pa210 h146) (pa210 h346) (pa021 h014) h045 (pa021 h034) (pa120 h124) h245 (pa021 h234) (pa102 h145) (pa120 h345)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h245 h026 h246 h025 h256 h024)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,3,5,6,4,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case66 (x := x ∘ e) (hg.comp e) h136 h134 (pa120 h013) h156 (pa021 h145) (pa021 h125) (pa021 h146) (pa021 h126) (pa120 h016) (pa021 h124) (pa120 h014) (pa021 h345) (pa120 h235) (pa120 h035) (pa021 h346) (pa120 h036) (pa120 h234) (pa120 h034) (pa210 h023) (pa120 h456) (pa120 h256) (pa210 h245) (pa210 h045) (pa210 h025) (pa210 h246) (pa210 h046) (pa210 h024)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,4,1,5,3] : Fin 7 → Fin 7) (by decide)
                            exact (case373 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h046) (pa201 h016) (pa201 h056) (pa201 h036) (pa201 h246) (pa210 h126) (pa201 h256) (pa201 h236) (pa210 h146) (pa201 h456) (pa210 h346) (pa201 h156) (pa201 h136) (pa210 h356) h024 (pa021 h012) h025 h023 (pa021 h014) h045 (pa021 h034) h013 (pa021 h035) (pa120 h124) h245 (pa021 h234) (pa102 h125) (pa102 h123) (pa021 h235) (pa102 h145) (pa201 h134) (pa120 h345) (pa021 h135)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![5,6,0,4,2,1,3] : Fin 7 → Fin 7) (by decide)
                            exact (case49 (x := x ∘ e) (hg.comp e) (pa120 h056) (pa120 h456) (pa120 h256) (pa120 h156) (pa120 h356) (pa201 h045) (pa201 h025) (pa201 h015) (pa201 h035) (pa210 h245) (pa210 h145) (pa210 h345) (pa210 h125) (pa201 h235) (pa201 h026) (pa201 h016) (pa201 h036) (pa210 h246) (pa210 h146) (pa210 h346) (pa210 h126) (pa201 h236) (pa201 h136) (pa021 h024) (pa021 h014) (pa021 h034) (pa021 h012) h023 h013 (pa210 h124) (pa201 h234) (pa201 h134)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,3,5,6,4,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case477 (x := x ∘ e) (hg.comp e) h135 h136 h134 (pa021 h123) (pa120 h013) h156 (pa021 h145) (pa021 h125) (pa120 h015) (pa021 h146) (pa021 h126) (pa120 h016) (pa021 h124) (pa120 h014) (pa120 h012) h356 (pa021 h345) (pa120 h235) (pa120 h035) (pa021 h346) (pa120 h236) (pa120 h036) (pa120 h234) (pa120 h034) (pa210 h023) (pa120 h456) (pa120 h256) (pa120 h056) (pa210 h245) (pa210 h045) (pa210 h025) (pa210 h246) (pa210 h046) (pa210 h026) (pa210 h024)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h145 h056 h156 h045 h456 h015)
                  · exact False.elim (impossible023false h125 h056 h156 h025 h256 h015)
            · exact False.elim (impossible023false h123 h036 h136 h023 h236 h013)
          · exact False.elim (impossible023false h123 h035 h135 h023 h235 h013)
        · exact False.elim (impossible023false h123 h034 h134 h023 h234 h013)
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,3,6,5,4,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case81 (x := x ∘ e) (pa021 h146) (pa021 h145) (pa021 h124) (pa120 h014) (pa021 h346) (pa021 h345) (pa120 h234) (pa120 h034) (pa210 h246) (pa210 h046) (pa210 h245) (pa210 h045)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,3,6,5,4,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case71 (x := x ∘ e) (pa021 h146) (pa021 h145) (pa021 h124) (pa120 h014) (pa021 h346) (pa021 h345) (pa120 h234) (pa120 h034) (pa210 h246) (pa210 h046) (pa210 h245) (pa210 h045)).trans (count_comp_le x e)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h245 h056 h256 h045 h456 h025)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,3,6,5,4,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case70 (x := x ∘ e) (pa021 h146) (pa021 h145) (pa021 h124) (pa120 h014) (pa021 h346) (pa021 h345) (pa120 h234) (pa120 h034) (pa210 h246) (pa210 h046) (pa210 h245) (pa210 h045)).trans (count_comp_le x e)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h245 h026 h246 h025 h256 h024)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h245 h046 h246 h045 h456 h024)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,3,6,5,4,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case69 (x := x ∘ e) (hg.comp e) h135 h134 (pa120 h013) (pa021 h156) (pa021 h146) (pa021 h126) (pa120 h016) (pa021 h145) (pa021 h125) (pa120 h015) (pa021 h124) (pa120 h014) (pa021 h346) (pa120 h236) (pa120 h036) (pa021 h345) (pa120 h035) (pa120 h234) (pa120 h034) (pa210 h023) (pa210 h456) (pa210 h256) (pa210 h056) (pa210 h246) (pa210 h046) (pa210 h026) (pa210 h245) (pa210 h045) (pa210 h024)).trans (count_comp_le x e)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,3,6,5,4,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case80 (x := x ∘ e) (hg.comp e) h136 h135 h134 (pa120 h013) (pa021 h156) (pa021 h146) (pa021 h126) (pa120 h016) (pa021 h145) (pa021 h125) (pa021 h124) (pa120 h014) (pa021 h356) (pa021 h346) (pa120 h036) (pa021 h345) (pa120 h235) (pa120 h035) (pa120 h234) (pa120 h034) (pa210 h456) (pa210 h256) (pa210 h246) (pa210 h046) (pa210 h245) (pa210 h045) (pa210 h025)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h245 h046 h246 h045 h456 h024)
                  · exact False.elim (impossible012false h245 h026 h246 h025 h256 h024)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,3,6,5,4,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case78 (x := x ∘ e) (hg.comp e) h136 h135 h134 (pa120 h013) (pa021 h156) (pa021 h146) (pa021 h126) (pa120 h016) (pa021 h145) (pa021 h125) (pa120 h015) (pa021 h124) (pa021 h356) (pa021 h346) (pa120 h236) (pa120 h036) (pa021 h345) (pa120 h235) (pa120 h035) (pa120 h234) (pa120 h034) (pa210 h023) (pa210 h456) (pa210 h256) (pa210 h246) (pa210 h046) (pa210 h026) (pa210 h245) (pa210 h045) (pa210 h025)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h245 h056 h256 h045 h456 h025)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible023true h134 h046 h146 h034 h346 h014)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible023true h135 h056 h156 h035 h356 h015)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,3,6,5,4,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case75 (x := x ∘ e) (hg.comp e) h136 h135 h134 (pa120 h013) (pa021 h156) (pa021 h146) (pa021 h126) (pa120 h016) (pa021 h145) (pa021 h125) (pa120 h015) (pa021 h124) (pa120 h014) (pa021 h356) (pa021 h346) (pa120 h236) (pa120 h036) (pa021 h345) (pa120 h235) (pa120 h035) (pa120 h234) (pa120 h034) (pa210 h023) (pa210 h456) (pa210 h256) (pa210 h056) (pa210 h246) (pa210 h046) (pa210 h026) (pa210 h245) (pa210 h045) (pa210 h025) (pa210 h024)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,3,6,5,4,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case68 (x := x ∘ e) (hg.comp e) h136 h135 h134 (pa120 h013) (pa021 h156) (pa021 h146) (pa021 h126) (pa120 h016) (pa021 h145) (pa021 h125) (pa120 h015) (pa021 h124) (pa120 h014) (pa120 h012) (pa021 h346) (pa120 h236) (pa120 h036) (pa021 h345) (pa120 h235) (pa120 h035) (pa120 h234) (pa120 h034) (pa210 h023) (pa210 h456) (pa210 h256) (pa210 h056) (pa210 h246) (pa210 h046) (pa210 h026) (pa210 h245) (pa210 h045) (pa210 h025) (pa210 h024)).trans (count_comp_le x e)
            · exact False.elim (impossible023false h123 h036 h136 h023 h236 h013)
          · exact False.elim (impossible023false h123 h035 h135 h023 h235 h013)
        · exact False.elim (impossible023false h123 h034 h134 h023 h234 h013)

set_option maxHeartbeats 800000 in
theorem nodennnnppn {x : Fin 7 → Point} (hg : Generic x) (hr : RadialOrder x)
    (h123 : Sgn false (area (x 1) (x 2) (x 3)))
    (h124 : Sgn false (area (x 1) (x 2) (x 4)))
    (h125 : Sgn false (area (x 1) (x 2) (x 5)))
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
    · exact False.elim (impossible012true h134 h016 h136 h014 h146 h013)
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
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,5,4,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case307 (x := x ∘ e) (hg.comp e) (pa201 h056) (pa201 h046) (pa201 h036) (pa201 h016) (pa201 h256) (pa201 h246) (pa201 h236) (pa210 h126) (pa210 h456) (pa210 h356) (pa210 h156) (pa210 h346) (pa210 h146) (pa210 h136) h025 h024 h023 (pa021 h045) (pa021 h035) (pa021 h015) (pa021 h034) (pa021 h014) (pa021 h013) (pa021 h245) (pa021 h235) (pa120 h125) (pa021 h234) (pa120 h124) (pa120 h123) (pa210 h345) (pa210 h145) (pa210 h135) (pa210 h134)).trans (count_comp_le x e)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,5,4,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case303 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h056) (pa201 h046) (pa201 h036) (pa201 h256) (pa201 h246) (pa201 h236) (pa210 h126) (pa210 h456) (pa210 h156) (pa210 h346) (pa210 h146) h025 h024 h023 (pa021 h012) (pa021 h045) (pa021 h035) (pa021 h015) (pa021 h034) (pa021 h014) (pa021 h013) (pa021 h245) (pa120 h125) (pa021 h234) (pa120 h124) (pa120 h123) (pa210 h345) (pa210 h145) (pa210 h135) (pa210 h134)).trans (count_comp_le x e)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case682 hg h013 h014 h015 h016 h023 h024 h026 h034 h035 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case683 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h236 h245 h246 h256 h345 h346 h456
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h245 h026 h246 h025 h256 h024)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case684 hg h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h235 h236 h245 h246 h256 h345 h346 h356 h456
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · exact case685 hg h012 h013 h014 h015 h016 h023 h024 h025 h026 h034 h035 h036 h045 h046 h056 h123 h124 h125 h126 h134 h135 h136 h145 h146 h156 h234 h236 h245 h246 h256 h345 h346 h456
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible012true h234 h026 h236 h024 h246 h023)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h235 h026 h236 h025 h256 h023)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,3,4,5,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case592 (x := x ∘ e) (hg.comp e) (pa021 h136) (pa021 h146) (pa021 h156) (pa120 h016) h134 h135 (pa021 h123) (pa120 h013) h145 (pa021 h124) (pa120 h014) (pa021 h125) (pa120 h015) (pa201 h346) (pa201 h356) (pa210 h236) (pa210 h036) (pa201 h456) (pa210 h246) (pa210 h046) (pa210 h256) (pa210 h056) (pa210 h026) h345 (pa120 h234) (pa120 h034) (pa120 h235) (pa120 h035) (pa210 h023) (pa120 h245) (pa120 h045) (pa210 h024) (pa210 h025)).trans (count_comp_le x e)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h145 h046 h146 h045 h456 h014)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,3,4,5,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case596 (x := x ∘ e) (hg.comp e) (pa021 h136) (pa021 h146) (pa021 h156) (pa021 h126) h134 h135 (pa021 h123) (pa120 h013) h145 (pa021 h124) (pa120 h014) (pa021 h125) (pa120 h015) (pa120 h012) (pa201 h346) (pa201 h356) (pa210 h236) (pa210 h036) (pa201 h456) (pa210 h246) (pa210 h046) (pa210 h256) (pa210 h026) h345 (pa120 h234) (pa120 h034) (pa120 h035) (pa210 h023) (pa120 h245) (pa120 h045) (pa210 h024) (pa210 h025)).trans (count_comp_le x e)
              · exact False.elim (impossible023false h124 h045 h145 h024 h245 h014)
          · exact False.elim (impossible023false h123 h035 h135 h023 h235 h013)
        · exact False.elim (impossible023false h123 h034 h134 h023 h234 h013)
  · rcases signs (hg.area_ne (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h146 | h146
    · exact False.elim (impossible012true h134 h016 h136 h014 h146 h013)
    · rcases signs (hg.area_ne (i := 1) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h156 | h156
      · exact False.elim (impossible012true h135 h016 h136 h015 h156 h013)
      · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h234 | h234
        · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h235 | h235
          · rcases signs (hg.area_ne (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h236 | h236
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,4,5,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case284 (x := x ∘ e) (pa201 h046) (pa201 h246) (pa210 h346) (pa210 h146) h045 (pa021 h034) (pa021 h014) h245 (pa021 h234) (pa120 h124) (pa120 h345) (pa120 h145)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,5,4,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case302 (x := x ∘ e) (pa201 h046) (pa201 h246) (pa210 h346) (pa210 h146) (pa021 h045) (pa021 h034) (pa021 h014) (pa021 h245) (pa021 h234) (pa120 h124) (pa210 h345) (pa210 h145)).trans (count_comp_le x e)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible023true h245 h056 h256 h045 h456 h025)
                          · exact case690 h014 h034 h045 h046 h124 h145 h146 h234 h245 h246 h345 h346
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h245 h026 h246 h025 h256 h024)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h245 h046 h246 h045 h456 h024)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,3,5,4,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case683 (x := x ∘ e) (hg.comp e) (pa021 h136) (pa021 h156) (pa021 h146) (pa021 h126) (pa120 h016) h135 h134 (pa021 h123) (pa120 h013) (pa021 h145) (pa021 h125) (pa120 h015) (pa021 h124) (pa120 h014) (pa201 h356) (pa201 h346) (pa210 h236) (pa210 h036) (pa210 h456) (pa210 h256) (pa210 h056) (pa210 h246) (pa210 h046) (pa210 h026) (pa021 h345) (pa120 h035) (pa120 h234) (pa120 h034) (pa210 h023) (pa210 h245) (pa210 h045) (pa210 h024)).trans (count_comp_le x e)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,2,4,5,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case287 (x := x ∘ e) (hg.comp e) (pa201 h026) (pa201 h046) (pa201 h056) (pa201 h246) (pa201 h256) (pa210 h126) (pa201 h456) (pa210 h346) (pa210 h146) (pa210 h356) (pa210 h156) (pa210 h136) h024 h025 h045 (pa021 h034) (pa021 h014) (pa021 h035) (pa021 h013) h245 (pa021 h234) (pa120 h124) (pa021 h235) (pa120 h125) (pa120 h123) (pa120 h345) (pa120 h145) (pa210 h134) (pa210 h135)).trans (count_comp_le x e)
                          · exact False.elim (impossible013false h245 h046 h246 h045 h456 h024)
                  · exact False.elim (impossible012false h245 h026 h246 h025 h256 h024)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,4,2,5,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case531 (x := x ∘ e) (hg.comp e) (pa201 h046) (pa201 h026) (pa201 h056) (pa201 h036) (pa201 h016) (pa210 h246) (pa201 h456) (pa210 h346) (pa210 h146) (pa201 h256) (pa201 h236) (pa210 h126) (pa210 h356) (pa210 h136) (pa021 h024) h045 (pa021 h034) (pa021 h014) h025 h023 (pa021 h012) (pa021 h035) (pa021 h015) (pa021 h013) (pa102 h245) (pa201 h234) (pa210 h124) (pa120 h345) (pa120 h145) (pa210 h134) (pa021 h235) (pa120 h125) (pa120 h123) (pa210 h135)).trans (count_comp_le x e)
                          · exact False.elim (impossible023false h245 h056 h256 h045 h456 h025)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,4,5,2,3,1] : Fin 7 → Fin 7) (by decide)
                            exact (case421 (x := x ∘ e) (hg.comp e) (pa201 h046) (pa201 h056) (pa201 h026) (pa201 h036) (pa201 h016) (pa201 h456) (pa210 h246) (pa210 h346) (pa210 h146) (pa210 h256) (pa210 h356) (pa210 h156) (pa201 h236) (pa210 h126) h045 (pa021 h024) (pa021 h034) (pa021 h014) (pa021 h025) (pa021 h035) (pa021 h015) h023 (pa021 h012) (pa021 h013) (pa120 h245) (pa120 h345) (pa120 h145) (pa201 h234) (pa210 h124) (pa210 h134) (pa201 h235) (pa210 h125) (pa210 h135)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,3,5,4,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case682 (x := x ∘ e) (hg.comp e) (pa021 h156) (pa021 h146) (pa021 h126) (pa120 h016) h135 h134 (pa120 h013) (pa021 h145) (pa021 h125) (pa120 h015) (pa021 h124) (pa120 h014) (pa120 h012) (pa201 h356) (pa201 h346) (pa210 h236) (pa210 h036) (pa210 h456) (pa210 h256) (pa210 h056) (pa210 h246) (pa210 h046) (pa210 h026) (pa021 h345) (pa120 h235) (pa120 h035) (pa120 h234) (pa120 h034) (pa210 h023) (pa210 h245) (pa210 h045) (pa210 h025) (pa210 h024)).trans (count_comp_le x e)
            · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h245 | h245
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible012true h234 h026 h236 h024 h246 h023)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h235 h026 h236 h025 h256 h023)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · exact False.elim (impossible013true h245 h046 h246 h045 h456 h024)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,3,5,4,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case582 (x := x ∘ e) (pa021 h156) (pa021 h146) h135 h134 (pa120 h013) (pa021 h145) (pa021 h125) (pa120 h015) (pa021 h124) (pa120 h014) (pa201 h346) (pa210 h236) (pa210 h036) (pa210 h456) (pa210 h046) (pa210 h026) (pa021 h345) (pa120 h035) (pa120 h234) (pa120 h034) (pa210 h023) (pa210 h245)).trans (count_comp_le x e)
              · rcases signs (hg.area_ne (i := 2) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h246 | h246
                · exact False.elim (impossible012true h234 h026 h236 h024 h246 h023)
                · rcases signs (hg.area_ne (i := 2) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h256 | h256
                  · exact False.elim (impossible012true h235 h026 h236 h025 h256 h023)
                  · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 5) (by decide) (by decide) (by decide)) with h345 | h345
                    · exact False.elim (impossible023true h134 h045 h145 h034 h345 h014)
                    · rcases signs (hg.area_ne (i := 3) (j := 4) (k := 6) (by decide) (by decide) (by decide)) with h346 | h346
                      · exact False.elim (impossible013true h134 h036 h136 h034 h346 h013)
                      · rcases signs (hg.area_ne (i := 3) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h356 | h356
                        · exact False.elim (impossible013true h135 h036 h136 h035 h356 h013)
                        · rcases signs (hg.area_ne (i := 4) (j := 5) (k := 6) (by decide) (by decide) (by decide)) with h456 | h456
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![6,0,4,5,3,2,1] : Fin 7 → Fin 7) (by decide)
                            exact (case445 (x := x ∘ e) (hg.comp e) (pa201 h046) (pa201 h056) (pa201 h036) (pa201 h026) (pa201 h016) (pa201 h456) (pa210 h346) (pa210 h246) (pa210 h146) (pa210 h356) (pa210 h256) (pa210 h156) (pa210 h236) h045 (pa021 h034) (pa021 h024) (pa021 h014) (pa021 h035) (pa021 h025) (pa021 h015) (pa021 h023) (pa021 h013) (pa120 h345) (pa120 h245) (pa120 h145) (pa210 h234) (pa210 h134) (pa210 h235) (pa210 h135) (pa210 h125) (pa210 h123)).trans (count_comp_le x e)
                          · let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (![1,6,3,5,4,2,0] : Fin 7 → Fin 7) (by decide)
                            exact (case581 (x := x ∘ e) (hg.comp e) (pa021 h136) (pa021 h156) (pa021 h126) (pa120 h016) h135 h134 (pa120 h013) (pa021 h145) (pa021 h125) (pa120 h015) (pa021 h124) (pa120 h014) (pa120 h012) (pa201 h356) (pa201 h346) (pa210 h236) (pa210 h036) (pa210 h456) (pa210 h256) (pa210 h056) (pa210 h246) (pa210 h046) (pa210 h026) (pa021 h345) (pa120 h235) (pa120 h035) (pa120 h234) (pa120 h034) (pa210 h023) (pa210 h245) (pa210 h045) (pa210 h025) (pa210 h024)).trans (count_comp_le x e)
          · exact False.elim (impossible023false h123 h035 h135 h023 h235 h013)
        · exact False.elim (impossible023false h123 h034 h134 h023 h234 h013)

end SierksmaSevenPoints.Cases
