module

public import SierksmaSevenPoints.Cases.Dispatch0
public import SierksmaSevenPoints.Cases.Dispatch1
public import SierksmaSevenPoints.Cases.Dispatch2
public import SierksmaSevenPoints.Cases.Dispatch3
public import SierksmaSevenPoints.Cases.Dispatch4
public import SierksmaSevenPoints.Cases.Dispatch5
public import SierksmaSevenPoints.Cases.Dispatch6

@[expose] public section

namespace SierksmaSevenPoints.Cases

theorem radial_bound {x : Fin 7 → Point} (hg : Generic x) (hr : RadialOrder x) :
    4 ≤ (tverbergPartitions x).card := by
  have h012 : Sgn true (area (x 0) (x 1) (x 2)) := hr 1 2 (by decide) (by decide)
  have h013 : Sgn true (area (x 0) (x 1) (x 3)) := hr 1 3 (by decide) (by decide)
  have h014 : Sgn true (area (x 0) (x 1) (x 4)) := hr 1 4 (by decide) (by decide)
  have h015 : Sgn true (area (x 0) (x 1) (x 5)) := hr 1 5 (by decide) (by decide)
  have h016 : Sgn true (area (x 0) (x 1) (x 6)) := hr 1 6 (by decide) (by decide)
  rcases signs (hg.area_ne (i := 1) (j := 2) (k := 3) (by decide) (by decide) (by decide)) with h123 | h123
  · rcases signs (hg.area_ne (i := 1) (j := 2) (k := 4) (by decide) (by decide) (by decide)) with h124 | h124
    · rcases signs (hg.area_ne (i := 1) (j := 2) (k := 5) (by decide) (by decide) (by decide)) with h125 | h125
      · rcases signs (hg.area_ne (i := 1) (j := 2) (k := 6) (by decide) (by decide) (by decide)) with h126 | h126
        · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h134 | h134
          · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h135 | h135
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact nodeppppppp hg hr h123 h124 h125 h126 h134 h135 h136
              · exact nodeppppppn hg hr h123 h124 h125 h126 h134 h135 h136
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact nodepppppnp hg hr h123 h124 h125 h126 h134 h135 h136
              · exact nodepppppnn hg hr h123 h124 h125 h126 h134 h135 h136
          · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h135 | h135
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact nodeppppnpp hg hr h123 h124 h125 h126 h134 h135 h136
              · exact nodeppppnpn hg hr h123 h124 h125 h126 h134 h135 h136
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact nodeppppnnp hg hr h123 h124 h125 h126 h134 h135 h136
              · exact nodeppppnnn hg hr h123 h124 h125 h126 h134 h135 h136
        · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h134 | h134
          · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h135 | h135
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact False.elim (impossible012true h123 h016 h126 h013 h136 h012)
              · exact nodepppnppn hg hr h123 h124 h125 h126 h134 h135 h136
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact False.elim (impossible012true h123 h016 h126 h013 h136 h012)
              · exact nodepppnpnn hg hr h123 h124 h125 h126 h134 h135 h136
          · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h135 | h135
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact False.elim (impossible012true h123 h016 h126 h013 h136 h012)
              · exact nodepppnnpn hg hr h123 h124 h125 h126 h134 h135 h136
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact False.elim (impossible012true h123 h016 h126 h013 h136 h012)
              · exact nodepppnnnn hg hr h123 h124 h125 h126 h134 h135 h136
      · rcases signs (hg.area_ne (i := 1) (j := 2) (k := 6) (by decide) (by decide) (by decide)) with h126 | h126
        · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h134 | h134
          · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h135 | h135
            · exact False.elim (impossible012true h123 h015 h125 h013 h135 h012)
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact nodeppnppnp hg hr h123 h124 h125 h126 h134 h135 h136
              · exact nodeppnppnn hg hr h123 h124 h125 h126 h134 h135 h136
          · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h135 | h135
            · exact False.elim (impossible012true h123 h015 h125 h013 h135 h012)
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact nodeppnpnnp hg hr h123 h124 h125 h126 h134 h135 h136
              · exact nodeppnpnnn hg hr h123 h124 h125 h126 h134 h135 h136
        · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h134 | h134
          · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h135 | h135
            · exact False.elim (impossible012true h123 h015 h125 h013 h135 h012)
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact False.elim (impossible012true h123 h016 h126 h013 h136 h012)
              · exact nodeppnnpnn hg hr h123 h124 h125 h126 h134 h135 h136
          · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h135 | h135
            · exact False.elim (impossible012true h123 h015 h125 h013 h135 h012)
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact False.elim (impossible012true h123 h016 h126 h013 h136 h012)
              · exact nodeppnnnnn hg hr h123 h124 h125 h126 h134 h135 h136
    · rcases signs (hg.area_ne (i := 1) (j := 2) (k := 5) (by decide) (by decide) (by decide)) with h125 | h125
      · rcases signs (hg.area_ne (i := 1) (j := 2) (k := 6) (by decide) (by decide) (by decide)) with h126 | h126
        · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h134 | h134
          · exact False.elim (impossible012true h123 h014 h124 h013 h134 h012)
          · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h135 | h135
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact nodepnppnpp hg hr h123 h124 h125 h126 h134 h135 h136
              · exact nodepnppnpn hg hr h123 h124 h125 h126 h134 h135 h136
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact nodepnppnnp hg hr h123 h124 h125 h126 h134 h135 h136
              · exact nodepnppnnn hg hr h123 h124 h125 h126 h134 h135 h136
        · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h134 | h134
          · exact False.elim (impossible012true h123 h014 h124 h013 h134 h012)
          · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h135 | h135
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact False.elim (impossible012true h123 h016 h126 h013 h136 h012)
              · exact nodepnpnnpn hg hr h123 h124 h125 h126 h134 h135 h136
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact False.elim (impossible012true h123 h016 h126 h013 h136 h012)
              · exact nodepnpnnnn hg hr h123 h124 h125 h126 h134 h135 h136
      · rcases signs (hg.area_ne (i := 1) (j := 2) (k := 6) (by decide) (by decide) (by decide)) with h126 | h126
        · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h134 | h134
          · exact False.elim (impossible012true h123 h014 h124 h013 h134 h012)
          · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h135 | h135
            · exact False.elim (impossible012true h123 h015 h125 h013 h135 h012)
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact nodepnnpnnp hg hr h123 h124 h125 h126 h134 h135 h136
              · exact nodepnnpnnn hg hr h123 h124 h125 h126 h134 h135 h136
        · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h134 | h134
          · exact False.elim (impossible012true h123 h014 h124 h013 h134 h012)
          · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h135 | h135
            · exact False.elim (impossible012true h123 h015 h125 h013 h135 h012)
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact False.elim (impossible012true h123 h016 h126 h013 h136 h012)
              · exact nodepnnnnnn hg hr h123 h124 h125 h126 h134 h135 h136
  · rcases signs (hg.area_ne (i := 1) (j := 2) (k := 4) (by decide) (by decide) (by decide)) with h124 | h124
    · rcases signs (hg.area_ne (i := 1) (j := 2) (k := 5) (by decide) (by decide) (by decide)) with h125 | h125
      · rcases signs (hg.area_ne (i := 1) (j := 2) (k := 6) (by decide) (by decide) (by decide)) with h126 | h126
        · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h134 | h134
          · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h135 | h135
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact nodenpppppp hg hr h123 h124 h125 h126 h134 h135 h136
              · exact False.elim (impossible012false h123 h016 h126 h013 h136 h012)
            · exact False.elim (impossible012false h123 h015 h125 h013 h135 h012)
          · exact False.elim (impossible012false h123 h014 h124 h013 h134 h012)
        · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h134 | h134
          · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h135 | h135
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact nodenppnppp hg hr h123 h124 h125 h126 h134 h135 h136
              · exact nodenppnppn hg hr h123 h124 h125 h126 h134 h135 h136
            · exact False.elim (impossible012false h123 h015 h125 h013 h135 h012)
          · exact False.elim (impossible012false h123 h014 h124 h013 h134 h012)
      · rcases signs (hg.area_ne (i := 1) (j := 2) (k := 6) (by decide) (by decide) (by decide)) with h126 | h126
        · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h134 | h134
          · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h135 | h135
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact nodenpnpppp hg hr h123 h124 h125 h126 h134 h135 h136
              · exact False.elim (impossible012false h123 h016 h126 h013 h136 h012)
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact nodenpnppnp hg hr h123 h124 h125 h126 h134 h135 h136
              · exact False.elim (impossible012false h123 h016 h126 h013 h136 h012)
          · exact False.elim (impossible012false h123 h014 h124 h013 h134 h012)
        · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h134 | h134
          · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h135 | h135
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact nodenpnnppp hg hr h123 h124 h125 h126 h134 h135 h136
              · exact nodenpnnppn hg hr h123 h124 h125 h126 h134 h135 h136
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact nodenpnnpnp hg hr h123 h124 h125 h126 h134 h135 h136
              · exact nodenpnnpnn hg hr h123 h124 h125 h126 h134 h135 h136
          · exact False.elim (impossible012false h123 h014 h124 h013 h134 h012)
    · rcases signs (hg.area_ne (i := 1) (j := 2) (k := 5) (by decide) (by decide) (by decide)) with h125 | h125
      · rcases signs (hg.area_ne (i := 1) (j := 2) (k := 6) (by decide) (by decide) (by decide)) with h126 | h126
        · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h134 | h134
          · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h135 | h135
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact nodennppppp hg hr h123 h124 h125 h126 h134 h135 h136
              · exact False.elim (impossible012false h123 h016 h126 h013 h136 h012)
            · exact False.elim (impossible012false h123 h015 h125 h013 h135 h012)
          · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h135 | h135
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact nodennppnpp hg hr h123 h124 h125 h126 h134 h135 h136
              · exact False.elim (impossible012false h123 h016 h126 h013 h136 h012)
            · exact False.elim (impossible012false h123 h015 h125 h013 h135 h012)
        · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h134 | h134
          · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h135 | h135
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact nodennpnppp hg hr h123 h124 h125 h126 h134 h135 h136
              · exact nodennpnppn hg hr h123 h124 h125 h126 h134 h135 h136
            · exact False.elim (impossible012false h123 h015 h125 h013 h135 h012)
          · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h135 | h135
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact nodennpnnpp hg hr h123 h124 h125 h126 h134 h135 h136
              · exact nodennpnnpn hg hr h123 h124 h125 h126 h134 h135 h136
            · exact False.elim (impossible012false h123 h015 h125 h013 h135 h012)
      · rcases signs (hg.area_ne (i := 1) (j := 2) (k := 6) (by decide) (by decide) (by decide)) with h126 | h126
        · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h134 | h134
          · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h135 | h135
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact nodennnpppp hg hr h123 h124 h125 h126 h134 h135 h136
              · exact False.elim (impossible012false h123 h016 h126 h013 h136 h012)
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact nodennnppnp hg hr h123 h124 h125 h126 h134 h135 h136
              · exact False.elim (impossible012false h123 h016 h126 h013 h136 h012)
          · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h135 | h135
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact nodennnpnpp hg hr h123 h124 h125 h126 h134 h135 h136
              · exact False.elim (impossible012false h123 h016 h126 h013 h136 h012)
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact nodennnpnnp hg hr h123 h124 h125 h126 h134 h135 h136
              · exact False.elim (impossible012false h123 h016 h126 h013 h136 h012)
        · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 4) (by decide) (by decide) (by decide)) with h134 | h134
          · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h135 | h135
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact nodennnnppp hg hr h123 h124 h125 h126 h134 h135 h136
              · exact nodennnnppn hg hr h123 h124 h125 h126 h134 h135 h136
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact nodennnnpnp hg hr h123 h124 h125 h126 h134 h135 h136
              · exact nodennnnpnn hg hr h123 h124 h125 h126 h134 h135 h136
          · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 5) (by decide) (by decide) (by decide)) with h135 | h135
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact nodennnnnpp hg hr h123 h124 h125 h126 h134 h135 h136
              · exact nodennnnnpn hg hr h123 h124 h125 h126 h134 h135 h136
            · rcases signs (hg.area_ne (i := 1) (j := 3) (k := 6) (by decide) (by decide) (by decide)) with h136 | h136
              · exact nodennnnnnp hg hr h123 h124 h125 h126 h134 h135 h136
              · exact nodennnnnnn hg hr h123 h124 h125 h126 h134 h135 h136

end SierksmaSevenPoints.Cases
