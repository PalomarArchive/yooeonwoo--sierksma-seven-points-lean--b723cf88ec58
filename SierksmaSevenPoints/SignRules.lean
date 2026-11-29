module

public import SierksmaSevenPoints.Normalize
import Mathlib.Tactic

@[expose] public section

namespace SierksmaSevenPoints

/-- The strict sign of a nonzero real number, with `true` indicating positivity. -/
def Sgn (s : Bool) (r : ℝ) : Prop := if s then 0 < r else r < 0

theorem signs {r : ℝ} (h : r ≠ 0) : Sgn true r ∨ Sgn false r :=
  (lt_or_gt_of_ne h).symm

theorem sign_negate {s : Bool} {r : ℝ} (h : Sgn s r) : Sgn (!s) (-r) := by
  cases s <;> simpa [Sgn] using h

theorem sign_mul {s t : Bool} {u v : ℝ} (hu : Sgn s u) (hv : Sgn t v) :
    Sgn (s == t) (u*v) := by
  cases s <;> cases t <;> simp [Sgn] at * <;>
    first | exact mul_pos hu hv | exact mul_pos_of_neg_of_neg hu hv |
      exact mul_neg_of_neg_of_pos hu hv | exact mul_neg_of_pos_of_neg hu hv

theorem sign_sub {s : Bool} {u v : ℝ} (hu : Sgn s u) (hv : Sgn (!s) v) :
    Sgn s (u-v) := by
  cases s <;> simp [Sgn] at * <;> linarith

theorem sign_unit {s t : Bool} {a b c d e f : Point}
    (ha : Sgn s (area c d a)) (hb : Sgn (!s) (area c d b))
    (hc : Sgn t (area e f a)) (hd : Sgn t (area e f b)) :
    Sgn (s == t) (bracket a b c d e f) := by
  apply sign_sub (sign_mul ha hd)
  cases s <;> cases t <;> exact sign_mul hb hc

theorem sign_shared {s t : Bool} {a b c d f : Point}
    (h₁ : Sgn s (area a b c)) (h₂ : Sgn t (area c d f)) :
    Sgn (s == t) (bracket a b c d c f) := by
  rw [bracket_shared]
  exact sign_mul h₁ h₂

/-- Affine parameter at which the line through `c,d` meets the line from `a` to `b`. -/
noncomputable def cut (a b c d : Point) : ℝ := area c d a / (area c d a - area c d b)

/-- Comparing two cuts amounts to a three-line determinant test. -/
theorem cut_lt {s t : Bool} {a b c d e f : Point}
    (h₁ : Sgn s (area c d a)) (h₂ : Sgn (!s) (area c d b))
    (h₃ : Sgn t (area e f a)) (h₄ : Sgn (!t) (area e f b))
    (h : Sgn (s == t) (bracket a b c d e f)) : cut a b c d < cut a b e f := by
  have hx := sign_sub h₁ h₂
  have hy := sign_sub h₃ h₄
  have hn {v : ℝ} {b : Bool} (hv : Sgn b v) : v ≠ 0 := by
    cases b <;> simp [Sgn] at hv <;> first | exact ne_of_lt hv | exact ne_of_gt hv
  have H : cut a b e f - cut a b c d = bracket a b c d e f /
      ((area c d a - area c d b) * (area e f a - area e f b)) := by
    unfold cut bracket
    field_simp [hn hx, hn hy]
    ring
  apply sub_pos.mp
  rw [H]
  have hm := sign_mul hx hy
  cases hst : (s == t) <;> simp [hst, Sgn] at h hm <;>
    first | exact div_pos h hm | exact div_pos_of_neg_of_neg h hm

/-- Linear dependence of four homogeneous point vectors, tested against a line. -/
theorem areaRelation (p q a b c d : Point) :
    area b c d * area p q a - area a c d * area p q b +
    area a b d * area p q c - area a b c * area p q d = 0 := by
  unfold area
  ring

theorem four {x : Fin 7 → Point} {P Q R S : Finset (Finset (Fin 7))}
    (hp : IsTverbergPartition x P) (hq : IsTverbergPartition x Q)
    (hr : IsTverbergPartition x R) (hs : IsTverbergPartition x S)
    (hc : ({P,Q,R,S} : Finset _).card = 4) : 4 ≤ (tverbergPartitions x).card :=
  fourWitnesses x P Q R S hc hp hq hr hs

end SierksmaSevenPoints

