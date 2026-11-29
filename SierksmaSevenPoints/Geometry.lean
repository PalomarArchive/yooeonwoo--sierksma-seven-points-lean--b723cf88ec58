module

public import SierksmaSevenPoints.Defs
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic

@[expose] public section

namespace SierksmaSevenPoints

/-- Twice the oriented area of a triangle. -/
def area {R : Type*} [CommRing R] (a b c : Fin 2 → R) : R :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

/-- Homogeneous determinant of the oriented lines through three pairs of points. -/
def bracket {R : Type*} [CommRing R] (a b c d e f : Fin 2 → R) : R :=
  area c d a * area e f b - area c d b * area e f a

theorem area_cycle (a b c : Point) : area b c a = area a b c := by unfold area; ring

theorem area_swap (a b c : Point) : area b a c = -area a b c := by unfold area; ring

theorem bracket_cycle (a b c d e f : Point) : bracket c d e f a b = bracket a b c d e f := by
  unfold bracket area
  ring

theorem bracket_swap (a b c d e f : Point) : bracket c d a b e f = -bracket a b c d e f := by
  unfold bracket area
  ring

theorem bracket_reverse (a b c d e f : Point) : bracket b a c d e f = -bracket a b c d e f := by
  unfold bracket
  ring

theorem bracket_shared (a b c d f : Point) :
    bracket a b c d c f = area a b c * area c d f := by
  unfold bracket area
  ring

private theorem mem_of_pos_areas {S : Set Point} {a b c q : Point}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (h₀ : 0 < area b c q) (h₁ : 0 < area c a q) (h₂ : 0 < area a b q) :
    q ∈ convexHull ℝ S := by
  have hsum : area b c q + area c a q + area a b q = area a b c := by unfold area; ring
  have ht : 0 < area a b c := by linarith
  let w : Fin 3 → ℝ := ![area b c q / area a b c, area c a q / area a b c, area a b q / area a b c]
  let z : Fin 3 → Point := ![a,b,c]
  apply mem_convexHull_of_exists_fintype w z
  · intro i; fin_cases i <;> simp [w] <;> positivity
  · simp [w, Fin.sum_univ_three, ← add_div, hsum, ht.ne'] 
  · intro i; fin_cases i <;> simp [z, ha, hb, hc]
  · ext j
    fin_cases j <;> simp [w,z,Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul] <;>
      field_simp [ht.ne'] <;> unfold area <;> ring

private noncomputable def cutPoint (a b c d : Point) : Point :=
  (-area c d b / (area c d a - area c d b)) • a +
  (area c d a / (area c d a - area c d b)) • b

private theorem cut_mem {S : Set Point} {a b c d : Point}
    (ha : a ∈ S) (hb : b ∈ S) (hp : 0 < area c d a) (hn : area c d b < 0) :
    cutPoint a b c d ∈ convexHull ℝ S := by
  have hpos : 0 < area c d a - area c d b := by linarith
  apply convex_convexHull ℝ S (subset_convexHull ℝ S ha) (subset_convexHull ℝ S hb)
  · exact div_nonneg (neg_nonneg.mpr hn.le) hpos.le
  · exact div_nonneg hp.le hpos.le
  · rw [← add_div]; field_simp; ring

private theorem cut_symm {a b c d : Point} (hp : 0 < area c d a) (hn : area c d b < 0) :
    cutPoint a b c d = cutPoint d c a b := by
  have he : area a b d - area a b c = area c d a - area c d b := by unfold area; ring
  have hne : area c d a - area c d b ≠ 0 := by linarith
  ext i; fin_cases i <;> simp [cutPoint,Pi.smul_apply,he] <;>
    field_simp [hne] <;> unfold area <;> ring

private theorem cut_side {a b c d e f : Point} (hp : 0 < area c d a) (hn : area c d b < 0)
    (h : 0 < bracket a b c d e f) : 0 < area e f (cutPoint a b c d) := by
  have hpos : 0 < area c d a - area c d b := by linarith
  have he : area e f (cutPoint a b c d) = bracket a b c d e f / (area c d a - area c d b) := by
    unfold cutPoint
    simp only [area, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
    unfold bracket area
    field_simp
    ring_nf at *
  rw [he]
  exact div_pos h hpos

private theorem vertex_mem {x : Fin 7 → Point} {S : Finset (Fin 7)} {i : Fin 7} (hi : i ∈ S) :
    x i ∈ x '' (S : Set (Fin 7)) := ⟨i, hi, rfl⟩

/-- A singleton and two triangles, each oriented counterclockwise around that singleton. -/
theorem singletonWitness (x : Fin 7 → Point) (i a b c d e f : Fin 7)
    (hp : IsThreePartition {{i}, {a,b,c}, {d,e,f}})
    (h₁ : 0 < area (x b) (x c) (x i)) (h₂ : 0 < area (x c) (x a) (x i))
    (h₃ : 0 < area (x a) (x b) (x i)) (h₄ : 0 < area (x e) (x f) (x i))
    (h₅ : 0 < area (x f) (x d) (x i)) (h₆ : 0 < area (x d) (x e) (x i)) :
    IsTverbergPartition x {{i},{a,b,c},{d,e,f}} := by
  refine ⟨hp, x i, ?_⟩
  intro A hA
  simp only [Finset.mem_insert, Finset.mem_singleton] at hA
  rcases hA with rfl | rfl | rfl
  · exact subset_convexHull _ _ (vertex_mem (by simp))
  · exact mem_of_pos_areas (vertex_mem (by simp)) (vertex_mem (by simp)) (vertex_mem (by simp)) h₁ h₂ h₃
  · exact mem_of_pos_areas (vertex_mem (by simp)) (vertex_mem (by simp)) (vertex_mem (by simp)) h₄ h₅ h₆

/-- Two crossing segments and a triangle whose three oriented edges face their crossing. -/
theorem crossingWitness (x : Fin 7 → Point) (a b c d e f g : Fin 7)
    (hp : IsThreePartition {{a,b}, {c,d}, {e,f,g}})
    (ha : 0 < area (x c) (x d) (x a)) (hb : area (x c) (x d) (x b) < 0)
    (hc : area (x a) (x b) (x c) < 0) (hd : 0 < area (x a) (x b) (x d))
    (he : 0 < bracket (x a) (x b) (x c) (x d) (x f) (x g))
    (hf : 0 < bracket (x a) (x b) (x c) (x d) (x g) (x e))
    (hg : 0 < bracket (x a) (x b) (x c) (x d) (x e) (x f)) :
    IsTverbergPartition x {{a,b},{c,d},{e,f,g}} := by
  refine ⟨hp, cutPoint (x a) (x b) (x c) (x d), ?_⟩
  intro A hA
  simp only [Finset.mem_insert, Finset.mem_singleton] at hA
  rcases hA with rfl | rfl | rfl
  · exact cut_mem (vertex_mem (by simp)) (vertex_mem (by simp)) ha hb
  · rw [cut_symm ha hb]
    exact cut_mem (vertex_mem (by simp)) (vertex_mem (by simp)) hd hc
  · exact mem_of_pos_areas (vertex_mem (by simp)) (vertex_mem (by simp)) (vertex_mem (by simp))
      (cut_side ha hb he) (cut_side ha hb hf) (cut_side ha hb hg)

/-- Four distinct verified partitions give the claimed lower bound. -/
theorem fourWitnesses (x : Fin 7 → Point) (P Q R S : Finset (Finset (Fin 7)))
    (hc : ({P,Q,R,S} : Finset _).card = 4)
    (hp : IsTverbergPartition x P) (hq : IsTverbergPartition x Q)
    (hr : IsTverbergPartition x R) (hs : IsTverbergPartition x S) :
    4 ≤ (tverbergPartitions x).card := by
  classical
  rw [← hc]
  apply Finset.card_le_card
  intro T hT
  simp only [Finset.mem_insert, Finset.mem_singleton] at hT
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rcases hT with rfl | rfl | rfl | rfl <;> assumption⟩

end SierksmaSevenPoints

