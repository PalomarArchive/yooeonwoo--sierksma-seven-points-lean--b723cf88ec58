module

public import SierksmaSevenPoints.Geometry
public import SierksmaSevenPoints.Limit
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

@[expose] public section

namespace SierksmaSevenPoints

open Filter Set Polynomial
open scoped Topology Polynomial

/-- Coordinate comparisons, triangle orientations, and three-line determinants. -/
def test {R : Type*} [CommRing R] (k : Fin 3) (p : Fin 7 → Fin 7) (x : Fin 7 → Fin 2 → R) : R :=
  match k with
  | 0 => x (p 0) 0 - x (p 1) 0
  | 1 => area (x (p 0)) (x (p 1)) (x (p 2))
  | 2 => bracket (x (p 0)) (x (p 1)) (x (p 2)) (x (p 3)) (x (p 4)) (x (p 5))

/-- All non-identically-zero tests have nonzero value. Repeated labels are allowed in a test. -/
def Generic (x : Fin 7 → Point) : Prop :=
  ∀ k p, (∃ y : Fin 7 → Point, test k p y ≠ 0) → test k p x ≠ 0

theorem Generic.comp {x : Fin 7 → Point} (hx : Generic x) (e : Equiv.Perm (Fin 7)) :
    Generic (x ∘ e) := by
  intro k p hy
  obtain ⟨y,hy⟩ := hy
  suffices H : test k (e ∘ p) x ≠ 0 from by fin_cases k <;> exact H
  apply hx
  refine ⟨y ∘ e.symm, ?_⟩
  fin_cases k <;> simpa [test, Function.comp_def] using hy

private theorem dense_test (k : Fin 3) (p : Fin 7 → Fin 7)
    (h : ∃ y : Fin 7 → Point, test k p y ≠ 0) :
    Dense {x : Fin 7 → Point | test k p x ≠ 0} := by
  obtain ⟨y,hy⟩ := h
  intro x
  let path (t : ℝ) (i : Fin 7) (j : Fin 2) := x i j + t * (y i j - x i j)
  let line (i : Fin 7) (j : Fin 2) : ℝ[X] := C (x i j) + X * C (y i j - x i j)
  let F : ℝ[X] := test k p line
  have he (t : ℝ) : F.eval t = test k p (path t) := by
    fin_cases k <;> simp [F, test, area, bracket, line, path]
  have h₁ : path 1 = y := by ext i j; simp [path]
  have h₀ : path 0 = x := by ext i j; simp [path]
  have hn : F ≠ 0 := by
    intro hz
    apply hy
    rw [← h₁, ← he, hz, eval_zero]
  have hev := (Polynomial.eventually_eval_ne_zero_cofinite hn).filter_mono (nhdsNE_le_cofinite 0)
  have hc : Continuous path := by dsimp [path]; fun_prop
  have ht : Tendsto path (𝓝[≠] 0) (𝓝 x) := h₀ ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto ht
  exact hev.mono (fun t h => show test k p (path t) ≠ 0 by rwa [← he])

/-- Configurations avoiding accidental collinearities and line concurrences are dense. -/
theorem dense_generic : Dense {x | Generic x} := by
  classical
  let U (a : Fin 3 × (Fin 7 → Fin 7)) : Set (Fin 7 → Point) :=
    if ∃ y : Fin 7 → Point, test a.1 a.2 y ≠ 0 then {x | test a.1 a.2 x ≠ 0} else univ
  have hop (a) : IsOpen (U a) := by
    dsimp [U]
    split_ifs
    · apply isOpen_ne_fun _ continuous_const
      obtain ⟨k,p⟩ := a
      fin_cases k <;> unfold test <;> simp only [bracket, area] <;> fun_prop
    · exact isOpen_univ
  have hden (a) : Dense (U a) := by
    dsimp [U]
    split_ifs with h
    · exact dense_test _ _ h
    · exact dense_univ
  apply (dense_iInter_of_isOpen hop hden).mono
  intro x hx k p h
  simpa [U, h] using mem_iInter.mp hx (k,p)

/-- It suffices to prove any fixed cardinality bound on generic configurations. -/
theorem of_generic_bound {n : ℕ} (h : ∀ x, Generic x → n ≤ (tverbergPartitions x).card)
    (x : Fin 7 → Point) : n ≤ (tverbergPartitions x).card :=
  (isClosed_partitionCount n).closure_subset_iff.mpr (fun y hy => h y hy) (dense_generic x)

end SierksmaSevenPoints

