import OMAStatements.S_mo_207466
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Tactic

namespace D8HalflineBall
open Set

theorem homeomorphic : Nonempty ((Ioi (0 : ℝ)) ≃ₜ Metric.ball (0 : ℝ) 1) :=
  ⟨Real.expOrderIso.toHomeomorph.symm.trans Homeomorph.unitBall⟩

theorem no_bilipschitz :
    ¬ ∃ (f : Ioi (0 : ℝ) → Metric.ball (0 : ℝ) 1) (K : ℝ), 0 < K ∧
      Function.Surjective f ∧
      ∀ x y, dist x y ≤ K * dist (f x) (f y) ∧
        dist (f x) (f y) ≤ K * dist x y := by
  rintro ⟨f, K, hK, _, hLip⟩
  let x : Ioi (0 : ℝ) := ⟨2 * K + 2, show (0 : ℝ) < 2 * K + 2 from by linarith⟩
  let y : Ioi (0 : ℝ) := ⟨1, by norm_num⟩
  have hdist : dist (f x) (f y) < 2 := by
    calc
      dist (f x) (f y) = dist (f x : ℝ) (f y : ℝ) := rfl
      _ ≤ dist (f x : ℝ) 0 + dist 0 (f y : ℝ) := dist_triangle _ _ _
      _ < 1 + 1 := add_lt_add (f x).property (by rw [dist_comm]; exact (f y).property)
      _ = 2 := by norm_num
  have hm := mul_lt_mul_of_pos_left hdist hK
  have hl := (hLip x y).1
  change dist (2 * K + 2 : ℝ) 1 ≤ K * dist (f x) (f y) at hl
  rw [Real.dist_eq, abs_of_nonneg (by linarith)] at hl
  linarith

theorem full_target : ∃ (U : Set ℝ) (g : ℝ → ℝ),
    ContDiff ℝ 1 g ∧ U = {x | 0 < g x} ∧ (∀ x, g x = 0 → deriv g x ≠ 0) ∧
    Nonempty (U ≃ₜ Metric.ball (0 : ℝ) 1) ∧
    ¬ ∃ (f : U → Metric.ball (0 : ℝ) 1) (K : ℝ), 0 < K ∧ Function.Surjective f ∧
      ∀ x y, dist x y ≤ K * dist (f x) (f y) ∧
        dist (f x) (f y) ≤ K * dist x y := by
  refine ⟨Ioi 0, id, contDiff_id, rfl, ?_, homeomorphic, no_bilipschitz⟩
  intro x hx
  simp

end D8HalflineBall

/-- A positive half-line gives a nonempty smooth boundary and the required obstruction. -/
theorem OMA.solution : type_of% @OMA.S_mo_207466.main := by
  exact D8HalflineBall.full_target
