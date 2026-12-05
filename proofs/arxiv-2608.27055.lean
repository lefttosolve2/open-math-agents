import OMAStatements.S_arxiv_2608_27055
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_27055.main := by

  intro E _ _ P Q hP hQ hPP hQQ hPQ hQP x y
  have k1 : inner ℝ (P x) (Q x) = inner ℝ (Q x) (Q x) := by
    rw [hP, hPQ, hQ x (Q x), hQQ]
  have k2 : inner ℝ (P x) (P y) = inner ℝ (P x) y := by
    rw [← hP, hPP]
  have k3 : inner ℝ (P x) (Q y) = inner ℝ (Q x) y := by
    rw [hP, hPQ, hQ]
  have k4 : inner ℝ (Q x) (P y) = inner ℝ (Q x) y := by
    rw [← hP, hPQ]
  have k5 : inner ℝ (Q x) (Q y) = inner ℝ (Q x) y := by
    rw [← hQ, hQQ]
  have e1 : ‖P x - y‖ ^ 2 = ‖P x‖ ^ 2 - 2 * inner ℝ (P x) y + ‖y‖ ^ 2 := norm_sub_sq_real _ _
  have e2 : ‖Q x - y‖ ^ 2 = ‖Q x‖ ^ 2 - 2 * inner ℝ (Q x) y + ‖y‖ ^ 2 := norm_sub_sq_real _ _
  have e3 : ‖(P - Q) x‖ ^ 2 = ‖P x‖ ^ 2 - 2 * inner ℝ (P x) (Q x) + ‖Q x‖ ^ 2 := by
    rw [LinearMap.sub_apply]
    exact norm_sub_sq_real _ _
  have e4 : inner ℝ ((P - Q) x) ((P - Q) y) = inner ℝ (P x) (P y) - inner ℝ (P x) (Q y)
      - inner ℝ (Q x) (P y) + inner ℝ (Q x) (Q y) := by
    rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  have e5 : inner ℝ (Q x) (Q x) = ‖Q x‖ ^ 2 := real_inner_self_eq_norm_sq _
  linarith [e1, e2, e3, e4, k1, k2, k3, k4, k5, e5]
