import OMAStatements.S_arxiv_2608_27055
import Mathlib

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_27055.main := by
  intro E _ _ P Q hP hQ hPP hQQ hPQ hQP x y
  have h1 : ‖P x - y‖ ^ 2 = ‖P x‖ ^ 2 - 2 * ⟪P x, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real (P x) y
  have h2 : ‖Q x - y‖ ^ 2 = ‖Q x‖ ^ 2 - 2 * ⟪Q x, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real (Q x) y
  have h3 : ‖(P - Q) x‖ ^ 2 = ‖P x‖ ^ 2 - 2 * ⟪P x, Q x⟫_ℝ + ‖Q x‖ ^ 2 := by
    rw [LinearMap.sub_apply]
    exact norm_sub_sq_real (P x) (Q x)
  have hPQx : ⟪P x, Q x⟫_ℝ = ‖Q x‖ ^ 2 := by
    calc ⟪P x, Q x⟫_ℝ = ⟪P x, Q (Q x)⟫_ℝ := by rw [hQQ]
      _ = ⟪Q (P x), Q x⟫_ℝ := (hQ (P x) (Q x)).symm
      _ = ⟪Q x, Q x⟫_ℝ := by rw [hQP]
      _ = ‖Q x‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hxy : ⟪(P - Q) x, (P - Q) y⟫_ℝ = ⟪P x, y⟫_ℝ - ⟪Q x, y⟫_ℝ := by
    rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right, inner_sub_right]
    rw [← hP (P x) y, hPP x, ← hQ (P x) y, hQP x, ← hP (Q x) y, hPQ x, ← hQ (Q x) y, hQQ x]
    ring
  rw [h1, h2, h3, hPQx, hxy]
  ring
