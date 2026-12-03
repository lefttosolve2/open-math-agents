import OMAStatements.S_arxiv_2608_27055
import Mathlib

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_27055.main := by
  intro E _ _ P Q hP hQ hPP hQQ hPQ hQP x y
  have hab : ⟪P x, Q x⟫_ℝ = ‖Q x‖ ^ 2 := by
    calc ⟪P x, Q x⟫_ℝ = ⟪x, P (Q x)⟫_ℝ := hP _ _
      _ = ⟪x, Q x⟫_ℝ := by rw [hPQ]
      _ = ⟪x, Q (Q x)⟫_ℝ := by rw [hQQ]
      _ = ⟪Q x, Q x⟫_ℝ := (hQ _ _).symm
      _ = ‖Q x‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hy : ⟪(P - Q) x, (P - Q) y⟫_ℝ = ⟪P x - Q x, y⟫_ℝ := by
    simp only [LinearMap.sub_apply]
    calc ⟪P x - Q x, P y - Q y⟫_ℝ = ⟪P x - Q x, P y⟫_ℝ - ⟪P x - Q x, Q y⟫_ℝ :=
          inner_sub_right _ _ _
      _ = ⟪P (P x - Q x), y⟫_ℝ - ⟪Q (P x - Q x), y⟫_ℝ := by rw [hP, hQ]
      _ = ⟪P x - Q x, y⟫_ℝ - ⟪Q x - Q x, y⟫_ℝ := by
          rw [map_sub, map_sub, hPP, hPQ, hQP, hQQ]
      _ = ⟪P x - Q x, y⟫_ℝ := by simp
  rw [hy]
  simp only [LinearMap.sub_apply]
  rw [norm_sub_sq_real (P x) y, norm_sub_sq_real (Q x) y, norm_sub_sq_real (P x) (Q x), hab,
    inner_sub_left]
  ring
