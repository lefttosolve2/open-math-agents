import OMAStatements.S_arxiv_2608_27055

namespace OMA.P_arxiv_2608_27055

open OMA.S_arxiv_2608_27055
open scoped InnerProductSpace

theorem solution : ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P Q : E →ₗ[ℝ] E)
    (hP : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hQ : ∀ x y, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ)
    (hPP : ∀ x, P (P x) = P x) (hQQ : ∀ x, Q (Q x) = Q x)
    (hPQ : ∀ x, P (Q x) = Q x) (hQP : ∀ x, Q (P x) = Q x) (x y : E),
    ‖P x - y‖ ^ 2 - ‖Q x - y‖ ^ 2 =
      ‖(P - Q) x‖ ^ 2 - 2 * ⟪(P - Q) x, (P - Q) y⟫_ℝ := by
  intro E _ _ P Q hP hQ hPP hQQ hPQ hQP x y
  have hPQ_inner : ⟪P x, Q x⟫_ℝ = ‖Q x‖ ^ 2 := by
    conv_lhs => rw [hP, hPQ, ← hQQ x, ← hQ]
    exact real_inner_self_eq_norm_sq (Q x)
  have hnorm_sub : ‖(P - Q) x‖ ^ 2 = ‖P x‖ ^ 2 - ‖Q x‖ ^ 2 := by
    change ‖P x - Q x‖ ^ 2 = _
    rw [norm_sub_sq_real, hPQ_inner]
    ring
  have hinner_sub : ⟪(P - Q) x, (P - Q) y⟫_ℝ = ⟪P x, y⟫_ℝ - ⟪Q x, y⟫_ℝ := by
    change ⟪P x - Q x, P y - Q y⟫_ℝ = _
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    have h1 : ⟪P x, P y⟫_ℝ = ⟪P x, y⟫_ℝ := by rw [← hP, hPP]
    have h2 : ⟪P x, Q y⟫_ℝ = ⟪Q x, y⟫_ℝ := by rw [← hQ, hQP]
    have h3 : ⟪Q x, P y⟫_ℝ = ⟪Q x, y⟫_ℝ := by rw [← hP, hPQ]
    have h4 : ⟪Q x, Q y⟫_ℝ = ⟪Q x, y⟫_ℝ := by rw [← hQ, hQQ]
    rw [h1, h2, h3, h4]
    ring
  rw [norm_sub_sq_real, norm_sub_sq_real, hnorm_sub, hinner_sub]
  ring

end OMA.P_arxiv_2608_27055

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_27055.main := OMA.P_arxiv_2608_27055.solution
