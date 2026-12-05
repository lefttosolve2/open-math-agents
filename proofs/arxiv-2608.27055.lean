import OMAStatements.S_arxiv_2608_27055
import Mathlib

/-!
Expand all squared norms into inner products. Since `P` and `Q` are symmetric idempotents with
`P Q = Q P = Q`, one has `⟪P x, Q x⟫ = ‖Q x‖ ^ 2`, `⟪P x, P y⟫ = ⟪P x, y⟫` and
`⟪P x, Q y⟫ = ⟪Q x, P y⟫ = ⟪Q x, Q y⟫ = ⟪Q x, y⟫`; both sides then equal
`‖P x‖ ^ 2 - ‖Q x‖ ^ 2 - 2 ⟪P x, y⟫ + 2 ⟪Q x, y⟫`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_27055.main := by
  intro E _ _ P Q hP hQ hPP hQQ hPQ hQP x y
  have e1 : inner ℝ (P x) (Q x) = ‖Q x‖ ^ 2 := by
    calc inner ℝ (P x) (Q x) = inner ℝ x (P (Q x)) := hP x (Q x)
      _ = inner ℝ x (Q (Q x)) := by rw [hPQ, hQQ]
      _ = inner ℝ (Q x) (Q x) := (hQ x (Q x)).symm
      _ = ‖Q x‖ ^ 2 := real_inner_self_eq_norm_sq _
  have e2 : inner ℝ (P x) (P y) = inner ℝ (P x) y := by
    rw [← hP (P x) y, hPP]
  have e3 : inner ℝ (P x) (Q y) = inner ℝ (Q x) y := by
    rw [← hQ (P x) y, hQP]
  have e4 : inner ℝ (Q x) (P y) = inner ℝ (Q x) y := by
    rw [← hP (Q x) y, hPQ]
  have e5 : inner ℝ (Q x) (Q y) = inner ℝ (Q x) y := by
    rw [← hQ (Q x) y, hQQ]
  simp only [LinearMap.sub_apply, norm_sub_sq_real, inner_sub_left, inner_sub_right,
    e1, e2, e3, e4, e5]
  ring
