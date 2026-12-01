import OMAStatements.S_arxiv_2302_14043
-- Credit: @Oceanswave

/-!
Pathwise inner-product identity (Lemma E.1), optimistic-gradient equivalence (Proposition B.6),
and scalar step-size inequalities (Lemma E.3) for the stochastic past extragradient method.
-/

open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_14043.main := by
  refine ⟨fun E _ _ g ω γ x xh h => ⟨fun k xs => ?_, fun k => ?_⟩,
    fun L μ δ ω hL hμ hδ hω hωL => ?_⟩
  · have h1 : x (k + 1) - xs = (x (k + 1) - xh k) + (xh k - xs) := by abel
    have h2 : x k - xs = (xh k - xs) - (xh k - x k) := by abel
    have h3 : (x (k + 1) - xh k) + (xh k - x k) = -(ω • g k (xh k)) := by
      rw [(h k).1]; abel
    have hn1 : ‖x (k + 1) - xs‖ ^ 2 =
        ‖x (k + 1) - xh k‖ ^ 2 + 2 * ⟪x (k + 1) - xh k, xh k - xs⟫ + ‖xh k - xs‖ ^ 2 := by
      rw [h1, norm_add_sq_real]
    have hn2 : ‖x k - xs‖ ^ 2 =
        ‖xh k - xs‖ ^ 2 - 2 * ⟪xh k - xs, xh k - x k⟫ + ‖xh k - x k‖ ^ 2 := by
      rw [h2, norm_sub_sq_real]
    have hin : ⟪x (k + 1) - xh k, xh k - xs⟫ + ⟪xh k - x k, xh k - xs⟫ =
        -(ω * ⟪g k (xh k), xh k - xs⟫) := by
      rw [← inner_add_left, h3, inner_neg_left, real_inner_smul_left]
    rw [real_inner_comm (xh k - x k) (xh k - xs)] at hn2
    linarith
  · have hx : x (k + 1) = xh (k + 1) + γ • g k (xh k) := by rw [(h k).2]; abel
    rw [(h (k + 1)).2, (h (k + 1)).1, hx, smul_sub]
    abel
  · have h4 : 4 * (ω * L) ≤ 1 := by
      have hpos : (0 : ℝ) < 4 * L := by linarith
      have hmul : ω * (4 * L) ≤ 1 := (le_div_iff₀ hpos).mp hωL
      have heq : 4 * (ω * L) = ω * (4 * L) := by ring
      linarith
    have hωL0 : 0 ≤ ω * L := mul_nonneg hω hL.le
    have hωμ : ω * μ ≤ ω * L := mul_le_mul_of_nonneg_left hμ hω
    have hsq : (ω * L) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
    have hδ2 : 0 ≤ ω ^ 2 * δ := mul_nonneg (sq_nonneg ω) hδ
    have heq1 : 2 * ω * (μ - ω * δ) + 8 * ω ^ 2 * L ^ 2 - 1 =
        2 * (ω * μ) - 2 * (ω ^ 2 * δ) + 8 * (ω * L) ^ 2 - 1 := by ring
    have heq2 : 8 * ω ^ 2 * (δ + L ^ 2) - (1 - ω * μ + 9 * ω ^ 2 * δ) =
        8 * (ω * L) ^ 2 + ω * μ - 1 - ω ^ 2 * δ := by ring
    exact ⟨by linarith, by linarith⟩
