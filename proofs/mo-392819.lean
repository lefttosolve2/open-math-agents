import OMAStatements.S_mo_392819
import Mathlib

open Filter Topology MeasureTheory

private lemma op_bound_helper {𝕜 : Type} [RCLike 𝕜] {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (A S B St : H →L[𝕜] H)
    (r : ℝ) (hr : ‖B‖ ≤ r) (hr1 : r < 1) (hA1 : ‖A‖ ≤ 1) :
    (1 - r ^ 2) * ‖S - St‖ ≤
      ‖S - St + A * S * ContinuousLinearMap.adjoint A -
        B * St * ContinuousLinearMap.adjoint B‖ +
      2 * ‖S‖ * ‖B - A‖ := by
  set D := S - St
  set Z := S - St + A * S * ContinuousLinearMap.adjoint A -
    B * St * ContinuousLinearMap.adjoint B
  have hD_eq : D = Z - B * D * ContinuousLinearMap.adjoint B -
      (A * S * ContinuousLinearMap.adjoint A - B * S * ContinuousLinearMap.adjoint B) := by
    simp only [D, Z, mul_sub, sub_mul]
    abel
  have hdiff_eq : A * S * ContinuousLinearMap.adjoint A - B * S * ContinuousLinearMap.adjoint B =
      (A - B) * S * ContinuousLinearMap.adjoint A +
      B * S * ContinuousLinearMap.adjoint (A - B) := by
    rw [map_sub, mul_sub, sub_mul, sub_mul]
    abel
  have hB_nonneg : 0 ≤ ‖B‖ := norm_nonneg B
  have hr_nonneg : 0 ≤ r := le_trans hB_nonneg hr
  have h_adj_B : ‖ContinuousLinearMap.adjoint B‖ = ‖B‖ := by
    exact LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint B
  have h_adj_A : ‖ContinuousLinearMap.adjoint A‖ = ‖A‖ := by
    exact LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint A
  have h_adj_AB : ‖ContinuousLinearMap.adjoint (A - B)‖ = ‖A - B‖ := by
    exact LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (A - B)
  have h1 : ‖B * D * ContinuousLinearMap.adjoint B‖ ≤ r ^ 2 * ‖D‖ := by
    calc ‖B * D * ContinuousLinearMap.adjoint B‖
        ≤ ‖B * D‖ * ‖ContinuousLinearMap.adjoint B‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖B‖ * ‖D‖) * ‖ContinuousLinearMap.adjoint B‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ = ‖B‖ ^ 2 * ‖D‖ := by rw [h_adj_B]; ring
      _ ≤ r ^ 2 * ‖D‖ := by
          gcongr
  have h2 : ‖A * S * ContinuousLinearMap.adjoint A - B * S * ContinuousLinearMap.adjoint B‖ ≤
      2 * ‖S‖ * ‖B - A‖ := by
    rw [hdiff_eq]
    have h2a : ‖(A - B) * S * ContinuousLinearMap.adjoint A‖ ≤ ‖B - A‖ * ‖S‖ * 1 := by
      calc ‖(A - B) * S * ContinuousLinearMap.adjoint A‖
          ≤ ‖(A - B) * S‖ * ‖ContinuousLinearMap.adjoint A‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖A - B‖ * ‖S‖) * ‖ContinuousLinearMap.adjoint A‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ = ‖B - A‖ * ‖S‖ * ‖A‖ := by rw [h_adj_A, norm_sub_rev]
        _ ≤ ‖B - A‖ * ‖S‖ * 1 := by
            gcongr
    have h2b : ‖B * S * ContinuousLinearMap.adjoint (A - B)‖ ≤ 1 * ‖S‖ * ‖B - A‖ := by
      calc ‖B * S * ContinuousLinearMap.adjoint (A - B)‖
          ≤ ‖B * S‖ * ‖ContinuousLinearMap.adjoint (A - B)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖B‖ * ‖S‖) * ‖ContinuousLinearMap.adjoint (A - B)‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ = ‖B‖ * ‖S‖ * ‖B - A‖ := by rw [h_adj_AB, norm_sub_rev]
        _ ≤ 1 * ‖S‖ * ‖B - A‖ := by
            gcongr
            exact le_trans hr hr1.le
    calc ‖(A - B) * S * ContinuousLinearMap.adjoint A +
          B * S * ContinuousLinearMap.adjoint (A - B)‖
        ≤ ‖(A - B) * S * ContinuousLinearMap.adjoint A‖ +
          ‖B * S * ContinuousLinearMap.adjoint (A - B)‖ := norm_add_le _ _
      _ ≤ ‖B - A‖ * ‖S‖ * 1 + 1 * ‖S‖ * ‖B - A‖ := add_le_add h2a h2b
      _ = 2 * ‖S‖ * ‖B - A‖ := by ring
  have hD_le : ‖D‖ ≤ ‖Z‖ + r ^ 2 * ‖D‖ + 2 * ‖S‖ * ‖B - A‖ := by
    calc ‖D‖ = ‖Z - B * D * ContinuousLinearMap.adjoint B -
          (A * S * ContinuousLinearMap.adjoint A - B * S * ContinuousLinearMap.adjoint B)‖ := by
          rw [← hD_eq]
      _ ≤ ‖Z - B * D * ContinuousLinearMap.adjoint B‖ +
          ‖A * S * ContinuousLinearMap.adjoint A - B * S * ContinuousLinearMap.adjoint B‖ :=
          norm_sub_le _ _
      _ ≤ (‖Z‖ + ‖B * D * ContinuousLinearMap.adjoint B‖) +
          ‖A * S * ContinuousLinearMap.adjoint A - B * S * ContinuousLinearMap.adjoint B‖ := by
          gcongr
          exact norm_sub_le _ _
      _ ≤ ‖Z‖ + r ^ 2 * ‖D‖ + 2 * ‖S‖ * ‖B - A‖ := by
          gcongr
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_392819.main := by
  intro 𝕜 _ H _ _ _ Ω _ μ _ A S Ah St hA hAh hSt ε hε
  set r : ℝ := (‖A‖ + 1) / 2
  have hr_gt : ‖A‖ < r := by simp only [r]; linarith
  have hr_lt : r < 1 := by simp only [r]; linarith
  have hr_nonneg : 0 ≤ r := le_trans (norm_nonneg A) hr_gt.le
  have hc_pos : 0 < 1 - r ^ 2 := by nlinarith
  set δ₁ : ℝ := r - ‖A‖
  have hδ₁_pos : 0 < δ₁ := sub_pos.mpr hr_gt
  set δ₂ : ℝ := (1 - r ^ 2) * ε / 2
  have hδ₂_pos : 0 < δ₂ := div_pos (mul_pos hc_pos hε) two_pos
  set δ₃ : ℝ := min δ₁ ((1 - r ^ 2) * ε / (2 * (2 * ‖S‖ + 1)))
  have hS_pos : 0 < 2 * ‖S‖ + 1 := by positivity
  have hδ₃_pos : 0 < δ₃ := lt_min hδ₁_pos (div_pos (mul_pos hc_pos hε) (mul_pos two_pos hS_pos))
  have h_sub : ∀ T : ℕ, {ω | ε ≤ ‖S - St T ω‖} ⊆
      {ω | δ₃ ≤ ‖Ah T ω - A‖} ∪
      {ω | δ₂ ≤ ‖S - St T ω + A * S * ContinuousLinearMap.adjoint A -
        Ah T ω * St T ω * ContinuousLinearMap.adjoint (Ah T ω)‖} := by
    intro T ω hω
    by_contra h_not
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at h_not
    rcases h_not with ⟨hB_close, hZ_small⟩
    have hB_le_r : ‖Ah T ω‖ ≤ r := by
      have h1 : ‖Ah T ω‖ ≤ ‖Ah T ω - A‖ + ‖A‖ := by
        simpa [sub_add_cancel] using norm_add_le (Ah T ω - A) A
      have h2 : ‖Ah T ω - A‖ < δ₁ := lt_of_lt_of_le hB_close (min_le_left _ _)
      linarith
    have h_bound := op_bound_helper A S (Ah T ω) (St T ω) r hB_le_r hr_lt hA.le
    have h_lhs : (1 - r ^ 2) * ε ≤ (1 - r ^ 2) * ‖S - St T ω‖ :=
      mul_le_mul_of_nonneg_left hω hc_pos.le
    have h_rhs1 : ‖S - St T ω + A * S * ContinuousLinearMap.adjoint A -
        Ah T ω * St T ω * ContinuousLinearMap.adjoint (Ah T ω)‖ < (1 - r ^ 2) * ε / 2 :=
      hZ_small
    have h_rhs2 : 2 * ‖S‖ * ‖Ah T ω - A‖ < (1 - r ^ 2) * ε / 2 := by
      have hB_lt : ‖Ah T ω - A‖ < (1 - r ^ 2) * ε / (2 * (2 * ‖S‖ + 1)) :=
        lt_of_lt_of_le hB_close (min_le_right _ _)
      calc 2 * ‖S‖ * ‖Ah T ω - A‖
          ≤ (2 * ‖S‖ + 1) * ‖Ah T ω - A‖ := by
            nlinarith [norm_nonneg (Ah T ω - A)]
        _ < (2 * ‖S‖ + 1) * ((1 - r ^ 2) * ε / (2 * (2 * ‖S‖ + 1))) :=
            mul_lt_mul_of_pos_left hB_lt hS_pos
        _ = (1 - r ^ 2) * ε / 2 := by field_simp
    linarith
  have h_le : ∀ T : ℕ, μ {ω | ε ≤ ‖S - St T ω‖} ≤
      μ {ω | δ₃ ≤ ‖Ah T ω - A‖} +
      μ {ω | δ₂ ≤ ‖S - St T ω + A * S * ContinuousLinearMap.adjoint A -
        Ah T ω * St T ω * ContinuousLinearMap.adjoint (Ah T ω)‖} := by
    intro T
    exact le_trans (measure_mono (h_sub T)) (measure_union_le _ _)
  have h_tendsto_sum : Tendsto (fun T => μ {ω | δ₃ ≤ ‖Ah T ω - A‖} +
      μ {ω | δ₂ ≤ ‖S - St T ω + A * S * ContinuousLinearMap.adjoint A -
        Ah T ω * St T ω * ContinuousLinearMap.adjoint (Ah T ω)‖}) atTop (𝓝 0) := by
    simpa only [add_zero] using (hAh δ₃ hδ₃_pos).add (hSt δ₂ hδ₂_pos)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_tendsto_sum
    (fun _ => bot_le) h_le
