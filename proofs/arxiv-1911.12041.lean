import OMAStatements.S_arxiv_1911_12041
import Mathlib

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12041.main := by
  intro H K _ _ _ _ _ _ A T γ hγ hγA hT ⟨w0, hw0⟩
  obtain ⟨-, hTc⟩ := hT
  have hA : 0 < ‖A‖ := by
    rcases (norm_nonneg A).lt_or_eq with h | h
    · exact h
    · rw [← h] at hγA; simp at hγA; linarith
  have hγA' : γ * ‖A‖ ^ 2 < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hγA; linarith
  have hadj : ∀ y : K, ‖(ContinuousLinearMap.adjoint A) y‖ ≤ ‖A‖ * ‖y‖ := by
    intro y
    have := (ContinuousLinearMap.adjoint A).le_opNorm y
    rwa [LinearIsometryEquiv.norm_map] at this
  -- fixed points of the Landweber operator
  have hfix : ∀ w : H, w - γ • (ContinuousLinearMap.adjoint A) (A w - T (A w)) = w → T (A w) = A w := by
    intro w hw
    have h1 : (ContinuousLinearMap.adjoint A) (A w - T (A w)) = 0 := by
      have : γ • (ContinuousLinearMap.adjoint A) (A w - T (A w)) = 0 := by
        have := congrArg (fun z => w - z) hw
        simpa using this
      exact (smul_eq_zero.mp this).resolve_left hγ.ne'
    have h2 := hTc (A w) (A w0) hw0
    have h3 : ⟪T (A w) - A w, A w - A w0⟫_ℝ = 0 := by
      rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_left, ← neg_sub, map_neg, h1]
      simp
    have h4 : T (A w) - A w0 = (T (A w) - A w) + (A w - A w0) := by abel
    rw [h4, inner_add_right, h3, add_zero, real_inner_self_eq_norm_sq] at h2
    have : ‖T (A w) - A w‖ = 0 := by nlinarith [norm_nonneg (T (A w) - A w)]
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  refine ⟨⟨w0, by simp [hw0]⟩, ?_⟩
  intro x w hw
  have hTw := hfix w hw
  set e := A x - T (A x) with he
  set v := (ContinuousLinearMap.adjoint A) e with hv
  have hc := hTc (A x) (A w) hTw
  have hc' : ‖e‖ ^ 2 ≤ ⟪e, A x - A w⟫_ℝ := by
    have h4 : T (A x) - A x = -e := by rw [he]; abel
    have h5 : T (A x) - A w = -e + (A x - A w) := by rw [he]; abel
    rw [h4, h5, inner_add_right, inner_neg_left, inner_neg_right, neg_neg,
      real_inner_self_eq_norm_sq] at hc
    rw [inner_neg_left] at hc
    linarith
  have hvx : ⟪v, x - w⟫_ℝ = ⟪e, A x - A w⟫_ℝ := by
    rw [hv, ContinuousLinearMap.adjoint_inner_left, map_sub]
  have hvn : ‖v‖ ≤ ‖A‖ * ‖e‖ := hadj e
  have g1 : x - γ • v - x = -(γ • v) := by abel
  have g2 : x - γ • v - w = (x - w) - γ • v := by abel
  rw [g1, g2, inner_neg_left, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hvx]
  have hv2 : ‖v‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖e‖ ^ 2 := by
    have := mul_le_mul hvn hvn (norm_nonneg _) (by positivity)
    nlinarith
  have hE := sq_nonneg ‖e‖
  nlinarith [mul_le_mul_of_nonneg_left hv2 (sq_nonneg γ), mul_le_mul_of_nonneg_left hc' hγ.le,
    mul_nonneg (mul_nonneg hγ.le hE) (sub_nonneg.mpr hγA'.le)]
