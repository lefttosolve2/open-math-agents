import OMAStatements.S_arxiv_1911_12041

open OMA.S_arxiv_1911_12041
open scoped InnerProductSpace

private theorem residual_bound {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {T : K → K} (hT : Cutter T) {z y : K} (hz : T z = z) :
    ‖y - T y‖ ^ 2 ≤ ⟪y - T y, y - z⟫_ℝ := by
  have hc := hT.2 y z hz
  rw [show T y - y = -(y - T y) by abel, inner_neg_left] at hc
  rw [show y - z = (y - T y) + (T y - z) by abel, inner_add_right,
    real_inner_self_eq_norm_sq]
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12041.main := by
  intro H K _ _ _ _ _ _ A T γ hγ hstep hT hex
  obtain ⟨z, hz⟩ := hex
  let V (x : H) := x - γ • A.adjoint (A x - T (A x))
  have hVz (x : H) (hx : T (A x) = A x) : V x = x := by simp [V, hx]
  change Cutter V
  refine ⟨⟨z, hVz z hz⟩, ?_⟩
  intro x w hw
  have hfix : T (A w) = A w := by
    let d := A w - T (A w)
    have hd : A.adjoint d = 0 := by
      have hs : γ • A.adjoint d = 0 := sub_eq_self.mp hw
      exact (smul_eq_zero.mp hs).resolve_left (ne_of_gt hγ)
    have hn := residual_bound hT hz (y := A w)
    change ‖d‖ ^ 2 ≤ ⟪d, A w - A z⟫_ℝ at hn
    rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_left, hd, inner_zero_left] at hn
    have hdn : ‖d‖ = 0 := by nlinarith [norm_nonneg d]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hdn)).symm
  let d := A x - T (A x)
  let b := A.adjoint d
  have hinner : ‖d‖ ^ 2 ≤ ⟪b, x - w⟫_ℝ := by
    change ‖d‖ ^ 2 ≤ ⟪A.adjoint d, x - w⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left, map_sub]
    exact residual_bound hT hfix
  have hnorm : ‖b‖ ≤ ‖A‖ * ‖d‖ := by
    simpa [b] using A.adjoint.le_opNorm d
  have hcoef : γ * ‖A‖ ^ 2 ≤ 1 := by
    by_cases hA : ‖A‖ = 0
    · simp [hA]
    · exact ((lt_div_iff₀ (sq_pos_of_ne_zero hA)).mp hstep).le
  have hsq : γ * ‖b‖ ^ 2 ≤ ‖d‖ ^ 2 := calc
    γ * ‖b‖ ^ 2 ≤ γ * (‖A‖ * ‖d‖) ^ 2 := by gcongr
    _ = (γ * ‖A‖ ^ 2) * ‖d‖ ^ 2 := by ring
    _ ≤ ‖d‖ ^ 2 := by simpa using mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖d‖)
  change ⟪x - γ • b - x, x - γ • b - w⟫_ℝ ≤ 0
  rw [show x - γ • b - x = -(γ • b) by abel,
    show x - γ • b - w = (x - w) - γ • b by abel,
    inner_neg_left, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  exact neg_nonpos.mpr (mul_nonneg hγ.le (sub_nonneg.mpr (hsq.trans hinner)))
