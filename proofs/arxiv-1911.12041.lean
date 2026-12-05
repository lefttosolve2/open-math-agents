import OMAStatements.S_arxiv_1911_12041

open OMA.S_arxiv_1911_12041

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12041.main := by
  intro H K _ _ _ _ _ _ A T γ hγ hγA hT hw0
  rcases hw0 with ⟨w0, hw0⟩
  have hApos : 0 < ‖A‖ := by
    by_contra h
    have h0 : ‖A‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg A)
    rw [h0] at hγA
    norm_num at hγA
    linarith
  have hγA2 : γ * ‖A‖ ^ 2 < 1 := by
    have hsq : 0 < ‖A‖ ^ 2 := pow_pos hApos 2
    exact (lt_div_iff₀ hsq).mp hγA
  refine ⟨⟨w0, ?_⟩, ?_⟩
  · simp [hw0]
  · intro x w hw
    have hadj0 : A.adjoint (A w - T (A w)) = 0 := by
      have h1 : γ • A.adjoint (A w - T (A w)) = 0 := sub_eq_self.mp hw
      exact (smul_eq_zero.mp h1).resolve_left (ne_of_gt hγ)
    have hTw : T (A w) = A w := by
      have hc := hT.2 (A w) (A w0) hw0
      have hsplit : T (A w) - A w0 = (T (A w) - A w) + A (w - w0) := by
        rw [map_sub]
        abel
      rw [hsplit, inner_add_right, real_inner_self_eq_norm_sq] at hc
      have horth : inner ℝ (T (A w) - A w) (A (w - w0)) = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_left]
        have hneg : T (A w) - A w = -(A w - T (A w)) := by abel
        rw [hneg, map_neg, hadj0, neg_zero, inner_zero_left]
      rw [horth, add_zero] at hc
      have hnorm : ‖T (A w) - A w‖ = 0 := by
        nlinarith [norm_nonneg (T (A w) - A w)]
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
    set v : K := A x - T (A x)
    set d : H := A.adjoint v
    have hlhs : (x - γ • d) - x = -(γ • d) := by abel
    have hrhs : (x - γ • d) - w = (x - w) - γ • d := by abel
    rw [hlhs, hrhs, inner_neg_left, inner_smul_left, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    have hdxw : ‖v‖ ^ 2 ≤ inner ℝ d (x - w) := by
      have h1 : inner ℝ d (x - w) = inner ℝ v (A x - A w) := by
        rw [ContinuousLinearMap.adjoint_inner_left, map_sub]
      rw [h1]
      have h2 : A x - A w = v + (T (A x) - A w) := by
        dsimp only [v]
        abel
      rw [h2, inner_add_right, real_inner_self_eq_norm_sq]
      have hcut : inner ℝ (T (A x) - A x) (T (A x) - A w) ≤ 0 := hT.2 (A x) (A w) hTw
      have hvneg : v = -(T (A x) - A x) := by
        dsimp only [v]
        abel
      rw [hvneg, inner_neg_left]
      linarith
    have hdnorm : ‖d‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖v‖ ^ 2 := by
      have h1 : ‖d‖ ≤ ‖A.adjoint‖ * ‖v‖ := ContinuousLinearMap.le_opNorm A.adjoint v
      have h2 : ‖A.adjoint‖ = ‖A‖ := LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint A
      rw [h2] at h1
      have h3 : 0 ≤ ‖d‖ := norm_nonneg d
      have h4 : 0 ≤ ‖A‖ * ‖v‖ := mul_nonneg (norm_nonneg A) (norm_nonneg v)
      nlinarith
    have hstep1 : γ * ‖d‖ ^ 2 ≤ γ * (‖A‖ ^ 2 * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hdnorm (le_of_lt hγ)
    have hstep2 : γ * (‖A‖ ^ 2 * ‖v‖ ^ 2) ≤ ‖v‖ ^ 2 := by
      have : γ * ‖A‖ ^ 2 * ‖v‖ ^ 2 ≤ 1 * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_of_lt hγA2) (sq_nonneg ‖v‖)
      linarith
    have hstep3 : 0 ≤ inner ℝ d (x - w) - γ * ‖d‖ ^ 2 := by linarith
    have hstep4 : 0 ≤ γ * (inner ℝ d (x - w) - γ * ‖d‖ ^ 2) :=
      mul_nonneg (le_of_lt hγ) hstep3
    linarith
