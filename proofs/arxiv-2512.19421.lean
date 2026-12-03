import OMAStatements.S_arxiv_2512_19421

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_19421.main := by
  intro c₁ c₂ α β q hc₁ hβ hαβ hα
  have hc₂ : 0 < c₂ := by linarith
  have hβpos : 0 < β := by linarith
  have hderiv : ∀ x ∈ interior (Set.Icc β α), HasDerivAt (fun x : ℝ => x ^ q) (q * x ^ (q - 1)) x := by
    intro x hx
    rw [interior_Icc] at hx
    exact Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1]))
  have hcont : ContinuousOn (fun x : ℝ => x ^ q) (Set.Icc β α) := by
    intro x hx
    exact (Real.continuousAt_rpow_const x q (Or.inl (by linarith [hx.1]))).continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun x : ℝ => x ^ q) (interior (Set.Icc β α)) :=
    fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt
  -- generic MVT bounds
  have upper : ∀ C, (∀ x ∈ Set.Ioo β α, q * x ^ (q - 1) ≤ C) → α ^ q - β ^ q ≤ C * (α - β) := by
    intro C hC
    exact (convex_Icc β α).image_sub_le_mul_sub_of_deriv_le hcont hdiff
      (fun x hx => by rw [(hderiv x hx).deriv]; rw [interior_Icc] at hx; exact hC x hx)
      β ⟨le_rfl, hαβ⟩ α ⟨hαβ, le_rfl⟩ hαβ
  have lower : ∀ C, (∀ x ∈ Set.Ioo β α, C ≤ q * x ^ (q - 1)) → C * (α - β) ≤ α ^ q - β ^ q := by
    intro C hC
    exact (convex_Icc β α).mul_sub_le_image_sub_of_le_deriv hcont hdiff
      (fun x hx => by rw [(hderiv x hx).deriv]; rw [interior_Icc] at hx; exact hC x hx)
      β ⟨le_rfl, hαβ⟩ α ⟨hαβ, le_rfl⟩ hαβ
  have e1 : ∀ x : ℝ, 0 < x → x ^ (q - 1) = x ^ q / x := fun x hx => Real.rpow_sub_one hx.ne' q
  have e2 : ∀ x : ℝ, 0 < x → x ^ (q - 1) = x / x ^ (2 - q) := by
    intro x hx
    rw [eq_div_iff (Real.rpow_pos_of_pos hx _).ne', ← Real.rpow_add hx]
    norm_num
  have hdab : 0 ≤ α - β := by linarith
  constructor
  · intro hq
    have hq0 : 0 ≤ q := by linarith
    have mono : ∀ x ∈ Set.Ioo β α, c₁ ^ (q - 1) ≤ x ^ (q - 1) ∧ x ^ (q - 1) ≤ c₂ ^ (q - 1) := by
      intro x hx
      exact ⟨Real.rpow_le_rpow hc₁.le (by linarith [hx.1]) (by linarith),
        Real.rpow_le_rpow (by linarith [hx.1]) (by linarith [hx.2]) (by linarith)⟩
    have k1 : c₁ ^ q / c₂ ≤ c₁ ^ (q - 1) := by
      rw [e1 c₁ hc₁]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hc₁.le _) hc₁ (by linarith)
    have k2 : c₂ ^ (q - 1) ≤ c₂ ^ q / c₁ := by
      rw [e1 c₂ hc₂]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hc₂.le _) hc₁ (by linarith)
    constructor
    · apply lower
      intro x hx
      have := (mono x hx).1
      have := mul_le_mul_of_nonneg_left k1 hq0
      nlinarith [mul_le_mul_of_nonneg_left (mono x hx).1 hq0]
    · apply upper
      intro x hx
      nlinarith [mul_le_mul_of_nonneg_left (mono x hx).2 hq0, mul_le_mul_of_nonneg_left k2 hq0]
  · intro hq0 hq1
    have anti : ∀ x ∈ Set.Ioo β α, c₂ ^ (q - 1) ≤ x ^ (q - 1) ∧ x ^ (q - 1) ≤ c₁ ^ (q - 1) := by
      intro x hx
      exact ⟨Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) (by linarith [hx.2])
          (by linarith),
        Real.rpow_le_rpow_of_nonpos hc₁ (by linarith [hx.1]) (by linarith)⟩
    have k1 : c₁ / c₂ ^ (2 - q) ≤ c₂ ^ (q - 1) := by
      rw [e2 c₂ hc₂]
      exact div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg hc₂.le _)
    have k2 : c₁ ^ (q - 1) ≤ c₂ / c₁ ^ (2 - q) := by
      rw [e2 c₁ hc₁]
      exact div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg hc₁.le _)
    constructor
    · apply lower
      intro x hx
      nlinarith [mul_le_mul_of_nonneg_left (anti x hx).1 hq0.le, mul_le_mul_of_nonneg_left k1 hq0.le]
    · apply upper
      intro x hx
      nlinarith [mul_le_mul_of_nonneg_left (anti x hx).2 hq0.le, mul_le_mul_of_nonneg_left k2 hq0.le]
