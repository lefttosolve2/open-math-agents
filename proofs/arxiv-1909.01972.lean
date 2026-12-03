import OMAStatements.S_arxiv_1909_01972

open MeasureTheory OMA.S_arxiv_1909_01972 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1909_01972.main := by
  intro V Ω _ _ _ μ _ P φ hrow hcol hint hφint hφ
  have hc : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have g1 : ∀ x, ∑ y, green P x y = 0 := by
    intro x
    unfold green
    rw [(integral_finset_sum Finset.univ
      (f := fun y t => P t x y - (Fintype.card V : ℝ)⁻¹) (fun y _ => hint x y)).symm]
    have : ∀ t, ∑ y, (P t x y - (Fintype.card V : ℝ)⁻¹) = 0 := fun t => by
      rw [Finset.sum_sub_distrib, hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hc, sub_self]
    simp only [this, integral_zero]
  have g2 : ∀ y, ∑ x, green P x y = 0 := by
    intro y
    unfold green
    rw [(integral_finset_sum Finset.univ
      (f := fun x t => P t x y - (Fintype.card V : ℝ)⁻¹) (fun x _ => hint x y)).symm]
    have : ∀ t, ∑ x, (P t x y - (Fintype.card V : ℝ)⁻¹) = 0 := fun t => by
      rw [Finset.sum_sub_distrib, hcol, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hc, sub_self]
    simp only [this, integral_zero]
  refine ⟨g1, g2, ?_⟩
  have heq : (fun ω => (∑ x, φ x ω) ^ 2) = fun ω => ∑ x, ∑ y, φ x ω * φ y ω := by
    funext ω
    rw [sq, Finset.sum_mul_sum]
  have hsq_int : Integrable (fun ω => (∑ x, φ x ω) ^ 2) μ := by
    rw [heq]
    exact integrable_finset_sum _ (fun x _ => integrable_finset_sum _ (fun y _ => hφint x y))
  have hzero : ∫ ω, (∑ x, φ x ω) ^ 2 ∂μ = 0 := by
    rw [heq, integral_finset_sum _ (fun x _ => integrable_finset_sum _ (fun y _ => hφint x y))]
    refine Finset.sum_eq_zero (fun x _ => ?_)
    rw [integral_finset_sum _ (fun y _ => hφint x y)]
    simp only [hφ]
    exact g1 x
  have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hsq_int).1 hzero
  filter_upwards [this] with ω hω
  have h0 : (∑ x, φ x ω) ^ 2 = 0 := hω
  rw [pow_eq_zero_iff two_ne_zero] at h0
  rw [h0, zero_div]
