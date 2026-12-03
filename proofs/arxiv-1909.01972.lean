import OMAStatements.S_arxiv_1909_01972

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_01972.main := by
  intro V Ω _ _ _ μ _ P φ hrow hcol hint hφ hcov
  have hcard : (Fintype.card V : ℝ) ≠ 0 := by
    have : 0 < Fintype.card V := Fintype.card_pos
    exact_mod_cast this.ne'
  have hrowsum : ∀ x, ∑ y, OMA.S_arxiv_1909_01972.green P x y = 0 := by
    intro x
    unfold OMA.S_arxiv_1909_01972.green
    rw [← integral_finsetSum _ (fun y _ => hint x y)]
    have : ∀ t, ∑ y, (P t x y - (Fintype.card V : ℝ)⁻¹) = 0 := by
      intro t
      rw [Finset.sum_sub_distrib, hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hcard, sub_self]
    simp [this]
  have hcolsum : ∀ y, ∑ x, OMA.S_arxiv_1909_01972.green P x y = 0 := by
    intro y
    unfold OMA.S_arxiv_1909_01972.green
    rw [← integral_finsetSum _ (fun x _ => hint x y)]
    have : ∀ t, ∑ x, (P t x y - (Fintype.card V : ℝ)⁻¹) = 0 := by
      intro t
      rw [Finset.sum_sub_distrib, hcol, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hcard, sub_self]
    simp [this]
  refine ⟨hrowsum, hcolsum, ?_⟩
  have hsq : (fun ω => (∑ x, φ x ω) ^ 2) = fun ω => ∑ x, ∑ y, φ x ω * φ y ω := by
    funext ω; rw [sq, Finset.sum_mul_sum]
  have hint2 : Integrable (fun ω => (∑ x, φ x ω) ^ 2) μ := by
    rw [hsq]
    exact integrable_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hφ x y))
  have hzero : ∫ ω, (∑ x, φ x ω) ^ 2 ∂μ = 0 := by
    rw [hsq, integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hφ x y))]
    apply Finset.sum_eq_zero
    intro x _
    rw [integral_finsetSum _ (fun y _ => hφ x y)]
    simp_rw [hcov]
    exact hrowsum x
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hint2).mp hzero
  filter_upwards [hae] with ω hω
  simp only [Pi.zero_apply] at hω
  have : ∑ x, φ x ω = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hω
  rw [this, zero_div]
