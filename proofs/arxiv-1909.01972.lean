import OMAStatements.S_arxiv_1909_01972

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_01972.main := by
  intro V Ω _ _ _ μ _ P φ hrow hcol hIntP hIntPhi hcov
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hrow_green : ∀ x, ∑ y, OMA.S_arxiv_1909_01972.green P x y = 0 := by
    intro x
    simp only [OMA.S_arxiv_1909_01972.green]
    rw [← integral_finsetSum _ fun y _ => hIntP x y]
    have hfun : (fun t => ∑ y : V, (P t x y - (Fintype.card V : ℝ)⁻¹)) = fun _ => 0 := by
      ext t
      rw [Finset.sum_sub_distrib, hrow t x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hcard_ne, sub_self]
    rw [hfun, integral_zero]
  have hcol_green : ∀ y, ∑ x, OMA.S_arxiv_1909_01972.green P x y = 0 := by
    intro y
    simp only [OMA.S_arxiv_1909_01972.green]
    rw [← integral_finsetSum _ fun x _ => hIntP x y]
    have hfun : (fun t => ∑ x : V, (P t x y - (Fintype.card V : ℝ)⁻¹)) = fun _ => 0 := by
      ext t
      rw [Finset.sum_sub_distrib, hcol t y, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hcard_ne, sub_self]
    rw [hfun, integral_zero]
  refine ⟨hrow_green, hcol_green, ?_⟩
  have hsq_eq : (fun ω => (∑ x, φ x ω) ^ 2) = fun ω => ∑ x, ∑ y, φ x ω * φ y ω := by
    ext ω
    rw [sq, Finset.sum_mul_sum]
  have hInt_sq : Integrable (fun ω => (∑ x, φ x ω) ^ 2) μ := by
    rw [hsq_eq]
    exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hIntPhi x y
  have hint_sq : ∫ ω, (∑ x, φ x ω) ^ 2 ∂μ = 0 := by
    rw [hsq_eq, integral_finsetSum _ fun x _ =>
      integrable_finsetSum _ fun y _ => hIntPhi x y]
    simp_rw [integral_finsetSum _ fun y _ => hIntPhi _ y, hcov, hrow_green, Finset.sum_const_zero]
  have hae : ∀ᵐ ω ∂μ, (∑ x, φ x ω) ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hInt_sq).mp hint_sq
  filter_upwards [hae] with ω hω
  rw [sq_eq_zero_iff.mp hω, zero_div]
