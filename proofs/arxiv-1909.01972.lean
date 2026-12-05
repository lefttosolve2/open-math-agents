import OMAStatements.S_arxiv_1909_01972

namespace OMA.P_arxiv_1909_01972

open MeasureTheory OMA.S_arxiv_1909_01972

theorem solution : type_of% @OMA.S_arxiv_1909_01972.main := by
  intro V Ω _ _ _ μ _ P φ hrow hcol hintP hintφ hcov
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hrow_green : ∀ x : V, ∑ y : V, green P x y = 0 := by
    intro x
    unfold green
    rw [← MeasureTheory.integral_finset_sum _ fun y _ => hintP x y]
    have hzero : (fun t : ℝ => ∑ y : V, (P t x y - (Fintype.card V : ℝ)⁻¹)) = fun _ => 0 := by
      funext t
      rw [Finset.sum_sub_distrib, hrow t x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hcard_ne, sub_self]
    rw [hzero, MeasureTheory.integral_zero]
  have hcol_green : ∀ y : V, ∑ x : V, green P x y = 0 := by
    intro y
    unfold green
    rw [← MeasureTheory.integral_finset_sum _ fun x _ => hintP x y]
    have hzero : (fun t : ℝ => ∑ x : V, (P t x y - (Fintype.card V : ℝ)⁻¹)) = fun _ => 0 := by
      funext t
      rw [Finset.sum_sub_distrib, hcol t y, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hcard_ne, sub_self]
    rw [hzero, MeasureTheory.integral_zero]
  refine ⟨hrow_green, hcol_green, ?_⟩
  have hsq_eq : (fun ω : Ω => (∑ x : V, φ x ω) ^ 2) =
      fun ω => ∑ x : V, ∑ y : V, φ x ω * φ y ω := by
    funext ω
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
  have hint_sq : Integrable (fun ω : Ω => (∑ x : V, φ x ω) ^ 2) μ := by
    rw [hsq_eq]
    exact integrable_finset_sum _ fun x _ => integrable_finset_sum _ fun y _ => hintφ x y
  have hmean_sq : (∫ ω : Ω, (∑ x : V, φ x ω) ^ 2 ∂μ) = 0 := by
    rw [hsq_eq, MeasureTheory.integral_finset_sum _ fun x _ =>
      integrable_finset_sum _ fun y _ => hintφ x y]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [MeasureTheory.integral_finset_sum _ fun y _ => hintφ x y]
    simp_rw [hcov]
    exact hrow_green x
  have hae : (fun ω : Ω => (∑ x : V, φ x ω) ^ 2) =ᵐ[μ] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint_sq).mp hmean_sq
  filter_upwards [hae] with ω hω
  have hsum0 : ∑ x : V, φ x ω = 0 := sq_eq_zero_iff.mp hω
  rw [hsum0, zero_div]

end OMA.P_arxiv_1909_01972

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_01972.main :=
  OMA.P_arxiv_1909_01972.solution
