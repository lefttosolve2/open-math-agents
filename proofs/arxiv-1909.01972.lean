import OMAStatements.S_arxiv_1909_01972

open OMA.S_arxiv_1909_01972
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_01972.main := by
  intro V Ω _ _ _ μ _ P φ hrow hcol hintP hintφ hcov
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hrow0 : ∀ x, ∑ y, green P x y = 0 := by
    intro x
    unfold green
    rw [← integral_finset_sum _ (fun y _ => hintP x y)]
    have hzero : ∀ t, ∑ y : V, (P t x y - (Fintype.card V : ℝ)⁻¹) = 0 := by
      intro t
      rw [Finset.sum_sub_distrib, hrow t x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_inv_cancel₀ hcard_ne, sub_self]
    simp [hzero]
  have hcol0 : ∀ y, ∑ x, green P x y = 0 := by
    intro y
    unfold green
    rw [← integral_finset_sum _ (fun x _ => hintP x y)]
    have hzero : ∀ t, ∑ x : V, (P t x y - (Fintype.card V : ℝ)⁻¹) = 0 := by
      intro t
      rw [Finset.sum_sub_distrib, hcol t y, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_inv_cancel₀ hcard_ne, sub_self]
    simp [hzero]
  refine ⟨hrow0, hcol0, ?_⟩
  have hsq_eq : (fun ω => (∑ x : V, φ x ω) ^ 2) =
      fun ω => ∑ x : V, ∑ y : V, φ x ω * φ y ω := by
    ext ω
    rw [sq, Finset.sum_mul_sum]
  have hint_sq : Integrable (fun ω => (∑ x : V, φ x ω) ^ 2) μ := by
    rw [hsq_eq]
    refine integrable_finset_sum _ fun x _ => integrable_finset_sum _ fun y _ => hintφ x y
  have hint_zero : ∫ ω, (∑ x : V, φ x ω) ^ 2 ∂μ = 0 := by
    rw [hsq_eq, integral_finset_sum _ (fun x _ => integrable_finset_sum _ fun y _ => hintφ x y)]
    calc
      ∑ x : V, ∫ ω, ∑ y : V, φ x ω * φ y ω ∂μ
          = ∑ x : V, ∑ y : V, ∫ ω, φ x ω * φ y ω ∂μ := by
              refine Finset.sum_congr rfl fun x _ =>
                integral_finset_sum _ (fun y _ => hintφ x y)
      _ = ∑ x : V, ∑ y : V, green P x y := by
              refine Finset.sum_congr rfl fun x _ =>
                Finset.sum_congr rfl fun y _ => hcov x y
      _ = 0 := by simp [hrow0]
  have hae : (fun ω => (∑ x : V, φ x ω) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hint_sq).1 hint_zero
  filter_upwards [hae] with ω hω
  have hsum0 : ∑ x : V, φ x ω = 0 := sq_eq_zero_iff.1 hω
  simp [hsum0]

