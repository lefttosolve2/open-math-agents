import OMAStatements.S_arxiv_1909_01972
import Mathlib

open MeasureTheory OMA.S_arxiv_1909_01972

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_01972.main := by
  intro V Ω _ _ _ μ _ P φ hrow hcol hint hφint hcov
  have hc : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hz1 : ∀ t x, ∑ y, (P t x y - (Fintype.card V : ℝ)⁻¹) = 0 := by
    intro t x
    rw [Finset.sum_sub_distrib, hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ hc, sub_self]
  have hz2 : ∀ t y, ∑ x, (P t x y - (Fintype.card V : ℝ)⁻¹) = 0 := by
    intro t y
    rw [Finset.sum_sub_distrib, hcol, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ hc, sub_self]
  have g1 : ∀ x, ∑ y, green P x y = 0 := by
    intro x
    have h := integral_finset_sum (μ := volume.restrict (Set.Ioi (0 : ℝ))) Finset.univ
      (f := fun y t => P t x y - (Fintype.card V : ℝ)⁻¹) (fun y _ => hint x y)
    have e : ∑ y, green P x y
        = ∑ y, ∫ t in Set.Ioi (0 : ℝ), (P t x y - (Fintype.card V : ℝ)⁻¹) := rfl
    rw [e, ← h]
    simp only [hz1, integral_zero]
  have g2 : ∀ y, ∑ x, green P x y = 0 := by
    intro y
    have h := integral_finset_sum (μ := volume.restrict (Set.Ioi (0 : ℝ))) Finset.univ
      (f := fun x t => P t x y - (Fintype.card V : ℝ)⁻¹) (fun x _ => hint x y)
    have e : ∑ x, green P x y
        = ∑ x, ∫ t in Set.Ioi (0 : ℝ), (P t x y - (Fintype.card V : ℝ)⁻¹) := rfl
    rw [e, ← h]
    simp only [hz2, integral_zero]
  refine ⟨g1, g2, ?_⟩
  have hfun : (fun ω => (∑ x, φ x ω) ^ 2) = fun ω => ∑ x, ∑ y, φ x ω * φ y ω := by
    funext ω
    rw [sq, Finset.sum_mul_sum]
  have hI2 : Integrable (fun ω => ∑ x, ∑ y, φ x ω * φ y ω) μ :=
    integrable_finset_sum _ (fun x _ => integrable_finset_sum _ (fun y _ => hφint x y))
  have h0 : ∫ ω, (∑ x, φ x ω) ^ 2 ∂μ = 0 := by
    rw [hfun, integral_finset_sum _
      (fun x _ => integrable_finset_sum _ (fun y _ => hφint x y))]
    apply Finset.sum_eq_zero
    intro x _
    rw [integral_finset_sum _ (fun y _ => hφint x y)]
    simp only [hcov]
    exact g1 x
  have hI : Integrable (fun ω => (∑ x, φ x ω) ^ 2) μ := by
    rw [hfun]; exact hI2
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hI).mp h0
  filter_upwards [hae] with ω hω
  have h : (∑ x, φ x ω) ^ 2 = 0 := hω
  rw [(pow_eq_zero_iff two_ne_zero).mp h, zero_div]
