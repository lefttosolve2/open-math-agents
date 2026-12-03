import OMAStatements.S_arxiv_1909_01972
import Mathlib

/-!
Summing the Green function over one variable exchanges with the time integral, and the integrand
sums to `1 - 1 = 0` by the row (or column) sum condition. The square of the sum of the field over
all vertices is integrable with integral the double sum of the Green function, which is zero, so
that sum vanishes almost surely.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_1909_01972.main := by
  intro V Ω _ _ _ μ _ P φ hrow hcol hint hφint hφ
  have hc : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hrow0 : ∀ x, ∑ y, OMA.S_arxiv_1909_01972.green P x y = 0 := by
    intro x
    unfold OMA.S_arxiv_1909_01972.green
    rw [← integral_finsetSum _ (fun y _ => hint x y)]
    have e : ∀ t : ℝ, ∑ y, (P t x y - (Fintype.card V : ℝ)⁻¹) = 0 := by
      intro t
      rw [Finset.sum_sub_distrib, hrow t x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hc, sub_self]
    simp only [e, integral_zero]
  have hcol0 : ∀ y, ∑ x, OMA.S_arxiv_1909_01972.green P x y = 0 := by
    intro y
    unfold OMA.S_arxiv_1909_01972.green
    rw [← integral_finsetSum _ (fun x _ => hint x y)]
    have e : ∀ t : ℝ, ∑ x, (P t x y - (Fintype.card V : ℝ)⁻¹) = 0 := by
      intro t
      rw [Finset.sum_sub_distrib, hcol t y, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hc, sub_self]
    simp only [e, integral_zero]
  refine ⟨hrow0, hcol0, ?_⟩
  have hS : ∀ ω, (∑ x, φ x ω) ^ 2 = ∑ x, ∑ y, φ x ω * φ y ω := by
    intro ω
    rw [sq, Finset.sum_mul_sum]
  have hSint : Integrable (fun ω => ∑ x, ∑ y, φ x ω * φ y ω) μ :=
    integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hφint x y
  have hSint' : Integrable (fun ω => (∑ x, φ x ω) ^ 2) μ := by
    simp_rw [hS]
    exact hSint
  have hI : ∫ ω, (∑ x, φ x ω) ^ 2 ∂μ = 0 := by
    simp_rw [hS]
    rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hφint x y)]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [integral_finsetSum _ (fun y _ => hφint x y)]
    simp_rw [hφ]
    exact hrow0 x
  have hae :=
    (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (∑ x, φ x ω)) hSint').mp hI
  filter_upwards [hae] with ω hω
  have h0 : (∑ x, φ x ω) = 0 := (pow_eq_zero_iff two_ne_zero).mp hω
  rw [h0, zero_div]
