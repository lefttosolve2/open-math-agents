import OMAStatements.S_arxiv_2307_16794
import Mathlib

/-!
Each factor has coefficients 1, c₁ = (1 - t⁻¹) x, c₂ = (1 - t⁻¹) x (-(t⁻¹ x)) in degrees 0, 1, 2.
By induction over finsets, the product has coefficients 1, ∑ c₁ and ∑ c₂ + ((∑ c₁)² - ∑ c₁²) / 2 in
degrees 0, 1, 2 (`PowerSeries.coeff_mul` on the antidiagonals). The claims are then field identities
using t * t⁻¹ = 1.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_16794.main := by
  intro N _ t ht x
  dsimp only
  have hv0 : ∀ y : ℂ, PowerSeries.coeff 0 (OMA.S_arxiv_2307_16794.virtualLetter t y) = 1 := by
    intro y
    unfold OMA.S_arxiv_2307_16794.virtualLetter
    rw [PowerSeries.coeff_mk, if_pos rfl]
  have hv1 : ∀ y : ℂ, PowerSeries.coeff 1 (OMA.S_arxiv_2307_16794.virtualLetter t y) =
      (1 - t⁻¹) * y := by
    intro y
    unfold OMA.S_arxiv_2307_16794.virtualLetter
    rw [PowerSeries.coeff_mk, if_neg one_ne_zero, Nat.sub_self, pow_zero, mul_one]
  have hv2 : ∀ y : ℂ, PowerSeries.coeff 2 (OMA.S_arxiv_2307_16794.virtualLetter t y) =
      (1 - t⁻¹) * y * (-(t⁻¹ * y)) := by
    intro y
    unfold OMA.S_arxiv_2307_16794.virtualLetter
    rw [PowerSeries.coeff_mk, if_neg two_ne_zero, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  have key : ∀ s : Finset (Fin N),
      PowerSeries.coeff 0 (∏ i ∈ s, OMA.S_arxiv_2307_16794.virtualLetter t (x i)) = 1 ∧
      PowerSeries.coeff 1 (∏ i ∈ s, OMA.S_arxiv_2307_16794.virtualLetter t (x i)) =
        ∑ i ∈ s, (1 - t⁻¹) * x i ∧
      PowerSeries.coeff 2 (∏ i ∈ s, OMA.S_arxiv_2307_16794.virtualLetter t (x i)) =
        ∑ i ∈ s, (1 - t⁻¹) * x i * (-(t⁻¹ * x i)) +
          ((∑ i ∈ s, (1 - t⁻¹) * x i) ^ 2 - ∑ i ∈ s, ((1 - t⁻¹) * x i) ^ 2) / 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      obtain ⟨h0, h1, h2⟩ := ih
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
      refine ⟨?_, ?_, ?_⟩
      · simp only [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hv0, h0,
          mul_one]
      · simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
          Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hv0, hv1, h0, h1]
        ring
      · simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
          Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hv0, hv1, hv2, h0, h1, h2]
        ring
  obtain ⟨-, h1, h2⟩ := key Finset.univ
  have s1 : ∑ i, (1 - t⁻¹) * x i = (1 - t⁻¹) * ∑ i, x i := (Finset.mul_sum _ _ _).symm
  have s2 : ∑ i, (1 - t⁻¹) * x i * (-(t⁻¹ * x i)) = -((1 - t⁻¹) * t⁻¹) * ∑ i, x i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have s3 : ∑ i, ((1 - t⁻¹) * x i) ^ 2 = (1 - t⁻¹) ^ 2 * ∑ i, x i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [h1, h2, s1, s2, s3]
  constructor
  · linear_combination (∑ i, x i) * mul_inv_cancel₀ ht
  · linear_combination (-(∑ i, x i ^ 2) * (t - 2 - (t * t⁻¹ - 1)) +
      ((∑ i, x i) ^ 2 - ∑ i, x i ^ 2) / 2 * (2 - 2 * t + (t * t⁻¹ - 1))) * mul_inv_cancel₀ ht
