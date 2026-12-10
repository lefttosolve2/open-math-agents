import OMAStatements.S_arxiv_2109_07985
import Mathlib

namespace ARX210907985
open OMA.S_arxiv_2109_07985

theorem inj : Function.Injective (algebraMap (MvPolynomial (Fin 2) ℚ) K) :=
  IsFractionRing.injective _ _

theorem hq : q ≠ 0 := by
  intro h
  have h' : algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0) =
      algebraMap (MvPolynomial (Fin 2) ℚ) K 0 := by rw [map_zero]; exact h
  have := congrArg (MvPolynomial.eval ![1, 1]) (inj h')
  simp at this

theorem ht : t ≠ 0 := by
  intro h
  have h' : algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1) =
      algebraMap (MvPolynomial (Fin 2) ℚ) K 0 := by rw [map_zero]; exact h
  have := congrArg (MvPolynomial.eval ![1, 1]) (inj h')
  simp at this

theorem hq2 : q ^ 2 ≠ 1 := by
  intro h
  have h' : algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0 ^ 2) =
      algebraMap (MvPolynomial (Fin 2) ℚ) K 1 := by rw [map_one, map_pow]; exact h
  have := congrArg (MvPolynomial.eval ![2, 1]) (inj h')
  simp at this
  norm_num at this

theorem hden : t ^ 4 + q ^ 6 ≠ 0 := by
  intro h
  have h' : algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1 ^ 4 + MvPolynomial.X 0 ^ 6) =
      algebraMap (MvPolynomial (Fin 2) ℚ) K 0 := by rw [map_zero, map_add, map_pow, map_pow]; exact h
  have := congrArg (MvPolynomial.eval ![1, 1]) (inj h')
  simp at this
  try norm_num at this

theorem hqq : q - q⁻¹ ≠ 0 := by
  intro h
  apply hq2
  have hq' := hq
  field_simp at h
  try linear_combination h

theorem hden' : 1 + q ^ 6 * (t ^ 4)⁻¹ ≠ 0 := by
  intro h
  apply hden
  have ht' := ht
  field_simp at h
  linear_combination h

theorem cart : cartanC2 = !![q * t⁻¹ + q⁻¹ * t, -(q + q⁻¹); -1, q ^ 2 * t⁻¹ + q ^ (-2 : ℤ) * t] := by
  have h1 := hqq
  have h2 := hq
  ext i j
  fin_cases i <;> fin_cases j
  · simp [cartanC2, deformedCartan]
  · simp only [cartanC2, deformedCartan, qInt]
    simp
    rw [div_eq_iff h1]
    field_simp
    ring
  · simp only [cartanC2, deformedCartan, qInt]
    simp
    rw [div_eq_iff h1]
    ring
  · simp [cartanC2, deformedCartan]

end ARX210907985

open ARX210907985 OMA.S_arxiv_2109_07985 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_07985.main := by
  have h1 := hq
  have h2 := ht
  have h3 := hden'
  have h4 : q ^ 6 + t ^ 4 ≠ 0 := by rw [add_comm]; exact hden
  refine ⟨cart, ?_, ?_, ?_⟩
  · rw [cart, Matrix.det_fin_two_of]
    simp only [zpow_neg, zpow_ofNat]
    field_simp
    ring
  · rw [cart, Matrix.det_fin_two_of]
    simp only [zpow_neg, zpow_ofNat]
    field_simp
    ring
  · apply Matrix.inv_eq_left_inv
    rw [cart]
    simp only [zpow_neg, zpow_ofNat] at h3 ⊢
    have hE : (1 : K) + q ^ 6 * (t ^ 4)⁻¹ = (q ^ 6 + t ^ 4) / t ^ 4 := by
      rw [add_div, div_self (pow_ne_zero 4 h2)]
      ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      rw [hE] <;> field_simp <;> ring1
