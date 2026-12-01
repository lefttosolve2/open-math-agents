import OMAStatements.S_arxiv_2109_07985
import Mathlib

/-!
`q` and `t` are the images of the variables in the fraction field, so `q`, `t`, `q² - 1` and
`t⁴ + q⁶` are nonzero (their numerators are nonzero polynomials, as an evaluation shows).
Then `[−2]_q = −(q + q⁻¹)` and `[−1]_q = −1`, the determinant is a direct expansion, and the
claimed inverse is checked by multiplying out.
-/

open OMA.S_arxiv_2109_07985

namespace PF6_210907985

theorem map_ne (p : MvPolynomial (Fin 2) ℚ) (x : Fin 2 → ℚ) (h : MvPolynomial.eval x p ≠ 0) :
    algebraMap (MvPolynomial (Fin 2) ℚ) K p ≠ 0 := by
  intro h0
  apply h
  have : p = 0 := (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) K) (by rw [h0, map_zero])
  rw [this, map_zero]

theorem q_ne : q ≠ 0 := map_ne _ (fun _ => 1) (by simp)
theorem t_ne : t ≠ 0 := map_ne _ (fun _ => 1) (by simp)
theorem q2_ne : q ^ 2 - 1 ≠ 0 := by
  have := map_ne (MvPolynomial.X 0 ^ 2 - 1) (fun _ => 0) (by simp)
  simpa [q] using this
theorem den_ne : t ^ 4 + q ^ 6 ≠ 0 := by
  have := map_ne (MvPolynomial.X 1 ^ 4 + MvPolynomial.X 0 ^ 6) (fun _ => 1) (by norm_num)
  simpa [q, t] using this

theorem entries :
    cartanC2 = !![q * t⁻¹ + q⁻¹ * t, -(q + q⁻¹); -1, q ^ 2 * t⁻¹ + q ^ (-2 : ℤ) * t] := by
  have hq := q_ne; have hq2 := q2_ne
  have hqq : q - q⁻¹ ≠ 0 := by
    intro h; apply hq2; field_simp at h; linear_combination h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cartanC2, deformedCartan, qInt] <;> field_simp <;> ring

end PF6_210907985

open PF6_210907985 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_07985.main := by
  have hq := q_ne; have ht := t_ne; have hd := den_ne
  have hdet : cartanC2.det = q ^ 3 * t ^ (-2 : ℤ) + q ^ (-3 : ℤ) * t ^ 2 := by
    rw [entries, Matrix.det_fin_two_of]
    simp only [zpow_neg, zpow_ofNat]
    field_simp
    ring
  have hden : 1 + q ^ 6 * t ^ (-4 : ℤ) ≠ 0 := by
    simp only [zpow_neg, zpow_ofNat]
    intro h; apply hd; field_simp at h; linear_combination h
  refine ⟨entries, hdet, ?_, ?_⟩
  · rw [hdet]; simp only [zpow_neg, zpow_ofNat]; field_simp; ring
  · apply Matrix.inv_eq_left_inv
    rw [entries]
    ext i j
    simp only [zpow_neg, zpow_ofNat] at hden ⊢
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
