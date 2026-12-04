import OMAStatements.S_mo_401426
import Mathlib

namespace OMA.X_mo_401426
open OMA.S_mo_401426 Polynomial
open scoped BigOperators


theorem coeff_formula {n : ℕ} (x : Fin n → ℝ) (i : ℕ) (hi : i < n) :
    (deletedProductSum x).coeff i =
      (i + 1 : ℝ) * (-1) ^ (n - (i + 1)) * elementarySum x (n - (i + 1)) := by
  have hD : deletedProductSum x = derivative (∏ j : Fin n, (X - C (x j))) := by
    rw [derivative_prod_finset]; simp [deletedProductSum]
  have hp : (∏ j : Fin n, (X - C (x j))) =
      ((Finset.univ.val.map x).map fun t => X - C t).prod := by
    rw [Multiset.map_map]; rfl
  rw [hD, coeff_derivative, hp, Multiset.prod_X_sub_C_coeff _ (by simp; omega)]
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin,
    elementarySum, MvPolynomial.aeval_esymm_eq_multiset_esymm]
  push_cast
  ring

end OMA.X_mo_401426

open OMA.S_mo_401426 OMA.X_mo_401426 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_401426.main := by
  intro n x hn
  refine ⟨fun i hi => coeff_formula x i hi, fun k hk => ?_, fun i hi => ?_⟩
  · have := congrArg (MvPolynomial.aeval x) (MvPolynomial.mul_esymm_eq_sum (Fin n) ℝ k)
    simp only [map_mul, map_sum, map_pow, map_neg, map_one, map_natCast] at this
    simp only [elementarySum, powerSum]
    rw [this]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    simp [MvPolynomial.psum]
  · dsimp only
    rw [coeff_formula x i (by omega), coeff_formula x (i + 1) (by omega),
      coeff_formula x (i + 2) (by omega)]
    have e1 : n - (i + 1) = (n - (i + 3)) + 2 := by omega
    have e2 : n - (i + 1 + 1) = (n - (i + 3)) + 1 := by omega
    have e3 : n - (i + 2 + 1) = n - (i + 3) := by omega
    rw [e1, e2, e3]
    set k := n - (i + 3)
    set s : ℝ := (-1) ^ k
    have hs : s * s = 1 := by
      simp only [s]; rw [← pow_add, ← two_mul, pow_mul]; simp
    have key : ((↑(i + 1) + 1 : ℝ) * (-1) ^ (k + 1) * elementarySum x (k + 1)) ^ 2 -
        4 * ((↑i + 1 : ℝ) * (-1) ^ (k + 2) * elementarySum x (k + 2)) *
          ((↑(i + 2) + 1 : ℝ) * (-1) ^ k * elementarySum x k) =
        ((i : ℝ) + 2) ^ 2 * elementarySum x (k + 1) ^ 2 -
          4 * ((i : ℝ) + 1) * ((i : ℝ) + 3) * elementarySum x (k + 2) * elementarySum x k := by
      rw [pow_succ, pow_succ, pow_succ]
      push_cast
      linear_combination (((i : ℝ) + 2) ^ 2 * elementarySum x (k + 1) ^ 2 -
        4 * ((i : ℝ) + 1) * ((i : ℝ) + 3) * elementarySum x (k + 2) * elementarySum x k) * hs
    rw [key]
    push_cast
    constructor <;> intro h <;> linarith
