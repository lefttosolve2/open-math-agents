import OMAStatements.S_mo_401426
import Mathlib

/-!
The deleted product sum is the derivative of P = ∏ (X - x j), and by Vieta the coefficient of
X ^ m in P is (-1) ^ (n - m) e_(n - m); this gives (1) through `coeff_derivative`. Claim (2) is
Newton's identity `MvPolynomial.mul_esymm_eq_sum` evaluated at x. For (3) we substitute (1):
the signs square to one, and the left side becomes 0 ≤ B - A where A ≤ B is the right side.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_401426.main := by
  intro n x _
  have hD : OMA.S_mo_401426.deletedProductSum x = derivative (∏ j : Fin n, (X - C (x j))) := by
    unfold OMA.S_mo_401426.deletedProductSum
    rw [derivative_prod_finset]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
  have hP : ∀ m, m ≤ n → (∏ j : Fin n, (X - C (x j))).coeff m =
      (-1) ^ (n - m) * OMA.S_mo_401426.elementarySum x (n - m) := by
    intro m hm
    have hcard : Multiset.card (Finset.univ.val.map x) = n := by simp
    have hprod : (∏ j : Fin n, (X - C (x j))) =
        ((Finset.univ.val.map x).map (fun t => X - C t)).prod :=
      (congrArg Multiset.prod (Multiset.map_map (fun t => X - C t) x Finset.univ.val)).symm
    rw [hprod, Multiset.prod_X_sub_C_coeff _ (by rw [hcard]; exact hm), hcard]
    unfold OMA.S_mo_401426.elementarySum
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  have h1 : ∀ i : ℕ, i < n → (OMA.S_mo_401426.deletedProductSum x).coeff i =
      (i + 1 : ℝ) * (-1) ^ (n - (i + 1)) * OMA.S_mo_401426.elementarySum x (n - (i + 1)) := by
    intro i hi
    rw [hD, coeff_derivative, hP (i + 1) (by omega)]
    ring
  refine ⟨h1, ?_, ?_⟩
  · intro k _
    have h := congrArg (MvPolynomial.aeval x) (MvPolynomial.mul_esymm_eq_sum (Fin n) ℝ k)
    simp only [map_mul, map_sum, map_pow, map_neg, map_one, map_natCast, MvPolynomial.psum,
      MvPolynomial.aeval_X] at h
    exact h
  · intro i hi c e k
    have hk : k = n - (i + 3) := rfl
    have c0 : c i = (i + 1 : ℝ) * (-1) ^ (k + 2) * e (k + 2) := by
      show (OMA.S_mo_401426.deletedProductSum x).coeff i =
        (i + 1 : ℝ) * (-1) ^ (k + 2) * OMA.S_mo_401426.elementarySum x (k + 2)
      rw [h1 i (by omega), show n - (i + 1) = k + 2 by omega]
    have c1 : c (i + 1) = (i + 2 : ℝ) * (-1) ^ (k + 1) * e (k + 1) := by
      show (OMA.S_mo_401426.deletedProductSum x).coeff (i + 1) =
        (i + 2 : ℝ) * (-1) ^ (k + 1) * OMA.S_mo_401426.elementarySum x (k + 1)
      rw [h1 (i + 1) (by omega), show n - (i + 1 + 1) = k + 1 by omega]
      push_cast
      ring
    have c2 : c (i + 2) = (i + 3 : ℝ) * (-1) ^ k * e k := by
      show (OMA.S_mo_401426.deletedProductSum x).coeff (i + 2) =
        (i + 3 : ℝ) * (-1) ^ k * OMA.S_mo_401426.elementarySum x k
      rw [h1 (i + 2) (by omega), show n - (i + 2 + 1) = k by omega]
      push_cast
      ring
    have sg : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul]
      exact Even.neg_one_pow ⟨k, by ring⟩
    rw [c0, c1, c2]
    have key : ((i + 2 : ℝ) * (-1) ^ (k + 1) * e (k + 1)) ^ 2 -
        4 * ((i + 1 : ℝ) * (-1) ^ (k + 2) * e (k + 2)) * ((i + 3 : ℝ) * (-1) ^ k * e k) =
        (i + 2 : ℝ) ^ 2 * e (k + 1) ^ 2 - 4 * (i + 1 : ℝ) * (i + 3 : ℝ) * e (k + 2) * e k := by
      linear_combination
        ((i + 2 : ℝ) ^ 2 * e (k + 1) ^ 2 - 4 * (i + 1 : ℝ) * (i + 3 : ℝ) * e (k + 2) * e k) * sg
    rw [key]
    exact sub_nonneg
