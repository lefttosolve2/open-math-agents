import OMAStatements.S_mo_401426

open OMA.S_mo_401426
open scoped BigOperators

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_401426.main := by
  intro n x _
  have hderiv : deletedProductSum x = (∏ j : Fin n, (X - C (x j))).derivative := by
    simp [deletedProductSum, derivative_prod_finset]
  have hcoeff (i : ℕ) (hi : i < n) :
      (deletedProductSum x).coeff i =
        (i + 1 : ℝ) * (-1) ^ (n - (i + 1)) * elementarySum x (n - (i + 1)) := by
    let s : Multiset ℝ := Finset.univ.val.map x
    have hcard : s.card = n := by simp [s]
    have hprod : (∏ j : Fin n, (X - C (x j))) = (s.map fun t => X - C t).prod := by
      simp only [s, Multiset.map_map, Finset.prod]
      rfl
    rw [hderiv, hprod, coeff_derivative, Multiset.prod_X_sub_C_coeff s (by omega), hcard]
    rw [elementarySum, MvPolynomial.aeval_esymm_eq_multiset_esymm]
    ring
  refine ⟨hcoeff, ?_, ?_⟩
  · intro k _
    have h := congrArg (MvPolynomial.aeval (R := ℝ) x) (MvPolynomial.mul_esymm_eq_sum (Fin n) ℝ k)
    simpa [elementarySum, powerSum, MvPolynomial.psum] using h
  · intro i hi
    dsimp only
    rw [hcoeff i (by omega), hcoeff (i + 1) (by omega), hcoeff (i + 2) hi]
    have h₁ : n - (i + 1) = n - (i + 3) + 2 := by omega
    have h₂ : n - (i + 1 + 1) = n - (i + 3) + 1 := by omega
    rw [h₁, h₂]
    have h₃ : i + 2 + 1 = i + 3 := by omega
    rw [h₃]
    push_cast
    rw [sub_nonneg]
    let k := n - (i + 3)
    have hs : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    simp only [pow_succ]
    constructor <;> intro h <;> nlinarith only [h, hs]
