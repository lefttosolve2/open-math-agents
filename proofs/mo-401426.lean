import OMAStatements.S_mo_401426

open OMA.S_mo_401426

namespace OMA.P_mo_401426

open Polynomial

lemma dps_eq {n : ℕ} (x : Fin n → ℝ) :
    deletedProductSum x = derivative (∏ j : Fin n, (X - C (x j))) := by
  classical
  rw [Polynomial.derivative_prod_finset]
  unfold deletedProductSum
  simp

lemma coeff_eq {n : ℕ} (x : Fin n → ℝ) (i : ℕ) (hi : i < n) :
    (deletedProductSum x).coeff i =
      (i + 1 : ℝ) * (-1) ^ (n - (i + 1)) * elementarySum x (n - (i + 1)) := by
  rw [dps_eq, coeff_derivative]
  have h := Multiset.prod_X_sub_C_coeff ((Finset.univ : Finset (Fin n)).val.map x)
    (k := i + 1) (by simp; omega)
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at h
  have hp : (∏ j : Fin n, (X - C (x j))) =
      (((Finset.univ : Finset (Fin n)).val.map x).map fun t => X - C t).prod := by
    rw [Multiset.map_map]; rfl
  rw [hp, h]
  unfold elementarySum
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  ring

lemma newton {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :
    (k : ℝ) * elementarySum x k =
        (-1 : ℝ) ^ (k + 1) * ∑ a ∈ (Finset.HasAntidiagonal.antidiagonal k).filter
          (fun a => a.1 < k),
          (-1 : ℝ) ^ a.1 * elementarySum x a.1 * powerSum x a.2 := by
  have h := congrArg (MvPolynomial.aeval x) (MvPolynomial.mul_esymm_eq_sum (Fin n) ℝ k)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, MvPolynomial.psum,
    MvPolynomial.aeval_X] at h
  unfold elementarySum powerSum
  exact h

end OMA.P_mo_401426

theorem OMA.solution : type_of% @OMA.S_mo_401426.main := by
  intro n x hn
  refine ⟨fun i hi => OMA.P_mo_401426.coeff_eq x i hi,
    fun k _ => OMA.P_mo_401426.newton x k, ?_⟩
  intro i hi c e k
  have h0 : (deletedProductSum x).coeff i = ((i : ℝ) + 1) * (-1) ^ (n - (i + 3) + 2) *
      elementarySum x (n - (i + 3) + 2) := by
    have := OMA.P_mo_401426.coeff_eq x i (by omega)
    rwa [show n - (i + 1) = n - (i + 3) + 2 by omega] at this
  have h1 : (deletedProductSum x).coeff (i + 1) = ((i : ℝ) + 2) * (-1) ^ (n - (i + 3) + 1) *
      elementarySum x (n - (i + 3) + 1) := by
    have := OMA.P_mo_401426.coeff_eq x (i + 1) (by omega)
    rw [show n - (i + 1 + 1) = n - (i + 3) + 1 by omega] at this
    rw [this]; push_cast; ring
  have h2 : (deletedProductSum x).coeff (i + 2) = ((i : ℝ) + 3) * (-1) ^ (n - (i + 3)) *
      elementarySum x (n - (i + 3)) := by
    have := OMA.P_mo_401426.coeff_eq x (i + 2) (by omega)
    rw [show n - (i + 2 + 1) = n - (i + 3) by omega] at this
    rw [this]; push_cast; ring
  show (0 ≤ (deletedProductSum x).coeff (i + 1) ^ 2 -
      4 * (deletedProductSum x).coeff i * (deletedProductSum x).coeff (i + 2)) ↔
    4 * ((i : ℝ) + 1) * ((i : ℝ) + 3) * elementarySum x (n - (i + 3) + 2) *
      elementarySum x (n - (i + 3)) ≤
      ((i : ℝ) + 2) ^ 2 * elementarySum x (n - (i + 3) + 1) ^ 2
  rw [h0, h1, h2, sub_nonneg]
  have hs : ((-1 : ℝ) ^ (n - (i + 3))) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e1 : 4 * (((i : ℝ) + 1) * (-1) ^ (n - (i + 3) + 2) * elementarySum x (n - (i + 3) + 2)) *
      (((i : ℝ) + 3) * (-1) ^ (n - (i + 3)) * elementarySum x (n - (i + 3))) =
      4 * ((i : ℝ) + 1) * ((i : ℝ) + 3) * elementarySum x (n - (i + 3) + 2) *
      elementarySum x (n - (i + 3)) := by
    rw [pow_add]
    linear_combination (4 * ((i : ℝ) + 1) * ((i : ℝ) + 3) * elementarySum x (n - (i + 3) + 2) *
      elementarySum x (n - (i + 3))) * hs
  have e2 : (((i : ℝ) + 2) * (-1) ^ (n - (i + 3) + 1) * elementarySum x (n - (i + 3) + 1)) ^ 2 =
      ((i : ℝ) + 2) ^ 2 * elementarySum x (n - (i + 3) + 1) ^ 2 := by
    rw [pow_add]
    linear_combination (((i : ℝ) + 2) ^ 2 * elementarySum x (n - (i + 3) + 1) ^ 2) * hs
  rw [e1, e2]
