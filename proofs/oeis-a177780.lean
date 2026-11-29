import OMAStatements.S_oeis_a177780
import Mathlib

namespace OMA.Proof_a177780

open PowerSeries Finset OMA.S_oeis_a177780

variable {K : Type*} [Field K] [CharZero K]

lemma ch2 (n k : ℕ) : (n + k).choose 2 = n.choose 2 + n * k + k.choose 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (n + (k + 1)).choose 2 = (n + k).choose 2 + (n + k) := by
      rw [← add_assoc, Nat.choose_succ_succ' (n + k) 1]; simp [Nat.choose_one_right]; omega
    have h2 : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ' k 1]; simp [Nat.choose_one_right]; omega
    rw [h1, h2, ih]; ring

lemma cc0 (q : K) : constantCoeff (E q) = 1 := by
  simp [E]

lemma dE (q : K) : derivative K (E q) = rescale q (E q) := by
  ext n
  rw [coeff_derivative, coeff_rescale]
  simp only [E, coeff_mk]
  rw [show (n + 1).choose 2 = n.choose 2 + n by
    rw [Nat.choose_succ_succ' n 1]; simp [Nat.choose_one_right]; omega,
    Nat.factorial_succ, pow_add]
  push_cast
  field_simp

lemma Leq (q : K) : L q = X * rescale q (E q) * (E q)⁻¹ := by
  rw [L, dE]

lemma resc_inv (a : K) (e : K⟦X⟧) (h : constantCoeff e ≠ 0) :
    rescale a (e⁻¹) = (rescale a e)⁻¹ := by
  have h2 : constantCoeff (rescale a e) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]; simpa using h
  rw [PowerSeries.eq_inv_iff_mul_eq_one h2, ← map_mul, PowerSeries.inv_mul_cancel _ h, map_one]

lemma cc_resc (a : K) (q : K) : constantCoeff (rescale a (E q)) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
  simpa using cc0 q

lemma prodL (q : K) (n : ℕ) :
    ∏ j ∈ range n, rescale (q ^ j) (L q) =
      C (q ^ n.choose 2) * X ^ n * rescale (q ^ n) (E q) * (E q)⁻¹ := by
  induction n with
  | zero =>
    simp only [range_zero, prod_empty, Nat.choose_zero_succ, pow_zero, map_one, one_mul, mul_one]
    rw [show rescale (1:K) (E q) = E q by simp]
    exact (PowerSeries.mul_inv_cancel _ (by rw [cc0]; exact one_ne_zero)).symm
  | succ n ih =>
    rw [prod_range_succ, ih, Leq, map_mul, map_mul, rescale_X, rescale_rescale,
      resc_inv _ _ (by rw [cc0]; exact one_ne_zero)]
    have h1 : rescale (q ^ n) (E q) * (rescale (q ^ n) (E q))⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by rw [cc_resc]; exact one_ne_zero)
    rw [show q * q ^ n = q ^ (n + 1) by ring, show (n + 1).choose 2 = n.choose 2 + n by
      rw [Nat.choose_succ_succ' n 1]; simp [Nat.choose_one_right]; omega, pow_add q (n.choose 2) n, map_mul]
    linear_combination (C (q ^ n.choose 2) * C (q ^ n) * X ^ (n + 1) * rescale (q ^ (n + 1)) (E q) * (E q)⁻¹) * h1

lemma summandE (q c : K) (n : ℕ) :
    summand q c n * E q = C (c ^ n / (n.factorial : K) * q ^ n.choose 2) * X ^ n * rescale (q ^ n) (E q) := by
  have h1 : (E q)⁻¹ * E q = 1 := PowerSeries.inv_mul_cancel _ (by rw [cc0]; exact one_ne_zero)
  rw [summand, prodL, map_mul]
  linear_combination (C (c ^ n / (n.factorial : K)) * C (q ^ n.choose 2) * X ^ n * rescale (q ^ n) (E q)) * h1

lemma coeff_summand (q c : K) (n k : ℕ) (hk : k < n) : coeff k (summand q c n) = 0 := by
  have h1 : (E q)⁻¹ * E q = 1 := PowerSeries.inv_mul_cancel _ (by rw [cc0]; exact one_ne_zero)
  have : summand q c n = X ^ n * (C (c ^ n / (n.factorial : K) * q ^ n.choose 2) * rescale (q ^ n) (E q) * (E q)⁻¹) := by
    rw [summand, prodL, map_mul]; ring
  rw [this, coeff_X_pow_mul', if_neg (by omega)]

lemma key (q c : K) : seriesSum q c * E q = rescale (1 + c) (E q) := by
  ext m
  have hS : ∀ i ≤ m, coeff i (seriesSum q c) = coeff i (∑ n ∈ range (m + 1), summand q c n) := by
    intro i hi
    simp only [seriesSum, coeff_mk, map_sum]
    apply Finset.sum_subset
    · intro x hx; simp at hx ⊢; omega
    · intro x hx hx'
      simp at hx hx'
      exact coeff_summand q c x i (by omega)
  have step : coeff m (seriesSum q c * E q) = coeff m ((∑ n ∈ range (m + 1), summand q c n) * E q) := by
    rw [coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [hS p.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega)]
  rw [step, Finset.sum_mul, map_sum, coeff_rescale]
  have hc : (1 + c) ^ m = ∑ n ∈ range (m + 1), c ^ n * (m.choose n : K) := by
    rw [add_comm, add_pow]; simp
  rw [hc, Finset.sum_mul, show coeff m (E q) = q ^ m.choose 2 / (m.factorial : K) by simp [E]]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' : n ≤ m := by simp at hn; omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn'
  rw [summandE, mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (Nat.le_add_right n k),
    Nat.add_sub_cancel_left, coeff_rescale, show coeff k (E q) = q ^ k.choose 2 / (k.factorial : K) by simp [E],
    ch2, pow_add, pow_add, ← pow_mul]
  have hch : ((n + k).choose n : K) * n.factorial * k.factorial = (n + k).factorial := by
    exact_mod_cast (by simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n k))
  have h1 : (n.factorial : K) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h2 : (k.factorial : K) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h3 : ((n + k).factorial : K) ≠ 0 := by exact_mod_cast (n + k).factorial_ne_zero
  have h4 : ((n + k).choose n : K) ≠ 0 := by exact_mod_cast (Nat.choose_pos (Nat.le_add_right n k)).ne'
  rw [← hch]
  field_simp

theorem gen (q : K) : L q = X * seriesSum q (q - 1) ∧ (E q)⁻¹ = seriesSum q (-1) := by
  have hc : constantCoeff (E q) ≠ 0 := by rw [cc0]; exact one_ne_zero
  constructor
  · have := key q (q - 1)
    rw [show 1 + (q - 1) = q by ring] at this
    rw [Leq, ← this]
    have h1 : E q * (E q)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hc
    linear_combination (X * seriesSum q (q - 1)) * h1
  · have := key q (-1)
    rw [show (1 : K) + -1 = 0 by ring, rescale_zero] at this
    simp [cc0] at this
    exact ((PowerSeries.eq_inv_iff_mul_eq_one hc).mpr this).symm

end OMA.Proof_a177780

open PowerSeries OMA.Proof_a177780 in
theorem OMA.solution : type_of% @OMA.S_oeis_a177780.main := by
  refine ⟨⟨?_, (gen (3:ℚ)).2⟩, fun K _ _ q => gen q⟩
  have h := (gen (3:ℚ)).1
  norm_num at h
  exact h
