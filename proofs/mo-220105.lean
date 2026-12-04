import OMAStatements.S_mo_220105
import Mathlib

open OMA.S_mo_220105

theorem OMA.mpf_eq (n : ℕ) (hn : n ≠ 0) :
    meanPrimeFactor n = ⌊(n : ℝ) ^ ((1 : ℝ) / (ArithmeticFunction.cardFactors n : ℝ))⌋₊ := by
  unfold meanPrimeFactor
  rw [Nat.prod_primeFactorsList hn, ArithmeticFunction.cardFactors_apply]

theorem OMA.root_pow (p k : ℕ) (hk : k ≠ 0) : (((p ^ k : ℕ) : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) = p := by
  rw [one_div, Nat.cast_pow]
  exact Real.pow_rpow_inv_natCast (Nat.cast_nonneg p) hk

theorem OMA.omega6500 : ArithmeticFunction.cardFactors 6500 = 6 := by
  have h : (6500 : ℕ) = (2 ^ 2 * 5 ^ 3) * 13 := by norm_num
  rw [h, ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num),
    ArithmeticFunction.cardFactors_mul (by norm_num) (by norm_num),
    ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num),
    ArithmeticFunction.cardFactors_apply_prime_pow (by norm_num),
    ArithmeticFunction.cardFactors_apply_prime (by norm_num)]

theorem OMA.solution : type_of% @OMA.S_mo_220105.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [OMA.mpf_eq 6500 (by norm_num), OMA.omega6500]
    rw [Nat.floor_eq_iff (by positivity)]
    push_cast
    constructor
    · have h1 : ((4 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / (6 : ℝ)) = 4 := by
        rw [one_div]; exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
      calc (4 : ℝ) = ((4 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / (6 : ℝ)) := h1.symm
        _ ≤ (6500 : ℝ) ^ ((1 : ℝ) / (6 : ℝ)) :=
          Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
    · have h1 : ((5 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / (6 : ℝ)) = 5 := by
        rw [one_div]; exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
      calc (6500 : ℝ) ^ ((1 : ℝ) / (6 : ℝ)) < ((5 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / (6 : ℝ)) :=
          Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
        _ = 4 + 1 := by rw [h1]; norm_num
  · intro p hp
    rw [OMA.mpf_eq p hp.ne_zero, ArithmeticFunction.cardFactors_apply_prime hp]
    simp
  · intro p k hp hk
    rw [OMA.mpf_eq (p ^ k) (pow_ne_zero _ hp.ne_zero),
      ArithmeticFunction.cardFactors_apply_prime_pow hp, OMA.root_pow p k (by omega)]
    exact Nat.floor_natCast p
  · intro n hn
    exact OMA.mpf_eq n (by omega)
