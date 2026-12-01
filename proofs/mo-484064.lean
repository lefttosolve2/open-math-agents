import OMAStatements.S_mo_484064
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_484064.main := by
  intro p hp
  have hp2 : 2 ≤ p := hp.two_le
  have hN : 2 ^ p - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ p := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hq : ∀ q ∈ (2 ^ p - 1).primeFactorsList, p + 1 ≤ q := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList hq
    have hqd : q ∣ 2 ^ p - 1 := Nat.dvd_of_mem_primeFactorsList hq
    haveI : Fact q.Prime := ⟨hqp⟩
    have h1 : (2 : ZMod q) ^ p = 1 := by
      have h2 : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqd
      rw [Nat.cast_sub Nat.one_le_two_pow] at h2
      push_cast at h2
      exact sub_eq_zero.mp h2
    have hord : orderOf (2 : ZMod q) = p := by
      have hdvd : orderOf (2 : ZMod q) ∣ p := orderOf_dvd_of_pow_eq_one h1
      rcases (Nat.dvd_prime hp).mp hdvd with h | h
      · exfalso
        have h21 : (2 : ZMod q) = 1 := orderOf_eq_one_iff.mp h
        have h10 : (1 : ZMod q) = 0 := by linear_combination h21
        exact one_ne_zero h10
      · exact h
    have h20 : (2 : ZMod q) ≠ 0 := by
      intro h
      rw [h, zero_pow hp.ne_zero] at h1
      exact zero_ne_one h1
    have hdvd : p ∣ q - 1 := by
      rw [← hord]
      exact ZMod.orderOf_dvd_card_sub_one h20
    have hq2 := hqp.two_le
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hpow : (p + 1) ^ (2 ^ p - 1).primeFactorsList.length ≤ 2 ^ p - 1 := by
    calc (p + 1) ^ (2 ^ p - 1).primeFactorsList.length
        ≤ (2 ^ p - 1).primeFactorsList.prod := List.pow_card_le_prod _ _ hq
      _ = 2 ^ p - 1 := Nat.prod_primeFactorsList hN
  rw [ArithmeticFunction.cardFactors_apply]
  set k := (2 ^ p - 1).primeFactorsList.length with hk
  have hpR : (0 : ℝ) < p := by positivity
  have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  rw [le_div_iff₀ hlogp]
  have h3 : ((p + 1 : ℕ) : ℝ) ^ k ≤ (2 : ℝ) ^ p := by
    have : (p + 1) ^ k ≤ 2 ^ p := le_trans hpow (Nat.sub_le _ _)
    exact_mod_cast this
  have h4 : (k : ℝ) * Real.log ((p + 1 : ℕ) : ℝ) ≤ p * Real.log 2 := by
    have := Real.log_le_log (by positivity) h3
    rwa [Real.log_pow, Real.log_pow] at this
  have h5 : Real.log (p : ℝ) ≤ Real.log ((p + 1 : ℕ) : ℝ) :=
    Real.log_le_log hpR (by push_cast; linarith)
  have h6 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h5 hk0, mul_le_mul_of_nonneg_left h6 hpR.le]
