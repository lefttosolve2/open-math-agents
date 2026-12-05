import OMAStatements.S_arxiv_2012_15653
import Mathlib

open OMA.S_arxiv_2012_15653

namespace OMA.P_arxiv_2012_15653
end OMA.P_arxiv_2012_15653

open Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2012_15653.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [sum_bernoulli, if_neg (by omega)]
  · intro n hn
    have key : ∀ k ∈ range (n + 1), (n.choose k : ℚ) * bernoulli k / ((n : ℚ) + 1 - k)
        = ((n + 1).choose k : ℚ) * bernoulli k / ((n : ℚ) + 1) := by
      intro k hk
      have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have h1 : ((n : ℚ) + 1 - k) ≠ 0 := by
        have : (k : ℚ) ≤ n := by exact_mod_cast hk'
        linarith
      have h2 : ((n : ℚ) + 1) ≠ 0 := by positivity
      have hc := Nat.choose_mul_succ_eq n k
      have hc' : (n.choose k : ℚ) * ((n : ℚ) + 1) = ((n + 1).choose k : ℚ) * ((n : ℚ) + 1 - k) := by
        have : ((n.choose k * (n + 1) : ℕ) : ℚ) = (((n + 1).choose k * (n + 1 - k) : ℕ) : ℚ) := by
          rw [hc]
        push_cast [Nat.cast_sub (by omega : k ≤ n + 1)] at this
        linarith
      rw [div_eq_div_iff h1 h2]
      calc (n.choose k : ℚ) * bernoulli k * ((n : ℚ) + 1)
          = ((n.choose k : ℚ) * ((n : ℚ) + 1)) * bernoulli k := by ring
        _ = (((n + 1).choose k : ℚ) * ((n : ℚ) + 1 - k)) * bernoulli k := by rw [hc']
        _ = ((n + 1).choose k : ℚ) * bernoulli k * ((n : ℚ) + 1 - k) := by ring
    rw [sum_congr rfl key, ← sum_div, sum_bernoulli, if_neg (by omega), zero_div]
  · intro n _
    rw [← sum_range_reflect]
    have key : ∀ j ∈ range (n + 1),
        bernoulli (n - (n + 1 - 1 - j)) /
          (((n - (n + 1 - 1 - j)).factorial : ℚ) * (n + 1 - 1 - j + 2).factorial)
        = ((n + 2).choose j : ℚ) * bernoulli j / ((n + 2).factorial : ℚ) := by
      intro j hj
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have e1 : n - (n + 1 - 1 - j) = j := by omega
      have e2 : n + 1 - 1 - j + 2 = n + 2 - j := by omega
      rw [e1, e2]
      have hc := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ n + 2)
      have hc' : ((n + 2).choose j : ℚ) * (j.factorial : ℚ) * ((n + 2 - j).factorial : ℚ)
          = ((n + 2).factorial : ℚ) := by exact_mod_cast hc
      have h1 : ((j.factorial : ℚ) * ((n + 2 - j).factorial : ℚ)) ≠ 0 := by positivity
      have h2 : ((n + 2).factorial : ℚ) ≠ 0 := by positivity
      rw [div_eq_div_iff h1 h2, ← hc']
      ring
    rw [sum_congr rfl key, ← sum_div]
    have hs := sum_bernoulli (n + 2)
    rw [if_neg (by omega), sum_range_succ] at hs
    have hs' : ∑ x ∈ range (n + 1), ((n + 2).choose x : ℚ) * bernoulli x
        = - ((n + 2 : ℕ) : ℚ) * bernoulli (n + 1) := by
      have : ((n + 2).choose (n + 1) : ℚ) = ((n + 2 : ℕ) : ℚ) := by
        rw [show n + 2 = (n + 1) + 1 by ring, Nat.choose_succ_self_right]
      rw [this] at hs
      linarith
    rw [hs', Nat.factorial_succ (n + 1)]
    have h3 : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
    have h4 : ((n + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  · intro n ho hne
    exact bernoulli_eq_zero_of_odd ho (by obtain ⟨m, rfl⟩ := ho; omega)
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [riemannZeta_two_mul_nat (by omega)]
    have e : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [e]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [mul_pow, show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
    have hf' : (((2 * m + 1 + 1).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsq : ((-1 : ℂ) ^ (m + 1 + 1)) ^ 2 = 1 := by
      rw [← pow_mul]; exact Even.neg_one_pow ⟨m + 1 + 1, by ring⟩
    field_simp
    rw [hsq]
    ring
