import OMAStatements.S_arxiv_2012_15653

/-!
Proof. (1) is Mathlib's `sum_bernoulli`. (2) and (3) reduce to (1) for `n + 1` and `n + 2`:
`C(n,k)/(n+1−k) = C(n+1,k)/(n+1)` and, after reflecting `k ↦ n − k`,
`1/(j! (n+2−j)!) = C(n+2,j)/(n+2)!`. (4) is `bernoulli_eq_zero_of_odd`, and (5) is
`riemannZeta_two_mul_nat` solved for `B_{2n}`.
-/

namespace OMA.P_arxiv_2012_15653

open Finset

lemma sumB (m : ℕ) (hm : 2 ≤ m) : ∑ k ∈ range m, (m.choose k : ℚ) * bernoulli k = 0 := by
  rw [sum_bernoulli, if_neg (by omega)]

end OMA.P_arxiv_2012_15653

open Finset OMA.P_arxiv_2012_15653 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2012_15653.main := by
  refine ⟨sumB, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have hterm : ∀ k ∈ range (n + 1), (n.choose k : ℚ) * bernoulli k / ((n : ℚ) + 1 - k) =
        1 / ((n : ℚ) + 1) * (((n + 1).choose k : ℚ) * bernoulli k) := by
      intro k hk
      have hk' : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
      have h1 : ((n : ℚ) + 1 - k) ≠ 0 := by
        have : (k : ℚ) ≤ n := by exact_mod_cast hk'
        linarith
      have h2 := Nat.choose_mul_succ_eq n k
      have h3 : (n.choose k : ℚ) * ((n : ℚ) + 1) = ((n + 1).choose k : ℚ) * ((n : ℚ) + 1 - k) := by
        have := congrArg (fun z : ℕ => (z : ℚ)) h2
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this
        rw [Nat.cast_sub (by omega)] at this
        push_cast at this
        linarith
      field_simp
      linear_combination bernoulli k * h3
    rw [sum_congr rfl hterm, ← mul_sum, sumB (n + 1) (by omega), mul_zero]
  · intro n hn
    have hrefl := sum_range_reflect
      (fun j => bernoulli j / ((j.factorial : ℚ) * ((n - j + 2).factorial : ℚ))) (n + 1)
    have hl : ∑ k ∈ range (n + 1), bernoulli (n - k) / (((n - k).factorial : ℚ) * (k + 2).factorial)
        = ∑ j ∈ range (n + 1), (fun j => bernoulli j / ((j.factorial : ℚ) *
            ((n - j + 2).factorial : ℚ))) (n + 1 - 1 - j) := by
      refine sum_congr rfl fun k hk => ?_
      have hk' : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
      simp only [show n + 1 - 1 - k = n - k by omega, show n - (n - k) + 2 = k + 2 by omega]
    rw [hl, hrefl]
    have hterm : ∀ j ∈ range (n + 1),
        bernoulli j / ((j.factorial : ℚ) * ((n - j + 2).factorial : ℚ)) =
          1 / ((n + 2).factorial : ℚ) * (((n + 2).choose j : ℚ) * bernoulli j) := by
      intro j hj
      have hj' : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
      have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ n + 2 by omega)
      rw [show n + 2 - j = n - j + 2 by omega] at h
      have h' : ((n + 2).choose j : ℚ) * (j.factorial : ℚ) * ((n - j + 2).factorial : ℚ) =
          ((n + 2).factorial : ℚ) := by exact_mod_cast h
      have hf1 : (j.factorial : ℚ) ≠ 0 := by positivity
      have hf2 : ((n - j + 2).factorial : ℚ) ≠ 0 := by positivity
      have hf3 : ((n + 2).factorial : ℚ) ≠ 0 := by positivity
      field_simp
      linear_combination (-bernoulli j) * h'
    rw [sum_congr rfl hterm, ← mul_sum]
    have hfull := sumB (n + 2) (by omega)
    rw [sum_range_succ] at hfull
    have hc : ((n + 2).choose (n + 1) : ℚ) = n + 2 := by
      rw [show n + 2 = (n + 1) + 1 by ring, Nat.choose_succ_self_right]; push_cast; ring
    rw [hc] at hfull
    have hfac : ((n + 2).factorial : ℚ) = ((n : ℚ) + 2) * ((n + 1).factorial : ℚ) := by
      rw [show n + 2 = (n + 1) + 1 by ring, Nat.factorial_succ]; push_cast; ring
    have hf : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
    rw [hfac, show ∑ x ∈ range (n + 1), ((n + 2).choose x : ℚ) * bernoulli x =
      -(((n : ℚ) + 2) * bernoulli (n + 1)) by linarith]
    field_simp
  · intro n hodd hn1
    have : 1 < n := by obtain ⟨m, rfl⟩ := hodd; omega
    exact bernoulli_eq_zero_of_odd hodd this
  · intro n hn
    rw [riemannZeta_two_mul_nat (by omega)]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hfac : (((2 * (m + 1)).factorial : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos _).ne'
    have hsq : ((-1 : ℂ) ^ (m + 1 + 1)) * ((-1 : ℂ) ^ (m + 1 + 1)) = 1 := by
      rw [← pow_add]; exact Even.neg_one_pow ⟨m + 2, by ring⟩
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    rw [show (2 * (m + 1) : ℕ) = 2 * m + 2 by ring]
    push_cast
    field_simp
    have hsq' : ((-1 : ℂ) ^ (m + 1 + 1)) ^ 2 = 1 := by rw [sq]; exact hsq
    rw [hsq']
    have hfac' : (((2 * m + 2).factorial : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos _).ne'
    field_simp
    ring
