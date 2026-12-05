import OMAStatements.S_arxiv_2012_15653
import Mathlib

open Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2012_15653.main := by
  have key : ∀ m : ℕ, 2 ≤ m → ∑ k ∈ range m, (m.choose k : ℚ) * bernoulli k = 0 := by
    intro m hm
    rw [sum_bernoulli]; simp; omega
  refine ⟨key, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have h := key (n+1) (by omega)
    have h2 : ∑ k ∈ range (n + 1), (n.choose k : ℚ) * bernoulli k / ((n : ℚ) + 1 - k)
        = (∑ k ∈ range (n + 1), ((n+1).choose k : ℚ) * bernoulli k) / (n+1) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
      have hne : ((n : ℚ) + 1 - k) ≠ 0 := by
        have : (k : ℚ) ≤ n := by exact_mod_cast hk'
        linarith
      have hc : (n.choose k : ℚ) * ((n:ℚ)+1) = ((n+1).choose k : ℚ) * ((n:ℚ)+1-k) := by
        have h3 := Nat.choose_mul_succ_eq n k
        have : (n.choose k : ℚ) * ((n + 1 : ℕ) : ℚ) = ((n+1).choose k : ℚ) * ((n + 1 - k : ℕ) : ℚ) := by
          exact_mod_cast h3
        rw [Nat.cast_sub (by omega)] at this
        simpa using this
      have hn1 : ((n:ℚ) + 1) ≠ 0 := by positivity
      rw [div_eq_div_iff hne hn1]
      linear_combination (bernoulli k : ℚ) * hc
    rw [h2, h]; simp
  · intro n hn
    have h := key (n+2) (by omega)
    rw [Finset.sum_range_succ] at h
    have hfac : ∀ k ∈ range (n+1), bernoulli (n - k) / (((n - k).factorial : ℚ) * (k + 2).factorial)
        = ((n+2).choose (n-k) : ℚ) * bernoulli (n-k) / ((n+2).factorial : ℚ) := by
      intro k hk
      have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
      have h1 := Nat.choose_mul_factorial_mul_factorial (show n - k ≤ n + 2 by omega)
      have e : n + 2 - (n - k) = k + 2 := by omega
      rw [e] at h1
      have h1' : ((n+2).choose (n-k) : ℚ) * (n-k).factorial * (k+2).factorial = (n+2).factorial := by
        exact_mod_cast h1
      have hA : ((n-k).factorial : ℚ) * ((k+2).factorial : ℚ) ≠ 0 := by positivity
      have hB : ((n+2).factorial : ℚ) ≠ 0 := by positivity
      rw [div_eq_div_iff hA hB, ← h1']
      ring
    rw [Finset.sum_congr rfl hfac, ← Finset.sum_div]
    have hr : ∑ k ∈ range (n+1), ((n+2).choose (n-k) : ℚ) * bernoulli (n-k)
        = ∑ j ∈ range (n+1), ((n+2).choose j : ℚ) * bernoulli j := by
      rw [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k < n + 1 := by simpa using hk
      congr 3 <;> omega
    rw [hr]
    have hf1 : ((n+1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hsum : ∑ j ∈ range (n+1), ((n+2).choose j : ℚ) * bernoulli j = - ((n:ℚ)+2) * bernoulli (n+1) := by
      have : ((n+2).choose (n+1) : ℚ) = n + 2 := by
        rw [Nat.choose_succ_self_right]; push_cast; ring
      rw [this] at h
      linarith
    rw [hsum, Nat.factorial_succ (n+1), Nat.cast_mul]
    push_cast
    field_simp
    ring
  · intro n _ hn1 
    exact bernoulli_eq_zero_of_odd ‹_› (by obtain ⟨m, hm⟩ := ‹Odd n›; omega)
  · intro n hn
    have hz := riemannZeta_two_mul_nat (k := n) (by omega)
    rw [hz]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hf : ((2 * n).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have h2 : (2:ℂ) ^ (2 * n) = 2 * 2 ^ (2 * n - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [mul_pow, h2]
    have : (2:ℂ) ^ (2 * n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hs : ((-1:ℂ) ^ (n+1)) * (-1) ^ (n+1) = 1 := by rw [← mul_pow]; simp
    have hf' := hf
    have hp : (Real.pi:ℂ) ^ (2 * n) ≠ 0 := pow_ne_zero _ hpi
    generalize (-1:ℂ) ^ (n+1) = s at hs ⊢
    generalize (2:ℂ) ^ (2 * n - 1) = t at this h2 ⊢
    generalize (Real.pi:ℂ) ^ (2 * n) = p at hp ⊢
    generalize ((2 * n).factorial : ℂ) = F at hf hf' ⊢
    generalize (bernoulli (2 * n) : ℂ) = B
    field_simp
    linear_combination (-B) * hs
