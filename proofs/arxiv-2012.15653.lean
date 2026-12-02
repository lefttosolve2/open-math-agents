import OMAStatements.S_arxiv_2012_15653
import Mathlib

namespace OMA.S_arxiv_2012_15653

open Finset

private lemma id1 (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ range n, (n.choose k : ℚ) * bernoulli k = 0 := by
  rw [sum_bernoulli, if_neg (by omega)]

private lemma id2 (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ range (n + 1), (n.choose k : ℚ) * bernoulli k / ((n : ℚ) + 1 - k) = 0 := by
  have hterm : ∀ k ∈ range (n + 1),
      (n.choose k : ℚ) * bernoulli k / ((n : ℚ) + 1 - k) =
        ((n + 1).choose k : ℚ) * bernoulli k / ((n : ℚ) + 1) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have hne1 : ((n : ℚ) + 1 - k) ≠ 0 := by
      have : (k : ℚ) ≤ n := by exact_mod_cast hkn
      linarith
    have hne2 : ((n : ℚ) + 1) ≠ 0 := by positivity
    have hnat : (n + 1).choose k * (n + 1 - k) = n.choose k * (n + 1) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ n + 1 by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial hkn
      have hfac1 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
      have hfac2 : (n + 1 - k).factorial = (n + 1 - k) * (n - k).factorial := by
        rw [show n + 1 - k = (n - k) + 1 by omega, Nat.factorial_succ]
      have hpos : 0 < k.factorial * (n - k).factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc (n + 1).choose k * (n + 1 - k) * (k.factorial * (n - k).factorial)
          = (n + 1).choose k * k.factorial * ((n + 1 - k) * (n - k).factorial) := by ring
        _ = (n + 1).choose k * k.factorial * (n + 1 - k).factorial := by rw [hfac2]
        _ = (n + 1).factorial := h1
        _ = (n + 1) * (n.choose k * k.factorial * (n - k).factorial) := by rw [hfac1, h2]
        _ = n.choose k * (n + 1) * (k.factorial * (n - k).factorial) := by ring
    have hq : ((n + 1).choose k : ℚ) * ((n : ℚ) + 1 - k) = (n.choose k : ℚ) * ((n : ℚ) + 1) := by
      have hq' : (((n + 1).choose k * (n + 1 - k) : ℕ) : ℚ) = ((n.choose k * (n + 1) : ℕ) : ℚ) := by
        exact_mod_cast hnat
      push_cast [Nat.cast_sub (show k ≤ n + 1 by omega)] at hq'
      linarith
    rw [div_eq_div_iff hne1 hne2]
    linear_combination bernoulli k * hq.symm
  rw [sum_congr rfl hterm, ← sum_div, id1 (n + 1) (by omega), zero_div]

private lemma id3 (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ range (n + 1), bernoulli (n - k) / (((n - k).factorial : ℚ) * (k + 2).factorial) =
      - bernoulli (n + 1) / ((n + 1).factorial : ℚ) := by
  have hrefl := Finset.sum_range_reflect
    (fun j : ℕ => bernoulli j / ((j.factorial : ℚ) * (n + 2 - j).factorial)) (n + 1)
  have hcong : ∑ k ∈ range (n + 1), bernoulli (n - k) / (((n - k).factorial : ℚ) * (k + 2).factorial) =
      ∑ j ∈ range (n + 1), bernoulli j / ((j.factorial : ℚ) * (n + 2 - j).factorial) := by
    rw [← hrefl]
    refine sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have h1 : n + 1 - 1 - k = n - k := by omega
    have h2 : n + 2 - (n - k) = k + 2 := by omega
    rw [h1, h2]
  rw [hcong]
  have hfact_ne : ((n + 2).factorial : ℚ) ≠ 0 := by positivity
  have hterm : ∀ j ∈ range (n + 1),
      bernoulli j / ((j.factorial : ℚ) * (n + 2 - j).factorial) =
        ((n + 2).choose j : ℚ) * bernoulli j / ((n + 2).factorial : ℚ) := by
    intro j hj
    have hjle : j ≤ n + 2 := by
      have := mem_range.1 hj; omega
    have hch := Nat.choose_mul_factorial_mul_factorial hjle
    have hchQ : ((n + 2).choose j : ℚ) * (j.factorial : ℚ) * ((n + 2 - j).factorial : ℚ) =
        ((n + 2).factorial : ℚ) := by exact_mod_cast hch
    have hdne : ((j.factorial : ℚ) * (n + 2 - j).factorial) ≠ 0 := by positivity
    rw [div_eq_div_iff hdne hfact_ne]
    linear_combination bernoulli j * hchQ.symm
  rw [sum_congr rfl hterm, ← sum_div]
  have hsum2 := id1 (n + 2) (by omega)
  rw [sum_range_succ] at hsum2
  have hch_last : ((n + 2).choose (n + 1) : ℚ) = (n : ℚ) + 2 := by
    rw [Nat.choose_succ_self_right]; push_cast; ring
  have hsum1 : ∑ j ∈ range (n + 1), ((n + 2).choose j : ℚ) * bernoulli j =
      -((n : ℚ) + 2) * bernoulli (n + 1) := by
    rw [hch_last] at hsum2; linarith
  rw [hsum1]
  have hfac : ((n + 2).factorial : ℚ) = ((n : ℚ) + 2) * ((n + 1).factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hn2 : ((n : ℚ) + 2) ≠ 0 := by positivity
  have hn1f : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
  rw [hfac, div_eq_div_iff (mul_ne_zero hn2 hn1f) hn1f]
  ring

private lemma id4 (n : ℕ) (hodd : Odd n) (hne : n ≠ 1) : bernoulli n = 0 := by
  rcases hodd with ⟨k, rfl⟩
  exact bernoulli_eq_zero_of_odd ⟨k, rfl⟩ (by omega)

private lemma id5 (n : ℕ) (hn : 1 ≤ n) :
    (bernoulli (2 * n) : ℂ) =
      (-1) ^ (n + 1) * 2 * ((2 * n).factorial : ℂ) / (2 * (Real.pi : ℂ)) ^ (2 * n) *
        riemannZeta (2 * n) := by
  have hn0 : n ≠ 0 := by omega
  have hz := riemannZeta_two_mul_nat hn0
  rw [hz]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hfac : ((2 * n).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2pow : (2 : ℂ) ^ (2 * n) = 2 * (2 : ℂ) ^ (2 * n - 1) := by
    conv_lhs => rw [show 2 * n = (2 * n - 1) + 1 by omega]
    rw [pow_succ]; ring
  have hsign : ((-1 : ℂ) ^ (n + 1)) * ((-1 : ℂ) ^ (n + 1)) = 1 := by
    rw [← pow_add, show (n + 1) + (n + 1) = 2 * (n + 1) by ring, pow_mul]
    norm_num
  rw [mul_pow, h2pow]
  field_simp [hpi, hfac]
  linear_combination (bernoulli (2 * n) : ℂ) * hsign.symm

end OMA.S_arxiv_2012_15653

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_15653.main :=
  ⟨OMA.S_arxiv_2012_15653.id1, OMA.S_arxiv_2012_15653.id2, OMA.S_arxiv_2012_15653.id3,
   OMA.S_arxiv_2012_15653.id4, OMA.S_arxiv_2012_15653.id5⟩
