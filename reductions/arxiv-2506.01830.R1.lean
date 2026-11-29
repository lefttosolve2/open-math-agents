import OMAStatements.S_arxiv_2506_01830
import Mathlib

/-!
Reduction arxiv-2506.01830.R1 of Conjecture 1.1 (sigma on odd numbers, halving on even
numbers; every orbit reaches 1).

By strong induction it suffices that every n > 1 has a smaller iterate (iterates of a positive
number stay positive).  Even n halves.  For odd n, sigma n is the product of the geometric sums
1 + p + ... + p^e over the prime powers p^e of n; for odd p such a sum has the parity of e + 1,
so sigma n is even unless n is a square.  Hence an odd non-square deficient n (sigma n < 2n,
for example every odd prime) goes to the even number sigma n and then to sigma n / 2 < n.
What is left: odd squares, and odd non-squares with sigma n at least 2n (abundant or perfect).
-/

namespace OMA.R_arxiv_2506_01830_R1

open OMA.S_arxiv_2506_01830

/-- Odd squares greater than 1 have a smaller iterate. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → Odd n → IsSquare n → ∃ k : ℕ, R^[k] n < n

/-- Odd non-squares with sigma n at least 2n have a smaller iterate. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → Odd n → ¬ IsSquare n →
  2 * n ≤ ArithmeticFunction.sigma 1 n → ∃ k : ℕ, R^[k] n < n

lemma R_pos (m : ℕ) (hm : 0 < m) : 0 < R m := by
  unfold R
  split_ifs with h
  · exact ArithmeticFunction.sigma_pos 1 m (by omega)
  · have : 2 ≤ m := by omega
    omega

lemma iter_pos (k : ℕ) : ∀ m : ℕ, 0 < m → 0 < R^[k] m := by
  induction k with
  | zero => intro m hm; simpa using hm
  | succ k ih =>
    intro m hm
    rw [Function.iterate_succ_apply]
    exact ih _ (R_pos m hm)

lemma geom_mod (p : ℕ) (hp : p % 2 = 1) (m : ℕ) :
    (∑ k ∈ Finset.range m, p ^ k) % 2 = m % 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have : p ^ m % 2 = 1 := by rw [Nat.pow_mod, hp]; simp
    rw [this]
    omega

lemma sq_of_sigma_odd (n : ℕ) (hn : Odd n) (hs : ¬ Even (ArithmeticFunction.sigma 1 n)) :
    IsSquare n := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors hn0] at hs
  have hfac : ∀ p ∈ n.primeFactors, n.factorization p % 2 = 0 := by
    intro p hp
    have hpo : p % 2 = 1 := by
      have hd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      exact Nat.odd_iff.mp (Odd.of_dvd_nat hn hd)
    have hodd : (∑ k ∈ Finset.range (n.factorization p + 1), p ^ k) % 2 = 1 := by
      by_contra hc
      apply hs
      apply even_iff_two_dvd.mpr
      exact dvd_trans (by omega) (Finset.dvd_prod_of_mem _ hp)
    rw [geom_mod p hpo] at hodd
    omega
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
  rw [← sq, ← Finset.prod_pow]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [← pow_mul]
  congr 1
  have := hfac p hp
  omega

lemma descent (h1 : H1) (h2 : H2) (n : ℕ) (hn : 1 < n) : ∃ k : ℕ, R^[k] n < n := by
  by_cases he : n % 2 = 0
  · refine ⟨1, ?_⟩
    rw [Function.iterate_one]
    unfold R
    rw [if_neg (by omega)]
    omega
  have ho : Odd n := Nat.odd_iff.mpr (by omega)
  by_cases hsq : IsSquare n
  · exact h1 n hn ho hsq
  by_cases hab : 2 * n ≤ ArithmeticFunction.sigma 1 n
  · exact h2 n hn ho hsq hab
  have hev : Even (ArithmeticFunction.sigma 1 n) := by
    by_contra hc
    exact hsq (sq_of_sigma_odd n ho hc)
  have h2s : ArithmeticFunction.sigma 1 n % 2 = 0 := Nat.even_iff.mp hev
  refine ⟨2, ?_⟩
  show R (R n) < n
  have e1 : R n = ArithmeticFunction.sigma 1 n := by unfold R; rw [if_pos (by omega)]
  rw [e1]
  unfold R
  rw [if_neg (by omega)]
  omega

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2506_01830.main := by
  intro h1 h2 n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn1 : n = 1
    · exact ⟨0, by simp [hn1]⟩
    obtain ⟨j, hj⟩ := descent h1 h2 n (by omega)
    obtain ⟨k, hk⟩ := ih _ hj (iter_pos j n hn)
    exact ⟨k + j, by rw [Function.iterate_add_apply]; exact hk⟩

end OMA.R_arxiv_2506_01830_R1
