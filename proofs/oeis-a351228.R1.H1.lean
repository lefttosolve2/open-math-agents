import OMAReductions.R_oeis_a351228_R1

/-! Step H1 of reduction oeis-a351228.R1: for k at most 100, the arithmetic derivative `ad k` and
the primorial base exp-function `A276086 k` agree exactly when k = 6.

Approach.
* `ad` satisfies the Leibniz rule `ad (p * m) = m + p * ad m` for every prime p (lemma
  `ad_mul_prime`, proved from `Nat.factorization_mul`).
* A table `dTab` of the values `ad k` for k at most 100 is certified by strong induction
  (`ad_table`): for k at least 2 the table `fTab` gives a prime factor p of k, and a kernel
  computation (`table_check`) confirms that p is in the list `pList` of primes up to 100, that
  p * (k / p) = k, and that the entries of `dTab` satisfy the Leibniz rule. The primes in `pList`
  are checked by `norm_num`.
* For n below 210, `A276086 n` is `2 ^ (n % 2) * 3 ^ (n / 2 % 3) * 5 ^ (n / 6 % 5) * 7 ^ (n / 30 % 7)`
  (`A_eq`), from the values of `Nat.nth Nat.Prime` at 0, 1, 2, 3 and four unfoldings of `pe`.
* A last kernel computation (`final_check`) compares the two tables. -/

namespace Q19A351228

open OMA.S_oeis_a351228

/-- The primes up to 100. -/
def pList : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

/-- `fTab.getD k 0` is the least prime factor of k, for k from 2 to 100. -/
def fTab : List ℕ :=
  [0, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 13, 2, 3, 2, 17, 2, 19, 2, 3, 2, 23, 2, 5, 2, 3, 2, 29,
    2, 31, 2, 3, 2, 5, 2, 37, 2, 3, 2, 41, 2, 43, 2, 3, 2, 47, 2, 7, 2, 3, 2, 53, 2, 5, 2, 3, 2, 59,
    2, 61, 2, 3, 2, 5, 2, 67, 2, 3, 2, 71, 2, 73, 2, 3, 2, 7, 2, 79, 2, 3, 2, 83, 2, 5, 2, 3, 2, 89,
    2, 7, 2, 3, 2, 5, 2, 97, 2, 3, 2]

/-- `dTab.getD k 0` is the arithmetic derivative of k, for k from 0 to 100. -/
def dTab : List ℕ :=
  [0, 0, 1, 1, 4, 1, 5, 1, 12, 6, 7, 1, 16, 1, 9, 8, 32, 1, 21, 1, 24, 10, 13, 1, 44, 10, 15, 27,
    32, 1, 31, 1, 80, 14, 19, 12, 60, 1, 21, 16, 68, 1, 41, 1, 48, 39, 25, 1, 112, 14, 45, 20, 56, 1,
    81, 16, 92, 22, 31, 1, 92, 1, 33, 51, 192, 18, 61, 1, 72, 26, 59, 1, 156, 1, 39, 55, 80, 18, 71,
    1, 176, 108, 43, 1, 124, 22, 45, 32, 140, 1, 123, 20, 96, 34, 49, 24, 272, 1, 77, 75, 140]

/-- Closed form of the primorial base exp-function below 210. -/
def bForm (n : ℕ) : ℕ := 2 ^ (n % 2) * 3 ^ (n / 2 % 3) * 5 ^ (n / 6 % 5) * 7 ^ (n / 30 % 7)

theorem pList_prime : ∀ p ∈ pList, p.Prime := by
  simp only [pList, List.forall_mem_cons]
  norm_num

theorem ad_eq_sum (n : ℕ) : ad n = n.factorization.sum (fun q e => e * (n / q)) := rfl

/-- The Leibniz rule for a prime factor. -/
theorem ad_mul_prime (p m : ℕ) (hp : p.Prime) : ad (p * m) = m + p * ad m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [ad]
  · rw [ad_eq_sum, ad_eq_sum m, Nat.factorization_mul hp.ne_zero hm.ne', hp.factorization,
      Finsupp.sum_add_index' (by simp) (by intros; ring),
      Finsupp.sum_single_index (by simp), one_mul, Nat.mul_div_cancel_left m hp.pos]
    congr 1
    simp only [Finsupp.sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Nat.support_factorization] at hq
    rw [Nat.mul_div_assoc p (Nat.dvd_of_mem_primeFactors hq)]
    ring

theorem table_check : ∀ k, k < 101 → 2 ≤ k →
    fTab.getD k 0 ∈ pList ∧ fTab.getD k 0 * (k / fTab.getD k 0) = k ∧ k / fTab.getD k 0 < k ∧
      dTab.getD k 0 = k / fTab.getD k 0 + fTab.getD k 0 * dTab.getD (k / fTab.getD k 0) 0 := by
  decide +kernel

theorem ad_table : ∀ k, k < 101 → ad k = dTab.getD k 0 := by
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ih hk
  rcases Nat.lt_or_ge k 2 with h | h
  · interval_cases k
    · show ad 0 = 0
      simp [ad]
    · show ad 1 = 0
      simp [ad]
  · obtain ⟨hP, hmul, hlt, hval⟩ := table_check k hk h
    calc ad k = ad (fTab.getD k 0 * (k / fTab.getD k 0)) := by rw [hmul]
      _ = k / fTab.getD k 0 + fTab.getD k 0 * ad (k / fTab.getD k 0) :=
          ad_mul_prime _ _ (pList_prime _ hP)
      _ = k / fTab.getD k 0 + fTab.getD k 0 * dTab.getD (k / fTab.getD k 0) 0 := by
          rw [ih _ hlt (hlt.trans hk)]
      _ = dTab.getD k 0 := hval.symm

theorem pe_zero_right (f i : ℕ) : pe f i 0 = 1 := by
  cases f <;> simp [pe]

theorem pe_succ (f i n : ℕ) : pe (f + 1) i n =
    Nat.nth Nat.Prime i ^ (n % Nat.nth Nat.Prime i) * pe f (i + 1) (n / Nat.nth Nat.Prime i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [pe_zero_right]
  · simp [pe, hn.ne']

theorem pe_four (f n : ℕ) : pe (f + 4) 0 n = 2 ^ (n % 2) * (3 ^ (n / 2 % 3) * (5 ^ (n / 2 / 3 % 5) *
    (7 ^ (n / 2 / 3 / 5 % 7) * pe f 4 (n / 2 / 3 / 5 / 7)))) := by
  simp only [pe_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.reduceAdd]

theorem A_eq (n : ℕ) (hn : n < 101) : A276086 n = bForm n := by
  unfold A276086 bForm
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n <;> simp [pe, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
  · obtain ⟨f, hf⟩ : ∃ f, n = f + 4 := ⟨n - 4, by omega⟩
    have e1 : pe n 0 n = pe (f + 4) 0 n := by rw [← hf]
    have e2 : n / 2 / 3 / 5 / 7 = 0 := by omega
    have e3 : n / 2 / 3 = n / 6 := by omega
    have e4 : n / 2 / 3 / 5 = n / 30 := by omega
    rw [e1, pe_four, e2, pe_zero_right, e4, e3]
    ring

theorem final_check : ∀ k, k < 101 → (dTab.getD k 0 = bForm k ↔ k = 6) := by
  decide +kernel

end Q19A351228

theorem OMA.solution : OMA.R_oeis_a351228_R1.H1 := by
  intro k hk
  rw [Q19A351228.ad_table k (by omega), Q19A351228.A_eq k (by omega)]
  exact Q19A351228.final_check k (by omega)
