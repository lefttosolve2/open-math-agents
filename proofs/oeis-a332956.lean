import OMAStatements.S_oeis_a332956
import Mathlib

/-!
# Disproof of the A332956 statement (conjunction of three conjectures)

Conjecture 2 (one symmetrical Zumkeller number among any twenty consecutive naturals) fails:
none of the twenty numbers 129589, ..., 129608 is a symmetrical Zumkeller number.

* A symmetrical Zumkeller number n has an even sum of divisors and an even sum of non-divisors
  below n; together these make up 1 + 2 + ... + n = n (n + 1) / 2, so n is 0 or 3 modulo 4.
* A Zumkeller number n has an even sum of divisors which is at least 2 n.
* The ten numbers of the window that are 0 or 3 modulo 4 are 129600 = 2^6 3^4 5^2, whose
  sum of divisors 476377 is odd, and nine deficient numbers (sum of divisors below 2 n).
-/

open OMA.S_oeis_a332956

/-- An equal-sum split of `S` forces the total of `S` to be twice the sum over `A`. -/
theorem OMA.split_total (S A : Finset ℕ) (h : IsEqualSumSplit S A) :
    ∑ k ∈ S, k = 2 * ∑ k ∈ A, k := by
  obtain ⟨hA, hs⟩ := h
  have := Finset.sum_sdiff (f := fun k => k) hA
  omega

/-- A Zumkeller number is not deficient: the side containing `n` already sums to at least `n`. -/
theorem OMA.two_mul_le_sigma (n : ℕ) (h : IsZumkeller n) :
    2 * n ≤ ∑ d ∈ n.divisors, d := by
  obtain ⟨hn, A, hA⟩ := h
  have htot := OMA.split_total _ _ hA
  obtain ⟨hsub, hs⟩ := hA
  have hmem : n ∈ n.divisors := Nat.mem_divisors_self n hn.ne'
  by_cases hnA : n ∈ A
  · have : n ≤ ∑ k ∈ A, k :=
      Finset.single_le_sum (f := fun k => k) (fun _ _ => Nat.zero_le _) hnA
    omega
  · have hmem' : n ∈ n.divisors \ A := Finset.mem_sdiff.mpr ⟨hmem, hnA⟩
    have : n ≤ ∑ k ∈ n.divisors \ A, k :=
      Finset.single_le_sum (f := fun k => k) (fun _ _ => Nat.zero_le _) hmem'
    omega

/-- The sum of divisors of a Zumkeller number is even. -/
theorem OMA.sigma_even (n : ℕ) (h : IsZumkeller n) :
    (∑ d ∈ n.divisors, d) % 2 = 0 := by
  obtain ⟨hn, A, hA⟩ := h
  have htot := OMA.split_total _ _ hA
  omega

/-- Non-divisors below `n` together with the divisors of `n` are exactly `1, ..., n`. -/
theorem OMA.sum_nonDiv_add (n : ℕ) :
    (∑ k ∈ nonDivisors n, k + ∑ d ∈ n.divisors, d) * 2 = (n + 1) * n := by
  have h1 : nonDivisors n = (Finset.Ico 1 (n + 1)).filter (fun k => ¬ k ∣ n) := by
    ext k
    simp only [nonDivisors, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, by omega⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, ?_⟩, h3⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | h
      · exact h
      · exact absurd (h ▸ dvd_rfl) h3
  have h2 : n.divisors = (Finset.Ico 1 (n + 1)).filter (fun k => k ∣ n) := rfl
  rw [h1, h2, add_comm, Finset.sum_filter_add_sum_filter_not]
  have h3 : ∑ k ∈ Finset.range (n + 1), k = ∑ k ∈ Finset.Ico 1 (n + 1), k := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (show 0 < n + 1 by omega)]
    simp
  rw [← h3, Finset.sum_range_id_mul_two]
  simp

/-- A symmetrical Zumkeller number is `0` or `3` modulo `4`. -/
theorem OMA.sym_mod_four (n : ℕ) (h : IsSymZumkeller n) : n % 4 = 0 ∨ n % 4 = 3 := by
  obtain ⟨hZ, B, hB⟩ := h
  obtain ⟨_, A, hA⟩ := hZ
  have e1 := OMA.split_total _ _ hA
  have e2 := OMA.split_total _ _ hB
  have e3 := OMA.sum_nonDiv_add n
  rw [e1, e2] at e3
  have h4 : (n + 1) * n % 4 = 0 := by omega
  have h5 := Nat.mul_mod (n + 1) n 4
  have h6 : (n + 1) % 4 = (n % 4 + 1) % 4 := by omega
  rw [h4, h6] at h5
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h
  · exact Or.inl h
  · rw [h] at h5
    norm_num at h5
  · rw [h] at h5
    norm_num at h5
  · exact Or.inr h

private def sumDiv (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (n.primeFactorsList.count p + 1), p ^ i

private theorem sumDiv_eq {n : ℕ} (hn : n ≠ 0) : ∑ d ∈ n.divisors, d = sumDiv n := by
  simpa only [sumDiv, Nat.primeFactorsList_count_eq] using Nat.sum_divisors hn

set_option maxRecDepth 50000 in
private theorem certificate : ∀ j : Fin 20, let n := 129589 + j.val
    (n % 4 = 0 ∨ n % 4 = 3) → sumDiv n % 2 = 1 ∨ sumDiv n < 2*n := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a332956.main) := by
  rintro ⟨-, h, -⟩
  obtain ⟨s, hs, hs', hsym⟩ := h 129589
  have hpar := OMA.sym_mod_four s hsym
  have heven := OMA.sigma_even _ hsym.1
  have hsize := OMA.two_mul_le_sigma _ hsym.1
  rw [sumDiv_eq (by omega : s ≠ 0)] at heven hsize
  have hc := certificate ⟨s-129589, by omega⟩
  simp only [show 129589+(s-129589)=s by omega] at hc
  rcases hc hpar with h | h <;> omega
