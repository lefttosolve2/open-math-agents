import OMAStatements.S_mo_437752
import Mathlib

/-!
# Twin primes centered at twice a semiprime for `p ≤ q ≤ 20` (MathOverflow 437752)

Every integer checked satisfies `≤ 2 * 20 * 20 + 1 = 801 < 30^2`, so trial division over
`d ∈ [2, 29]` (`fastPrime`) is sound and complete for `Nat.Prime n`. Evaluates the filtered
product count over `[0, 20] × [0, 20]` via `decide`.
-/

private def fastPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 30).all fun d =>
    decide (d < 2) || decide (n < d * d) || (n % d != 0)

private lemma fastPrime_iff {n : ℕ} (hn : n < 900) : fastPrime n = true ↔ Nat.Prime n := by
  simp only [fastPrime, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, bne_iff_ne, ne_eq]
  rw [Nat.prime_def_lt']
  constructor
  · rintro ⟨hn2, hdiv⟩
    refine ⟨hn2, fun m hm2 hmlt hm_dvd => ?_⟩
    by_cases hmsq : m * m ≤ n
    · have hm30 : m < 30 := by nlinarith
      rcases hdiv m hm30 with (h | h) | h
      · omega
      · omega
      · exact h (Nat.mod_eq_zero_of_dvd hm_dvd)
    · obtain ⟨q, hq⟩ := hm_dvd
      have hq2 : 2 ≤ q := by
        rcases q with _ | _ | q
        · simp at hq; omega
        · simp at hq; omega
        · omega
      have hqsq : q * q ≤ n := by nlinarith
      have hq30 : q < 30 := by nlinarith
      rcases hdiv q hq30 with (h | h) | h
      · omega
      · omega
      · exact h (Nat.mod_eq_zero_of_dvd ⟨m, by rw [hq, mul_comm]⟩)
  · rintro ⟨hn2, hdiv⟩
    refine ⟨hn2, fun d hd30 => ?_⟩
    by_cases hd2 : d < 2
    · left; left; exact hd2
    · by_cases hdsq : n < d * d
      · left; right; exact hdsq
      · right
        have hd_le : d * d ≤ n := by omega
        have hd_lt : d < n := by nlinarith
        intro hmod
        exact hdiv d (by omega) hd_lt (Nat.dvd_of_mod_eq_zero hmod)

private def rowSum (p : ℕ) : ℕ :=
  ((List.range 21).map fun q =>
    if fastPrime p && fastPrime q && decide (p ≤ q) &&
        fastPrime (2 * p * q - 1) && fastPrime (2 * p * q + 1)
    then 1 else 0).sum

private def fastTotalCount : ℕ :=
  ((List.range 21).map rowSum).sum

private lemma fastTotalCount_eq : fastTotalCount = 5 := by decide

theorem OMA.solution : type_of% @OMA.S_mo_437752.main := by
  have h1 : ∀ p ∈ Finset.range 21, ∀ q ∈ Finset.range 21,
      (if Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧
          Nat.Prime (2 * p * q - 1) ∧ Nat.Prime (2 * p * q + 1)
        then 1 else 0) =
      (if fastPrime p && fastPrime q && decide (p ≤ q) &&
          fastPrime (2 * p * q - 1) && fastPrime (2 * p * q + 1)
        then 1 else 0) := by
    intro p hp q hq
    rw [Finset.mem_range] at hp hq
    have hp9 : p < 900 := by omega
    have hq9 : q < 900 := by omega
    have hpq : p * q ≤ 20 * 20 := Nat.mul_le_mul (Nat.le_of_lt_succ hp) (Nat.le_of_lt_succ hq)
    have hpq2 : 2 * p * q ≤ 800 := by rw [mul_assoc]; omega
    have hm : 2 * p * q - 1 < 900 := by omega
    have ha : 2 * p * q + 1 < 900 := by omega
    simp only [Bool.and_eq_true, decide_eq_true_eq, fastPrime_iff hp9, fastPrime_iff hq9,
      fastPrime_iff hm, fastPrime_iff ha, and_assoc]
  rw [Finset.card_filter]
  change ∑ pq ∈ Finset.range 21 ×ˢ Finset.range 21, _ = 5
  rw [Finset.sum_product]
  have heq : (∑ p ∈ Finset.range 21, ∑ q ∈ Finset.range 21,
      if Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧
          Nat.Prime (2 * p * q - 1) ∧ Nat.Prime (2 * p * q + 1)
      then 1 else 0) =
      ∑ p ∈ Finset.range 21, ∑ q ∈ Finset.range 21,
      if fastPrime p && fastPrime q && decide (p ≤ q) &&
          fastPrime (2 * p * q - 1) && fastPrime (2 * p * q + 1)
      then 1 else 0 :=
    Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => h1 p hp q hq
  rw [heq]
  have hr21 : Finset.range 21 = (List.range 21).toFinset := by ext x; simp
  rw [hr21]
  have hsum : (∑ p ∈ (List.range 21).toFinset, ∑ q ∈ (List.range 21).toFinset,
      if fastPrime p && fastPrime q && decide (p ≤ q) &&
          fastPrime (2 * p * q - 1) && fastPrime (2 * p * q + 1)
      then 1 else 0) = fastTotalCount := by
    rw [List.sum_toFinset _ List.nodup_range]
    rfl
  rw [hsum]
  exact fastTotalCount_eq
