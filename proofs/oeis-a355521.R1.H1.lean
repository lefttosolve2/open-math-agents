import OMAReductions.R_oeis_a355521_R1

/-!
# OEIS A355521, step R1.H1: the exceptional primes up to 271

A prime `n` is representable when `n = 2 p + q` with `p`, `q` and `r = (2 p ^ 2 + q ^ 2) / 3`
prime. Among the primes `n ≤ 271` exactly `2, 3, 5, 7, 13, 31, 37, 97, 211, 271` are not.

* `primeB` is a Boolean primality test by trial division up to the square root, written with
  structural recursion on a fuel argument so that the kernel can evaluate it. `primeB_iff`
  shows it agrees with `Nat.Prime`: soundness uses the smallest prime factor, whose square is
  at most `n` for composite `n`; completeness uses that a prime has no divisor `k` with
  `2 ≤ k` and `k * k ≤ n`.
* A representation has `p ≤ n / 2`, `q = n - 2 p` and `r = (2 p ^ 2 + q ^ 2) / 3`, so it is
  fully determined by `p`. `repB n` searches `p ≤ n / 2`, and `rep_iff` shows
  `IsRepresentable n ↔ repB n = true`.
* `table` checks, for every prime `n < 272`, that `repB n = false` holds exactly for the ten
  listed numbers. It is a closed Boolean statement, verified by `decide +kernel`.
-/

namespace OMA.Q1_oeis_a355521_R1_H1

open OMA.S_oeis_a355521

/-- Trial division: `trialOK n fuel k` checks that no `d ≥ k` with `d * d ≤ n` divides `n`.
When the fuel runs out it only accepts if `n < k * k`. -/
def trialOK (n : ℕ) : ℕ → ℕ → Bool
  | 0, k => decide (n < k * k)
  | fuel + 1, k => if n < k * k then true else if n % k = 0 then false else trialOK n fuel (k + 1)

/-- Boolean primality test. -/
def primeB (n : ℕ) : Bool := decide (2 ≤ n) && trialOK n n 2

theorem trialOK_sound (n : ℕ) : ∀ fuel k, trialOK n fuel k = true →
    ∀ d, k ≤ d → d * d ≤ n → n % d ≠ 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro k h d hkd hdd
    simp only [trialOK, decide_eq_true_eq] at h
    have : k * k ≤ d * d := Nat.mul_le_mul hkd hkd
    omega
  | succ f ih =>
    intro k h d hkd hdd
    simp only [trialOK] at h
    by_cases h1 : n < k * k
    · have : k * k ≤ d * d := Nat.mul_le_mul hkd hkd
      omega
    · by_cases h2 : n % k = 0
      · rw [if_neg h1, if_pos h2] at h
        cases h
      · rw [if_neg h1, if_neg h2] at h
        rcases eq_or_lt_of_le hkd with rfl | hlt
        · exact h2
        · exact ih (k + 1) h d hlt hdd

theorem trialOK_complete (n : ℕ) (hn : n.Prime) : ∀ fuel k, 2 ≤ k →
    n < (k + fuel) * (k + fuel) → trialOK n fuel k = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro k _ h
    simp only [trialOK, decide_eq_true_eq]
    simpa using h
  | succ f ih =>
    intro k hk h
    simp only [trialOK]
    by_cases h1 : n < k * k
    · rw [if_pos h1]
    · have h2 : ¬ n % k = 0 := by
        intro h0
        have hdvd : k ∣ n := Nat.dvd_of_mod_eq_zero h0
        have hkk : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk
        rcases hn.eq_one_or_self_of_dvd k hdvd with h3 | h3 <;> omega
      rw [if_neg h1, if_neg h2]
      have e : k + 1 + f = k + (f + 1) := by omega
      exact ih (k + 1) (by omega) (by rw [e]; exact h)

theorem primeB_iff (n : ℕ) : primeB n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [primeB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h2, ht⟩ := h
    by_contra hnp
    have hpos : 0 < n := by omega
    have hn1 : n ≠ 1 := by omega
    have hmp := Nat.minFac_prime hn1
    have hsq : Nat.minFac n * Nat.minFac n ≤ n := by
      rw [← pow_two]; exact Nat.minFac_sq_le_self hpos hnp
    exact trialOK_sound n n 2 ht (Nat.minFac n) hmp.two_le hsq
      (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro h
    simp only [primeB, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h.two_le, trialOK_complete n h n 2 le_rfl (by nlinarith)⟩

/-- The test for one value of `p`: `q = n - 2 p` and `r = (2 p ^ 2 + q ^ 2) / 3`. -/
def candB (n p : ℕ) : Bool :=
  primeB p && primeB (n - 2 * p) && decide ((2 * (p * p) + (n - 2 * p) * (n - 2 * p)) % 3 = 0) &&
    primeB ((2 * (p * p) + (n - 2 * p) * (n - 2 * p)) / 3)

/-- Search over all `p ≤ n / 2`. -/
def repB (n : ℕ) : Bool := (List.range (n / 2 + 1)).any (candB n)

theorem rep_iff (n : ℕ) : IsRepresentable n ↔ repB n = true := by
  constructor
  · rintro ⟨p, q, r, hp, hq, hr, hn, hs⟩
    simp only [repB, List.any_eq_true, List.mem_range]
    refine ⟨p, by omega, ?_⟩
    have hq' : n - 2 * p = q := by omega
    have hs' : 2 * (p * p) + q * q = 3 * r := by rw [← hs]; ring
    simp only [candB, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨(primeB_iff _).2 hp, ?_⟩, ?_⟩, ?_⟩
    · rw [hq']; exact (primeB_iff _).2 hq
    · rw [hq', hs']; exact Nat.mul_mod_right 3 r
    · rw [hq', hs', Nat.mul_div_cancel_left r (by norm_num : 0 < 3)]; exact (primeB_iff _).2 hr
  · intro h
    simp only [repB, List.any_eq_true, List.mem_range] at h
    obtain ⟨p, hp, hc⟩ := h
    simp only [candB, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    refine ⟨p, n - 2 * p, (2 * (p * p) + (n - 2 * p) * (n - 2 * p)) / 3, (primeB_iff _).1 h1,
      (primeB_iff _).1 h2, (primeB_iff _).1 h4, by omega, ?_⟩
    rw [pow_two, pow_two, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h3)]

/-- The finite table: for every prime `n < 272`, the search fails exactly at the ten
listed numbers. -/
theorem table : ∀ n, n < 272 → primeB n = true →
    (repB n = false ↔ (n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 13 ∨ n = 31 ∨ n = 37 ∨ n = 97 ∨
      n = 211 ∨ n = 271)) := by
  decide +kernel

end OMA.Q1_oeis_a355521_R1_H1

theorem OMA.solution : OMA.R_oeis_a355521_R1.H1 := by
  intro n hn hp
  have e : ¬ OMA.S_oeis_a355521.IsRepresentable n ↔ OMA.Q1_oeis_a355521_R1_H1.repB n = false := by
    rw [OMA.Q1_oeis_a355521_R1_H1.rep_iff]
    cases OMA.Q1_oeis_a355521_R1_H1.repB n <;> simp
  rw [e]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact OMA.Q1_oeis_a355521_R1_H1.table n (by omega)
    ((OMA.Q1_oeis_a355521_R1_H1.primeB_iff n).2 hp)
