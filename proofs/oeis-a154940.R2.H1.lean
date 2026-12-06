import OMAReductions.R_oeis_a154940_R2
import Mathlib

-- The 2-adic valuation lemmas below are reused from the merged proof file proofs/oeis-a228456.lean
-- of this repository (Apache 2.0); credit there: Daniel Whorlow (@draonbioetl).

namespace OMA.P_a154940

private def s2 (n : ℕ) : ℕ := (Nat.digits 2 n).sum

private lemma s2_zero : s2 0 = 0 := by simp [s2]

private lemma s2_two_mul {m : ℕ} (hm : 0 < m) : s2 (2 * m) = s2 m := by
  simp only [s2]
  rw [Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < 2 * m)]
  simp [Nat.mul_div_right m (by decide : 0 < 2)]

private lemma s2_two_mul_add_one (m : ℕ) : s2 (2 * m + 1) = s2 m + 1 := by
  simp only [s2]
  rw [Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < 2 * m + 1)]
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hmod, hdiv, List.sum_cons]
  ring

private lemma s2_succ_add_v2 (n : ℕ) : s2 (n + 1) + padicValNat 2 (n + 1) = s2 n + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hev : n % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      have hnd : ¬ 2 ∣ (2 * m + 1) := by omega
      rw [padicValNat.eq_zero_of_not_dvd hnd, add_zero, s2_two_mul_add_one]
      cases m with
      | zero => simp [s2_zero]
      | succ k => rw [s2_two_mul (by omega)]
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
      have h2eq : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
      rw [h2eq, s2_two_mul (by omega), s2_two_mul_add_one,
        padicValNat.mul (by decide) (by omega : m + 1 ≠ 0), padicValNat.self (by decide)]
      have hih := ih m (by omega)
      omega

private lemma v2_factorial_add_s2 (n : ℕ) : padicValNat 2 n.factorial + s2 n = n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction n with
  | zero => simp [s2_zero]
  | succ k ih =>
    rw [Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero k)]
    have hs := s2_succ_add_v2 k
    omega

private lemma v2_choose {n k : ℕ} (hk : k ≤ n) :
    padicValNat 2 (n.choose k) = s2 k + s2 (n - k) - s2 n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := Nat.choose_mul_factorial_mul_factorial hk
  have hch_ne : n.choose k ≠ 0 := (Nat.choose_pos hk).ne'
  have hv := congrArg (padicValNat 2) h
  rw [padicValNat.mul (mul_ne_zero hch_ne (Nat.factorial_ne_zero k)) (Nat.factorial_ne_zero (n - k)),
    padicValNat.mul hch_ne (Nat.factorial_ne_zero k)] at hv
  have hf1 := v2_factorial_add_s2 n
  have hf2 := v2_factorial_add_s2 k
  have hf3 := v2_factorial_add_s2 (n - k)
  omega

private lemma v2_central (j : ℕ) : padicValNat 2 ((2 * j).choose j) = s2 j := by
  rw [v2_choose (by omega : j ≤ 2 * j), show 2 * j - j = j by omega]
  cases j with
  | zero => simp [s2_zero]
  | succ k => rw [s2_two_mul (by omega)]; omega

private lemma catalan_mul_succ (n : ℕ) : (n + 1) * catalan n = (2 * n).choose n := by
  rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
  exact Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom n)

private lemma catalan_ne_zero (n : ℕ) : catalan n ≠ 0 := by
  have h := catalan_mul_succ n
  intro h0; rw [h0, mul_zero] at h
  exact (Nat.choose_pos (by omega : n ≤ 2 * n)).ne h

private lemma v2_catalan (n : ℕ) : padicValNat 2 (catalan n) = s2 (n + 1) - 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcat : (n + 1) * catalan n = (2 * n).choose n := catalan_mul_succ n
  have hcat_ne : catalan n ≠ 0 := catalan_ne_zero n
  have hv := congrArg (padicValNat 2) hcat
  rw [padicValNat.mul (by omega) hcat_ne, v2_central] at hv
  have hs := s2_succ_add_v2 n
  omega

private lemma s2_pos_of_pos {n : ℕ} (hn : 0 < n) : 1 ≤ s2 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hev : n % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
      rw [s2_two_mul (by omega)]; exact ih m (by omega) (by omega)
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
      rw [s2_two_mul_add_one]; omega

private lemma s2_eq_one_iff (n : ℕ) : s2 n = 1 ↔ ∃ r : ℕ, n = 2 ^ r := by
  constructor
  · induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hs
      have hn : 0 < n := by
        by_contra h0; have hn0 : n = 0 := by omega
        rw [hn0, s2_zero] at hs; omega
      by_cases hev : n % 2 = 0
      · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
        rw [s2_two_mul (by omega)] at hs
        rcases ih m (by omega) hs with ⟨r, rfl⟩
        exact ⟨r + 1, by rw [pow_succ]; ring⟩
      · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
        rw [s2_two_mul_add_one] at hs
        have hm0 : m = 0 := by
          by_contra hm; have := s2_pos_of_pos (by omega : 0 < m); omega
        subst hm0; exact ⟨0, by norm_num⟩
  · rintro ⟨r, rfl⟩
    induction r with
    | zero => simp [s2]
    | succ k ih =>
      rw [pow_succ, mul_comm, s2_two_mul (pow_pos (by decide) k), ih]


end OMA.P_a154940

open OMA.P_a154940 in
theorem OMA.solution : OMA.R_oeis_a154940_R2.H1 := by
  intro t
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv := v2_catalan t
  have hne := catalan_ne_zero t
  have hpos := s2_pos_of_pos (by omega : 0 < t + 1)
  constructor
  · intro h
    have h0 : padicValNat 2 (catalan t) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
    obtain ⟨r, hr⟩ := (s2_eq_one_iff (t + 1)).1 (by omega)
    exact ⟨r, hr⟩
  · rintro ⟨k, hk⟩
    have hs := (s2_eq_one_iff (t + 1)).2 ⟨k, hk⟩
    have h0 : padicValNat 2 (catalan t) = 0 := by omega
    rcases padicValNat.eq_zero_iff.1 h0 with h | h | h
    · omega
    · exact absurd h hne
    · omega
