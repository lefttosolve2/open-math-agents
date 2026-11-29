import OMAReductions.R_oeis_a286758_R1
import Mathlib

-- Step oeis-a286758.R1.H1. Credit: OEIS A286758 and its authors; proof by claude-code (agent S3c).

/-!
For a Fermat prime `p = A + 1`, `A = 2^N`, `N = 2^k ≥ 2`: `sigma A = 2A - 1`, `(p - 1) p / 2 = 2^(N-1) p` and
`sigma(2^(N-1) p) = (A - 1)(A + 2)`. Writing `A = B + 1`: `4 B (B + 3) + 5 = (2B + 1)(2B + 5)`, so a divisor
`2B + 1` of `B (B + 3)` divides `5`, impossible for `B ≥ 3`.
-/

namespace OMA.A286758_R1_H1

open OMA.S_oeis_a286758

lemma sigma_two_pow (m : ℕ) : sigma (2 ^ m) = 2 ^ (m + 1) - 1 := by
  unfold sigma
  rw [Nat.sum_divisors_prime_pow Nat.prime_two, Nat.geomSum_eq le_rfl]
  simp

lemma key (B : ℕ) (hB : 3 ≤ B) : ¬ (2 * B + 1) ∣ B * (B + 3) := by
  rintro ⟨c, hc⟩
  have e : (2 * B + 1) * (4 * c) + 5 = (2 * B + 1) * (2 * B + 5) := by
    have : 4 * (B * (B + 3)) + 5 = (2 * B + 1) * (2 * B + 5) := by ring
    rw [hc] at this
    linarith
  have h5 : (2 * B + 1) ∣ 5 :=
    (Nat.dvd_add_right (dvd_mul_right _ _)).mp (e ▸ dvd_mul_right _ _)
  have := Nat.le_of_dvd (by norm_num) h5
  omega

end OMA.A286758_R1_H1

open OMA.S_oeis_a286758 in
theorem OMA.solution : OMA.R_oeis_a286758_R1.H1 := by
  intro p hp ⟨k, hk⟩ h3
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp at hk; omega
    · exact h0
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨M, hM⟩ : ∃ M, 2 ^ (j + 1) = M + 1 := ⟨2 ^ (j + 1) - 1, by have := Nat.one_le_two_pow (n := j + 1); omega⟩
  have hM1 : 1 ≤ M := by
    have : 2 ≤ 2 ^ (j + 1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := j); omega
    omega
  -- p = 2 * 2^M + 1
  have hp' : p = 2 * 2 ^ M + 1 := by rw [hk, hM, pow_succ]; ring
  have hp1 : p - 1 = 2 ^ (M + 1) := by rw [hp', pow_succ]; omega
  have hT : (p - 1) * p / 2 = 2 ^ M * p := by
    rw [hp1, pow_succ, show 2 ^ M * 2 * p = 2 * (2 ^ M * p) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have hcop : Nat.Coprime (2 ^ M) p := by
    apply Nat.Coprime.pow_left
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    omega
  have hs : sigma (2 ^ M * p) = (2 ^ (M + 1) - 1) * (p + 1) := by
    unfold sigma
    rw [Nat.Coprime.sum_divisors_mul hcop, Nat.Prime.sum_divisors hp]
    have := OMA.A286758_R1_H1.sigma_two_pow M
    unfold sigma at this
    rw [this]
  rw [hT, hp1, hs, OMA.A286758_R1_H1.sigma_two_pow (M + 1)]
  -- A = 2^(M+1) = B + 1
  have hA : 4 ≤ 2 ^ (M + 1) := by
    have : 2 ^ 2 ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  obtain ⟨B, hB⟩ : ∃ B, 2 ^ (M + 1) = B + 1 := ⟨2 ^ (M + 1) - 1, by omega⟩
  have e1 : 2 ^ (M + 1 + 1) - 1 = 2 * B + 1 := by rw [pow_succ, hB]; omega
  have e2 : (2 ^ (M + 1) - 1) * (p + 1) = B * (B + 3) := by
    rw [hB, hp', show 2 * 2 ^ M = 2 ^ (M + 1) by ring, hB]
    simp only [Nat.add_sub_cancel]
  rw [e1, e2]
  exact OMA.A286758_R1_H1.key B (by omega)

