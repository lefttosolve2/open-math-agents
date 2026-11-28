import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H2

Since `3 ^ 2 ≡ 1 (mod 4)`:
- for odd `e = 2k + 1`, `1 + 3 ^ e ≡ 0 (mod 4)`, giving `2 ≤ (1 + 3 ^ e).factorization 2`;
- for even `e = 2k`, `1 + 3 ^ e ≡ 2 (mod 4)`, giving `(1 + 3 ^ e).factorization 2 = 1`.

Credit: @DPS0340
-/

namespace ProofR1H2R2H1R2H2

theorem h2 : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2.H2 := by
  intro n hn h3n
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn.2.ne'⟩
  have h9mod : ∀ k : ℕ, (3 ^ 2) ^ k % 4 = 1 := by
    intro k
    rw [Nat.pow_mod]
    norm_num
  refine ⟨h3mem, fun hOdd => ?_, fun hEv => ?_⟩
  · obtain ⟨k, hk⟩ := hOdd
    have hmod4 : (1 + 3 ^ n.factorization 3) % 4 = 0 := by
      rw [hk, pow_succ, pow_mul, Nat.add_mod, Nat.mul_mod, h9mod k]
    have h4 : 2 ^ 2 ∣ 1 + 3 ^ n.factorization 3 := by omega
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h4
  · obtain ⟨k, hk⟩ := hEv
    have hmod4 : (1 + 3 ^ n.factorization 3) % 4 = 2 := by
      rw [hk, ← two_mul, pow_mul, Nat.add_mod, h9mod k]
    have h2dvd : 2 ∣ 1 + 3 ^ n.factorization 3 := by omega
    have hnot4 : ¬ (2 ^ 2 ∣ 1 + 3 ^ n.factorization 3) := by omega
    have hlo : 1 ≤ (1 + 3 ^ n.factorization 3).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp h2dvd
    have hhi : ¬ 2 ≤ (1 + 3 ^ n.factorization 3).factorization 2 := fun hle =>
      hnot4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr hle)
    omega

end ProofR1H2R2H1R2H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2.H2 :=
  ProofR1H2R2H1R2H2.h2
