import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R2.H2.R2.H2

Since `5 % 4 = 1`, `5 ^ e % 4 = 1` for every `e : ℕ`, so `1 + 5 ^ e ≡ 2 (mod 4)`, giving
`(1 + 5 ^ n.factorization 5).factorization 2 = 1`.

Credit: @DPS0340
-/

namespace ProofR1H2R2H2R2H2

theorem h2 : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2.H2 := by
  intro n hn h5n
  have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5n, hn.2.ne'⟩
  have hpowmod : 5 ^ n.factorization 5 % 4 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have h2dvd : 2 ∣ 1 + 5 ^ n.factorization 5 := by omega
  have hnot4 : ¬ (2 ^ 2 ∣ 1 + 5 ^ n.factorization 5) := by omega
  have hlo : 1 ≤ (1 + 5 ^ n.factorization 5).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp h2dvd
  have hhi : ¬ 2 ≤ (1 + 5 ^ n.factorization 5).factorization 2 := fun hle =>
    hnot4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr hle)
  exact ⟨h5mem, by omega⟩

end ProofR1H2R2H2R2H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2.H2 :=
  ProofR1H2R2H2R2H2.h2
