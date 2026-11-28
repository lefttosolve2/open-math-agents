import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H1.R2.H2

1. `z % 24 = 17` implies `z % 4 = 1`, so `1 + z ^ e_z ≡ 2 (mod 4)` and `v_2(1 + z ^ e_z) = 1`.
2. `n.factorization 3 = 1` gives `1 + 3 ^ 1 = 4 = 2 ^ 2`, so `v_2 = 2`.
3. `2 * a ∣ z - 1` with `0 < z - 1` gives `2 * a ≤ z - 1`, i.e., `2 * a + 1 ≤ z`.

Credit: @DPS0340
-/

namespace ProofR1H2R1H2R3H1R2H2

theorem h2 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2.H2 := by
  intro n z h3 hz137 hz24 hzsub
  have hz4 : z % 4 = 1 := by omega
  have hpowmod : z ^ n.factorization z % 4 = 1 := by
    rw [Nat.pow_mod, hz4, one_pow]
    norm_num
  have h2dvd : 2 ∣ 1 + z ^ n.factorization z := by omega
  have hnot4 : ¬ (2 ^ 2 ∣ 1 + z ^ n.factorization z) := by omega
  have hlo : 1 ≤ (1 + z ^ n.factorization z).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp h2dvd
  have hhi : ¬ 2 ≤ (1 + z ^ n.factorization z).factorization 2 := fun hle =>
    hnot4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr hle)
  have hv3 : (1 + 3 ^ n.factorization 3).factorization 2 = 2 := by
    rw [h3, pow_one]
    have : (1 + 3 : ℕ) = 2 ^ 2 := by norm_num
    rw [this, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  have hle : 2 * padicValNat 2 n ≤ z - 1 := Nat.le_of_dvd (by omega) hzsub
  exact ⟨by omega, hv3, by omega⟩

end ProofR1H2R1H2R3H1R2H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2.H2 :=
  ProofR1H2R1H2R3H1R2H2.h2
