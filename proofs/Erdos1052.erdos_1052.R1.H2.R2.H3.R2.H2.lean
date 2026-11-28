import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R2.H3.R2.H2

For any prime `q ∣ 2 ^ a + 1`:
1. `q % 8 = 1` implies `q ≠ 2` and `q ∣ 2 * n`, so `q ∈ n.primeFactors.erase 2`.
2. Since `1` and `9` are not prime, `q % 8 = 1` forces `17 ≤ q`.
3. `q % 4 = 1` implies `q ^ e % 4 = 1` for all `e`, so `1 + q ^ e ≡ 2 (mod 4)` and `v_2 = 1`.

Credit: @DPS0340
-/

namespace ProofR1H2R2H3R2H2

theorem h2 : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2.H2 := by
  intro n hn hq8 q hqpr hqdvd
  have hmod8 : q % 8 = 1 := hq8 q hqpr hqdvd
  have hq2 : q ≠ 2 := by omega
  have hdvd2n : q ∣ 2 * n := hqdvd.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R2.two_pow_add_one_dvd_two_mul hn)
  have hqn : q ∣ n := (hqpr.coprime_iff_not_dvd.mpr (by
    intro h; have := Nat.le_of_dvd (by decide) h; have := hqpr.two_le; omega)).dvd_of_dvd_mul_left hdvd2n
  have hqmem : q ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hqpr, hqn, hn.2.ne'⟩⟩
  have hq17 : 17 ≤ q := by
    by_contra hlt
    have hqne1 : q ≠ 1 := hqpr.ne_one
    have hqne9 : q ≠ 9 := by rintro rfl; exact absurd hqpr (by decide)
    omega
  have hmod4 : q % 4 = 1 := by omega
  have hpowmod : q ^ n.factorization q % 4 = 1 := by
    rw [Nat.pow_mod, hmod4, one_pow]
    norm_num
  have h2dvd : 2 ∣ 1 + q ^ n.factorization q := by omega
  have hnot4 : ¬ (2 ^ 2 ∣ 1 + q ^ n.factorization q) := by omega
  have hlo : 1 ≤ (1 + q ^ n.factorization q).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp h2dvd
  have hhi : ¬ 2 ≤ (1 + q ^ n.factorization q).factorization 2 := fun hle =>
    hnot4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr hle)
  exact ⟨hqmem, hq17, by omega⟩

end ProofR1H2R2H3R2H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R2.H2 :=
  ProofR1H2R2H3R2H2.h2
