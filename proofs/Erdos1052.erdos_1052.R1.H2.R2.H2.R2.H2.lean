import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2
import Mathlib

/-! Proof of the exact two-adic valuation at the forced prime `5`. -/

namespace ProofR1H2R2H2R2H2

theorem h2 : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2.H2 := by
  intro n hn h5dvd
  have hn0 : n ≠ 0 := hn.2.ne'
  have h5mem : 5 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5dvd, hn0⟩
  refine ⟨h5mem, ?_⟩
  let N := 1 + 5 ^ n.factorization 5
  change N.factorization 2 = 1
  have hpow : 5 ^ n.factorization 5 ≡ 1 [MOD 4] := by
    have hbase : 5 ≡ 1 [MOD 4] := by norm_num [Nat.ModEq]
    simpa using hbase.pow (n.factorization 5)
  have hpowmod : 5 ^ n.factorization 5 % 4 = 1 := by
    norm_num [Nat.ModEq] at hpow ⊢
    exact hpow
  have hres : N % 4 = 2 := by
    dsimp [N]
    rw [Nat.add_mod, hpowmod]
  have hmod4 : N ≡ 2 [MOD 4] := by
    change N % 4 = 2 % 4
    omega
  have hmod2 : N ≡ 0 [MOD 2] := by
    have h := hmod4.of_dvd (by norm_num : 2 ∣ 4)
    change N % 2 = 0 % 2
    change N % 2 = 2 % 2 at h
    omega
  have hdvd2 : 2 ∣ N := Nat.modEq_zero_iff_dvd.mp hmod2
  have hnot4 : ¬ 4 ∣ N := by
    intro hd
    have hzero : N ≡ 0 [MOD 4] := Nat.modEq_zero_iff_dvd.mpr hd
    change N % 4 = 0 % 4 at hzero
    omega
  have hN0 : N ≠ 0 := by positivity
  have hge1 : 1 ≤ N.factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization hN0).mp hdvd2
  have hle1 : N.factorization 2 ≤ 1 := by
    by_contra hle
    have hge2 : 2 ≤ N.factorization 2 := by omega
    have hd4pow : 2 ^ 2 ∣ N :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hN0).mpr hge2
    exact hnot4 (by simpa using hd4pow)
  exact Nat.le_antisymm hle1 hge1

end ProofR1H2R2H2R2H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2.H2 :=
  ProofR1H2R2H2R2H2.h2
