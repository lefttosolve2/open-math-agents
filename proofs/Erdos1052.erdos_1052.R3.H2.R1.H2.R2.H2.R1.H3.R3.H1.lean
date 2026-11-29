import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R3.H1 := by
  intro n hn hprod
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have htwo (hmem : 2 ∈ n.primeFactors) :
      (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    have ha : n.factorization 2 ≠ 0 := by
      have hd : 2 ∣ n := Nat.dvd_of_mem_primeFactors hmem
      have hle : 1 ≤ n.factorization 2 :=
        (Nat.prime_two.dvd_iff_one_le_factorization hn.ne').mp hd
      omega
    have hodd : Odd (2 ^ n.factorization 2 + 1) := by
      rw [Nat.odd_iff]
      calc
        (2 ^ n.factorization 2 + 1) % 2
            = (2 ^ n.factorization 2 % 2 + 1 % 2) % 2 := Nat.add_mod _ _ _
        _ = ((2 % 2) ^ n.factorization 2 % 2 + 1 % 2) % 2 := by rw [Nat.pow_mod]
        _ = (0 ^ n.factorization 2 % 2 + 1 % 2) % 2 := by simp [Nat.mod_self]
        _ = 1 := by
            rw [Nat.zero_pow ha, Nat.zero_mod, Nat.zero_add,
              Nat.mod_eq_of_lt (by decide : 1 < 2)]
    rw [Nat.add_comm]
    exact Nat.factorization_eq_zero_of_not_dvd
      (fun hd => (Nat.odd_iff_not_even.mp hodd) (Nat.even_iff_two_dvd.mpr hd))
  have hsum :
      (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
        ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    rw [Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply]
    by_cases hmem : 2 ∈ n.primeFactors
    · rw [← Finset.sum_erase _ (htwo hmem)]
    · rw [Finset.erase_eq_of_not_mem hmem]
  have hv : (2 * n).factorization 2 = padicValNat 2 n + 1 := by
    rw [Nat.factorization_mul (by decide) hn.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.factorization_def n Nat.prime_two]
    omega
  rw [← hsum, hprod, hv]
