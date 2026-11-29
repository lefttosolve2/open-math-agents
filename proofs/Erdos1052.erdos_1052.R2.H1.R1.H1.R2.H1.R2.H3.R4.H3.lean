import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2_H3_R4
import Mathlib

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2_H3_R4.H3 := by
  intro n hn hs1
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have hval3 := congrArg (fun m : ℕ => m.factorization 3) hsum
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hpos.ne', Finsupp.add_apply,
    Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, if_neg (by decide : (2 : ℕ) ≠ 3),
    zero_add] at hval3
  have hmod3_le : (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤
      n.factorization 3 := by
    calc (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card
        = ∑ _p ∈ n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p)), 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p)),
            (1 + p ^ n.factorization p).factorization 3 := by
          apply Finset.sum_le_sum
          intro p hp
          have hmf := (Finset.mem_filter.mp hp).2
          have h3dvd : 3 ∣ 1 + p ^ n.factorization p := by
            have hbase : 3 ∣ 1 + p := ⟨(1 + p) / 3, by omega⟩
            exact hbase.trans (by simpa only [one_pow] using hmf.2.nat_add_dvd_pow_add_pow 1 p)
          exact Nat.prime_three.factorization_pos_of_dvd (by positivity) h3dvd
      _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 3 :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = n.factorization 3 := hval3
  refine ⟨?_, hmod3_le⟩
  set s := (n.factorization 2).factorization 2
  have h2s : 2 ∣ 2 ^ s := dvd_pow_self 2 (by omega)
  obtain ⟨k, hk⟩ := h2s
  have h4 : (2 : ℕ) ^ 2 ≡ 1 [MOD 3] := by decide
  have hpow : (2 : ℕ) ^ (2 ^ s) % 3 = 1 := by
    rw [hk, pow_mul]; simpa [Nat.ModEq, one_pow] using h4.pow k
  omega
