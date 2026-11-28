import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R3.H2.R3.H1

Every odd prime in `R ∪ S` contributes a factor of 2 to `∏ (1 + p ^ e_p) = 2 * n`, giving
`S.card + R.card ≤ n.factorization 2 + 1`. Since `4 ≤ S.card` and `(R \ U).card + U.card = R.card`,
we obtain `3 ≤ n.factorization 2` and `(R \ U).card + U.card + 3 ≤ n.factorization 2`.

Credit: @DPS0340
-/

namespace ProofR2H1R3H2R3H1

open OMA.R_Erdos1052_erdos_1052_R2

theorem h1 : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3.H1 := by
  intro n hn hS4
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  intro U hUR
  obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  have hn0 : n ≠ 0 := hnpos.ne'
  rw [sum_udiv_eq_prod hn0] at hsum
  have hodd_part : n.primeFactors.erase 2 = R ∪ S := by
    ext p
    simp only [R, S, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisjRS : Disjoint R S := by
    refine Finset.disjoint_left.mpr fun p hpR hpS => ?_
    exact (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have h2dvd_each : ∀ p ∈ R ∪ S, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hp' : p ∈ n.primeFactors.erase 2 := hodd_part ▸ hp
    obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hp'
    obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2).pow
      (n := n.factorization p)
    exact ⟨k + 1, by omega⟩
  have hpow2_dvd : 2 ^ (R.card + S.card) ∣ ∏ p ∈ R ∪ S, (1 + p ^ n.factorization p) := by
    rw [← Finset.card_union_of_disjoint hdisjRS]
    have h1 : ∏ _p ∈ R ∪ S, (2 : ℕ) ∣ ∏ p ∈ R ∪ S, (1 + p ^ n.factorization p) :=
      Finset.prod_dvd_prod_of_dvd _ _ h2dvd_each
    simpa [Finset.prod_const] using h1
  have hsub_pf : R ∪ S ⊆ n.primeFactors := by
    rw [← hodd_part]; exact Finset.erase_subset 2 _
  have hpow2_2n : 2 ^ (R.card + S.card) ∣ 2 * n := by
    rw [← hsum]
    exact hpow2_dvd.trans (Finset.prod_dvd_prod_of_subset (R ∪ S) n.primeFactors _ hsub_pf)
  have hcnt : S.card + R.card ≤ n.factorization 2 + 1 := by
    have hv := (Nat.factorization_le_iff_dvd (by positivity : 2 ^ (R.card + S.card) ≠ 0)
      (by positivity : 2 * n ≠ 0)).mpr hpow2_2n 2
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two] at hv
    omega
  have hRsplit : (R \ U).card + U.card = R.card := Finset.card_sdiff_add_card_eq_card hUR
  refine ⟨by omega, by omega, fun q hq => ?_⟩
  obtain ⟨hqpf, hq2, hqne1⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1
  have hqpr := Nat.prime_of_mem_primeFactors hqpf
  have h2le := hqpr.two_le
  have hpos := hqpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hqpf)
  exact ⟨hqpr, by omega, by omega⟩

end ProofR2H1R3H2R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3.H1 :=
  ProofR2H1R3H2R3H1.h1
