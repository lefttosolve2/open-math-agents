import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R3.H1

Derive `4 ≤ padicValNat 2 n`, `n.factorization 3 = 1`, exact 2-adic valuation balance from
`prod_eq_two_mul`, and `3 ∉ O` since `3 + 1 = 2 ^ 2`.

Credit: @DPS0340
-/

namespace ProofR1H2R1H2R2H2R3H1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

private lemma even_of_up {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1 ≤ padicValNat 2 n := by
  have hpos : 0 < n := hn.2
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul hn
  have hfac_eq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  by_contra h0
  have hf2 : n.factorization 2 = 0 := by omega
  have h2_not_dvd : ¬ 2 ∣ n := by
    intro hd
    have := (Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mp hd
    omega
  have h2_not_pf : 2 ∉ n.primeFactors := fun h => h2_not_dvd (Nat.dvd_of_mem_primeFactors h)
  have hne : n ≠ 1 := by
    rintro rfl
    simp [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors] at hn
  have hpf_ne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hv_lhs : n.primeFactors.card ≤
      (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 := by
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finset_sum_apply]
    calc
      n.primeFactors.card = ∑ _p ∈ n.primeFactors, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_ne2 : p ≠ 2 := fun h2 => h2_not_pf (h2 ▸ hp)
        have hodd : Odd (p ^ n.factorization p) :=
          ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp_ne2).pow
        have heven : 2 ∣ 1 + p ^ n.factorization p := by
          obtain ⟨t, ht⟩ := hodd
          exact ⟨t + 1, by omega⟩
        exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp heven
  have hv_rhs : (2 * n).factorization 2 = 1 := by
    rw [Nat.factorization_mul two_ne_zero hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, hf2, add_zero]
  rw [hbal, hv_rhs] at hv_lhs
  have hcard_eq1 : n.primeFactors.card = 1 := by
    have hcard1 : 1 ≤ n.primeFactors.card := Finset.card_pos.mpr hpf_ne
    omega
  obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard_eq1
  have hn_eq : n = q ^ n.factorization q := by
    have hself := (prod_primeFactors_pow_self hpos.ne').symm
    rw [hq_eq, Finset.prod_singleton] at hself
    exact hself
  rw [hq_eq, Finset.prod_singleton, ← hn_eq] at hbal
  omega

theorem h1 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R3.H1 := by
  intro n hn h4a h3n S hS hS128
  have ha1 : 1 ≤ padicValNat 2 n := even_of_up hn
  have ha4 : 4 ≤ padicValNat 2 n := Nat.le_of_dvd (by omega) h4a
  have hn0 : n ≠ 0 := hn.2.ne'
  have h3notS : 3 ∉ S := fun h => by have := hS128 3 h; omega
  have h3pos : 1 ≤ n.factorization 3 := (Nat.prime_three.dvd_iff_one_le_factorization hn0).mp h3n
  have h3not2 : ¬ 2 ≤ n.factorization 3 := fun hle =>
    h3notS ((hS 3).mpr ⟨Nat.prime_three, by decide,
      (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mpr hle⟩)
  have hf3 : n.factorization 3 = 1 := by omega
  have haeq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hsum : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul hn
  have hv2eq : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 = (2 * n).factorization 2 :=
    congrArg (fun m => m.factorization 2) hsum
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finset_sum_apply,
    Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
    Nat.prime_two.factorization_self, haeq] at hv2eq
  rw [← Finset.add_sum_erase _ _ h2mem, haeq] at hv2eq
  have hodd2 : (1 + 2 ^ padicValNat 2 n).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have h2pow : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    intro hdvd
    have h1 : 2 ∣ 1 := (Nat.dvd_add_left h2pow).mp hdvd
    omega
  rw [hodd2, zero_add] at hv2eq
  have h3notO : 3 ∉ ((n.primeFactors.erase 2) \ S).filter (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2) := by
    intro hmem
    have hne := (Finset.mem_filter.mp hmem).2
    have h4fac : (3 + 1 : ℕ).factorization 2 = 2 := by
      have : (3 + 1 : ℕ) = 2 ^ 2 := by norm_num
      rw [this, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    apply hne
    rw [h4fac]; norm_num
  exact ⟨ha4, hf3, by omega, h3notO⟩

end ProofR1H2R1H2R2H2R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R3.H1 :=
  ProofR1H2R1H2R2H2R3H1.h1
