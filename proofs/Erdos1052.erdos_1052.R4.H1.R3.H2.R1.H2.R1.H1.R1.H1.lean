import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Factorization of a unitary perfect number with squarefree odd part. -/

open OMA.R_Erdos1052_erdos_1052_R4

-- Evenness argument adapted from the R1 branch proof by @DPS0340.
private lemma even_of_up {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1 ≤ padicValNat 2 n := by
  have hpos : 0 < n := hn.2
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := balance_eq hn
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
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply]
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
    have hself := (prod_ppow_eq hpos.ne').symm
    rw [hq_eq, Finset.prod_singleton] at hself
    exact hself
  rw [hq_eq, Finset.prod_singleton, ← hn_eq] at hbal
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro n hn hs
  have hpos : 0 < n := hn.2
  have ha : 0 < n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact even_of_up hn
  have htwo : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact ha.ne'
  let S := n.primeFactors.erase 2
  have hp {p : ℕ} (h : p ∈ S) := Finset.mem_erase.mp h
  have simple {p : ℕ} (h : p ∈ S) : p ^ n.factorization p = p := by
    obtain ⟨hne, hm⟩ := hp h
    have prime := Nat.prime_of_mem_primeFactors hm
    have lower := (prime.dvd_iff_one_le_factorization hpos.ne').mp (Nat.dvd_of_mem_primeFactors hm)
    have upper := mt (prime.pow_dvd_iff_le_factorization hpos.ne').mpr (hs p prime hne)
    rw [show n.factorization p = 1 by omega, pow_one]
  refine ⟨_, S, ha, fun p h => ⟨Nat.prime_of_mem_primeFactors (hp h).2, (hp h).1⟩, ?_, ?_⟩
  · calc
      n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := (prod_ppow_eq hpos.ne').symm
      _ = _ := by
        rw [← Finset.mul_prod_erase _ _ htwo]
        exact congrArg (_ * ·) (Finset.prod_congr rfl fun p h => simple h)
  · have hb := balance_eq hn
    rw [← Finset.mul_prod_erase _ _ htwo] at hb
    rw [← hb, Nat.add_comm 1]
    apply congrArg (fun x : ℕ => (2 ^ n.factorization 2 + 1) * x)
    exact Finset.prod_congr rfl fun p h => by rw [simple h, add_comm]
