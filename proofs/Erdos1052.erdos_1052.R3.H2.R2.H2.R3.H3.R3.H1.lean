import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R3.H2.R2.H2.R3.H3.R3.H1

Split the 2-adic valuation balance over `R` and `S` and verify `4 ∣ 1 + q ^ (2k + 1)` when `q % 4 = 3`.

Credit: @DPS0340
-/

namespace ProofR3H2R2H2R3H3R3H1

private lemma prod_eq_2n {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
  OMA.R_Erdos1052_erdos_1052_R3_H2_R2.ucnt1052_formula n h
private lemma prod_pf_pow {n : ℕ} (hn0 : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have h := Nat.factorization_prod_pow_eq_self hn0
  rw [Finsupp.prod, Nat.support_factorization] at h
  exact h

private lemma one_le_v2 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1 ≤ padicValNat 2 n := by
  have hpos : 0 < n := hn.2
  have hprod := prod_eq_2n hn
  have haeq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  by_contra h0
  have hf2 : n.factorization 2 = 0 := by omega
  have h2_not_dvd : ¬ 2 ∣ n := by
    intro hd
    have := (Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mp hd
    omega
  have h2_not_pf : 2 ∉ n.primeFactors := fun h => h2_not_dvd (Nat.dvd_of_mem_primeFactors h)
  have hne1 : n ≠ 1 := by rintro rfl; simp at hprod
  have hpf_ne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hv_lhs : n.primeFactors.card ≤
      (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 := by
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply]
    calc n.primeFactors.card = ∑ _p ∈ n.primeFactors, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_ne2 : p ≠ 2 := fun h2 => h2_not_pf (h2 ▸ hp)
          obtain ⟨t, ht⟩ := ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp_ne2).pow
            (n := n.factorization p)
          exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp ⟨t + 1, by omega⟩
  have hv_rhs : (2 * n).factorization 2 = 1 := by
    rw [Nat.factorization_mul two_ne_zero hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, hf2, add_zero]
  rw [hprod, hv_rhs] at hv_lhs
  have hcard1 : 1 ≤ n.primeFactors.card := Finset.card_pos.mpr hpf_ne
  have hcard_eq1 : n.primeFactors.card = 1 := by omega
  obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard_eq1
  have hn_eq : n = q ^ n.factorization q := by
    have hself := (prod_pf_pow hpos.ne').symm
    rw [hq_eq, Finset.prod_singleton] at hself
    exact hself
  rw [hq_eq, Finset.prod_singleton, ← hn_eq] at hprod
  omega

theorem h1 : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R3.H1 := by
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have ha1 : 1 ≤ padicValNat 2 n := one_le_v2 hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have haeq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hodd_part : n.primeFactors.erase 2 = R ∪ S := by
    ext p
    simp only [R, S, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint R S := Finset.disjoint_left.mpr fun p hpR hpS =>
    (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hv := congrArg (fun m : ℕ => m.factorization 2) (prod_eq_2n hn)
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
    Nat.prime_two.factorization_self, haeq, ← Finset.add_sum_erase _ _ h2mem, haeq] at hv
  have hodd2 : (1 + 2 ^ padicValNat 2 n).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have h2p : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    intro hd; have : 2 ∣ 1 := (Nat.dvd_add_left h2p).mp hd; omega
  rw [hodd2, zero_add, hodd_part, Finset.sum_union hdisj] at hv
  have hS_eq : ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 = ∑ p ∈ S, (1 + p).factorization 2 :=
    Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  rw [hS_eq] at hv
  have hgeR : ∀ q ∈ R, 1 ≤ (1 + q ^ n.factorization q).factorization 2 := by
    intro q hq
    obtain ⟨hpf, hq2, _⟩ := Finset.mem_filter.mp hq
    obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hq2).pow
      (n := n.factorization q)
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp ⟨k + 1, by omega⟩
  have hgeS : ∀ p ∈ S, 1 ≤ (1 + p).factorization 2 := by
    intro p hp
    obtain ⟨hpf, hp2, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨k, hk⟩ := (Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp ⟨k + 1, by omega⟩
  have hR3 : ∀ q ∈ R, q % 4 = 3 → Odd (n.factorization q) → 2 ≤ (1 + q ^ n.factorization q).factorization 2 := by
    intro q _ hq4 ⟨k, hk⟩
    rw [hk]
    have hpow4 : q ^ (2 * k + 1) % 4 = 3 := by
      have hsq : (q * q) % 4 = 1 := by rw [Nat.mul_mod, hq4]; try norm_num
      rw [pow_succ, pow_mul, pow_two, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, hq4]
      try norm_num
    have h4dvd : 2 ^ 2 ∣ 1 + q ^ (2 * k + 1) := by omega
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h4dvd
  exact ⟨ha1, by omega, hgeR, hgeS, hR3⟩

end ProofR3H2R2H2R3H3R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R3.H1 :=
  ProofR3H2R2H2R3H3R3H1.h1
