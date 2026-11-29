import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R3.H2

Split `∑_{q ∈ R} v_2(1 + q ^ e_q)` by `q % 4 = 3 ∧ Odd e_q` and cancel `2 ^ (a + 1)` from
`(∏ p ∈ S, ordCompl[2] (1 + p)) ∣ 2 * n`.

Credit: @DPS0340
-/

namespace ProofR3H2R2H2R2H3R3H2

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

theorem h2 : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R3.H2 := by
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  intro ha1 hsumRS hgeR hgeS hR3
  have hn0 : n ≠ 0 := hn.2.ne'
  have haeq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hR_bound : (R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card + R.card ≤
      ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2 := by
    have hsplitR := (Finset.sum_filter_add_sum_filter_not R
      (fun q => q % 4 = 3 ∧ Odd (n.factorization q))
      (fun q => (1 + q ^ n.factorization q).factorization 2)).symm
    have hcardR := Finset.card_filter_add_card_filter_not (s := R)
      (fun q => q % 4 = 3 ∧ Odd (n.factorization q))
    have hR3_le : 2 * (R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card ≤
        ∑ q ∈ R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q)),
          (1 + q ^ n.factorization q).factorization 2 := by
      calc 2 * (R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card
          = ∑ _q ∈ R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q)), 2 := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun q hq => by
            obtain ⟨hqR, hq4, hqodd⟩ := Finset.mem_filter.mp hq
            exact hR3 q hqR hq4 hqodd
    have hRnot_le : (R.filter (fun q => ¬ (q % 4 = 3 ∧ Odd (n.factorization q)))).card ≤
        ∑ q ∈ R.filter (fun q => ¬ (q % 4 = 3 ∧ Odd (n.factorization q))),
          (1 + q ^ n.factorization q).factorization 2 := by
      calc (R.filter (fun q => ¬ (q % 4 = 3 ∧ Odd (n.factorization q)))).card
          = ∑ _q ∈ R.filter (fun q => ¬ (q % 4 = 3 ∧ Odd (n.factorization q))), 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun q hq => hgeR q (Finset.mem_filter.mp hq).1
    omega
  have hS_le : S.card ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
    calc S.card = ∑ _p ∈ S, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum hgeS
  have hRwt : (R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card + R.card + S.card ≤
      padicValNat 2 n + 1 := by omega
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hodd_part : n.primeFactors.erase 2 = R ∪ S := by
    ext p
    simp only [R, S, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint R S := Finset.disjoint_left.mpr fun p hpR hpS =>
    (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hSsub : S ⊆ n.primeFactors := Finset.filter_subset _ _
  have hd_S : (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ 2 * n := by
    have h1 : (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ ∏ p ∈ S, (1 + p) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun p _ => Nat.ordCompl_dvd (1 + p) 2
    have h2 : ∏ p ∈ S, (1 + p) = ∏ p ∈ S, (1 + p ^ n.factorization p) :=
      Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
    rw [h2] at h1
    exact h1.trans ((Finset.prod_dvd_prod_of_subset S n.primeFactors _ hSsub).trans (by rw [prod_eq_2n hn]))
  have h2n_eq : 2 * n = 2 ^ (padicValNat 2 n + 1) * ((∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p)) := by
    conv_lhs => rw [← prod_pf_pow hn0]
    rw [← Finset.mul_prod_erase _ _ h2mem, haeq, hodd_part, Finset.prod_union hdisj]
    have hS1 : ∏ p ∈ S, p ^ n.factorization p = ∏ p ∈ S, p :=
      Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
    rw [hS1, pow_succ]
    ring
  rw [h2n_eq] at hd_S
  have hcop : (∏ p ∈ S, ordCompl[2] (1 + p)).Coprime (2 ^ (padicValNat 2 n + 1)) := by
    apply Nat.Coprime.pow_right
    exact Nat.coprime_prod_left_iff.mpr fun p _ =>
      (Nat.prime_two.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + p ≠ 0))).symm
  exact ⟨hRwt, hcop.dvd_of_dvd_mul_left hd_S⟩

end ProofR3H2R2H2R2H3R3H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R3.H2 :=
  ProofR3H2R2H2R2H3R3H2.h2
