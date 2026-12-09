import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R4.H1.R1.H1 of Erdos Problem 1052.
-- Proof: for q a prime factor of n other than p, Fermat gives
-- q ^ a = q ^ (a % (p - 1)) modulo p, so every q in the filter has p | 1 + q ^ a_q.
-- These factors occur in the balance product prod (1 + q ^ a_q) = 2 * n, so
-- p ^ card divides 2 * n and card <= v_p(2 * n) = v_p(n) since p is odd.

namespace OMA.Erdos1052StepR4H1R1H1

theorem fermat_lift {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p)
    (h : p ∣ 1 + q ^ (e % (p - 1))) : p ∣ 1 + q ^ e := by
  have : Fact p.Prime := ⟨hp⟩
  have hq0 : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd).symm
  have hpow : (q : ZMod p) ^ e = (q : ZMod p) ^ (e % (p - 1)) := by
    conv_lhs => rw [← Nat.div_add_mod e (p - 1)]
    rw [pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hq0, one_pow, one_mul]
  rw [← ZMod.natCast_eq_zero_iff] at h ⊢
  push_cast at h ⊢
  rw [hpow]
  exact h

theorem card_le {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime) (hp2 : p ≠ 2) :
    (n.primeFactors.filter (fun q => q ≠ p ∧
      p ∣ 1 + q ^ (n.factorization q % (p - 1)))).card ≤ n.factorization p := by
  classical
  obtain ⟨hpos, hs⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hs
  set T := n.primeFactors.filter (fun q => q ≠ p ∧
      p ∣ 1 + q ^ (n.factorization q % (p - 1))) with hT
  have hdvd1 : ∏ q ∈ T, (1 + q ^ n.factorization q) ∣ 2 * n := by
    rw [← hs]
    exact Finset.prod_dvd_prod_of_subset T n.primeFactors _ (Finset.filter_subset _ _)
  have hdvd2 : p ^ T.card ∣ ∏ q ∈ T, (1 + q ^ n.factorization q) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ (fun q hq => ?_)
    obtain ⟨hm, hne, hd⟩ := Finset.mem_filter.mp hq
    exact fermat_lift hp (Nat.prime_of_mem_primeFactors hm) hne hd
  have h2n : 2 * n ≠ 0 := by omega
  have hle := (hp.pow_dvd_iff_le_factorization h2n).mp (hdvd2.trans hdvd1)
  have h2 : (Nat.factorization 2) p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  rw [Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply, h2, zero_add] at hle
  exact hle

end OMA.Erdos1052StepR4H1R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1.H1 := by
  intro n hn p hp hp2
  exact OMA.Erdos1052StepR4H1R1H1.card_le hn hp hp2
