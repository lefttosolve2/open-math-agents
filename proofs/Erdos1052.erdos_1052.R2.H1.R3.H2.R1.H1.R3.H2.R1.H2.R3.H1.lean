import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1_H2_R3

/-! Proof of Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R3.H2.R1.H2.R3.H1: rational abundancy partition and 4/3 lower bound. -/

namespace UnitaryCore
theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn

theorem up_prod_and_even {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ 1 ≤ padicValNat 2 n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  have h2dvd : 2 ∣ n := by
    by_contra hnot2
    have hodd_p : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpne2 : p ≠ 2 := fun h => hnot2 (h ▸ Nat.dvd_of_mem_primeFactors hp)
      rw [add_comm, ← even_iff_two_dvd]
      exact (hpr.odd_of_ne_two hpne2).pow.add_one
    by_cases hcard : 2 ≤ n.primeFactors.card
    · have hdvd2 : 2 ^ n.primeFactors.card ∣ 2 * n := by
        rw [← hsum, ← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ hodd_p
      have h4 : 4 ∣ 2 * n := (pow_dvd_pow 2 hcard).trans hdvd2
      omega
    · by_cases h0 : n.primeFactors.card = 0
      · have hemp := Finset.card_eq_zero.mp h0
        have hself := prod_primeFactors_pow_self hpos.ne'
        rw [hemp, Finset.prod_empty] at hself
        have hn1 : n = 1 := hself.symm
        subst hn1
        norm_num at hsum
      · have h1 : n.primeFactors.card = 1 := by omega
        obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
        have hp_mem : p ∈ n.primeFactors := by rw [hp]; exact Finset.mem_singleton_self p
        have hp2 := (Nat.prime_of_mem_primeFactors hp_mem).two_le
        have hple := Nat.le_of_dvd hpos (Nat.dvd_of_mem_primeFactors hp_mem)
        have hself := prod_primeFactors_pow_self hpos.ne'
        rw [hp, Finset.prod_singleton] at hsum hself
        omega
  have hval : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have ha_pos : 1 ≤ padicValNat 2 n := by
    rw [← hval]
    exact Nat.prime_two.factorization_pos_of_dvd hpos.ne' h2dvd
  exact ⟨hpos, ha_pos, hsum⟩
end UnitaryCore


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1_H2_R3.H1 := by
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  obtain ⟨hpos, h2pos, hprod⟩ := UnitaryCore.up_prod_and_even hn
  have hval : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hval]
    omega
  have hnum : (∏ p ∈ n.primeFactors, ((1 : ℚ) + (p : ℚ) ^ n.factorization p)) = 2 * (n : ℚ) := by
    exact_mod_cast hprod
  have hden : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = (n : ℚ) := by
    exact_mod_cast UnitaryCore.prod_primeFactors_pow_self hpos.ne'
  have hquot : ∀ p ∈ n.primeFactors, (1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹ =
      (1 + (p : ℚ) ^ n.factorization p) / ((p : ℚ) ^ n.factorization p) := by
    intro p hp
    have hp0 : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    field_simp
    ring
  have hratio : (∏ p ∈ n.primeFactors, ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
    rw [Finset.prod_congr rfl hquot, Finset.prod_div_distrib, hnum, hden]
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp
  rw [← Finset.mul_prod_erase n.primeFactors (fun p => (1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) h2mem] at hratio
  have hdisj : Disjoint R S := by
    rw [Finset.disjoint_left]
    intro p hpR hpS
    exact (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hunion : R ∪ S = n.primeFactors.erase 2 := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase, R, S]
    tauto
  rw [← hunion, Finset.prod_union hdisj] at hratio
  have hS_eq : (∏ p ∈ S, ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹)) =
      ∏ p ∈ S, ((1 : ℚ) + (p : ℚ)⁻¹) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  rw [hS_eq, hval, ← mul_assoc] at hratio
  have htwo_le : (2 : ℚ) ≤ (2 : ℚ) ^ padicValNat 2 n := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) h2pos
  have hinv_le : ((2 : ℚ) ^ padicValNat 2 n)⁻¹ ≤ (2 : ℚ)⁻¹ :=
    inv_anti₀ (by norm_num) htwo_le
  have hfac_le : (1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹ ≤ 3 / 2 := by linarith
  have hRS_nonneg : (0 : ℚ) ≤ (∏ q ∈ R, ((1 : ℚ) + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, ((1 : ℚ) + (p : ℚ)⁻¹)) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
  have hmul_eq : ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((∏ q ∈ R, ((1 : ℚ) + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, ((1 : ℚ) + (p : ℚ)⁻¹))) = 2 := by
    rw [← mul_assoc]
    exact hratio
  refine ⟨h2pos, hratio, ?_⟩
  nlinarith
