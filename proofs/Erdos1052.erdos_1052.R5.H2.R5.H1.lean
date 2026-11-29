import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R5
import Mathlib

/-!
# Unitary perfect arithmetic lemmas for Erdos 1052
-/

namespace OMA.Proof_Erdos1052_unitary_prod

open scoped BigOperators

private def unitaryDivisors (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d))

private lemma sum_unitaryDivisors_eq (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ unitaryDivisors n, d = (∑ d ∈ Erdos1052.properUnitaryDivisors n, d) + n := by
  have hnot : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  have heq : unitaryDivisors n = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [unitaryDivisors, Erdos1052.properUnitaryDivisors, Finset.mem_filter,
      Finset.mem_Icc, Finset.mem_Ico, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hd1, hdn⟩, hdvd, hcop⟩
      rcases eq_or_lt_of_le hdn with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hd1, hlt⟩, hdvd, hcop⟩
    · rintro (rfl | ⟨⟨hd1, hlt⟩, hdvd, hcop⟩)
      · refine ⟨⟨hn, le_rfl⟩, dvd_rfl, ?_⟩
        rw [Nat.div_self hn]
        exact Nat.coprime_one_right d
      · exact ⟨⟨hd1, le_of_lt hlt⟩, hdvd, hcop⟩
  rw [heq, Finset.sum_insert hnot, add_comm]

private lemma prod_subset_unitary (n : ℕ) (hn : 0 < n) (S : Finset ℕ) (hS : S ⊆ n.primeFactors) :
    let d := ∏ p ∈ S, p ^ n.factorization p
    d ∈ unitaryDivisors n := by
  intro d
  have hne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hprod_all : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    (Nat.prod_primeFactors_pow_factorization hne).symm
  have hsplit : n = d * ∏ p ∈ n.primeFactors \ S, p ^ n.factorization p := by
    conv_lhs => rw [← hprod_all]
    rw [mul_comm]
    exact (Finset.prod_sdiff (f := fun p => p ^ n.factorization p) hS).symm
  have hd_pos : 0 < d := by
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (Nat.prime_of_mem_primeFactors (hS hp)).pos _
  have hd_dvd : d ∣ n := ⟨∏ p ∈ n.primeFactors \ S, p ^ n.factorization p, hsplit⟩
  have hdiv_eq : n / d = ∏ p ∈ n.primeFactors \ S, p ^ n.factorization p := by
    conv_lhs => rw [hsplit]
    exact Nat.mul_div_cancel_left _ hd_pos
  have hcop : d.Coprime (n / d) := by
    rw [hdiv_eq]
    apply Nat.Coprime.prod_left
    intro p hp
    apply Nat.Coprime.prod_right
    intro q hq
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors (hS hp)
    have hq' : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
    have hpq : p ≠ q := by
      rintro rfl
      exact (Finset.mem_sdiff.mp hq).2 hp
    exact ((hp'.coprime_iff_not_dvd).mpr (fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp' hq').mp h))).pow _ _
  simp only [unitaryDivisors, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hd_pos, Nat.le_of_dvd hn hd_dvd⟩, hd_dvd, hcop⟩

private lemma prod_subset_inj (n : ℕ) (hn : 0 < n) :
    ∀ S₁ ∈ n.primeFactors.powerset, ∀ S₂ ∈ n.primeFactors.powerset,
      (∏ p ∈ S₁, p ^ n.factorization p) = (∏ p ∈ S₂, p ^ n.factorization p) → S₁ = S₂ := by
  intro S₁ hS₁ S₂ hS₂ heq
  rw [Finset.mem_powerset] at hS₁ hS₂
  have hmem : ∀ (S : Finset ℕ), S ⊆ n.primeFactors → ∀ p : ℕ, p.Prime →
      (p ∣ ∏ q ∈ S, q ^ n.factorization q ↔ p ∈ S) := by
    intro S hS p hp
    constructor
    · intro hdvd
      rw [hp.prime.dvd_finsetProd_iff] at hdvd
      obtain ⟨q, hqS, hpq⟩ := hdvd
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hS hqS)
      have hpdq : p ∣ q := hp.prime.dvd_of_dvd_pow hpq
      have : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpdq
      rwa [this]
    · intro hpS
      have hpos : 0 < n.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hp (Nat.pos_iff_ne_zero.mp hn) (Nat.dvd_of_mem_primeFactors (hS hpS))
      exact dvd_trans (dvd_pow_self p (Nat.pos_iff_ne_zero.mp hpos)) (Finset.dvd_prod_of_mem _ hpS)
  ext p
  constructor
  · intro hp1
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hS₁ hp1)
    have hd1 : p ∣ ∏ q ∈ S₁, q ^ n.factorization q := (hmem S₁ hS₁ p hp_prime).mpr hp1
    rw [heq] at hd1
    exact (hmem S₂ hS₂ p hp_prime).mp hd1
  · intro hp2
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hS₂ hp2)
    have hd2 : p ∣ ∏ q ∈ S₂, q ^ n.factorization q := (hmem S₂ hS₂ p hp_prime).mpr hp2
    rw [← heq] at hd2
    exact (hmem S₁ hS₁ p hp_prime).mp hd2

private lemma unitary_eq_prod_subset (n : ℕ) (hn : 0 < n) (d : ℕ) (hd : d ∈ unitaryDivisors n) :
    ∃ S ∈ n.primeFactors.powerset, (∏ p ∈ S, p ^ n.factorization p) = d := by
  simp only [unitaryDivisors, Finset.mem_filter, Finset.mem_Icc] at hd
  rcases hd with ⟨⟨hd1, _⟩, hdvd, hcop⟩
  have hd_ne : d ≠ 0 := Nat.pos_iff_ne_zero.mp hd1
  have hn_ne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hsub : d.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hdvd hn_ne
  refine ⟨d.primeFactors, Finset.mem_powerset.mpr hsub, ?_⟩
  have hfact_eq : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    have hq_ne : n / d ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul
      exact hn_ne hmul.symm
    have hnot_dvd : ¬ (p ∣ n / d) := by
      intro hdiv
      have := Nat.dvd_gcd hpd hdiv
      rw [hcop.gcd_eq_one] at this
      exact hp_prime.not_dvd_one this
    rw [← hmul, Nat.factorization_mul hd_ne hq_ne, Finsupp.add_apply]
    have h0 : (n / d).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnot_dvd
    rw [h0, add_zero]
  rw [Finset.prod_congr rfl (fun p hp => by rw [hfact_eq p hp])]
  exact (Nat.prod_primeFactors_pow_factorization hd_ne).symm

private lemma prod_one_add_eq_sum_unitary (n : ℕ) (hn : 0 < n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = ∑ d ∈ unitaryDivisors n, d := by
  have h1 : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) :=
    Finset.prod_congr rfl (fun p _ => add_comm _ _)
  rw [h1, Finset.prod_add]
  simp only [Finset.prod_const_one, mul_one]
  refine Finset.sum_bij (fun S _ => ∏ p ∈ S, p ^ n.factorization p) ?_ ?_ ?_ ?_
  · intro S hS
    exact prod_subset_unitary n hn S (Finset.mem_powerset.mp hS)
  · intro S₁ hS₁ S₂ hS₂ heq
    exact prod_subset_inj n hn S₁ hS₁ S₂ hS₂ heq
  · intro d hd
    obtain ⟨S, hS, heq⟩ := unitary_eq_prod_subset n hn d hd
    exact ⟨S, hS, heq⟩
  · intro S _
    rfl

private lemma unitary_prod_eq (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [prod_one_add_eq_sum_unitary n hn.2, sum_unitaryDivisors_eq n hn.2, hn.1]
  ring

private lemma unitary_even_and_dvd (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    0 < padicValNat 2 n ∧ 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos : 0 < n := hn.2
  have hne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hpos
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := unitary_prod_eq n hn
  have hpadic_eq : padicValNat 2 n = n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
  have h2dvd : 2 ∣ n := by
    by_contra hodd
    have hnot2 : 2 ∉ n.primeFactors := by
      intro hmem
      exact hodd (Nat.dvd_of_mem_primeFactors hmem)
    have hodd_n : Odd n := Nat.odd_iff.mpr (by omega)
    have hcard_le1 : n.primeFactors.card ≤ 1 := by
      by_contra hge2
      have hdvd : 2 ^ n.primeFactors.card ∣ 2 * n := by
        rw [← hprod, ← Finset.prod_const]
        apply Finset.prod_dvd_prod_of_dvd
        intro p hp
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp_ne2 : p ≠ 2 := fun h => hnot2 (h ▸ hp)
        obtain ⟨k, hk⟩ := (hp_prime.odd_of_ne_two hp_ne2).pow (n := n.factorization p)
        exact ⟨k + 1, by omega⟩
      have h4dvd : 4 ∣ 2 * n := dvd_trans (by
        have hle : 2 ≤ n.primeFactors.card := by omega
        exact pow_dvd_pow 2 hle) hdvd
      obtain ⟨t, ht⟩ := h4dvd
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_le1 with h0 | h1
    · have hpf0 : n.primeFactors = ∅ := Finset.card_eq_zero.mp h0
      rw [hpf0, Finset.prod_empty] at hprod
      omega
    · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
      have hp_mem : p ∈ n.primeFactors := hp_eq ▸ Finset.mem_singleton_self p
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hpe_pos : 1 ≤ n.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hp_prime hne (Nat.dvd_of_mem_primeFactors hp_mem)
      have hn_ge2 : 2 ≤ p ^ n.factorization p := by
        calc 2 ≤ p := hp_prime.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hp_prime.pos hpe_pos
      have hprod_n : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n :=
        (Nat.prod_primeFactors_pow_factorization hne).symm
      rw [hp_eq, Finset.prod_singleton] at hprod hprod_n
      omega
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hne⟩
  have ha_pos : 0 < padicValNat 2 n := by
    rw [hpadic_eq]
    exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two hne h2dvd
  refine ⟨ha_pos, ?_⟩
  rw [hpadic_eq]
  have hdvd_2n : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
    rw [← hprod, add_comm]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have hpow_dvd : 2 ^ n.factorization 2 ∣ n := Nat.ordProj_dvd n 2
  have hmul : 2 * n = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    have h := Nat.mul_div_cancel' hpow_dvd
    rw [pow_succ']
    linarith
  rw [hmul] at hdvd_2n
  have hcop : Nat.Coprime (2 ^ n.factorization 2 + 1) (2 ^ (n.factorization 2 + 1)) := by
    apply Nat.Coprime.pow_right
    have h1 : Nat.Coprime (2 ^ n.factorization 2 + 1) 2 := by
      refine ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr ?_).symm
      have ha1 : 1 ≤ n.factorization 2 := by rw [← hpadic_eq]; exact ha_pos
      have h2p : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
      intro hdiv
      have : 2 ∣ 1 := (Nat.dvd_add_right h2p).mp hdiv
      omega
    exact h1
  exact hcop.dvd_of_dvd_mul_left hdvd_2n

private lemma main_proof : OMA.R_Erdos1052_erdos_1052_R5_H2_R5.H1 := by
  intro n hn ha2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos : 0 < n := hn.2
  have hne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hpos
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := unitary_prod_eq n hn
  have hpadic_eq : padicValNat 2 n = n.factorization 2 := Nat.factorization_def n Nat.prime_two
  have ha_ge2 : 2 ≤ n.factorization 2 := hpadic_eq ▸ ha2
  have h2mem : 2 ∈ n.primeFactors := by
    have h2dvd : 2 ∣ n := dvd_trans (dvd_pow_self 2 (by omega)) (Nat.ordProj_dvd n 2)
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hne⟩
  have hsplit_prod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
      (1 + 2 ^ n.factorization 2) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) :=
    (Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem).symm
  have hsplit_n : n = 2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
    have hall : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
      (Nat.prod_primeFactors_pow_factorization hne).symm
    conv_lhs => rw [← hall]
    exact (Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem).symm
  by_contra hlt2
  have hle1 : (n.primeFactors.erase 2).card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · have hemp : n.primeFactors.erase 2 = ∅ := Finset.card_eq_zero.mp h0
    rw [hemp, Finset.prod_empty, mul_one] at hsplit_prod hsplit_n
    have heq : 1 + 2 ^ n.factorization 2 = 2 * 2 ^ n.factorization 2 := by
      rw [← hsplit_prod, hprod, ← hsplit_n]
    have hpow : 4 ≤ 2 ^ n.factorization 2 := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by norm_num) ha_ge2
    omega
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
    have hp_mem : p ∈ n.primeFactors.erase 2 := hp_eq ▸ Finset.mem_singleton_self p
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp_mem)
    have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp hp_mem).1
    have hp_ge3 : 3 ≤ p := by have := hp_prime.two_le; omega
    have hpe_pos : 1 ≤ n.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hp_prime hne (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp_mem))
    have hpe_ge3 : 3 ≤ p ^ n.factorization p := by
      calc 3 ≤ p := hp_ge3
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hp_prime.pos hpe_pos
    have hpow : 4 ≤ 2 ^ n.factorization 2 := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by norm_num) ha_ge2
    rw [hp_eq, Finset.prod_singleton] at hsplit_prod hsplit_n
    have heq : (1 + 2 ^ n.factorization 2) * (1 + p ^ n.factorization p) =
        2 * (2 ^ n.factorization 2 * p ^ n.factorization p) := by
      rw [← hsplit_prod, hprod, ← hsplit_n]
    nlinarith

end OMA.Proof_Erdos1052_unitary_prod

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R5.H1 :=
  OMA.Proof_Erdos1052_unitary_prod.main_proof
