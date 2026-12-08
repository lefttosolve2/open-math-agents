import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1 Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1.H1 := by
  intro n hn S hS P
  have hn0 := hn.2.ne'
  have hc := card_odd_primeFactors_le hn
  have haeq := Nat.factorization_def n Nat.prime_two
  have hbal := prod_eq_two_mul hn
  have hself := prod_primeFactors_pow_self hn0
  have ha1 : 1 ≤ padicValNat 2 n := by
    by_contra h0
    have h2 : 2 ∉ n.primeFactors := by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
    have hflt : n.primeFactors.filter (· ≠ 2) = n.primeFactors := filter_eq_self.mpr fun p hp hp2 => h2 (hp2 ▸ hp)
    rw [hflt, Nat.eq_zero_of_not_pos h0] at hc
    have h1 : n ≠ 1 := by rintro rfl; simp [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors] at hn
    obtain ⟨q, hq⟩ := card_eq_one.mp <| hc.antisymm <| card_pos.mpr <| Nat.nonempty_primeFactors.mpr (by omega)
    rw [hq, prod_singleton] at hbal hself; omega
  have h2m : 2 ∈ n.primeFactors := by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hS_eq : S = n.primeFactors.filter fun p => p ≠ 2 ∧ n.factorization p ≠ 1 := by
    ext p; rw [hS, mem_filter, Nat.mem_primeFactors]
    refine ⟨fun ⟨hp, h2, h⟩ => ⟨⟨hp, (dvd_pow_self _ two_ne_zero).trans h, hn0⟩, h2,
      by have := (hp.pow_dvd_iff_le_factorization hn0).mp h; omega⟩,
      fun ⟨⟨hp, hd, _⟩, h2, h1⟩ => ⟨hp, h2, (hp.pow_dvd_iff_le_factorization hn0).mpr
      (by have := hp.factorization_pos_of_dvd hn0 hd; omega)⟩⟩
  have hodd : n.primeFactors.erase 2 = S ∪ P := by
    rw [hS_eq]; ext; simp only [P, mem_erase, mem_union, mem_filter]; tauto
  have hdisj : Disjoint S P := by
    rw [hS_eq]; exact disjoint_left.mpr fun p h1 h2 => (mem_filter.mp h1).2.2 (mem_filter.mp h2).2.2
  have hP {f : ℕ → ℕ} : ∏ p ∈ P, f (p ^ n.factorization p) = ∏ p ∈ P, f p :=
    prod_congr rfl fun p hp => by rw [(mem_filter.mp hp).2.2, pow_one]
  rw [← mul_prod_erase _ _ h2m, haeq, hodd, prod_union hdisj] at hbal hself
  rw [hP (f := (1 + ·))] at hbal; rw [hP (f := (·))] at hself
  refine ⟨ha1, by rw [mul_assoc, hbal]; (conv_lhs => rw [← hself]); rw [pow_succ]; ring, ?_⟩
  rw [show n.primeFactors.filter (· ≠ 2) = n.primeFactors.erase 2 by ext; simp [and_comm],
    hodd, card_union_of_disjoint hdisj] at hc
  exact hc
