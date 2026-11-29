import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R2

/-! Every unitary perfect number has positive two-adic valuation, and its odd part
is divisible by one more than its full power of two. -/

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R2.H1 := by
  intro n hn
  rw [← Nat.factorization_def n Nat.prime_two]
  let a := n.factorization 2
  have ha : 0 < a := by
    by_cases h : a < 5
    · obtain h | h | h := small_two_exponent hn h
      all_goals subst n; change 0 < Nat.factorization _ 2; decide +kernel
    · omega
  refine ⟨ha, ?_⟩
  obtain ⟨Q, _, _, hsplit, hbalance⟩ := odd_component_data hn
  change (if a = 0 then 1 else 1 + 2 ^ a) * _ = 2 * n at hbalance
  rw [if_neg ha.ne', add_comm 1] at hbalance
  have hd : 2 ^ a + 1 ∣ 2 * n := ⟨_, hbalance.symm⟩
  change n = 2 ^ a * _ at hsplit
  have hc : (2 ^ a + 1).Coprime 2 := by
    apply Nat.coprime_two_right.mpr
    exact (even_two.pow_of_ne_zero ha.ne').add_one
  rw [hsplit, ← mul_assoc, ← pow_succ'] at hd
  change 2 ^ a + 1 ∣ n / 2 ^ a
  rw [hsplit, Nat.mul_div_cancel_left _ (by positivity : 0 < 2 ^ a)]
  exact (hc.pow_right _).dvd_of_dvd_mul_left hd
