import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R2

/-! Evenness and odd-part divisibility for unitary perfect numbers. -/

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R2.H1 := by
  intro n hn
  rw [← Nat.factorization_def n Nat.prime_two]
  let a := n.factorization 2
  change 0 < a ∧ 2 ^ a + 1 ∣ n / 2 ^ a
  have ha : 0 < a := by
    by_contra! hz
    have hsmall := small_two_exponent hn (show n.factorization 2 < 5 from (by change a < 5; omega))
    have he : 2 ∣ n := by rcases hsmall with rfl | rfl | rfl <;> decide
    exact (Nat.not_lt_of_ge hz) (Nat.prime_two.factorization_pos_of_dvd hn.2.ne' he)
  refine ⟨ha, ?_⟩
  obtain ⟨Q, _, _, hself, hsum⟩ := odd_component_data hn
  change n = 2 ^ a * _ at hself
  change (if a = 0 then 1 else 1 + 2 ^ a) * _ = 2 * n at hsum
  rw [if_neg ha.ne', add_comm 1, hself, ← Nat.mul_assoc] at hsum
  have hc : (2 ^ a + 1).Coprime 2 := by
    rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
    have := dvd_pow_self 2 ha.ne'
    omega
  have hd := (hc.mul_right (hc.pow_right a)).dvd_of_dvd_mul_left
    (Dvd.intro _ hsum)
  conv_rhs => rw [hself, Nat.mul_div_cancel_left _ (by positivity : 0 < 2 ^ a)]
  exact hd
