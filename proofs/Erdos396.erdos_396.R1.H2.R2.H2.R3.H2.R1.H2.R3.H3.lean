import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R3

/-! If p^a | n + 1 then every base-p level 1 <= j <= a carries under doubling. -/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R3.H3 := by
  intro p a n hp hn hdiv
  have hsub : Icc 1 a ⊆ Icc 1 (Nat.log p (2 * n)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    refine ⟨hj.1, hj.2.trans ?_⟩
    exact Nat.le_log_of_pow_le hp.one_lt (by
      have hle : p ^ a ≤ n + 1 := Nat.le_of_dvd (by omega) hdiv
      omega)
  have hone : ∀ j ∈ Icc 1 a, 1 ≤ (2 * n) / p ^ j - 2 * (n / p ^ j) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hpj : p ^ j ∣ n + 1 := (pow_dvd_pow p hj.2).trans hdiv
    obtain ⟨q, hq⟩ := hpj
    have hqpos : 1 ≤ q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq
      omega
    have hpj_ge2 : 2 ≤ p ^ j := by
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj.1
    have hpos : 0 < p ^ j := by omega
    have hn_eq : n = p ^ j * (q - 1) + (p ^ j - 1) := by
      have : p ^ j * q = p ^ j * (q - 1) + p ^ j := by
        conv_lhs => rw [show q = (q - 1) + 1 by omega, mul_add, mul_one]
      omega
    have hdiv1 : n / p ^ j = q - 1 := by
      conv_lhs => rw [hn_eq]
      rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega : p ^ j - 1 < p ^ j), add_zero]
    have h2n_eq : 2 * n = p ^ j * (2 * q - 1) + (p ^ j - 2) := by
      have h1 : p ^ j * (2 * q) = p ^ j * (2 * q - 1) + p ^ j := by
        conv_lhs => rw [show 2 * q = (2 * q - 1) + 1 by omega, mul_add, mul_one]
      have h2 : 2 * (p ^ j * q) = p ^ j * (2 * q) := by ring
      omega
    have hdiv2 : (2 * n) / p ^ j = 2 * q - 1 := by
      conv_lhs => rw [h2n_eq]
      rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega : p ^ j - 2 < p ^ j), add_zero]
    rw [hdiv1, hdiv2]
    omega
  calc a = (Icc 1 a).card := by simp
    _ = ∑ _j ∈ Icc 1 a, 1 := by rw [Finset.card_eq_sum_ones]
    _ ≤ ∑ j ∈ Icc 1 a, ((2 * n) / p ^ j - 2 * (n / p ^ j)) := Finset.sum_le_sum hone
    _ ≤ ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) :=
        Finset.sum_le_sum_of_subset hsub
