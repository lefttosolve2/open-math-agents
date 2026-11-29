import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R2_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R2_H3_R3.H2 := by
  intro n p L hp hn hdvd
  have hsub : Finset.Icc 1 L ⊆ Finset.Ico 1 (2 * n + 1) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hdj : p ^ j ∣ n + 1 := (pow_dvd_pow p hj.2).trans hdvd
    have hle : p ^ j ≤ 2 * n := by
      have := Nat.le_of_dvd (by omega) hdj
      omega
    have hlog : j ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt hle
    exact Finset.mem_Ico.mpr ⟨hj.1, lt_of_le_of_lt (hlog.trans (Nat.log_le_self p (2 * n))) (Nat.lt_succ_self _)⟩
  have hterm : ∀ j ∈ Finset.Icc 1 L, 1 ≤ (2 * n) / p ^ j - 2 * (n / p ^ j) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hdj : p ^ j ∣ n + 1 := (pow_dvd_pow p hj.2).trans hdvd
    rcases hdj with ⟨q, hq⟩
    have hpj2 : 2 ≤ p ^ j := by
      have h1 : p ≤ p ^ j := by simpa using Nat.pow_le_pow_right hp.pos hj.1
      exact le_trans hp.two_le h1
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | hqp
      · simp at hq
      · omega
    have hmod : n % p ^ j = p ^ j - 1 := by
      have hn' : n = p ^ j * (q - 1) + (p ^ j - 1) := by
        have : p ^ j * q = p ^ j * (q - 1) + p ^ j := by
          cases q with
          | zero => omega
          | succ q' => simp [Nat.mul_succ]
        omega
      have hlt_pj : p ^ j - 1 < p ^ j := by omega
      conv_lhs => rw [hn']
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_pj]
    have hpos : 0 < p ^ j := pow_pos hp.pos j
    have ha := Nat.div_add_mod n (p ^ j)
    have hdecomp : 2 * n = p ^ j * (2 * (n / p ^ j) + 1) + (2 * (n % p ^ j) - p ^ j) := by
      rw [Nat.mul_add, mul_one]
      have h2 : p ^ j * (2 * (n / p ^ j)) = 2 * (p ^ j * (n / p ^ j)) := by ring
      rw [h2, hmod]
      omega
    have hlt_rem : 2 * (n % p ^ j) - p ^ j < p ^ j := by rw [hmod]; omega
    have hdiv : (2 * n) / p ^ j = 2 * (n / p ^ j) + 1 := by
      conv_lhs => rw [hdecomp]
      rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt_rem, add_zero]
    omega
  calc L = (Finset.Icc 1 L).card := by simp [Nat.card_Icc]
    _ = ∑ _j ∈ Finset.Icc 1 L, 1 := by simp
    _ ≤ ∑ j ∈ Finset.Icc 1 L, ((2 * n) / p ^ j - 2 * (n / p ^ j)) := Finset.sum_le_sum hterm
    _ ≤ ∑ j ∈ Finset.Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) :=
      Finset.sum_le_sum_of_subset hsub
