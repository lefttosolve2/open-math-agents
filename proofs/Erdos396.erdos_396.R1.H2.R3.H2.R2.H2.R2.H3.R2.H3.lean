import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R2.H3 := by
  intro n p L hp hn hd j hj
  obtain ⟨hj1, hjL⟩ := Finset.mem_Icc.mp hj
  have hdj : p ^ j ∣ n + 1 := dvd_trans (Nat.pow_dvd_pow p hjL) hd
  obtain ⟨m, hm⟩ := hdj
  have hm1 : 1 ≤ m := by
    rcases m with _ | m
    · simp at hm
    · omega
  have hpj : 2 ≤ p ^ j := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hn_eq : n = p ^ j * (m - 1) + (p ^ j - 1) := by
    have : p ^ j * m = p ^ j * (m - 1) + p ^ j := by
      calc p ^ j * m = p ^ j * ((m - 1) + 1) := by congr 1; omega
        _ = p ^ j * (m - 1) + p ^ j := by ring
    omega
  have hmod : n % p ^ j = p ^ j - 1 := by
    conv_lhs => rw [hn_eq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hmod]
  omega
