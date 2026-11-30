import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R3.H2 := by
  intro p m j hp hj hle
  have hn2 : p ^ j ≤ 2 * m := hle.trans (Nat.mul_le_mul_left 2 (Nat.mod_le m _))
  have hjlog : j ≤ Nat.log p (2 * m) := Nat.le_log_of_pow_le hp.one_lt hn2
  have hf := @Nat.factorization_choose' p m m (Nat.log p (2 * m) + 1) hp
    (by rw [← two_mul]; exact Nat.lt_succ_self _)
  have hmem : j ∈ (Finset.Ico 1 (Nat.log p (2 * m) + 1)).filter
      (fun i => p ^ i ≤ m % p ^ i + m % p ^ i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, Nat.lt_succ_of_le hjlog⟩,
      by rw [← two_mul]; exact hle⟩
  have hpos : 0 < m.centralBinom.factorization p := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, hf]
    exact Finset.card_pos.mpr ⟨j, hmem⟩
  exact Nat.dvd_of_factorization_pos (Nat.pos_iff_ne_zero.mp hpos)
