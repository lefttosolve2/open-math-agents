import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R2
-- Credit: @mattdorman
-- If p^L divides n+1, each j from 1 to L is a base-p carry inside the log window.

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2.H1 := by
  intro p n L hp hn hdvd
  by_cases hL0 : L = 0
  · simp [hL0]
  · have hLpos : 0 < L := by omega
    have hpow : p ^ L ≤ n + 1 := Nat.le_of_dvd (by omega) hdvd
    have hlog : L ≤ Nat.log p (2 * n) := by
      rw [Nat.le_log_iff_pow_le hp.one_lt (by omega : 2 * n ≠ 0)]
      exact hpow.trans (by omega)
    have hsub : Icc 1 L ⊆
        (Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
      intro j hj
      have ⟨hj1, hjL⟩ := mem_Icc.mp hj
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hj1, hjL.trans hlog⟩, ?_⟩
      have hdj : p ^ j ∣ n + 1 := (pow_dvd_pow p hjL).trans hdvd
      have hmod : n % p ^ j = p ^ j - 1 :=
        (Nat.mod_eq_sub_iff (by decide : 0 < 1) (Nat.one_le_of_lt (pow_pos hp.pos j))).mpr hdj
      have htwo : 2 ≤ p ^ j :=
        hp.two_le.trans (by simpa using Nat.pow_le_pow_right hp.pos hj1)
      rw [hmod]
      omega
    have hcard : (Icc 1 L).card = L := by
      rw [Nat.card_Icc]
      omega
    rw [← hcard]
    exact card_le_card hsub
