import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R2
-- Credit: @dogaozden
-- If p^L divides n+1, then for each j with 1 <= j <= L we have p^j | n+1, so
-- n = p^j * q - 1, hence n % p^j = p^j - 1 (as p^j >= 2), giving p^j <= 2*(n % p^j).
-- Also p^L <= n+1 and L < p^L <= 2n+1, so L <= log p (2n). Thus all j in [1,L] lie in the filter.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2.H1 := by
  intro p n L hp hn hdvd
  rcases Nat.eq_zero_or_pos L with rfl | hLpos
  · exact Nat.zero_le _
  have hp1 : 1 < p := hp.one_lt
  have hp2 : 2 ≤ p := hp.two_le
  have hpL_le : p ^ L ≤ n + 1 := Nat.le_of_dvd (by omega) hdvd
  have hL_lt_pow : L < p ^ L := Nat.lt_pow_self hp1
  have hlog : L ≤ Nat.log p (2 * n) := by
    rw [Nat.le_log_iff_pow_le hp1 (by omega)]
    omega
  have hsub : Finset.Icc 1 L ⊆
      (Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj1 : 1 ≤ j := hj.1
    have hjL : j ≤ L := hj.2
    have hj_dvd : p ^ j ∣ n + 1 := (pow_dvd_pow p hjL).trans hdvd
    obtain ⟨q, hq⟩ := hj_dvd
    have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hqp
      · simp at hq
      · exact hqp
    have hn_eq : n = (p ^ j - 1) + p ^ j * (q - 1) := by
      have hq' : p ^ j * q = p ^ j + p ^ j * (q - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hq_pos]
        ring
      omega
    have hmod : n % p ^ j = p ^ j - 1 := by
      rw [hn_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hpj_ge2 : 2 ≤ p ^ j :=
      le_trans hp2 (le_trans (by simp) (Nat.pow_le_pow_right hp.pos hj1))
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hj1, le_trans hjL hlog⟩, ?_⟩
    rw [hmod]
    omega
  calc
    L = (Finset.Icc 1 L).card := by simp
    _ ≤ ((Finset.Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card :=
      Finset.card_le_card hsub
