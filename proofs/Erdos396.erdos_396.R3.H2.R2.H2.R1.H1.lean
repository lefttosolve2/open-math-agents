import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R3.H2.R2.H2.R1.H1`

If `p ^ L ∣ n + 1` and `0 < n`, then `p ^ L ≤ n + 1 ≤ 2 * n`, so `L ≤ Nat.log p (2 * n)`,
and for every `j ∈ Icc 1 L` we have `p ^ j ∣ n + 1`, hence `n % p ^ j = p ^ j - 1` and
`p ^ j ≤ 2 * (n % p ^ j)`.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1.H1 := by
  intro p n L hp hn hdvd
  have hpow_le : p ^ L ≤ 2 * n := by
    have hle := Nat.le_of_dvd (Nat.succ_pos n) hdvd
    omega
  have hL_log : L ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt hpow_le
  have hsub : Icc 1 L ⊆ (Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j) := by
    intro j hj
    rw [mem_Icc] at hj
    rw [mem_filter, mem_Icc]
    refine ⟨⟨hj.1, hj.2.trans hL_log⟩, ?_⟩
    have hjdvd : p ^ j ∣ n + 1 := (Nat.pow_dvd_pow p hj.2).trans hdvd
    obtain ⟨q, hq⟩ := hjdvd
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hpos
      · simp at hq
      · exact hpos
    have hpj_ge2 : 2 ≤ p ^ j := by
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj.1
    have hn_eq : n = p ^ j * (q - 1) + (p ^ j - 1) := by
      have h1 : p ^ j * q = p ^ j * (q - 1) + p ^ j := by
        cases q with
        | zero => omega
        | succ q' => simp [Nat.mul_succ]
      omega
    have hmod : n % p ^ j = p ^ j - 1 := by
      rw [hn_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    omega
  calc L = (Icc 1 L).card := by simp
    _ ≤ ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card :=
      Finset.card_le_card hsub
