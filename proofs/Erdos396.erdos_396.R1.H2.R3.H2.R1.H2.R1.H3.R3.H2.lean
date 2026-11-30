import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R3
import Mathlib

-- READY step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R1.H3.R3.H2 | PR 61632 | by LB (claude-code, claude-opus-5-5)

open Finset

namespace LBcar

theorem mod_eq (p n j : ℕ) (hp : p.Prime) (h : p ^ j ∣ n + 1) : n % p ^ j = p ^ j - 1 := by
  obtain ⟨q, hq⟩ := h
  have hm : 0 < p ^ j := pow_pos hp.pos j
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · rw [h0, mul_zero] at hq; omega
    · exact h0
  have hX : p ^ j ≤ p ^ j * q := Nat.le_mul_of_pos_right _ hq1
  have hs : p ^ j * (q - 1) = p ^ j * q - p ^ j := Nat.mul_sub_one _ _
  have hn : n = (p ^ j - 1) + p ^ j * (q - 1) := by omega
  rw [hn, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

theorem digit_ge (p a n : ℕ) (hp : p.Prime) (hn : 0 < n) (h : p ^ a ∣ n + 1) :
    a ≤ ((Finset.Ico 1 (Nat.log p n + 2)).filter fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)).card := by
  have hsub : Icc 1 a ⊆ (Finset.Ico 1 (Nat.log p n + 2)).filter
      (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hd1 := (pow_dvd_pow p hj.2).trans h
    have hd0 := (pow_dvd_pow p (show i ≤ a by omega)).trans h
    have m1 := mod_eq p n (i + 1) hp hd1
    have m0 := mod_eq p n i hp hd0
    have hms : n % p ^ (i + 1) = n % p ^ i + p ^ i * ((n / p ^ i) % p) := Nat.mod_pow_succ
    have hQ : 0 < p ^ i := pow_pos hp.pos i
    have hle1 : p ^ (i + 1) ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hd1
    have hps : p ^ (i + 1) = p ^ i * p := pow_succ p i
    have hlt : p ^ i < p ^ (i + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self i)
    have hdig : p ^ i * p = p ^ i * (1 + (n / p ^ i) % p) := by
      rw [mul_add, mul_one]; omega
    have hd : p = 1 + (n / p ^ i) % p := Nat.eq_of_mul_eq_mul_left hQ hdig
    rw [Finset.mem_filter, Finset.mem_Ico]
    simp only [Nat.add_sub_cancel]
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · have : i ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt (by omega)
      omega
    · have := hp.two_le; omega
  have := Finset.card_le_card hsub
  rw [Nat.card_Icc] at this
  omega

end LBcar

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R3.H2 :=
  fun p a n hp hn h => LBcar.digit_ge p a n hp hn h
