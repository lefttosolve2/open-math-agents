import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R2_H1_R1
import Mathlib

-- READY step Erdos1052.erdos_1052.R2.H2.R5.H1.R2.H1.R1.H1 | PR 97730 | by LB1 (claude-code, claude-opus-5-5)

open Finset

namespace LB1ord

theorem step : ∀ p : ℕ, p.Prime → 3 < p → ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ p + 1 ∧ orderOf (-2 : ZMod q) = p := by
  intro p hp h3
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hmod9 : 2 ^ p % 9 = 2 ∨ 2 ^ p % 9 = 5 := by
    have hmod : p % 6 = 1 ∨ p % 6 = 5 := by
      have h2 : ¬ 2 ∣ p := by
        intro h; exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)
      have h3' : ¬ 3 ∣ p := by
        intro h
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
        omega
      omega
    have e : 2 ^ p = (2 ^ 6) ^ (p / 6) * 2 ^ (p % 6) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [e, Nat.mul_mod, Nat.pow_mod]
    rcases hmod with h | h <;> rw [h] <;> norm_num
  have h9 : ¬ (9 ∣ 2 ^ p + 1) := by omega
  have h3d : 3 ∣ 2 ^ p + 1 := by omega
  obtain ⟨k, hk⟩ := h3d
  have h3k : ¬ 3 ∣ k := by
    intro ⟨j, hj⟩
    apply h9
    exact ⟨j, by omega⟩
  have hbig : 16 ≤ 2 ^ p := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hk1 : k ≠ 1 := by omega
  have hqp : (Nat.minFac k).Prime := Nat.minFac_prime hk1
  have hqk : Nat.minFac k ∣ k := Nat.minFac_dvd k
  have hqN : Nat.minFac k ∣ 2 ^ p + 1 := by
    rw [hk]; exact Dvd.dvd.mul_left hqk 3
  have hq3 : Nat.minFac k ≠ 3 := by
    intro h; apply h3k; rw [← h]; exact hqk
  refine ⟨Nat.minFac k, hqp, hqN, ?_⟩
  set q := Nat.minFac k with hqdef
  have hz : ((2 ^ p + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqN
  push_cast at hz
  have hpow : (-2 : ZMod q) ^ p = 1 := by
    rw [Odd.neg_pow hodd]
    linear_combination -hz
  have hd : orderOf (-2 : ZMod q) ∣ p := orderOf_dvd_of_pow_eq_one hpow
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · exfalso
    have h1 : (-2 : ZMod q) = 1 := orderOf_eq_one_iff.mp h
    have h3z : ((3 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination -h1
    have : q ∣ 3 := (ZMod.natCast_eq_zero_iff _ _).mp h3z
    have := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_three).mp this
    exact hq3 this
  · exact h

end LB1ord

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R2_H1_R1.H1 :=
  LB1ord.step
