import OMAStatements.S_oeis_a010051
import Mathlib

open OMA.S_oeis_a010051

theorem s1_H1 (m : ℕ) : (H (m + 1) : ZMod (m + 1)) = (m.factorial : ZMod (m + 1)) := by
  unfold H
  rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_add, Nat.cast_sum]
  have h0 : ∀ k ∈ Finset.Icc 1 m, (((m + 1).factorial / k : ℕ) : ZMod (m + 1)) = 0 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.dvd_factorial (by omega) hk.2),
      Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rw [Finset.sum_eq_zero h0, zero_add, Nat.factorial_succ,
    Nat.mul_div_cancel_left _ (by omega)]

theorem s1_H2 (m : ℕ) : (H (m + 1 + 1) : ZMod (m + 1)) = (m.factorial : ZMod (m + 1)) := by
  unfold H
  rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), Nat.cast_add,
    Nat.cast_add, Nat.cast_sum]
  have h0 : ∀ k ∈ Finset.Icc 1 m, (((m + 1 + 1).factorial / k : ℕ) : ZMod (m + 1)) = 0 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Nat.factorial_succ, Nat.factorial_succ, ← mul_assoc,
      Nat.mul_div_assoc _ (Nat.dvd_factorial (by omega) hk.2),
      Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_mul]
  have h1 : (m + 1 + 1).factorial / (m + 1) = (m + 1 + 1) * m.factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ, ← mul_assoc, mul_comm (m + 1 + 1) (m + 1),
      mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
  have h2 : (m + 1 + 1).factorial / (m + 1 + 1) = (m + 1).factorial := by
    rw [Nat.factorial_succ, Nat.mul_div_cancel_left _ (by omega)]
  rw [Finset.sum_eq_zero h0, zero_add, h1, h2, Nat.factorial_succ]
  push_cast
  have hz : ((m : ZMod (m + 1)) + 1) = 0 := by exact_mod_cast ZMod.natCast_self (m + 1)
  linear_combination (2 * (m.factorial : ZMod (m + 1))) * hz

theorem OMA.solution : type_of% @OMA.S_oeis_a010051.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hP : ((H (m + 1) * H (m + 1 + 1) : ℕ) : ZMod (m + 1)) = ((m.factorial ^ 2 : ℕ) : ZMod (m + 1)) := by
    push_cast
    rw [s1_H1, s1_H2]
    ring
  unfold a
  split_ifs with hp
  · have : Fact (m + 1).Prime := ⟨hp⟩
    have hw := ZMod.wilsons_lemma (p := m + 1)
    rw [Nat.add_sub_cancel] at hw
    have : ((H (m + 1) * H (m + 1 + 1) : ℕ) : ZMod (m + 1)) = 1 := by
      rw [hP]; push_cast; rw [hw]; ring
    have hv := congrArg ZMod.val this
    rw [ZMod.val_natCast, ZMod.val_one] at hv
    exact hv.symm
  · rcases Nat.lt_or_ge m 1 with h1 | h1
    · have : m = 0 := by omega
      subst this
      rw [Nat.mod_one]
    · obtain ⟨d, hd, hd2, hdn⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
      obtain ⟨e, he⟩ := hd
      have he2 : 2 ≤ e := by
        rcases Nat.lt_or_ge e 2 with h | h
        · interval_cases e <;> omega
        · exact h
      have hed : e < m + 1 := by nlinarith
      have hdv : m + 1 ∣ m.factorial ^ 2 := by
        rw [he, sq]
        exact mul_dvd_mul (Nat.dvd_factorial (by omega) (by omega))
          (Nat.dvd_factorial (by omega) (by omega))
      have : ((H (m + 1) * H (m + 1 + 1) : ℕ) : ZMod (m + 1)) = 0 := by
        rw [hP, ZMod.natCast_eq_zero_iff]
        exact hdv
      rw [ZMod.natCast_eq_zero_iff] at this
      exact (Nat.mod_eq_zero_of_dvd this).symm
