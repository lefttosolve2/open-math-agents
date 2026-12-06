import OMAStatements.S_oeis_a010051
import Mathlib

open OMA.S_oeis_a010051

theorem OMA.a010051_succ (n : ℕ) : H (n + 1) = (n + 1) * H n + n.factorial := by
  unfold H
  rw [Finset.sum_Icc_succ_top (by omega), Nat.factorial_succ,
    Nat.mul_div_cancel_left _ (Nat.succ_pos n), Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Icc] at hk
  exact Nat.mul_div_assoc _ (Nat.dvd_factorial hk.1 hk.2)

/-- Modulo `m + 1`, both `H (m+1)` and `H (m+2)` are `m!`, so the product is `(m!)^2`. -/
theorem OMA.a010051_zmod (m : ℕ) :
    ((H (m + 1) * H (m + 1 + 1) : ℕ) : ZMod (m + 1)) = ((m.factorial ^ 2 : ℕ) : ZMod (m + 1)) := by
  have h0 : ((m + 1 : ℕ) : ZMod (m + 1)) = 0 := ZMod.natCast_self _
  have e1 : ((H (m + 1) : ℕ) : ZMod (m + 1)) = (m.factorial : ZMod (m + 1)) := by
    rw [OMA.a010051_succ]
    push_cast
    rw [show ((m : ZMod (m + 1)) + 1) = ((m + 1 : ℕ) : ZMod (m + 1)) by push_cast; ring, h0]
    ring
  have e2 : ((H (m + 1 + 1) : ℕ) : ZMod (m + 1)) = (m.factorial : ZMod (m + 1)) := by
    rw [OMA.a010051_succ, Nat.factorial_succ]
    push_cast
    rw [e1, show ((m : ZMod (m + 1)) + 1) = ((m + 1 : ℕ) : ZMod (m + 1)) by push_cast; ring, h0]
    ring
  push_cast
  rw [e1, e2]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a010051.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [← ZMod.val_natCast, OMA.a010051_zmod]
  unfold a
  split_ifs with hp
  · haveI := Fact.mk hp
    have w := ZMod.wilsons_lemma (p := m + 1)
    rw [show m + 1 - 1 = m by omega] at w
    push_cast
    rw [w]
    simp only [even_two, Even.neg_pow, one_pow]
    exact (ZMod.val_one'' (by have := hp.two_le; omega)).symm
  · rw [(ZMod.natCast_eq_zero_iff _ _).mpr ?_, ZMod.val_zero]
    rcases Nat.lt_or_ge m 1 with h1 | h1
    · obtain rfl : m = 0 := by omega
      exact one_dvd _
    obtain ⟨a, ha, ha1, ham⟩ := Nat.exists_dvd_of_not_prime2 (n := m + 1) (by omega) hp
    obtain ⟨b, hb⟩ := ha
    have hb1 : 2 ≤ b := by
      rcases Nat.lt_or_ge b 2 with h | h
      · interval_cases b <;> omega
      · exact h
    have hbm : b < m + 1 := by nlinarith
    rw [hb, pow_two]
    exact Nat.mul_dvd_mul (Nat.dvd_factorial (by omega) (by omega))
      (Nat.dvd_factorial (by omega) (by omega))
