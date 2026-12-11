import OMAReductions.R_oeis_a267360_R1
import Mathlib

/-! # OEIS A267360 step H1: the order-4 recurrence a n = 17 a(n-2) - 16 a(n-4) for n > 8.

This is the recurrence `P` established inside the merged sibling proof of
`oeis-a267360.R1.H2`; the Rule-125 cellular-automaton lemmas (`bit_iff`, `r1`–`r4`,
`state_iff`, `a_step2`) are reproduced here so the file is self-contained. -/

namespace OMA.ProofA267360

open OMA.S_oeis_a267360

lemma bit_iff (l c r : Bool) : Nat.testBit 125 (4 * l.toNat + 2 * c.toNat + r.toNat) = true ↔
    r = false ∨ l = true ∧ c = false ∨ l = false ∧ c = true := by
  cases l <;> cases c <;> cases r <;> decide

lemma r1 (x : ℤ) : state 125 1 x = true ↔ x ≠ -1 := by
  simp only [state, step, bit_iff, Bool.eq_false_iff, ne_eq, decide_eq_true_eq]; omega
lemma r2 (x : ℤ) : state 125 2 x = true ↔ -2 ≤ x ∧ x ≤ 0 := by
  rw [state, step, bit_iff]; simp only [Bool.eq_false_iff, ne_eq, r1]; omega
lemma r3 (x : ℤ) : state 125 3 x = true ↔ x ≠ -3 ∧ x ≠ -1 := by
  rw [state, step, bit_iff]; simp only [Bool.eq_false_iff, ne_eq, r2]; omega
lemma r4 (x : ℤ) : state 125 4 x = true ↔ -4 ≤ x ∧ x ≤ 0 := by
  rw [state, step, bit_iff]; simp only [Bool.eq_false_iff, ne_eq, r3]; omega

lemma state_iff (m : ℕ) : ∀ x : ℤ, state 125 (m + 5) x = true ↔
    m % 2 = 0 ∧ x ≠ -((m : ℤ) + 5) ∧ ¬(-((m : ℤ) + 3) ≤ x ∧ x ≤ -((m : ℤ) + 1)) ∨
    m % 2 = 1 ∧ (-((m : ℤ) + 5) ≤ x ∧ x ≤ -((m : ℤ) + 1) ∨ x = -(m : ℤ) + 1) := by
  induction m with
  | zero =>
    intro x; show state 125 5 x = true ↔ _
    rw [state, step, bit_iff]; simp [Bool.eq_false_iff, r4]; omega
  | succ m ih =>
    intro x; show state 125 ((m + 5) + 1) x = true ↔ _
    rw [state, step, bit_iff]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
      simp [Bool.eq_false_iff, ih, hm, show (m + 1) % 2 = 1 - m % 2 by omega] <;> omega

lemma a_step2 (m : ℕ) : a (m + 7) = 16 * a (m + 5) + (if m % 2 = 0 then 15 else 0) := by
  nth_rw 1 [a]; unfold rowValue
  rw [show 2 * (m + 7) + 1 = 4 + (2 * (m + 5) + 1) by omega, Finset.sum_range_add]
  have hbot : (∑ x ∈ Finset.range 4, (state 125 (m + 7) ((m + 7 : ℕ) - x)).toNat * 2 ^ x) =
      if m % 2 = 0 then 15 else 0 := by
    have hr : ∀ x < 4, state 125 (m + 7) ((m + 7 : ℕ) - (x : ℕ)) = decide (m % 2 = 0) := fun x hx =>
      Bool.eq_iff_iff.2 (by rw [state_iff (m + 2), decide_eq_true_eq]; push_cast; omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero,
      hr 0 (by omega), hr 1 (by omega), hr 2 (by omega), hr 3 (by omega)]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm]
  have htop : (∑ x ∈ Finset.range (2 * (m + 5) + 1),
      (state 125 (m + 7) ((m + 7 : ℕ) - ↑(4 + x))).toNat * 2 ^ (4 + x)) = 16 * a (m + 5) := by
    unfold a rowValue; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [show state 125 (m + 7) ((m + 7 : ℕ) - ↑(4 + k)) = state 125 (m + 5) ((m + 5 : ℕ) - k) from
      Bool.eq_iff_iff.2 (by rw [state_iff (m + 2), state_iff m]; push_cast; omega)]
    ring
  rw [hbot, htop]; omega

end OMA.ProofA267360

open OMA.S_oeis_a267360 OMA.ProofA267360 in
theorem OMA.solution : OMA.R_oeis_a267360_R1.H1 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
  have s0 := a_step2 m; have s2 := a_step2 (m + 2)
  rw [show (m + 2) % 2 = m % 2 by omega, show m + 2 + 7 = m + 9 by ring,
    show m + 2 + 5 = m + 7 by ring] at s2
  show (a (m + 9) : ℤ) = 17 * a (m + 7) - 16 * a (m + 5)
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm] at s0 s2 <;> omega
