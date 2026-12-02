import OMAStatements.S_oeis_a295321
import Mathlib

open OMA.S_oeis_a295321 in
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a295321.main := by
  intro n hn
  have p : ∀ i c, (2 * i + c) / 2 = i + c / 2 := by omega
  have h2 : ∀ x, (x + 2) / 2 = x / 2 + 1 := by omega
  have p0 : ∀ i, (2 * i) / 2 = i := by omega
  have sE (x m : ℕ) (hx : x % 2 = 0) (hm : m ≤ x) :
      ((∑ i ∈ Finset.Icc 1 m, i * (x - i) * ((x - i + 1) % 2) : ℕ) : ℚ) =
      x * (m / 2 : ℕ) * ((m / 2 : ℕ) + 1) - (2 * (m / 2 : ℕ) * ((m / 2 : ℕ) + 1) *
        (2 * (m / 2 : ℕ) + 1) : ℚ) / 3 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_add, ih (by omega)]
      obtain ⟨j, rfl | rfl⟩ := m.even_or_odd'
      · have w : (x - (2 * j + 1) + 1) % 2 = 0 := by omega
        rw [w, mul_zero, Nat.cast_zero, add_zero]
        simp [add_assoc, p, p0, h2]
      · have w : (x - (2 * j + 1 + 1) + 1) % 2 = 1 := by omega
        rw [w, mul_one]
        push_cast [Nat.cast_sub (by omega : 2 * j + 1 + 1 ≤ x)]
        simp [add_assoc, p, p0, h2]; ring
  have sO (x m : ℕ) (hx : x % 2 = 1) (hm : m ≤ x) :
      ((∑ i ∈ Finset.Icc 1 m, i * (x - i) * ((x - i + 1) % 2) : ℕ) : ℚ) =
      x * ((m + 1) / 2 : ℕ) ^ 2 - (((m + 1) / 2 : ℕ) * (2 * ((m + 1) / 2 : ℕ) - 1) *
        (2 * ((m + 1) / 2 : ℕ) + 1) : ℚ) / 3 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_add, ih (by omega)]
      obtain ⟨j, rfl | rfl⟩ := m.even_or_odd'
      · have w : (x - (2 * j + 1) + 1) % 2 = 1 := by omega
        rw [w, mul_one]
        push_cast [Nat.cast_sub (by omega : 2 * j + 1 ≤ x)]
        simp [add_assoc, p, p0, h2]; ring
      · have w : (x - (2 * j + 1 + 1) + 1) % 2 = 0 := by omega
        rw [w, mul_zero, Nat.cast_zero, add_zero]
        simp [add_assoc, p, p0, h2]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 14 ≤ n from hn)
  obtain ⟨t, rfl | rfl⟩ := k.even_or_odd'
  · qify
    simp (disch := omega) only [a, sE, sO, p, p0, h2, Nat.reduceSubDiff]
    push_cast
    ring
  · qify
    simp (disch := omega) only [a, sE, sO, p, p0, h2, Nat.reduceSubDiff]
    push_cast
    ring
