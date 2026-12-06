import OMAReductions.R_LebesgueNagell_lebesgue_nagell_R1_H1_R1_H1_R1

open Finset

private theorem pair_adjacent (f : ℕ → ℤ) (m : ℕ) :
    ∑ k ∈ range (2 * m), f k =
      ∑ j ∈ range m, (f (2 * j) + f (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
      sum_range_succ, sum_range_succ, ih, sum_range_succ] <;> ring

theorem OMA.solution : OMA.R_LebesgueNagell_lebesgue_nagell_R1_H1_R1_H1_R1.H1 := by
  intro h p hp ho a b hsum
  obtain ⟨m, rfl⟩ := odd_iff_exists_bit1.mp ho
  let f : ℕ → ℤ := fun k =>
    ((2 * m + 1).choose k : ℤ) * a ^ (2 * m + 1 - k) * b ^ k * 2 ^ (k / 2)
  change ∑ k ∈ range (2 * m + 1 + 1), f k = 1 at hsum
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pair_adjacent] at hsum
  apply h m (by have := hp.two_le; omega) hp a b
  rw [← hsum]
  apply sum_congr rfl
  intro j hj
  simp only [f, show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega,
    show 2 * m + 1 - (2 * j + 1) = 2 * m - 2 * j by omega, add_mul]
