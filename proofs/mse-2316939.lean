import OMAStatements.S_mse_2316939
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2316939.main := by
  have key : ∀ d y : ℕ, (∑ k ∈ Finset.range (2 * y + d + 2), k / 2) = (∑ k ∈ Finset.range (d + 2), k / 2) + (y + d + 1) * y := by
    intro d y
    induction y with
    | zero => simp
    | succ y ih =>
      rw [show 2 * (y + 1) + d + 2 = 2 * y + d + 2 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have h : (2 * y + d + 2) / 2 + (2 * y + d + 3) / 2 = 2 * y + d + 2 := by omega
      nlinarith [h]
  intro x y hxy
  obtain ⟨d, rfl⟩ : ∃ d, x = y + d + 1 := ⟨x - y - 1, by omega⟩
  rw [show y + d + 1 + y + 1 = 2 * y + d + 2 by ring, show y + d + 1 - y + 1 = d + 2 by omega, key d y,
    Nat.add_sub_cancel_left]
