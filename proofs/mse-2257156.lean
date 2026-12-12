import OMAStatements.S_mse_2257156
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2257156.main := by
  have hs : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), (j + 2).choose 2 = (m + 3).choose 3 := by
    intro m
    induction m with
    | zero => decide
    | succ k ih =>
      have e : (k + 3 + 1).choose 3 = (k + 3).choose 2 + (k + 3).choose 3 := Nat.choose_succ_succ (k + 3) 2
      rw [Finset.sum_range_succ, ih, show k + 1 + 2 = k + 3 by ring, show k + 1 + 3 = k + 3 + 1 by ring, e]
      ring
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 + 1 = m + 3 by ring]
  calc ∑ k ∈ Finset.range (m + 1), (m + 2 - k).choose 2
        = ∑ j ∈ Finset.range (m + 1), ((m + 1 - 1 - j) + 2).choose 2 := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mem_range] at hk
          congr 1
          omega
    _ = ∑ j ∈ Finset.range (m + 1), (j + 2).choose 2 := Finset.sum_range_reflect (fun j => (j + 2).choose 2) (m + 1)
    _ = (m + 3).choose 3 := hs m
