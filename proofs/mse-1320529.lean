import OMAStatements.S_mse_1320529
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1320529.main := by
  intro p h1 hs n hn
  induction n, hn using Nat.le_induction with
  | base => rw [h1]; norm_num
  | succ n hn ih =>
    have h := hs n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h
    linear_combination h - ih / 6
