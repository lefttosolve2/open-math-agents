import OMAStatements.S_arxiv_2611_34784
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_34784.main := by
  intro α inst f x
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] x)
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j - i, by omega, by simpa [Nat.add_sub_of_le (Nat.le_of_lt h)] using heq.symm⟩
  · exact ⟨j, i - j, by omega, by simpa [Nat.add_sub_of_le (Nat.le_of_lt h)] using heq⟩