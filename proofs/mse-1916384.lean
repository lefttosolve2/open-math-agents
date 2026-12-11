import OMAStatements.S_mse_1916384
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1916384.main := by
  intro m n M hr hc
  have h1 : ∑ i, ∑ j, M i j = (m : ℝ) := by simp [hr]
  have h2 : ∑ i, ∑ j, M i j = (n : ℝ) := by
    calc ∑ i, ∑ j, M i j = ∑ j, ∑ i, M i j := Finset.sum_comm
      _ = ∑ _j : Fin n, (1 : ℝ) := Finset.sum_congr rfl (fun j _ => hc j)
      _ = (n : ℝ) := by simp
  exact_mod_cast h1.symm.trans h2
