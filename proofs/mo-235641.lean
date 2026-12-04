import OMAStatements.S_mo_235641
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_235641.main := by
  intro I J K _ _ _ p q A C B h k
  have key : ∀ (r : I → ℝ) (M : I → J → ℝ),
      (∑ i, ∑ j, r i * M i j * B j k) = ∑ j, (∑ i, r i * M i j) * B j k := by
    intro r M
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => (Finset.sum_mul _ _ _).symm)
  rw [key, key]
  exact Finset.sum_congr rfl (fun j _ => by rw [h j])
