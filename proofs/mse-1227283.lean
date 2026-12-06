import OMAStatements.S_mse_1227283
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1227283.main := by
  intro a ha
  have h1 : Summable a := ha.of_abs
  have hinj : Function.Injective (fun n : ℕ => 2 * n) := fun m n h => Nat.mul_left_cancel (by norm_num) h
  exact h1.comp_injective hinj
