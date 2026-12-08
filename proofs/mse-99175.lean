import OMAStatements.S_mse_99175
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_99175.main := by
  refine ⟨fun K _ _ n hn A B h => ?_, ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], by decide⟩⟩
  have ht := congrArg Matrix.trace h
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, Matrix.trace_one, Fintype.card_fin] at ht
  exact (Nat.cast_ne_zero.mpr hn.ne') ht.symm
