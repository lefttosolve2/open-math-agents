import OMAStatements.S_mse_1245601
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1245601.main := by
  intro F _ n hn hW
  have hle : Submodule.span F {M : Matrix (Fin n) (Fin n) F | ∃ A B : Matrix (Fin n) (Fin n) F, M = A * B - B * A} ≤ LinearMap.ker (Matrix.traceLinearMap (Fin n) F F) := by
    rw [Submodule.span_le]
    rintro M ⟨A, B, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.traceLinearMap_apply, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  have hx : Matrix.single (⟨0, hn⟩ : Fin n) (⟨0, hn⟩ : Fin n) (1 : F) ∈ Submodule.span F {M : Matrix (Fin n) (Fin n) F | ∃ A B : Matrix (Fin n) (Fin n) F, M = A * B - B * A} := by
    rw [hW]
    exact Submodule.mem_top
  have hmem := hle hx
  rw [LinearMap.mem_ker, Matrix.traceLinearMap_apply, Matrix.trace_single_eq_same] at hmem
  exact one_ne_zero hmem
