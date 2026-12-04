import OMAStatements.S_mo_448993
import Mathlib

open OMA.S_mo_448993 in
theorem OMA.solution : type_of% @OMA.S_mo_448993.main := by
  refine ⟨0, by simp, ⟨fun inst => ?_⟩⟩
  have key : ∀ (c : Aᵐᵒᵖ) (x : K), c • x = x * (c • (1:K)) := by
    intro c x; fin_cases x
    · show c • (0:K) = 0 * _
      rw [smul_zero, zero_mul]
    · show c • (1:K) = 1 * _
      rw [one_mul]
  let E : Fin 2 → Fin 2 → A := fun i j => Matrix.single i j 1
  have hc : ∀ c d : Aᵐᵒᵖ, (c * d) • (1:K) = (d * c) • (1:K) := by
    intro c d; rw [mul_smul, mul_smul, key c (d • 1), key d (c • 1)]; simp [mul_comm]
  have h1 : (MulOpposite.op (E 0 0) + MulOpposite.op (E 1 1)) • (1:K) = 1 := by
    have : MulOpposite.op (E 0 0) + MulOpposite.op (E 1 1) = 1 := by
      apply MulOpposite.unop_injective; ext i j; fin_cases i <;> fin_cases j <;> simp [E]
    rw [this, one_smul]
  have h2 : MulOpposite.op (E 0 0) • (1:K) = MulOpposite.op (E 1 1) • (1:K) := by
    have a : MulOpposite.op (E 0 0) = MulOpposite.op (E 1 0) * MulOpposite.op (E 0 1) := by
      rw [← MulOpposite.op_mul]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [E]
    have b : MulOpposite.op (E 1 1) = MulOpposite.op (E 0 1) * MulOpposite.op (E 1 0) := by
      rw [← MulOpposite.op_mul]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [E]
    rw [a, b, hc]
  rw [add_smul, h2] at h1
  generalize MulOpposite.op (E 1 1) • (1:K) = t at h1
  revert t; decide
