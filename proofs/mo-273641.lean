import OMAStatements.S_mo_273641
import Mathlib
open OMA.S_mo_273641
namespace OMAAux_S_mo_273641

theorem main_aux :
    ∀ x y : Matrix (Fin 2) (Fin 2) ℂ, x.IsHermitian → y.IsHermitian →
      x ^ 2 + y ^ 2 = 1 + (x * y - y * x) ^ 2 →
        x * (-Complex.I • (x * y - y * x)) + (-Complex.I • (x * y - y * x)) * x = 0 ∧
          y * (-Complex.I • (x * y - y * x)) + (-Complex.I • (x * y - y * x)) * y = 0  := by
  intro x y _ _ h
  have anti : ∀ a b : Matrix (Fin 2) (Fin 2) ℂ,
      a * (a * b - b * a) + (a * b - b * a) * a = a.trace • (a * b - b * a) := by
    intro a b
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two] <;> ring
  have anti2 : ∀ a b : Matrix (Fin 2) (Fin 2) ℂ,
      b * (a * b - b * a) + (a * b - b * a) * b = b.trace • (a * b - b * a) := by
    intro a b
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two] <;> ring
  have ch : ∀ a : Matrix (Fin 2) (Fin 2) ℂ, a ^ 2 = a.trace • a - a.det • 1 := by
    intro a
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring
  have tz : (x * y - y * x).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  have hz : (x * y - y * x) ^ 2 = -((x * y - y * x).det • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [ch, tz, zero_smul, zero_sub]
  have hsc : x.trace • x + y.trace • y
      = (x.det + y.det + 1 - (x * y - y * x).det) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [ch x, ch y, hz] at h
    have e : x.trace • x + y.trace • y
        = (x.trace • x - x.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (y.trace • y - y.det • 1))
          + (x.det • 1 + y.det • 1) := by abel
    rw [e, h, sub_smul, add_smul, add_smul, one_smul]
    abel
  have hx0 : y.trace • (x * y - y * x) = 0 := by
    have c1 : x * (x.trace • x + y.trace • y) = (x.trace • x + y.trace • y) * x := by
      rw [hsc, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc] at c1
    rw [smul_sub, add_left_cancel c1, sub_self]
  have hy0 : x.trace • (x * y - y * x) = 0 := by
    have c1 : (x.trace • x + y.trace • y) * y = y * (x.trace • x + y.trace • y) := by
      rw [hsc, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc] at c1
    rw [smul_sub, add_right_cancel c1, sub_self]
  constructor
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_add, anti, hy0, smul_zero]
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_add, anti2, hx0, smul_zero]
end OMAAux_S_mo_273641

theorem OMA.solution : type_of% @OMA.S_mo_273641.main := by exact @OMAAux_S_mo_273641.main_aux
