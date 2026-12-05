import OMAStatements.S_mo_273641
import Mathlib

theorem OMA.sq273641 (w : Matrix (Fin 2) (Fin 2) ℂ) (ht : w.trace = 0) :
    w * w = (w 0 0 * w 0 0 + w 0 1 * w 1 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Matrix.trace_fin_two] at ht
  have h11 : w 1 1 = -w 0 0 := by linear_combination ht
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h11] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_273641.main := by
  intro x y _ _ h
  obtain ⟨c, hc⟩ : ∃ c : ℂ, (x * y - y * x) * (x * y - y * x)
      = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨_, OMA.sq273641 _ (by rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self])⟩
  rw [pow_two, pow_two, pow_two, hc] at h
  have hx2 : x * x = (1 + c) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - y * y := by
    rw [add_smul, one_smul, ← h]
    abel
  have hy2 : y * y = (1 + c) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - x * x := by
    rw [add_smul, one_smul, ← h]
    abel
  have key1 : x * x * y = y * (x * x) := by
    rw [hx2]
    simp [sub_mul, mul_sub, mul_assoc]
  have key2 : x * (y * y) = y * y * x := by
    rw [hy2]
    simp [sub_mul, mul_sub, mul_assoc]
  have e1 : x * (x * y - y * x) + (x * y - y * x) * x = x * x * y - y * (x * x) := by
    noncomm_ring
  have e2 : y * (x * y - y * x) + (x * y - y * x) * y = x * (y * y) - y * y * x := by
    noncomm_ring
  constructor
  · rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, e1, key1, sub_self, smul_zero]
  · rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, e2, key2, sub_self, smul_zero]
