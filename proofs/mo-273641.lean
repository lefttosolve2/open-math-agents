import OMAStatements.S_mo_273641
import Mathlib

lemma OMA.ch2 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M * M = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two,
      Matrix.one_apply] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_273641.main := by
  intro x y _ _ h
  have hK : (x * y - y * x).trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm]; exact sub_self _
  have hKK := OMA.ch2 (x * y - y * x)
  rw [hK, zero_smul, zero_sub] at hKK
  have hxx := OMA.ch2 x
  have hyy := OMA.ch2 y
  simp only [pow_two] at h
  rw [hKK, hxx, hyy] at h
  generalize (x * y - y * x).det = d at h
  generalize x.det = a at h hxx
  generalize y.det = b at h hyy
  generalize x.trace = t at h hxx
  generalize y.trace = s at h hyy
  have hx : t • x = (1 - d + a + b) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - s • y := by
    rw [add_smul, add_smul, sub_smul, one_smul]
    rw [← sub_eq_zero] at h ⊢
    rw [← h]; abel
  have hy : s • y = (1 - d + a + b) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - t • x := by
    rw [hx]; abel
  have htK : t • (x * y - y * x) = 0 := by
    rw [smul_sub, ← smul_mul_assoc, ← mul_smul_comm, hx]
    simp [sub_mul, mul_sub]
  have hsK : s • (x * y - y * x) = 0 := by
    rw [smul_sub, ← mul_smul_comm, ← smul_mul_assoc, hy]
    simp [sub_mul, mul_sub]
  have e1 : x * (x * y - y * x) + (x * y - y * x) * x = t • (x * y - y * x) := by
    have e : x * (x * y - y * x) + (x * y - y * x) * x = (x * x) * y - y * (x * x) := by
      noncomm_ring
    rw [e, hxx]
    simp [sub_mul, mul_sub, smul_sub]
  have e2 : y * (x * y - y * x) + (x * y - y * x) * y = s • (x * y - y * x) := by
    have e : y * (x * y - y * x) + (x * y - y * x) * y = x * (y * y) - (y * y) * x := by
      noncomm_ring
    rw [e, hyy]
    simp [sub_mul, mul_sub, smul_sub]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, e1, htK, smul_zero]
  · rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, e2, hsK, smul_zero]
