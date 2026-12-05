import OMAStatements.S_mo_273641
import Mathlib

namespace OMA.Aux273641

lemma sq_scalar (c : Matrix (Fin 2) (Fin 2) ℂ) (h : c.trace = 0) :
    ∃ s : ℂ, c * c = s • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h' : c 0 0 + c 1 1 = 0 := by
    rw [Matrix.trace_fin_two] at h
    exact h
  refine ⟨c 0 0 * c 0 0 + c 0 1 * c 1 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first
      | linear_combination (c 0 1) * h'
      | linear_combination (c 1 0) * h'
      | linear_combination (c 1 1 - c 0 0) * h'
      | ring

end OMA.Aux273641

theorem OMA.solution : type_of% @OMA.S_mo_273641.main := by
  intro x y _ _ H
  obtain ⟨c, hc⟩ : ∃ c : Matrix (Fin 2) (Fin 2) ℂ, c = x * y - y * x := ⟨_, rfl⟩
  rw [← hc] at H ⊢
  have htr : c.trace = 0 := by
    rw [hc, Matrix.trace_sub, Matrix.trace_mul_comm x y, sub_self]
  obtain ⟨s, hs⟩ := OMA.Aux273641.sq_scalar c htr
  have hc2 : c ^ 2 = s • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [pow_two]
    exact hs
  rw [hc2] at H
  have hcomm : ∀ z : Matrix (Fin 2) (Fin 2) ℂ,
      (1 + s • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * z = z * (1 + s • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    intro z
    rw [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  constructor
  · have key : x * c + c * x = 0 := by
      have e : x * c + c * x = (x ^ 2 + y ^ 2) * y - y * (x ^ 2 + y ^ 2) := by
        rw [hc]
        noncomm_ring
      rw [e, H, hcomm y, sub_self]
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, key, smul_zero]
  · have key : y * c + c * y = 0 := by
      have e : y * c + c * y = x * (x ^ 2 + y ^ 2) - (x ^ 2 + y ^ 2) * x := by
        rw [hc]
        noncomm_ring
      rw [e, H, hcomm x, sub_self]
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, key, smul_zero]
