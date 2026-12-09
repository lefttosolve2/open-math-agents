import OMAStatements.S_mo_312542
import Mathlib

-- Problem: mo-312542
-- Upstream: https://mathoverflow.net/questions/312542
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_312542.main := by
  intro K _
  refine ⟨fun M _ _ _ _ => inferInstance, ?_⟩
  intro hflat
  have hX : (Polynomial.X : Polynomial K) ∈ nonZeroDivisors (Polynomial K) :=
    mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors
    (M := Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K)}) hX
  have h1 : (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K)}) 1) = 0 := by
    apply hreg
    simp only [smul_zero]
    rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      Submodule.Quotient.mk_eq_zero]
    exact Ideal.subset_span rfl
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1
  exact Polynomial.not_isUnit_X (isUnit_of_dvd_one h1)
