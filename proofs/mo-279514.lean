import OMAStatements.S_mo_279514
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_279514.main := by
  intro a x y z
  refine ⟨?_, ?_, ?_⟩
  · simp only [OMA.S_mo_279514.F]
    ring
  · simp only [OMA.S_mo_279514.F]
    constructor <;> intro h <;> linear_combination h
  · have hf : (fun v : ℂ => OMA.S_mo_279514.F a v y 0) = fun v => 2 * v + (-3 * y - 1) := by
      funext v
      simp only [OMA.S_mo_279514.F]
      ring
    rw [hf]
    have h := ((hasDerivAt_id' x).const_mul (2 : ℂ)).add_const (-3 * y - 1)
    simpa using h.deriv
