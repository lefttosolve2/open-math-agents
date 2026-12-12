import OMAStatements.S_mo_473747
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_473747.main := by
  intro ι E _ _ _ _ b pairing _ f a
  have h : ∀ i, deriv (fun t : ℝ => f (a + t • b i)) 0 = f (b i) := by
    intro i
    have e : (fun t : ℝ => f (a + t • b i)) = fun t : ℝ => f a + t • f (b i) := by
      funext t
      rw [map_add, map_smul]
    have d : HasDerivAt (fun t : ℝ => f a + t • f (b i)) (f (b i)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (f (b i))).const_add (f a)
    rw [e]
    exact d.deriv
  simp only [h, LinearEquiv.apply_symm_apply, Matrix.trace, Matrix.diag_apply,
    LinearMap.toMatrix_apply, Module.Basis.coord_apply]
