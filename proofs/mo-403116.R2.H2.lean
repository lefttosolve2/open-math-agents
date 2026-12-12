import OMAReductions.R_mo_403116_R2
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.HomologySequence

-- Step mo-403116.R2.H2: hypothesis H2 of reduction mo-403116.R2
-- Credit: @dywsy21

open groupCohomology CategoryTheory

theorem OMA.solution : OMA.R_mo_403116_R2.H2 := by
  intro G _ _ A x hx
  let K := inhomogeneousCochains A
  let T' := ShortComplex.mk (K.toCycles 1 2) (K.homologyπ 2) (by simp)
  have hT' : T'.Exact :=
    T'.exact_of_g_is_cokernel (K.homologyIsCokernel 1 2 (by simp))
  exact (ShortComplex.moduleCat_exact_iff T').mp hT' x hx
