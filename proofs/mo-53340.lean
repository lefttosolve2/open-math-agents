import OMAStatements.S_mo_53340
import Mathlib
open OMA.S_mo_53340
open scoped InnerProductSpace
private theorem collapse {n} (a w : E n) (ha : ⟪a,a⟫_ℂ = 1) : proj a (lc a w) = proj a w := by
  simp only [proj,lc,inner_sub_right,inner_smul_right,ha,mul_one,sub_smul]
  abel
theorem OMA.solution : type_of% @OMA.S_mo_53340.main := by
  intro n hn N u v f hN h1 hu hv hf hU hV t
  have du := (hu.differentiable (by simp) t).hasDerivAt
  have dv := (hv.differentiable (by simp) t).hasDerivAt
  have df := (hf.differentiable (by simp) t).hasDerivAt
  simp only [D, collapse _ _ (h1 t)]
  refine ⟨by simp only [proj,inner_sub_right,inner_smul_right,h1 t,mul_one,sub_self], ?_, ?_, ?_⟩
  · rw [(du.fun_add dv).deriv]
    simp only [proj,inner_add_right,add_smul]
    abel
  · rw [(df.fun_smul du).deriv]
    simp only [proj,inner_add_right,inner_smul_right,hU t,mul_zero,add_zero,smul_sub,smul_smul]
    abel
  · rw [(du.inner ℂ dv).deriv]
    have hz : ⟪u t,N t⟫_ℂ = 0 := by rw [← inner_conj_symm, hU t, map_zero]
    simp [proj,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,hV t,hz,add_comm]
