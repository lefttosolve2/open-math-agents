import OMAStatements.S_mo_331719
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_331719.main := by
  intro F φ
  have h1 : HasFDerivAt (fun z : ℂ × ℂ => z.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) 0 :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : ℂ × ℂ => z.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) 0 :=
    hasFDerivAt_snd
  have h3 : HasFDerivAt (fun z : ℂ × ℂ => z.1 ^ 2)
      ((2 • (0 : ℂ × ℂ).1 ^ (2 - 1)) • ContinuousLinearMap.fst ℂ ℂ ℂ) 0 := h1.pow 2
  have hF : HasFDerivAt F (ContinuousLinearMap.id ℂ (ℂ × ℂ)) 0 := by
    have h : HasFDerivAt (fun z : ℂ × ℂ => (z.1, z.2 + z.1 ^ 2)) _ 0 :=
      h1.prodMk (h2.fun_add h3)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    refine Prod.ext ?_ ?_ <;> simp
  have hφ : HasFDerivAt φ (ContinuousLinearMap.id ℂ (ℂ × ℂ)) 0 := by
    have h : HasFDerivAt (fun z : ℂ × ℂ => (z.1, z.2 - z.1 ^ 2)) _ 0 :=
      h1.prodMk (h2.fun_sub h3)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    refine Prod.ext ?_ ?_ <;> simp
  refine ⟨?_, ?_, ?_, ?_, hF.fderiv, hφ.fderiv, ?_⟩
  · show Differentiable ℂ (fun z : ℂ × ℂ => (z.1, z.2 + z.1 ^ 2))
    fun_prop
  · show Differentiable ℂ (fun z : ℂ × ℂ => (z.1, z.2 - z.1 ^ 2))
    fun_prop
  · show ((0 : ℂ × ℂ).1, (0 : ℂ × ℂ).2 + (0 : ℂ × ℂ).1 ^ 2) = 0
    simp
  · show ((0 : ℂ × ℂ).1, (0 : ℂ × ℂ).2 - (0 : ℂ × ℂ).1 ^ 2) = 0
    simp
  · intro z
    constructor
    · show (z.1, z.2 - z.1 ^ 2 + z.1 ^ 2) = z
      refine Prod.ext ?_ ?_ <;> simp
    · show (z.1, z.2 + z.1 ^ 2 - z.1 ^ 2) = z
      refine Prod.ext ?_ ?_ <;> simp
