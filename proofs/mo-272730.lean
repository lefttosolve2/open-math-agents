import OMAStatements.S_mo_272730
import Mathlib

open OMA.S_mo_272730 in
theorem OMA.solution : type_of% @OMA.S_mo_272730.main := by
  have hcomp : ∀ i : Fin 4, (fun x : Fin 4 → ℝ => cusp x i) =
      if i = 0 then (fun x => |x 0|) else (fun _ => 0) := by
    intro i
    funext x
    fin_cases i <;> simp [cusp]
  have hdiff : ∀ x : Fin 4 → ℝ, x 0 ≠ 0 → DifferentiableAt ℝ cusp x := by
    intro x hx
    rw [differentiableAt_pi]
    intro i
    rw [hcomp i]
    split_ifs
    · exact (differentiableAt_apply (𝕜 := ℝ) 0 x).abs hx
    · exact differentiableAt_const _
  refine ⟨?_, ?_, ?_⟩
  · apply continuous_pi
    intro i
    rw [hcomp i]
    split_ifs
    · exact (continuous_apply 0).abs
    · exact continuous_const
  · intro h
    have h0 : DifferentiableAt ℝ (fun x : Fin 4 → ℝ => cusp x 0) 0 :=
      (differentiableAt_pi.mp h) 0
    have hl : DifferentiableAt ℝ (fun t : ℝ => t • (Pi.basisFun ℝ (Fin 4)) 0) 0 :=
      (differentiableAt_id).smul_const _
    have h0' : DifferentiableAt ℝ (fun x : Fin 4 → ℝ => cusp x 0)
        ((fun t : ℝ => t • (Pi.basisFun ℝ (Fin 4)) 0) 0) := by
      show DifferentiableAt ℝ _ ((0:ℝ) • _)
      rw [zero_smul]; exact h0
    have h2 := h0'.comp (0 : ℝ) hl
    have heq : ((fun x : Fin 4 → ℝ => cusp x 0) ∘ fun t : ℝ => t • (Pi.basisFun ℝ (Fin 4)) 0)
        = fun t : ℝ => |t| := by
      funext t
      simp [cusp]
    rw [heq] at h2
    exact not_differentiableAt_abs_zero h2
  · intro x hx
    refine ⟨hdiff x hx, ?_⟩
    apply Matrix.det_eq_zero_of_column_eq_zero (1 : Fin 4)
    intro i
    rw [LinearMap.toMatrix_apply]
    have hd := (hdiff x hx).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => x + t • (Pi.basisFun ℝ (Fin 4)) 1)
        ((Pi.basisFun ℝ (Fin 4)) 1) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const ((Pi.basisFun ℝ (Fin 4)) 1)).const_add x
    have hd' : HasFDerivAt cusp (fderiv ℝ cusp x)
        ((fun t : ℝ => x + t • (Pi.basisFun ℝ (Fin 4)) 1) 0) := by
      simpa using hd
    have h3 := hd'.comp_hasDerivAt (0:ℝ) hline
    have hconst : (cusp ∘ fun t : ℝ => x + t • (Pi.basisFun ℝ (Fin 4)) 1) = fun _ => cusp x := by
      funext t
      simp [cusp]
    rw [hconst] at h3
    have := h3.unique (hasDerivAt_const (0:ℝ) (cusp x))
    simp only [ContinuousLinearMap.coe_coe]
    rw [this]
    simp

