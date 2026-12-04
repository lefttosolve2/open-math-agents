import OMAStatements.S_mo_272730
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_272730.main := by
  have hcomp0 : (fun x : Fin 4 → ℝ => OMA.S_mo_272730.cusp x 0) = fun x => |x 0| := by
    funext x; simp [OMA.S_mo_272730.cusp]
  have hcompi : ∀ i : Fin 4, i ≠ 0 →
      (fun x : Fin 4 → ℝ => OMA.S_mo_272730.cusp x i) = fun _ => 0 := by
    intro i hi
    funext x
    fin_cases i <;> simp [OMA.S_mo_272730.cusp] at hi ⊢
  refine ⟨?_, ?_, ?_⟩
  · refine continuous_pi fun i => ?_
    by_cases hi : i = 0
    · subst hi
      rw [hcomp0]
      exact continuous_abs.comp (continuous_apply 0)
    · rw [hcompi i hi]
      exact continuous_const
  · intro hd
    have h0 : DifferentiableAt ℝ (fun x : Fin 4 → ℝ => |x 0|) 0 := by
      rw [← hcomp0]
      exact differentiableAt_pi.mp hd 0
    have hc : DifferentiableAt ℝ (fun t : ℝ => (Pi.single 0 t : Fin 4 → ℝ)) 0 := by
      refine differentiableAt_pi.mpr fun i => ?_
      by_cases hi : i = 0
      · subst hi
        simp
      · simp [Pi.single_apply, hi]
    have hc0 : (fun t : ℝ => (Pi.single 0 t : Fin 4 → ℝ)) 0 = 0 := by simp
    have h0' : DifferentiableAt ℝ (fun x : Fin 4 → ℝ => |x 0|)
        ((fun t : ℝ => (Pi.single 0 t : Fin 4 → ℝ)) 0) := by
      rw [hc0]; exact h0
    have h1 := DifferentiableAt.comp (0 : ℝ) h0' hc
    have h2 : ((fun x : Fin 4 → ℝ => |x 0|) ∘ (fun t : ℝ => (Pi.single 0 t : Fin 4 → ℝ)))
        = (abs : ℝ → ℝ) := by
      funext t; simp
    rw [h2] at h1
    exact not_differentiableAt_abs_zero h1
  · intro x hx
    have hd : DifferentiableAt ℝ OMA.S_mo_272730.cusp x := by
      refine differentiableAt_pi.mpr fun i => ?_
      by_cases hi : i = 0
      · subst hi
        rw [hcomp0]
        exact (differentiableAt_apply 0 x).abs hx
      · rw [hcompi i hi]
        exact differentiableAt_const _
    refine ⟨hd, ?_⟩
    apply Matrix.det_eq_zero_of_row_eq_zero (i := 1)
    intro j
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr]
    have h := fderiv_apply hd 1
    rw [hcompi 1 (by decide)] at h
    have h3 : fderiv ℝ (fun _ : Fin 4 → ℝ => (0 : ℝ)) x = 0 := by simp
    rw [h3] at h
    have h4 := DFunLike.congr_fun h ((Pi.basisFun ℝ (Fin 4)) j)
    simpa using h4.symm
