import OMAStatements.S_mo_237823

open OMA.S_mo_237823

namespace OMA.P_mo_237823

open Complex

/-- real derivative of `w ↦ f (star w)` -/
theorem hasFDerivAt_comp_star (f : ℂ → ℂ) (z : ℂ) (hf : DifferentiableAt ℂ f (star z)) :
    HasFDerivAt (fun w => f (star w))
      (((ContinuousLinearMap.toSpanSingleton ℂ (deriv f (star z))).restrictScalars ℝ).comp
        (conjCLE : ℂ →L[ℝ] ℂ)) z := by
  have h1 : HasFDerivAt f ((ContinuousLinearMap.toSpanSingleton ℂ (deriv f (star z))).restrictScalars ℝ)
      (star z) := hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have h2 : HasFDerivAt (fun w : ℂ => star w) (conjCLE : ℂ →L[ℝ] ℂ) z :=
    conjCLE.hasFDerivAt
  exact HasFDerivAt.comp z h1 h2

theorem g_diff_iff (f : ℂ → ℂ) (z : ℂ) (hf : DifferentiableAt ℂ f (star z)) :
    DifferentiableAt ℂ (fun w => f (star w)) z ↔ deriv f (star z) = 0 := by
  have h := hasFDerivAt_comp_star f z hf
  constructor
  · intro hd
    have h3 : HasFDerivAt (fun w => f (star w))
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (fun w => f (star w)) z)).restrictScalars ℝ) z :=
      hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have huniq := h.unique h3
    have e1 := DFunLike.congr_fun huniq 1
    have e2 := DFunLike.congr_fun huniq I
    simp at e1 e2
    -- e1 : c = d ; e2 : relation at I
    rw [← e1] at e2
    have e2' : -(I * deriv f (star z)) = I * deriv f (star z) := e2
    have h2 : I * deriv f (star z) = 0 := by
      linear_combination (-1/2 : ℂ) * e2'
    simpa [I_ne_zero] using h2
  · intro hc
    rw [hc] at h
    have h0 : HasFDerivAt (fun w => f (star w)) (0 : ℂ →L[ℝ] ℂ) z := by
      convert h using 1
      ext <;> simp
    have h1 : HasFDerivAt (fun w => f (star w)) (0 : ℂ →L[ℂ] ℂ) z := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero] at h0 ⊢
      simpa using h0
    exact h1.differentiableAt

end OMA.P_mo_237823

theorem OMA.solution : type_of% @OMA.S_mo_237823.main := by
  intro f z hfz hfs hz hs F
  have hss : star (star z) = z := star_star z
  refine ⟨?_, ?_⟩
  · show f z / f (star z) * (f (star z) / f (star (star z))) = 1
    rw [hss]
    field_simp
  · rw [← OMA.P_mo_237823.g_diff_iff f z hfs]
    have hgc : ContinuousAt (fun w => f (star w)) z :=
      (OMA.P_mo_237823.hasFDerivAt_comp_star f z hfs).continuousAt
    constructor
    · intro hF
      have hFz : F z ≠ 0 := div_ne_zero hz hs
      have hq : DifferentiableAt ℂ (fun w => f w / F w) z := hfz.div hF hFz
      refine hq.congr_of_eventuallyEq ?_
      have ev1 : ∀ᶠ w in nhds z, f w ≠ 0 := hfz.continuousAt.eventually_ne hz
      have ev2 : ∀ᶠ w in nhds z, f (star w) ≠ 0 := hgc.eventually_ne hs
      filter_upwards [ev1, ev2] with w h1 h2
      show f (star w) = f w / (f w / f (star w))
      field_simp
    · intro hg
      exact hfz.div hg hs
