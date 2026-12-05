import OMAStatements.S_mo_237823
import Mathlib

open Complex ComplexConjugate

theorem OMA.aux_conj_diff (h : ℂ → ℂ) (z e : ℂ) (hh : HasDerivAt h e z) :
    DifferentiableAt ℂ (fun w => conj (h w)) z ↔ e = 0 := by
  have hR : HasFDerivAt (𝕜 := ℝ) (fun w => conj (h w))
      ((conjCLE : ℂ →L[ℝ] ℂ).comp
        ((ContinuousLinearMap.toSpanSingleton ℂ e).restrictScalars ℝ)) z :=
    (conjCLE.hasFDerivAt (x := h z)).comp z (hh.hasFDerivAt.restrictScalars ℝ)
  constructor
  · intro hd
    have hC := hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have key := hR.unique hC
    have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) key
    have hI := congrArg (fun L : ℂ →L[ℝ] ℂ => L I) key
    simp at h1 hI
    rw [← h1] at hI
    have h2 : I * conj e = 0 := by linear_combination (-1 / 2 : ℂ) * hI
    have h3 : conj e = 0 := by simpa [I_ne_zero] using h2
    simpa using h3
  · rintro rfl
    refine (hasFDerivAt_of_restrictScalars ℝ hR (f' := (0 : ℂ →L[ℂ] ℂ)) ?_).differentiableAt
    ext
    simp

theorem OMA.solution : type_of% @OMA.S_mo_237823.main := by
  intro f z hz hsz hfz hfsz
  have hzz : star (star z) = z := star_star z
  refine ⟨?_, ?_⟩
  · simp only [hzz]
    field_simp
  · have hh : HasDerivAt (conj ∘ f ∘ conj) (conj (deriv f (star z))) z := by
      have := hsz.hasDerivAt.conj_conj
      simpa using this
    have haux := OMA.aux_conj_diff _ z _ hh
    have hg : DifferentiableAt ℂ (fun w => f (star w)) z ↔ deriv f (star z) = 0 := by
      have e1 : (fun w => conj ((conj ∘ f ∘ conj) w)) = fun w => f (star w) := by
        funext w
        simp
      rw [e1] at haux
      rw [haux]
      simp
    rw [← hg]
    constructor
    · intro hF
      have hFz : f z / f (star z) ≠ 0 := div_ne_zero hfz hfsz
      have hq : DifferentiableAt ℂ (fun w => f w / (f w / f (star w))) z := hz.div hF hFz
      refine hq.congr_of_eventuallyEq ?_
      filter_upwards [hz.continuousAt.eventually_ne hfz] with w hw
      exact (div_div_cancel₀ hw).symm
    · intro hg'
      exact hz.div hg' hfsz
