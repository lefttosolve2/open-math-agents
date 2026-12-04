import OMAStatements.S_mo_337493
import Mathlib

open scoped ContDiff

 theorem OMA.solution : type_of% @OMA.S_mo_337493.main := by
  intro U curve orientation hU hcurve hne hor
  let v : ℝ × ℝ → ℂ := fun q => fderiv ℝ curve q (1, 0)
  let e₁ : ℝ × ℝ → ℂ := fun q => (‖v q‖)⁻¹ • v q
  let e₂ : ℝ × ℝ → ℂ := fun q => orientation • (Complex.I * e₁ q)
  have hv' : ContDiffOn ℝ ∞ (fderiv ℝ curve) U := by
    exact hcurve.fderiv_of_isOpen hU (by simp)
  have hv : ContDiffOn ℝ ∞ v U := by
    dsimp [v]
    fun_prop
  have hvnorm : ContDiffOn ℝ ∞ (fun q => ‖v q‖) U := by
    exact hv.norm ℝ hne
  have hpos : ∀ q ∈ U, ‖v q‖ ≠ 0 := by
    intro q hq
    exact norm_ne_zero_iff.mpr (hne q hq)
  have he₁ : ContDiffOn ℝ ∞ e₁ U := by
    exact (hvnorm.inv hpos).smul hv
  have he₂ : ContDiffOn ℝ ∞ e₂ U := by
    dsimp [e₂]
    fun_prop
  refine ⟨e₁, e₂, he₁, he₂, ?_, ?_⟩
  · intro q hq
    have hvne : v q ≠ 0 := hne q hq
    have hnorm : ‖v q‖ ≠ 0 := norm_ne_zero_iff.mpr hvne
    have hn : ‖(‖v q‖)⁻¹ • v q‖ = 1 := by
      simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hnorm]
    have hprod : ‖v q‖ • ((‖v q‖)⁻¹ • v q) = v q := by
      rw [smul_smul]
      simp [hnorm]
    have hI : ‖Complex.I * e₁ q‖ = 1 := by
      rw [Complex.norm_mul, Complex.norm_I, one_mul]
      exact hn
    refine ⟨hn, ?_, ?_, hprod, rfl⟩
    · dsimp [e₂]
      have ho : ‖(orientation : ℂ)‖ = 1 := by
        rcases hor with rfl | rfl <;> norm_num
      rw [Complex.norm_mul, ho, hI, mul_one]
    · dsimp [e₂]
      rcases hor with rfl | rfl <;> simp <;> ring
  · intro f₁ f₂ hf
    have h : Set.EqOn f₁ e₁ U := by
      intro q hq
      have ha : ‖v q‖ • f₁ q = v q := (hf q hq).2.2.2.1
      calc
        f₁ q = (‖v q‖)⁻¹ • (‖v q‖ • f₁ q) := by simp [smul_smul, hpos q hq]
        _ = e₁ q := by rw [ha]
    refine ⟨h, fun q hq => ?_⟩
    rw [(hf q hq).2.2.2.2, h hq]
