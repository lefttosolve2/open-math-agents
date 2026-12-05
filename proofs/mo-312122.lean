import OMAStatements.S_mo_312122
import Mathlib

/-!
For a test function `u`, the energy with weight `a ≥ m` dominates `m` times the plain Dirichlet
energy (monotonicity of the integral, the integrands being integrable since `‖Du‖²` is continuous
with compact support and `a` is essentially bounded), and the Poincaré hypothesis bounds the plain
energy below by `1 / C`. Hence every element of the set is at least `m / C`, and so is its infimum.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_312122.main := by
  intro d _ a m M C hm hC ha hb hP hne
  refine ⟨div_pos hm hC, ?_⟩
  obtain ⟨u0, hu0⟩ := hne
  unfold OMA.S_mo_312122.bottom
  refine le_csInf ⟨_, u0, hu0, rfl⟩ ?_
  rintro r ⟨u, hu, rfl⟩
  have hcont : Continuous (fun x => ‖fderiv ℝ u x‖ ^ 2) :=
    (hu.1.continuous_fderiv (by simp)).norm.pow 2
  have hcs : HasCompactSupport (fun x => ‖fderiv ℝ u x‖ ^ 2) :=
    (hu.2.1.fderiv (𝕜 := ℝ)).comp_left (g := fun v => ‖v‖ ^ 2) (by simp)
  have hint : Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2)
      (volume.restrict (OMA.S_mo_312122.Ball d)) :=
    (hcont.integrable_of_hasCompactSupport hcs).restrict
  have hint2 : Integrable (fun x => a x * ‖fderiv ℝ u x‖ ^ 2)
      (volume.restrict (OMA.S_mo_312122.Ball d)) := by
    refine Integrable.mono' (hint.const_mul (max |m| |M|))
      (ha.mul hcont.measurable).aestronglyMeasurable ?_
    filter_upwards [hb] with x hx
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖fderiv ℝ u x‖)]
    exact mul_le_mul_of_nonneg_right (abs_le_max_abs_abs hx.1 hx.2) (by positivity)
  have hmono : ∫ x in OMA.S_mo_312122.Ball d, m * ‖fderiv ℝ u x‖ ^ 2 ≤
      ∫ x in OMA.S_mo_312122.Ball d, a x * ‖fderiv ℝ u x‖ ^ 2 := by
    refine integral_mono_ae (hint.const_mul m) hint2 ?_
    filter_upwards [hb] with x hx
    exact mul_le_mul_of_nonneg_right hx.1 (by positivity)
  rw [integral_const_mul] at hmono
  have hE := hP u hu
  unfold OMA.S_mo_312122.energy at hE ⊢
  simp only [one_mul] at hE
  have h1 : 1 / C ≤ ∫ x in OMA.S_mo_312122.Ball d, ‖fderiv ℝ u x‖ ^ 2 := by
    rw [div_le_iff₀ hC]
    linarith
  calc m / C = m * (1 / C) := by ring
    _ ≤ m * ∫ x in OMA.S_mo_312122.Ball d, ‖fderiv ℝ u x‖ ^ 2 :=
      mul_le_mul_of_nonneg_left h1 hm.le
    _ ≤ _ := hmono
