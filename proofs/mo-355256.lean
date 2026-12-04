import OMAStatements.S_mo_355256
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_355256.main := by
  intro L hL k u v
  have hL0 : L ≠ 0 := ne_of_gt hL
  have hkL : k * L = Real.pi := by
    show Real.pi / L * L = Real.pi
    field_simp
  have hkL2 : k * (L / 2) = Real.pi / 2 := by
    show Real.pi / L * (L / 2) = Real.pi / 2
    field_simp
  have hlin : ∀ x : ℝ, HasDerivAt (fun y : ℝ => k * y) k x := by
    intro x
    simpa using (hasDerivAt_id x).const_mul k
  have hu : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Real.sin (k * y)) (k * Real.cos (k * x)) x := by
    intro x
    exact (hlin x).sin.congr_deriv (by ring)
  have hv : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Real.cos (k * y)) (-k * Real.sin (k * x)) x := by
    intro x
    exact (hlin x).cos.congr_deriv (by ring)
  have hdu : deriv u = fun x : ℝ => k * Real.cos (k * x) := by
    funext x
    exact (hu x).deriv
  have hdv : deriv v = fun x : ℝ => -k * Real.sin (k * x) := by
    funext x
    exact (hv x).deriv
  have hu2 : ∀ x : ℝ, HasDerivAt (fun y : ℝ => k * Real.cos (k * y))
      (-(k ^ 2) * Real.sin (k * x)) x := by
    intro x
    exact ((hv x).const_mul k).congr_deriv (by ring)
  have hv2 : ∀ x : ℝ, HasDerivAt (fun y : ℝ => -k * Real.sin (k * y))
      (-(k ^ 2) * Real.cos (k * x)) x := by
    intro x
    exact ((hu x).const_mul (-k)).congr_deriv (by ring)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Real.sin (k * 0) = 0
    rw [mul_zero, Real.sin_zero]
  · show Real.sin (k * L) = 0
    rw [hkL, Real.sin_pi]
  · show Real.sin (k * (L / 2)) = 1
    rw [hkL2, Real.sin_pi_div_two]
  · rw [hdv]
    show -k * Real.sin (k * 0) = 0
    rw [mul_zero, Real.sin_zero, mul_zero]
  · rw [hdv]
    show -k * Real.sin (k * L) = 0
    rw [hkL, Real.sin_pi, mul_zero]
  · show Real.cos (k * 0) = 1
    rw [mul_zero, Real.cos_zero]
  · intro x
    rw [hdu]
    exact (hu2 x).deriv
  · intro x
    rw [hdv]
    exact (hv2 x).deriv
