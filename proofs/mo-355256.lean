import OMAStatements.S_mo_355256
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_355256.main := by
  intro L hL
  have hL0 : L ≠ 0 := hL.ne'
  have hdv : ∀ c : ℝ, deriv (fun x : ℝ => Real.cos (c * x)) = fun x => -(Real.sin (c * x) * c) := by
    intro c; funext x
    have := ((hasDerivAt_id x).const_mul c).cos
    simpa using this.deriv
  have hdu : ∀ c : ℝ, deriv (fun x : ℝ => Real.sin (c * x)) = fun x => Real.cos (c * x) * c := by
    intro c; funext x
    have := ((hasDerivAt_id x).const_mul c).sin
    simpa using this.deriv
  have hk : Real.pi / L * L = Real.pi := by field_simp
  have hk2 : Real.pi / L * (L / 2) = Real.pi / 2 := by field_simp
  simp only
  refine ⟨by simp, by rw [hk, Real.sin_pi], by rw [hk2, Real.sin_pi_div_two], ?_, ?_, by simp, ?_, ?_⟩
  · rw [hdv]; simp
  · rw [hdv]; simp [hk]
  · intro x
    rw [hdu]
    have : deriv (fun x : ℝ => Real.cos (Real.pi / L * x) * (Real.pi / L)) x
        = -(Real.sin (Real.pi / L * x) * (Real.pi / L)) * (Real.pi / L) := by
      have := (((hasDerivAt_id x).const_mul (Real.pi / L)).cos).mul_const (Real.pi / L)
      simpa using this.deriv
    rw [this]; ring
  · intro x
    rw [hdv]
    have : deriv (fun x : ℝ => -(Real.sin (Real.pi / L * x) * (Real.pi / L))) x
        = -(Real.cos (Real.pi / L * x) * (Real.pi / L) * (Real.pi / L)) := by
      have := ((((hasDerivAt_id x).const_mul (Real.pi / L)).sin).mul_const (Real.pi / L)).neg
      simpa using this.deriv
    rw [this]; ring
