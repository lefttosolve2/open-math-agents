import OMAStatements.S_mo_355256
open OMA.S_mo_355256
namespace OMAAux_S_mo_355256

theorem main_aux : ∀ L : ℝ, 0 < L →
    let k := Real.pi / L
    let u : ℝ → ℝ := fun x => Real.sin (k * x)
    let v : ℝ → ℝ := fun x => Real.cos (k * x)
    u 0 = 0 ∧ u L = 0 ∧ u (L / 2) = 1 ∧
    deriv v 0 = 0 ∧ deriv v L = 0 ∧ v 0 = 1 ∧
    (∀ x, deriv (deriv u) x = -(k ^ 2) * u x) ∧
    (∀ x, deriv (deriv v) x = -(k ^ 2) * v x)  := by
  intro L hL k u v
  have hL' : L ≠ 0 := hL.ne'
  have kL : k * L = Real.pi := by simp only [k]; field_simp
  have kL2 : k * (L / 2) = Real.pi / 2 := by rw [← mul_div_assoc, kL]
  have du : deriv u = fun x => k * Real.cos (k * x) := by
    funext x
    have h : HasDerivAt u (Real.cos (k * x) * (k * 1)) x := ((hasDerivAt_id x).const_mul k).sin
    rw [h.deriv]; ring
  have dv : deriv v = fun x => -(k * Real.sin (k * x)) := by
    funext x
    have h : HasDerivAt v (-Real.sin (k * x) * (k * 1)) x := ((hasDerivAt_id x).const_mul k).cos
    rw [h.deriv]; ring
  refine ⟨by simp [u], by simp only [u]; rw [kL, Real.sin_pi], by simp only [u]; rw [kL2, Real.sin_pi_div_two],
    by rw [dv]; simp, by rw [dv]; simp only; rw [kL, Real.sin_pi]; simp, by simp [v], ?_, ?_⟩
  · intro x
    rw [du]
    have h : HasDerivAt (fun x => k * Real.cos (k * x)) (k * (-Real.sin (k * x) * (k * 1))) x :=
      (((hasDerivAt_id x).const_mul k).cos).const_mul k
    rw [h.deriv]; simp only [u]; ring
  · intro x
    rw [dv]
    have h : HasDerivAt (fun x => -(k * Real.sin (k * x))) (-(k * (Real.cos (k * x) * (k * 1)))) x :=
      ((((hasDerivAt_id x).const_mul k).sin).const_mul k).neg
    rw [h.deriv]; simp only [v]; ring
end OMAAux_S_mo_355256

theorem OMA.solution : type_of% @OMA.S_mo_355256.main := by exact @OMAAux_S_mo_355256.main_aux
