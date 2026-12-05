import OMAStatements.S_mo_355256
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_355256.main := by
  intro L hL k u v
  have hkL : k * L = Real.pi := by simp only [k]; field_simp
  have hk2 : k * (L/2) = Real.pi / 2 := by rw [← hkL]; ring
  have du : ∀ x, HasDerivAt u (k * Real.cos (k * x)) x := fun x =>
    (((hasDerivAt_id x).const_mul k).sin).congr_deriv (by simp; ring)
  have dv : ∀ x, HasDerivAt v (-(k * Real.sin (k * x))) x := fun x =>
    (((hasDerivAt_id x).const_mul k).cos).congr_deriv (by simp; ring)
  have du2 : ∀ x, HasDerivAt (fun x => k * Real.cos (k * x)) (-(k^2) * Real.sin (k*x)) x := fun x =>
    ((((hasDerivAt_id x).const_mul k).cos).const_mul k).congr_deriv (by simp; ring)
  have dv2 : ∀ x, HasDerivAt (fun x => -(k * Real.sin (k * x))) (-(k^2) * Real.cos (k*x)) x := fun x =>
    ((((hasDerivAt_id x).const_mul k).sin).const_mul k).neg.congr_deriv (by simp; ring)
  have hU : deriv u = fun x => k * Real.cos (k * x) := funext fun x => (du x).deriv
  have hV : deriv v = fun x => -(k * Real.sin (k * x)) := funext fun x => (dv x).deriv
  refine ⟨by simp [u], by simp [u, hkL], by simp [u, hk2], by rw [hV]; simp, by rw [hV]; simp [hkL],
    by simp [v], fun x => by rw [hU]; exact (du2 x).deriv, fun x => by rw [hV]; exact (dv2 x).deriv⟩
