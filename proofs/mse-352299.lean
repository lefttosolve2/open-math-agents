import OMAStatements.S_mse_352299
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_352299.main := by
  intro G _ hZ φ hφ
  have key : ∀ g y : G, φ (g * y * g⁻¹) = g * φ y * g⁻¹ := by
    intro g y
    have h := congrArg (fun ψ : MulAut G => ψ y) (hφ (MulAut.conj g))
    simpa [MulAut.mul_apply, MulAut.conj_apply] using h
  have hc : ∀ g z : G, (g⁻¹ * φ g) * z = z * (g⁻¹ * φ g) := by
    intro g z
    obtain ⟨y, rfl⟩ := φ.surjective z
    have h1 := key g y
    rw [map_mul, map_mul, map_inv] at h1
    calc g⁻¹ * φ g * φ y = g⁻¹ * (φ g * φ y * (φ g)⁻¹) * φ g := by group
      _ = g⁻¹ * (g * φ y * g⁻¹) * φ g := by rw [h1]
      _ = φ y * (g⁻¹ * φ g) := by group
  ext x
  have h2 := hZ _ (hc x)
  rw [inv_mul_eq_one] at h2
  rw [MulAut.one_apply]
  exact h2.symm
