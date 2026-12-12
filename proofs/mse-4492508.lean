import OMAStatements.S_mse_4492508
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4492508.main := by
  intro G H _ _ φ
  constructor
  · intro h x y
    rw [MonoidHom.mem_ker]
    simp only [map_mul, map_inv]
    rw [h (φ x) (MonoidHom.mem_range.mpr ⟨x, rfl⟩) (φ y) (MonoidHom.mem_range.mpr ⟨y, rfl⟩)]
    group
  · intro h a ha b hb
    obtain ⟨x, rfl⟩ := MonoidHom.mem_range.mp ha
    obtain ⟨y, rfl⟩ := MonoidHom.mem_range.mp hb
    have e := h x y
    rw [MonoidHom.mem_ker] at e
    simp only [map_mul, map_inv] at e
    calc φ x * φ y = (φ x * φ y * (φ x)⁻¹ * (φ y)⁻¹) * (φ y * φ x) := by group
      _ = φ y * φ x := by rw [e, one_mul]
