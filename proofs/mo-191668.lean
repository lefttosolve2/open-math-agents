import OMAStatements.S_mo_191668
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_191668.main := by
  intro G _ _ hleft hright hG
  constructor
  · rw [isometry_iff_dist_eq]
    intro x y
    change dist x⁻¹ y⁻¹ = dist x y
    calc
      dist x⁻¹ y⁻¹ = dist (x⁻¹ * y) 1 := by
        rw [← hright x⁻¹ y⁻¹ y]
        simp
      _ = dist y x := by
        rw [← hleft x (x⁻¹ * y) 1]
        simp
      _ = dist x y := dist_comm _ _
  · rintro ⟨a, b, h⟩
    have hab : a * b = 1 := by
      simpa using (h 1).symm
    have hb : b = a⁻¹ := by
      rw [← one_mul b, ← inv_mul_cancel a, mul_assoc, hab, mul_one]
    have hconj : ∀ x : G, x⁻¹ = a * x * a⁻¹ := by
      intro x
      simpa [hb] using h x
    rcases hG with ⟨x, y, hxy⟩
    have h3 : (x * y)⁻¹ = x⁻¹ * y⁻¹ := by
      calc
        (x * y)⁻¹ = a * (x * y) * a⁻¹ := hconj (x * y)
        _ = (a * x * a⁻¹) * (a * y * a⁻¹) := by group
        _ = x⁻¹ * y⁻¹ := by rw [← hconj x, ← hconj y]
    have h1 : (x * y)⁻¹ = y⁻¹ * x⁻¹ := by simp
    have hcomm_inv : y⁻¹ * x⁻¹ = x⁻¹ * y⁻¹ := by
      rw [← h1, h3]
    have hxy' : x * y = y * x := by
      calc
        x * y = (y⁻¹ * x⁻¹)⁻¹ := by simp
        _ = (x⁻¹ * y⁻¹)⁻¹ := congrArg (fun z : G => z⁻¹) hcomm_inv
        _ = y * x := by simp
    exact hxy hxy'
