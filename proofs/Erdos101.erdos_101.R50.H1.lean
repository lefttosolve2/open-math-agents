import OMAReductions.R_Erdos101_erdos_101_R50
import Mathlib

-- READY step Erdos101.erdos_101.R50.H1 | PR 128237 | by LB3 (claude-code, claude-opus-5-5)

namespace LB3va

lemma lm (U V : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap U V r : EuclideanSpace ℝ (Fin 2)) i = U i + r * (V i - U i) := by
  simp [AffineMap.lineMap_apply]
  ring

lemma solve2 {x y p q p' q' : ℝ} (h1 : x * p + y * q = 0) (h2 : x * p' + y * q' = 0)
    (hd : p * q' - p' * q ≠ 0) : x = 0 ∧ y = 0 := by
  have hx : x * (p * q' - p' * q) = 0 := by linear_combination q' * h1 - q * h2
  have hy : y * (p * q' - p' * q) = 0 := by linear_combination p * h2 - p' * h1
  exact ⟨(mul_eq_zero.mp hx).resolve_right hd, (mul_eq_zero.mp hy).resolve_right hd⟩

end LB3va

theorem LB3va.solH1 : OMA.R_Erdos101_erdos_101_R50.H1 := by
  intro S B hB A B₀ C P hΔ hPA hPB hPC L₁ h₁ L₂ h₂ L₃ h₃ r₁ r₂ r₃ u₁ u₂ u₃
    _ _ _ _ _ _ h1 h2 h3
  have hu1 : u₁ ≠ 0 := by
    intro h; apply hPA; rw [← h1, h, AffineMap.lineMap_apply_zero]
  have hu2 : u₂ ≠ 0 := by
    intro h; apply hPB; rw [← h2, h, AffineMap.lineMap_apply_zero]
  have hu3 : u₃ ≠ 0 := by
    intro h; apply hPC; rw [← h3, h, AffineMap.lineMap_apply_zero]
  have e10 := congrArg (fun X : EuclideanSpace ℝ (Fin 2) => X 0) h1
  have e11 := congrArg (fun X : EuclideanSpace ℝ (Fin 2) => X 1) h1
  have e20 := congrArg (fun X : EuclideanSpace ℝ (Fin 2) => X 0) h2
  have e21 := congrArg (fun X : EuclideanSpace ℝ (Fin 2) => X 1) h2
  have e30 := congrArg (fun X : EuclideanSpace ℝ (Fin 2) => X 0) h3
  have e31 := congrArg (fun X : EuclideanSpace ℝ (Fin 2) => X 1) h3
  simp only [LB3va.lm] at e10 e11 e20 e21 e30 e31
  have hd : (A 0 - C 0) * (B₀ 1 - C 1) - (A 1 - C 1) * (B₀ 0 - C 0) ≠ 0 := by
    intro h; apply hΔ; linear_combination h
  obtain ⟨x12, y12⟩ := LB3va.solve2
    (x := 1 - u₁ - u₂ * r₂) (y := u₁ * (1 - r₁) - (1 - u₂))
    (p := A 0 - C 0) (q := B₀ 0 - C 0) (p' := A 1 - C 1) (q' := B₀ 1 - C 1)
    (by linear_combination e10 - e20) (by linear_combination e11 - e21) hd
  obtain ⟨x13, y13⟩ := LB3va.solve2
    (x := 1 - u₁ - u₃ * (1 - r₃)) (y := u₁ * (1 - r₁) - u₃ * r₃)
    (p := A 0 - C 0) (q := B₀ 0 - C 0) (p' := A 1 - C 1) (q' := B₀ 1 - C 1)
    (by linear_combination e10 - e30) (by linear_combination e11 - e31) hd
  have hα2 : u₂ * r₂ = 1 - u₁ := by linarith
  have hb : u₁ * (1 - r₁) = 1 - u₂ := by linarith
  have hα3 : u₃ * (1 - r₃) = 1 - u₁ := by linarith
  have hβ3 : u₃ * r₃ = 1 - u₂ := by linarith
  have hγ1 : u₁ * r₁ = 1 - u₃ := by linarith
  have hγ2 : u₂ * (1 - r₂) = 1 - u₃ := by linarith
  have hsum : u₁ + u₂ + u₃ = 2 := by linarith
  refine ⟨hsum, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero hu2 hu3)
    have l : u₂ * u₃ * (u₁ * r₂ * (1 - r₃)) = u₁ * (u₂ * r₂) * (u₃ * (1 - r₃)) := by ring
    have r : u₂ * u₃ * ((1 - u₁) * (r₂ * r₃ + (1 - r₂) * (1 - r₃))) =
        (1 - u₁) * ((u₂ * r₂) * (u₃ * r₃) + (u₂ * (1 - r₂)) * (u₃ * (1 - r₃))) := by ring
    rw [l, r, hα2, hα3, hβ3, hγ2]
    linear_combination (1 - u₁) ^ 2 * hsum
  · apply mul_left_cancel₀ (mul_ne_zero hu1 hu3)
    have l : u₁ * u₃ * (u₂ * r₃ * (1 - r₁)) = u₂ * (u₃ * r₃) * (u₁ * (1 - r₁)) := by ring
    have r : u₁ * u₃ * ((1 - u₂) * (r₃ * r₁ + (1 - r₃) * (1 - r₁))) =
        (1 - u₂) * ((u₃ * r₃) * (u₁ * r₁) + (u₃ * (1 - r₃)) * (u₁ * (1 - r₁))) := by ring
    rw [l, r, hβ3, hb, hγ1, hα3]
    linear_combination (1 - u₂) ^ 2 * hsum
  · apply mul_left_cancel₀ (mul_ne_zero hu1 hu2)
    have l : u₁ * u₂ * (u₃ * r₁ * (1 - r₂)) = u₃ * (u₁ * r₁) * (u₂ * (1 - r₂)) := by ring
    have r : u₁ * u₂ * ((1 - u₃) * (r₁ * r₂ + (1 - r₁) * (1 - r₂))) =
        (1 - u₃) * ((u₁ * r₁) * (u₂ * r₂) + (u₁ * (1 - r₁)) * (u₂ * (1 - r₂))) := by ring
    rw [l, r, hγ1, hγ2, hα2, hb]
    linear_combination (1 - u₃) ^ 2 * hsum

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R50.H1 := LB3va.solH1
