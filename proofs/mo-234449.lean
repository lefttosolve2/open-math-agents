import OMAStatements.S_mo_234449
open OMA.S_mo_234449
namespace OMAAux_S_mo_234449

theorem main_aux : ∀ t : ℝ, 0 < t → t < 1 →
    let v₁ := (1 / (2 * t)) ^ 2
    let v₂ := (Real.sqrt ((1 - t) / t)) ^ 2
    let v₃ := (2 * (1 - t)) ^ 2
    t = (1 + t - Real.sqrt (t * t) * Real.sqrt v₁) /
        (1 + Real.sqrt (t / t) * Real.sqrt v₁) ∧
    t = (2 - t - Real.sqrt ((1 - t) * t) * Real.sqrt v₂) /
        (1 + Real.sqrt ((1 - t) / t) * Real.sqrt v₂) ∧
    t = (2 - t - Real.sqrt ((1 - t) * (1 - t)) * Real.sqrt v₃) /
        (1 + Real.sqrt ((1 - t) / (1 - t)) * Real.sqrt v₃)  := by
  intro t h0 h1 v₁ v₂ v₃
  have hs : (0:ℝ) < 1 - t := by linarith
  have e1 : Real.sqrt v₁ = 1 / (2*t) := Real.sqrt_sq (by positivity)
  have e2 : Real.sqrt v₂ = Real.sqrt ((1 - t) / t) := Real.sqrt_sq (Real.sqrt_nonneg _)
  have e3 : Real.sqrt v₃ = 2 * (1-t) := Real.sqrt_sq (by positivity)
  have f1 : Real.sqrt (t*t) = t := Real.sqrt_mul_self h0.le
  have f2 : Real.sqrt (t/t) = 1 := by rw [div_self h0.ne', Real.sqrt_one]
  have f3 : Real.sqrt ((1-t)*(1-t)) = 1-t := Real.sqrt_mul_self hs.le
  have f4 : Real.sqrt ((1-t)/(1-t)) = 1 := by rw [div_self hs.ne', Real.sqrt_one]
  have g1 : Real.sqrt ((1-t)*t) * Real.sqrt ((1-t)/t) = 1 - t := by
    rw [← Real.sqrt_mul (by positivity)]
    have : (1-t)*t * ((1-t)/t) = (1-t)*(1-t) := by field_simp
    rw [this, f3]
  have g2 : Real.sqrt ((1-t)/t) * Real.sqrt ((1-t)/t) = (1-t)/t :=
    Real.mul_self_sqrt (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, f1, f2]
    have : (0:ℝ) < 1 + 1 * (1 / (2*t)) := by positivity
    rw [eq_div_iff this.ne']
    field_simp
    ring
  · rw [e2, g1, g2]
    have : (0:ℝ) < 1 + (1-t)/t := by positivity
    rw [eq_div_iff this.ne']
    field_simp
    ring
  · rw [e3, f3, f4]
    have : (0:ℝ) < 1 + 1 * (2*(1-t)) := by positivity
    rw [eq_div_iff this.ne']
    ring
end OMAAux_S_mo_234449

theorem OMA.solution : type_of% @OMA.S_mo_234449.main := by exact @OMAAux_S_mo_234449.main_aux
