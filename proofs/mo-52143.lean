import OMAStatements.S_mo_52143
import Mathlib

/- Direct differentiation of the quadratic `u` and of the linear first derivatives. -/
theorem OMA.solution : type_of% @OMA.S_mo_52143.main := by
  intro d₁ d₂ c h1 h2 u
  have hd : d₁ + d₂ ≠ 0 := by positivity
  have key : ∀ x : ℝ, HasDerivAt (fun t => c * t / (d₁ + d₂)) (c / (d₁ + d₂)) x := by
    intro x
    have h := ((hasDerivAt_id x).const_mul c).div_const (d₁ + d₂)
    simpa using h
  have key2 : ∀ k x : ℝ,
      HasDerivAt (fun t => c * (t ^ 2 + k) / (2 * (d₁ + d₂))) (c * x / (d₁ + d₂)) x := by
    intro k x
    have h := (((hasDerivAt_pow 2 x).add_const k).const_mul c).div_const (2 * (d₁ + d₂))
    refine h.congr_deriv ?_
    norm_num <;> field_simp <;> ring
  refine ⟨fun x y => ⟨?_, ?_⟩, fun x y => ⟨by field_simp, key x, key y⟩, fun x y h => ?_⟩
  · have e : (fun t => u t y) = fun t => c * (t ^ 2 + (y ^ 2 - 1)) / (2 * (d₁ + d₂)) := by
      funext t
      simp only [u]
      ring
    rw [e]
    exact key2 (y ^ 2 - 1) x
  · have e : (fun t => u x t) = fun t => c * (t ^ 2 + (x ^ 2 - 1)) / (2 * (d₁ + d₂)) := by
      funext t
      simp only [u]
      ring
    rw [e]
    exact key2 (x ^ 2 - 1) y
  · simp only [u]
    rw [h]
    simp
