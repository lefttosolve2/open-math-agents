import OMAStatements.S_mo_52143
import Mathlib

-- Explicit quadratic solution: differentiate termwise and simplify.
theorem OMA.solution : type_of% @OMA.S_mo_52143.main := by
  intro d₁ d₂ c h1 h2 u
  have hd : d₁ + d₂ ≠ 0 := by positivity
  have hlin : ∀ x : ℝ, HasDerivAt (fun t => c * t / (d₁ + d₂)) (c / (d₁ + d₂)) x := by
    intro x
    have h := ((hasDerivAt_id x).const_mul c).div_const (d₁ + d₂)
    simpa using h
  refine ⟨fun x y => ⟨?_, ?_⟩, fun x y => ⟨by field_simp, hlin x, hlin y⟩, fun x y hxy => ?_⟩
  · have h := ((((hasDerivAt_id x).pow 2).add_const (y ^ 2)).sub_const 1).const_mul c
      |>.div_const (2 * (d₁ + d₂))
    have h' : HasDerivAt (fun t => u t y) _ x := h
    refine h'.congr_deriv ?_
    simp only [id, Nat.cast_ofNat, pow_one, mul_one]
    field_simp
    try ring
  · have h := ((((hasDerivAt_id y).pow 2).const_add (x ^ 2)).sub_const 1).const_mul c
      |>.div_const (2 * (d₁ + d₂))
    have h' : HasDerivAt (fun t => u x t) _ y := h
    refine h'.congr_deriv ?_
    simp only [id, Nat.cast_ofNat, pow_one, mul_one]
    field_simp
    try ring
  · show c * (x ^ 2 + y ^ 2 - 1) / (2 * (d₁ + d₂)) = 0
    rw [hxy]; simp
