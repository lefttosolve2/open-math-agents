import OMAStatements.S_mo_52143
import Mathlib

open OMA.S_mo_52143 in
theorem OMA.solution : type_of% @OMA.S_mo_52143.main := by
  intro d₁ d₂ c h1 h2 u
  have hne : d₁ + d₂ ≠ 0 := by positivity
  have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => c * t / (d₁ + d₂)) (c / (d₁ + d₂)) x := by
    intro x
    simpa using ((hasDerivAt_id x).const_mul c).div_const (d₁ + d₂)
  refine ⟨fun x y => ⟨?_, ?_⟩, fun x y => ⟨?_, hd x, hd y⟩, fun x y hxy => ?_⟩
  · have h := ((((hasDerivAt_id x).pow 2).add_const (y ^ 2)).sub_const 1).const_mul c
    have h2' := h.div_const (2 * (d₁ + d₂))
    refine h2'.congr_deriv ?_
    field_simp
    simp
  · have h := (((((hasDerivAt_id y).pow 2).const_add (x ^ 2))).sub_const 1).const_mul c
    have h2' := h.div_const (2 * (d₁ + d₂))
    refine h2'.congr_deriv ?_
    field_simp
    simp
  · field_simp
  · simp only [u]
    rw [hxy]; simp
