import OMAStatements.S_mo_52143
open OMA.S_mo_52143
namespace OMAAux_S_mo_52143

theorem main_aux : ∀ (d₁ d₂ c : ℝ), 0 < d₁ → 0 < d₂ →
    let u := fun x y : ℝ => c * (x^2 + y^2 - 1) / (2*(d₁+d₂))
    (∀ x y, HasDerivAt (fun t => u t y) (c*x/(d₁+d₂)) x ∧
            HasDerivAt (fun t => u x t) (c*y/(d₁+d₂)) y) ∧
    (∀ x y, d₁ * (c/(d₁+d₂)) + d₂ * (c/(d₁+d₂)) = c ∧
            HasDerivAt (fun t => c*t/(d₁+d₂)) (c/(d₁+d₂)) x ∧
            HasDerivAt (fun t => c*t/(d₁+d₂)) (c/(d₁+d₂)) y) ∧
    (∀ x y, x^2+y^2=1 → u x y = 0)  := by
  intro d₁ d₂ c h1 h2 u
  have hs : d₁ + d₂ ≠ 0 := by positivity
  refine ⟨fun x y => ⟨?_, ?_⟩, fun x y => ⟨?_, ?_, ?_⟩, fun x y h => ?_⟩
  · have h := ((((hasDerivAt_pow 2 x).add_const (y^2)).sub_const 1).const_mul c).div_const (2*(d₁+d₂))
    simp only [u]
    refine h.congr_deriv ?_
    push_cast; field_simp
  · have h := ((((hasDerivAt_pow 2 y).const_add (x^2)).sub_const 1).const_mul c).div_const (2*(d₁+d₂))
    simp only [u]
    refine h.congr_deriv ?_
    push_cast; field_simp
  · field_simp
  · have h := ((hasDerivAt_id x).const_mul c).div_const (d₁+d₂)
    simpa using h
  · have h := ((hasDerivAt_id y).const_mul c).div_const (d₁+d₂)
    simpa using h
  · simp only [u]
    rw [h]; simp
end OMAAux_S_mo_52143

theorem OMA.solution : type_of% @OMA.S_mo_52143.main := by exact @OMAAux_S_mo_52143.main_aux
