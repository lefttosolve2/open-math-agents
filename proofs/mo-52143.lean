import OMAStatements.S_mo_52143
import Mathlib

namespace OMA.P_mo_52143

theorem solution : ∀ (d₁ d₂ c : ℝ), 0 < d₁ → 0 < d₂ →
    let u := fun x y : ℝ => c * (x^2 + y^2 - 1) / (2*(d₁+d₂))
    (∀ x y, HasDerivAt (fun t => u t y) (c*x/(d₁+d₂)) x ∧
            HasDerivAt (fun t => u x t) (c*y/(d₁+d₂)) y) ∧
    (∀ x y, d₁ * (c/(d₁+d₂)) + d₂ * (c/(d₁+d₂)) = c ∧
            HasDerivAt (fun t => c*t/(d₁+d₂)) (c/(d₁+d₂)) x ∧
            HasDerivAt (fun t => c*t/(d₁+d₂)) (c/(d₁+d₂)) y) ∧
    (∀ x y, x^2+y^2=1 → u x y = 0) := by
  intro d₁ d₂ c hd₁ hd₂ u
  have hden : d₁ + d₂ ≠ 0 := ne_of_gt (add_pos hd₁ hd₂)
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    constructor
    · have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2 - 1) (2 * x) x := by
        simpa using ((hasDerivAt_pow 2 x).add_const (y ^ 2)).sub_const 1
      have h2 := (h1.const_mul c).div_const (2 * (d₁ + d₂))
      have hval : c * (2 * x) / (2 * (d₁ + d₂)) = c * x / (d₁ + d₂) := by
        field_simp [hden]
      rwa [hval] at h2
    · have h1 : HasDerivAt (fun t : ℝ => x ^ 2 + t ^ 2 - 1) (2 * y) y := by
        simpa using ((hasDerivAt_pow 2 y).const_add (x ^ 2)).sub_const 1
      have h2 := (h1.const_mul c).div_const (2 * (d₁ + d₂))
      have hval : c * (2 * y) / (2 * (d₁ + d₂)) = c * y / (d₁ + d₂) := by
        field_simp [hden]
      rwa [hval] at h2
  · intro x y
    refine ⟨by field_simp [hden], ?_, ?_⟩
    · simpa using ((hasDerivAt_id x).const_mul c).div_const (d₁ + d₂)
    · simpa using ((hasDerivAt_id y).const_mul c).div_const (d₁ + d₂)
  · intro x y hxy
    dsimp only [u]
    rw [hxy, sub_self, mul_zero, zero_div]

end OMA.P_mo_52143

theorem OMA.solution : type_of% @OMA.S_mo_52143.main :=
  OMA.P_mo_52143.solution
