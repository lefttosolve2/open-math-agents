import OMAStatements.S_mo_402483

namespace OMA.P_mo_402483

open OMA.S_mo_402483

theorem solution : ∀ (f g : ℝ → ℝ) (x b : ℝ), 0 < f x →
    HasDerivAt f (g x) x → HasDerivAt g b x →
    HasDerivAt (fun t => (f t)⁻¹) (-(g x)/(f x)^2) x ∧
    HasDerivAt (fun t => -(g t)/(f t)^2) ((2*(g x)^2-f x*b)/(f x)^3) x ∧
    (f x*b ≤ 2*(g x)^2 ↔ 0 ≤ (2*(g x)^2-f x*b)/(f x)^3) := by
  intro f g x b hfx hf hg
  have hne : f x ≠ 0 := hfx.ne'
  refine ⟨?_, ?_, ?_⟩
  · exact hf.inv hne
  · have hnum : HasDerivAt (fun t => -g t) (-b) x := hg.neg
    have hden : HasDerivAt (fun t => (f t) ^ 2) (2 * f x ^ (2 - 1) * g x) x := hf.pow 2
    have hdiv := hnum.div hden (pow_ne_zero 2 hne)
    refine hdiv.congr_deriv ?_
    field_simp [hne]
    ring
  · have hpos3 : 0 < (f x) ^ 3 := pow_pos hfx 3
    rw [div_nonneg_iff]
    constructor
    · intro hle
      exact Or.inl ⟨by linarith, hpos3.le⟩
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · linarith
      · linarith

end OMA.P_mo_402483

theorem OMA.solution : type_of% @OMA.S_mo_402483.main := OMA.P_mo_402483.solution
