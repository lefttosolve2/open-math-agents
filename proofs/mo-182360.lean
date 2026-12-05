import OMAStatements.S_mo_182360
open OMA.S_mo_182360
namespace OMAAux_S_mo_182360

theorem main_aux : ∀ a b c d k : ℝ, 0 < k → a^2+b^2+c^2+d^2 = 1 →
    (a*(-b)+b*a+c*(-k*d)+d*(k*c) = 0) ∧
    (-b ≠ 0 ∨ a ≠ 0 ∨ -k*d ≠ 0 ∨ k*c ≠ 0) ∧
    ∀ t : ℝ,
      (a*Real.cos t-b*Real.sin t)^2 + (a*Real.sin t+b*Real.cos t)^2 = a^2+b^2 ∧
      (c*Real.cos (k*t)-d*Real.sin (k*t))^2 + (c*Real.sin (k*t)+d*Real.cos (k*t))^2 = c^2+d^2  := by
  intro a b c d k hk h
  refine ⟨by ring, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    have hb : b = 0 := by linarith
    have hd : d = 0 := by
      rcases mul_eq_zero.mp h3 with h | h
      · linarith
      · exact h
    have hcz : c = 0 := by
      rcases mul_eq_zero.mp h4 with h | h
      · linarith
      · exact h
    rw [hb, hd, hcz, h2] at h
    norm_num at h
  · intro t
    constructor
    · linear_combination (a^2+b^2) * Real.sin_sq_add_cos_sq t
    · linear_combination (c^2+d^2) * Real.sin_sq_add_cos_sq (k*t)
end OMAAux_S_mo_182360

theorem OMA.solution : type_of% @OMA.S_mo_182360.main := by exact @OMAAux_S_mo_182360.main_aux
