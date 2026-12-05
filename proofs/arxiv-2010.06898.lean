import OMAStatements.S_arxiv_2010_06898
import Mathlib

/-!
The fixed point equation is equivalent to the quadratic c x^2 + (d - a) x - b = 0 (the
determinant condition rules out a vanishing denominator), and
(2 c x + (d - a))^2 - D = 4 c (c x^2 + (d - a) x - b) with D the discriminant, so the
quadratic factors through the two roots (2 c x - (a - d) - s) (2 c x - (a - d) + s), s = sqrt D.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_06898.main := by
  intro a b c d hdet hc hD x
  obtain ⟨s, hs_def⟩ : ∃ s, s = Real.sqrt ((d - a) ^ 2 + 4 * b * c) := ⟨_, rfl⟩
  rw [← hs_def]
  have hs : s * s = (d - a) ^ 2 + 4 * b * c := by
    rw [hs_def]
    exact Real.mul_self_sqrt hD.le
  have h2c : 2 * c ≠ 0 := mul_ne_zero two_ne_zero hc
  have quad : (c * x + d ≠ 0 ∧ (a * x + b) / (c * x + d) = x) ↔
      c * x ^ 2 + (d - a) * x - b = 0 := by
    constructor
    · rintro ⟨hne, h⟩
      rw [div_eq_iff hne] at h
      linear_combination -h
    · intro hq
      have hne : c * x + d ≠ 0 := by
        intro h0
        have h10 : (1 : ℝ) = 0 := by
          linear_combination -hdet + (a - c * x) * h0 + c * hq
        exact one_ne_zero h10
      refine ⟨hne, ?_⟩
      rw [div_eq_iff hne]
      linear_combination -hq
  rw [quad, eq_div_iff h2c, eq_div_iff h2c]
  constructor
  · intro hq
    have hp : (x * (2 * c) - (a - d + s)) * (x * (2 * c) - (a - d - s)) = 0 := by
      linear_combination (4 * c) * hq - hs
    rcases mul_eq_zero.mp hp with h | h
    · left
      linear_combination h
    · right
      linear_combination h
  · rintro (h | h)
    · have hp : (4 * c) * (c * x ^ 2 + (d - a) * x - b) = 0 := by
        linear_combination (x * (2 * c) - (a - d - s)) * h + hs
      exact (mul_eq_zero.mp hp).resolve_left (mul_ne_zero four_ne_zero hc)
    · have hp : (4 * c) * (c * x ^ 2 + (d - a) * x - b) = 0 := by
        linear_combination (x * (2 * c) - (a - d + s)) * h + hs
      exact (mul_eq_zero.mp hp).resolve_left (mul_ne_zero four_ne_zero hc)
