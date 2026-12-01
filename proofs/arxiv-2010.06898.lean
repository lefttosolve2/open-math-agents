import OMAStatements.S_arxiv_2010_06898
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_06898.main := by
  intro a b c d hdet hc hΔ x
  set s := Real.sqrt ((d - a) ^ 2 + 4 * b * c) with hs
  have hss : s * s = (d - a) ^ 2 + 4 * b * c := Real.mul_self_sqrt hΔ.le
  have hdisc : discrim c (d - a) (-b) = s * s := by
    rw [discrim, hss]
    ring
  have hquad := quadratic_eq_zero_iff hc hdisc x
  have hroots : (x = (a - d + s) / (2 * c) ∨ x = (a - d - s) / (2 * c)) ↔
      (x = (-(d - a) + s) / (2 * c) ∨ x = (-(d - a) - s) / (2 * c)) := by
    rw [show a - d + s = -(d - a) + s by ring, show a - d - s = -(d - a) - s by ring]
  rw [hroots, ← hquad]
  constructor
  · rintro ⟨hne, heq⟩
    rw [div_eq_iff hne] at heq
    linear_combination -heq
  · intro hE1
    have hne : c * x + d ≠ 0 := by
      intro hE2
      have h0 : a * d - b * c = 0 := by
        linear_combination c * hE1 - (c * x - a) * hE2
      linarith
    refine ⟨hne, ?_⟩
    rw [div_eq_iff hne]
    linear_combination -hE1
