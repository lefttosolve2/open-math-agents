import OMAStatements.S_arxiv_2010_06898
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_06898.main := by
  intro a b c d had hc hpos x
  have hs : Real.sqrt ((d - a)^2 + 4 * b * c) * Real.sqrt ((d - a)^2 + 4 * b * c)
      = (d - a)^2 + 4 * b * c := Real.mul_self_sqrt (le_of_lt hpos)
  have hdisc : discrim c (d - a) (-b)
      = Real.sqrt ((d - a)^2 + 4 * b * c) * Real.sqrt ((d - a)^2 + 4 * b * c) := by
    rw [hs]
    unfold discrim
    ring
  have key := quadratic_eq_zero_iff hc hdisc x
  rw [neg_sub] at key
  rw [← key]
  constructor
  · rintro ⟨hne, heq⟩
    rw [div_eq_iff hne] at heq
    linear_combination -heq
  · intro hQ
    have hne : c * x + d ≠ 0 := by
      intro h0
      have hax : a * x + b = 0 := by linear_combination x * h0 - hQ
      have hzero : a * d - b * c = 0 := by linear_combination a * h0 - c * hax
      linarith
    refine ⟨hne, ?_⟩
    rw [div_eq_iff hne]
    linear_combination -hQ
