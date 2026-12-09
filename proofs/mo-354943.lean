import OMAStatements.S_mo_354943
import Mathlib

-- Problem: mo-354943
-- Upstream: https://mathoverflow.net/questions/354943
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : type_of% @OMA.S_mo_354943.main := by
  refine ⟨?_, ?_⟩
  · intro t s
    constructor
    · rintro ⟨x, y, z, h1, h2, h3, h4⟩
      have hx : x = 0 := by simpa using h2
      have hy : y = 0 := by simpa using h3
      subst hx; subst hy
      have ht : t = -3 * z ^ 2 := by linear_combination h4
      have hs : s = 2 * z ^ 3 := by linear_combination h1 - z * h4
      subst ht; subst hs; ring
    · intro h
      by_cases ht : t = 0
      · subst ht
        have hs : s = 0 := by
          have : s ^ 2 = 0 := by linear_combination h / 27
          simpa using this
        subst hs
        exact ⟨0, 0, 0, by simp⟩
      · refine ⟨0, 0, -3 * s / (2 * t), ?_, by simp, by simp, ?_⟩
        · field_simp
          linear_combination (-s) * h
        · field_simp
          linear_combination h
  · intro u v w h
    have hw : w = -u - v := by linear_combination h
    subst hw; ring
