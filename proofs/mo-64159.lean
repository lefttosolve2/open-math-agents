import OMAStatements.S_mo_64159
import Mathlib

/-!
From x - 1 = 0 we get x = 1, then the circle equation gives y ^ 2 = 0, so y = 0,
and the determinant vanishes by computation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_64159.main := by
  intro x y h1 h2
  have hx : x = 1 := sub_eq_zero.1 h2
  subst hx
  have hy : y ^ 2 = 0 := by linear_combination h1
  have hy0 : y = 0 := (pow_eq_zero_iff two_ne_zero).1 hy
  subst hy0
  exact ⟨rfl, rfl, by ring⟩
