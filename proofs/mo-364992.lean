import OMAStatements.S_mo_364992
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_364992.main := by
  intro d x y hd hd'
  have hrad : 0 < 1 - d^2 / 4 := by nlinarith
  have hs : (Real.sqrt (1 - d^2 / 4))^2 = 1 - d^2 / 4 := by
    exact (Real.sq_sqrt (le_of_lt hrad))
  have hsp : 0 < Real.sqrt (1 - d^2 / 4) := Real.sqrt_pos.2 hrad
  constructor
  · exact hsp
  constructor
  · intro h
    rcases h with ⟨h1, h2⟩
    have hx : x = d / 2 := by nlinarith [h1, h2]
    have hy : y^2 = 1 - d^2 / 4 := by nlinarith [h1]
    have hycases : y = Real.sqrt (1 - d^2 / 4) ∨ y = -Real.sqrt (1 - d^2 / 4) := by
      by_cases hy0 : 0 ≤ y
      · left
        nlinarith [Real.sq_sqrt (le_of_lt hrad)]
      · right
        nlinarith [Real.sq_sqrt (le_of_lt hrad)]
    exact ⟨hx, hycases⟩
  · rintro ⟨hx, hy⟩
    rcases hy with hy | hy
    · subst x
      subst y
      constructor <;> nlinarith [hs]
    · subst x
      subst y
      constructor <;> nlinarith [hs]
