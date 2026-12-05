import OMAStatements.S_mo_319896
import Mathlib

open OMA.S_mo_319896

theorem OMA.solution : type_of% @OMA.S_mo_319896.main := by
  intro X op h n
  constructor
  · intro i hi x
    have h0 : i ≠ i + 1 + 1 := by omega
    have h1 : i + 1 + 1 ≠ i := by omega
    funext k
    by_cases a : k.val = i <;> by_cases b : k.val = i + 1 <;> by_cases c : k.val = i + 2 <;>
      simp [s, a, b, c, h0, h1] <;> first | omega | exact (h _ _ _).symm
  · intro i j hi hj x hij
    have h0 : i ≠ j := by omega
    have h1 : i + 1 ≠ j := by omega
    have h2 : j ≠ i := by omega
    have h3 : j + 1 ≠ i := by omega
    have h4 : i ≠ j + 1 := by omega
    have h5 : j ≠ i + 1 := by omega
    funext k
    by_cases a : k.val = i <;> by_cases b : k.val = i + 1 <;> by_cases c : k.val = j <;> by_cases d : k.val = j + 1 <;>
      simp [s, a, b, c, d, h0, h1, h2, h3, h4, h5] <;> omega
