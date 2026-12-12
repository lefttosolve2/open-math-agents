import OMAStatements.S_mse_1415513
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1415513.main := by
  constructor
  · rw [LinearIndependent.pair_iff]
    intro s t h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    clear h
    revert s t
    decide
  · rw [LinearIndependent.pair_iff]
    intro h
    have h10 : (1 : ZMod 3) • (![6, 9] : Fin 2 → ZMod 3) + (0 : ZMod 3) • ![7, 8] = 0 := by
      funext i
      fin_cases i <;> simp <;> decide
    exact absurd (h 1 0 h10).1 (by decide)
