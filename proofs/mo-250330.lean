import OMAStatements.S_mo_250330
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_250330.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, ?_, ?_⟩
    · simp [OMA.S_mo_250330.Q₁] <;> ring
    · simp [OMA.S_mo_250330.Q₂] <;> ring
    · simp [OMA.S_mo_250330.Q₃] <;> ring
  · intro s t h
    have := congrFun h 1
    simpa using this
  · intro a b c h
    have h1 : a * ((0 : ℂ) * 0 - 1 ^ 2) + b * ((0 : ℂ) * 0 - 1 * 0)
        + c * ((1 : ℂ) * 0 - 0 ^ 2) = 0 := h ![0, 1, 0, 0]
    have h2 : a * ((1 : ℂ) * 1 - 0 ^ 2) + b * ((1 : ℂ) * 0 - 0 * 1)
        + c * ((0 : ℂ) * 0 - 1 ^ 2) = 0 := h ![1, 0, 1, 0]
    have h3 : a * ((1 : ℂ) * 0 - 0 ^ 2) + b * ((1 : ℂ) * 1 - 0 * 0)
        + c * ((0 : ℂ) * 1 - 0 ^ 2) = 0 := h ![1, 0, 0, 1]
    have ha : a = 0 := by linear_combination -h1
    have hc : c = 0 := by linear_combination ha - h2
    have hb : b = 0 := by linear_combination h3
    exact ⟨ha, hb, hc⟩
