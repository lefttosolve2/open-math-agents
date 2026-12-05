import OMAStatements.S_mo_439826
import Mathlib

open OMA.S_mo_439826

theorem OMA.solution : type_of% @OMA.S_mo_439826.main := by
  refine ⟨fun v h1 h3 => ?_, fun m hm v h1 h3 => ⟨?_, ?_⟩⟩
  · rw [h1, h3]
    intro h
    have : 4 * (v 0 * v 0 - v 2 * v 2) = -2 := by linarith
    generalize v 0 * v 0 - v 2 * v 2 = z at this
    omega
  · have : m * (v 1 - 2 * v 0) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hm
    · linarith
  · have : m * (v 3 + 2 * v 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hm
    · linarith
