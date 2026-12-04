import OMAStatements.S_mo_198156
import Mathlib

open MeasureTheory
open scoped commutatorElement Matrix

theorem OMA.solution : type_of% @OMA.S_mo_198156.main := by
  refine ⟨fun p q h => ?_, fun x y h => ⟨by rw [neg_sq]; exact h, ?_⟩⟩
  · simp only [Prod.mk.injEq, neg_inj] at h
    exact Prod.ext h.1 h.2
  · constructor
    · intro hy
      have y0 : y = 0 := by linarith
      subst y0
      have : x^2 = 1 := by simpa using h
      refine ⟨?_, rfl⟩
      have : (x - 1) * (x + 1) = 0 := by linear_combination this
      rcases mul_eq_zero.mp this with h' | h'
      · left; linarith
      · right; linarith
    · rintro ⟨_, rfl⟩; simp
