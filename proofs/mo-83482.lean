import OMAStatements.S_mo_83482
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_83482.main := by
  refine ⟨?_, ?_⟩
  · intro t ht h
    simp at h
    linarith
  · intro z h0 hpos δ hδ
    refine ⟨δ / 2, by linarith, by linarith, ?_⟩
    rw [hpos (δ / 2) (by linarith) true, h0 true]
    have e : |(1 : ℝ) - 1 / 2| = 1 / 2 := by
      rw [abs_of_pos] <;> norm_num
    simpa using e
