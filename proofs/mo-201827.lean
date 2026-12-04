import OMAStatements.S_mo_201827
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_201827.main := by
  intro t x s ht
  constructor
  · rintro ⟨h1, h2⟩
    rcases abs_cases (x - t / 2) with ⟨e, _⟩ | ⟨e, _⟩
    · rw [e]
      have := le_abs_self x
      linarith
    · rw [e]
      have := neg_abs_le (x - t)
      linarith
  · intro h
    have h3 := abs_le.mp (show |x - t / 2| ≤ 1 - t / 2 - s by linarith)
    constructor
    · have : |x| ≤ 1 - s := abs_le.mpr ⟨by linarith [h3.1], by linarith [h3.2]⟩
      linarith
    · have : |x - t| ≤ 1 - s := abs_le.mpr ⟨by linarith [h3.1], by linarith [h3.2]⟩
      linarith
