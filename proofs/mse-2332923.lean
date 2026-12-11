import OMAStatements.S_mse_2332923
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2332923.main := by
  intro D f
  constructor
  · intro hf
    exact ⟨hf.max continuous_const, hf.neg.max continuous_const⟩
  · rintro ⟨h1, h2⟩
    have e : f = fun x => max (f x) 0 - max (-f x) 0 := by
      funext x
      rcases le_total 0 (f x) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]
        ring
      · rw [max_eq_right h, max_eq_left (by linarith)]
        ring
    rw [e]
    exact h1.sub h2
