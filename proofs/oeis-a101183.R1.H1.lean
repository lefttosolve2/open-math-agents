import OMAReductions.R_oeis_a101183_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a101183_R1.H1 := by
  unfold OMA.R_oeis_a101183_R1.H1
  intro n h0 h10
  refine ⟨1, one_pos, ?_⟩
  rw [Function.iterate_one, OMA.S_oeis_a101183.f, Nat.digits_of_lt 10 n (by omega) h10]
  exact ⟨2, by simp only [List.sum_cons, List.sum_nil]; omega⟩
