import OMAStatements.S_mse_22413
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_22413.main := by
  intro b
  constructor
  · intro h
    refine ⟨by rw [h 1 le_rfl]; norm_num, fun n hn => ?_⟩
    rw [h (n + 1) (by omega), h n hn, pow_succ]
    first | (field_simp; ring) | field_simp
  · rintro ⟨h1, hrec⟩ n hn
    induction n, hn using Nat.le_induction with
    | base => rw [h1]; norm_num
    | succ m hm ih =>
      rw [hrec m hm, ih, pow_succ]
      first | (field_simp; ring) | field_simp
