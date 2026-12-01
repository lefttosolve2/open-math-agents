import OMAStatements.S_oeis_a074760
import Mathlib

private theorem digitBound (l : List ℕ) (h : l.all (fun x => decide (x < 10)) = true) (n : ℕ) : l[n]?.getD 0 < 10 := by
  induction l generalizing n with
  | nil => simp
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    cases n with
    | zero => exact h.1
    | succ n => exact ih h.2 n

theorem OMA.solution : type_of% @OMA.S_oeis_a074760.main := by
  intro n
  unfold OMA.S_oeis_a074760.a
  apply digitBound
  decide
