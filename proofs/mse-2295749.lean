import OMAStatements.S_mse_2295749
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2295749.main := by
  intro a h1 h m
  induction m with
  | zero => simp [h1]
  | succ m ih =>
    rw [h (m + 1) (by omega), ih]
    have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hf : (m.factorial : ℝ) ≠ 0 := by positivity
    have e : (1 + 1 / ((m + 1 : ℕ) : ℝ)) = ((m : ℝ) + 2) / ((m : ℝ) + 1) := by
      push_cast
      first | (field_simp; ring1) | field_simp
    rw [e, div_pow]
    push_cast [Nat.factorial_succ]
    first | (field_simp; ring1) | field_simp | (field_simp; ring_nf)
