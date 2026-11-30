import OMAStatements.S_mo_224341
import Mathlib

-- The form is `2b` at the two equal-sign vectors and `-2b` at the two mixed ones, so exactly two
-- sign vectors (all four when `b = 0`) give a nonnegative value.

open OMA.S_mo_224341

private theorem univ_eq : (Finset.univ : Finset (Bool × Bool)) =
    {(false, false), (false, true), (true, false), (true, true)} := by decide

private theorem count_eq (a b : ℝ) : count a b =
    (if 0 ≤ 2*b then 2 else 0) + (if 0 ≤ -2*b then 2 else 0) := by
  have h1 : form a b (false, false) = 2*b := by simp [form, sign]
  have h2 : form a b (false, true) = -2*b := by simp [form, sign]
  have h3 : form a b (true, false) = -2*b := by simp [form, sign]
  have h4 : form a b (true, true) = 2*b := by simp [form, sign]
  unfold count
  rw [univ_eq]
  simp only [Finset.filter_insert, Finset.filter_singleton, h1, h2, h3, h4]
  by_cases hp : 0 ≤ 2*b <;> by_cases hn : 0 ≤ -2*b <;>
    simp only [hp, hn, if_true, if_false] <;> decide

theorem OMA.solution : type_of% @OMA.S_mo_224341.main := by
  intro a b
  rw [count_eq]
  rcases lt_trichotomy b 0 with h | h | h
  · have hp : ¬ 0 ≤ 2*b := by linarith
    have hn : 0 ≤ -2*b := by linarith
    rw [if_neg hp, if_pos hn]
    exact ⟨by norm_num, fun _ => by norm_num⟩
  · subst h; simp
  · have hp : 0 ≤ 2*b := by linarith
    have hn : ¬ 0 ≤ -2*b := by linarith
    rw [if_pos hp, if_neg hn]
    exact ⟨by norm_num, fun _ => by norm_num⟩
