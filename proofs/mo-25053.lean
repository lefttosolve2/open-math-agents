import OMAStatements.S_mo_25053
import Mathlib

open MeasureTheory Filter Topology OMA.S_mo_25053

private lemma T_zero_zero (f : AddCircle (1 : ℝ) → ℝ) : T 0 0 f = f := by
  ext x
  simp [T]

private lemma T_zero_zero_iterate (n : ℕ) (f : AddCircle (1 : ℝ) → ℝ) :
    (T 0 0)^[n] f = f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, T_zero_zero]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_25053.main) := by
  intro h
  obtain ⟨f, _, hf⟩ := h 1 le_rfl 0 0 ⟨0, by simp⟩
  apply hf
  filter_upwards with x
  refine ⟨f x, ?_⟩
  simp only [T_zero_zero_iterate]
  exact tendsto_const_nhds
