import OMAStatements.S_mo_444926
import Mathlib

open scoped BigOperators

 theorem OMA.solution : type_of% @OMA.S_mo_444926.main := by
  intro alpha ha m n p q h
  have hdiff : alpha * ((n : ℝ)^2 - (q : ℝ)^2) = (p : ℝ)^2 - (m : ℝ)^2 := by
    linarith
  have hnq : n = q := by
    by_contra hnq
    have hne : (n : ℝ)^2 - (q : ℝ)^2 ≠ 0 := by
      intro hz
      have : (n : ℝ)^2 = (q : ℝ)^2 := by linarith
      have : (n : ℝ) = (q : ℝ) := by nlinarith
      exact hnq (by exact_mod_cast this)
    have halpha : alpha = ((p : ℝ)^2 - (m : ℝ)^2) / ((n : ℝ)^2 - (q : ℝ)^2) := by
      apply (eq_div_iff hne).2
      linarith
    apply ha
    refine ⟨((p : ℚ)^2 - (m : ℚ)^2) / ((n : ℚ)^2 - (q : ℚ)^2), ?_⟩
    norm_num [halpha]
  subst q
  constructor
  · have hm : (m : ℝ)^2 = (p : ℝ)^2 := by linarith
    have : (m : ℝ) = (p : ℝ) := by nlinarith
    exact_mod_cast this
  · rfl
