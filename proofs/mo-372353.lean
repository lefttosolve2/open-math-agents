import OMAStatements.S_mo_372353
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_372353.main := by
  intro n hn
  have h : ∑ j ∈ Finset.range n, (Real.exp (-((2*(j:ℝ)+2)^2)) - Real.exp (-((2*(j:ℝ)+1)^2))) <
      ∑ _j ∈ Finset.range n, (0 : ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hn.ne')
    intro j _
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have : Real.exp (-((2*(j:ℝ)+2)^2)) < Real.exp (-((2*(j:ℝ)+1)^2)) := by
      apply Real.exp_lt_exp.mpr
      nlinarith
    linarith
  simpa using h
