import OMAStatements.S_mo_352099
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_352099.main := by
  intro n r C
  have hpos : ∀ i, 0 < r i := by
    intro i
    show (0:ℝ) < (i.val : ℝ) + 1
    positivity
  refine ⟨hpos, ?_, ?_⟩
  · intro i j h
    have hm : ((r i, 0) : ℝ × ℝ) ∈ C i := by
      show (r i) ^ 2 + (0:ℝ) ^ 2 = (r i) ^ 2
      ring
    rw [h] at hm
    have hm' : (r i) ^ 2 + (0:ℝ) ^ 2 = (r j) ^ 2 := hm
    have hi := hpos i
    have hj := hpos j
    have hprod : (r i - r j) * (r i + r j) = 0 := by nlinarith
    have hsum : r i + r j ≠ 0 := by linarith
    have hdiff : r i - r j = 0 := by
      rcases mul_eq_zero.mp hprod with h1 | h1
      · exact h1
      · exact absurd h1 hsum
    have hij : (i.val : ℝ) + 1 = (j.val : ℝ) + 1 := by
      have : r i = r j := by linarith
      exact this
    have hv : (i.val : ℝ) = (j.val : ℝ) := by linarith
    have hv' : i.val = j.val := by exact_mod_cast hv
    exact Fin.ext hv'
  · intro i j
    simp
