import OMAStatements.S_mo_352099
import Mathlib

/-!
mo-352099: concentric circles of radii `1, 2, …, n` about the origin are pairwise distinct, have
positive radii, and all relative distances `dist(c_i, c_j)/(r_i + r_j)` vanish
(MathOverflow question 352099).

Positivity of `r i = i + 1` is immediate. For injectivity, the point `(r i, 0)` lies on `C i`, so
if `C i = C j` it lies on `C j`, giving `(i+1)^2 = (j+1)^2`, i.e. `(i − j)(i + j + 2) = 0`; the
second factor is positive, so `i = j`. The centres coincide, so the distance is `0`.

AI-assisted (Claude). Credit @timlantin.
-/

theorem OMA.solution : type_of% @OMA.S_mo_352099.main := by
  intro n r C
  refine ⟨fun i => ?_, ?_, fun i j => ?_⟩
  · show (0 : ℝ) < (i.val : ℝ) + 1
    positivity
  · intro i j h
    have hi : (((i.val : ℝ) + 1, (0 : ℝ)) : ℝ × ℝ) ∈ C i := by
      show ((i.val : ℝ) + 1) ^ 2 + (0 : ℝ) ^ 2 = ((i.val : ℝ) + 1) ^ 2
      ring
    rw [h] at hi
    have hj : ((i.val : ℝ) + 1) ^ 2 + (0 : ℝ) ^ 2 = ((j.val : ℝ) + 1) ^ 2 := hi
    have h2 : ((i.val : ℝ) - j.val) * ((i.val : ℝ) + j.val + 2) = 0 := by
      linear_combination hj
    have h3 : (0 : ℝ) < (i.val : ℝ) + j.val + 2 := by positivity
    have h4 : (i.val : ℝ) - j.val = 0 := by
      rcases mul_eq_zero.mp h2 with h5 | h5
      · exact h5
      · exact absurd h5 h3.ne'
    have h6 : (i.val : ℝ) = (j.val : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective h6)
  · rw [dist_self, zero_div]
