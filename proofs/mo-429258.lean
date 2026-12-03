import OMAStatements.S_mo_429258
import Mathlib

/-!
Take x = 1, which is rational. By Dirichlet's approximation theorem applied to pi there are
integers j and k with k positive and |k pi - j| at most 1 / (n! + 1), and this quantity is not
zero because pi is irrational. Up to a sign this gives the required linear form.
-/

theorem OMA.solution : type_of% @OMA.S_mo_429258.main := by
  intro h
  refine not_irrational_one (h 1 ?_)
  intro n
  obtain ⟨j, k, hk, -, hjk⟩ :=
    Real.exists_int_int_abs_mul_sub_le Real.pi (n := n.factorial) (Nat.factorial_pos n)
  have hne : (k : ℝ) * Real.pi - j ≠ 0 := by
    intro h0
    exact (irrational_pi.intCast_mul hk.ne').ne_int j (by linarith)
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hlt : |(k : ℝ) * Real.pi - j| < 1 / (n.factorial : ℝ) :=
    lt_of_le_of_lt hjk (one_div_lt_one_div_of_lt hfac (by linarith))
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rw [abs_of_neg hneg] at hlt
    refine ⟨-k, j, ?_, ?_⟩
    · push_cast
      linarith
    · push_cast
      linarith
  · rw [abs_of_pos hpos] at hlt
    refine ⟨k, -j, ?_, ?_⟩
    · push_cast
      linarith
    · push_cast
      linarith
