import OMAStatements.S_mo_429258
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429258.main := by
  intro h
  refine not_irrational_one (h 1 ?_)
  intro n
  have hpos : 0 < n.factorial := Nat.factorial_pos n
  obtain ⟨j, k, hk0, -, hjk⟩ := Real.exists_int_int_abs_mul_sub_le Real.pi hpos
  have hfpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast hpos
  have hlt : (1 : ℝ) / ((n.factorial : ℝ) + 1) < 1 / (n.factorial : ℝ) := by
    apply one_div_lt_one_div_of_lt hfpos
    linarith
  have hk0' : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
  have hne : (k : ℝ) * Real.pi - j ≠ 0 := by
    intro h0
    have hpi : Real.pi = (j : ℝ) / (k : ℝ) := by
      rw [eq_div_iff hk0']
      linarith
    exact irrational_pi.ne_rational j k hpi
  have habs := lt_of_le_of_lt hjk hlt
  rw [abs_lt] at habs
  rcases lt_or_gt_of_ne hne with hneg | hpos'
  · refine ⟨-k, j, ?_, ?_⟩
    · push_cast
      linarith
    · push_cast
      linarith [habs.1]
  · refine ⟨k, -j, ?_, ?_⟩
    · push_cast
      linarith
    · push_cast
      linarith [habs.2]
