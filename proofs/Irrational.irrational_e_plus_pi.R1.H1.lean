import OMAReductions.R_Irrational_irrational_e_plus_pi_R1

-- Step Irrational.irrational_e_plus_pi.R1.H1
-- Transfer step: the Diophantine-approximation criterion (arbitrarily good nonzero integer
-- approximations of `e + π`) implies irrationality of `e + π`. Pure logic + integer arithmetic:
-- a rational `a / b` cannot have linear forms `q * (a / b) - p` that are nonzero and arbitrarily
-- small, because they equal `(q * a - p * b) / b` with an integer numerator, so their absolute
-- value is either `0` or at least `1 / |b|`.

namespace OMA.EplusPiApproxStep

private lemma key (a b p : ℤ) (q : ℕ) (hb : b ≠ 0) :
    ((q : ℝ) * ((a : ℝ) / (b : ℝ)) - (p : ℝ)) =
      ((((q : ℤ) * a - p * b : ℤ)) : ℝ) / ((b : ℤ) : ℝ) := by
  have hb' : ((b : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hb
  field_simp
  push_cast
  ring

end OMA.EplusPiApproxStep

open OMA.EplusPiApproxStep in
theorem OMA.solution : OMA.R_Irrational_irrational_e_plus_pi_R1.H1 := by
  classical
  intro h
  rw [irrational_iff_ne_rational]
  intro a b hb hEq
  -- pick the approximation given by the hypothesis at index `|b|`
  obtain ⟨p, q, hpos, hlt⟩ := h b.natAbs
  rw [hEq] at hpos hlt
  rw [key a b p q hb, abs_div] at hpos hlt
  have hbR : ((b : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hb
  have hbabs : (0 : ℝ) < |((b : ℤ) : ℝ)| := abs_pos.mpr hbR
  have hsmall : ((b.natAbs : ℕ) : ℝ) = |((b : ℤ) : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [hsmall, inv_eq_one_div] at hlt
  -- the integer numerator is either `0` (then the linear form vanishes) or `≥ 1` in absolute value
  rcases eq_or_ne ((q : ℤ) * a - p * b) 0 with hzero | hne
  · rw [hzero] at hpos
    simp at hpos
  · have hnum : (1 : ℝ) ≤ |(((q : ℤ) * a - p * b : ℤ) : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |(q : ℤ) * a - p * b| := Int.one_le_abs hne
      calc (1 : ℝ) ≤ ((|(q : ℤ) * a - p * b| : ℤ) : ℝ) := by exact_mod_cast h1
        _ = |(((q : ℤ) * a - p * b : ℤ) : ℝ)| := by push_cast; ring
    have hdiv : (1 : ℝ) / |((b : ℤ) : ℝ)| ≤
        |(((q : ℤ) * a - p * b : ℤ) : ℝ)| / |((b : ℤ) : ℝ)| := by gcongr
    have hlt2 : (1 : ℝ) / (|((b : ℤ) : ℝ)| + 1) < 1 / |((b : ℤ) : ℝ)| := by
      apply one_div_lt_one_div_of_lt hbabs
      linarith
    linarith
