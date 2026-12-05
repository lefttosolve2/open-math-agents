import OMAReductions.R_Bugeaud07_problem_10_7_R1

/-!
If one can confine the fractional parts of the powers of an arbitrarily large non-Pisot
alpha to an interval of length epsilon over twice alpha, then one can confine them to an
interval of length epsilon over alpha. Proof: apply the premise with half the tolerance and
with the lower bound raised to at least one, so alpha is positive, then widen the interval.
-/

namespace OMAStepBugeaud107H2

lemma width_le {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α) : (ε / 2) / (2 * α) ≤ ε / α := by
  rw [show (ε / 2) / (2 * α) = (ε / α) / 4 by field_simp; ring]
  have : 0 ≤ ε / α := div_nonneg hε.le hα.le
  linarith

end OMAStepBugeaud107H2

theorem OMA.solution : OMA.R_Bugeaud07_problem_10_7_R1.H2 := by
  intro h ε hε M
  obtain ⟨α, hαM, hαnp, c, hc⟩ := h (ε / 2) (by linarith) (max M 1)
  have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one ((le_max_right M 1).trans hαM.le)
  refine ⟨α, (le_max_left M 1).trans_lt hαM, hαnp, c, fun n hn => ⟨(hc n hn).1, ?_⟩⟩
  have := (hc n hn).2
  have := OMAStepBugeaud107H2.width_le hε hαpos
  linarith
