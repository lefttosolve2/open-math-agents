import OMAStatements.S_mse_4507749

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace D7ZetaFactor

lemma inverse_summable (n : ℕ) :
    Summable (fun k : ℕ => (1 / ((k:ℝ)+1)^(n+2)) / ((n+2).factorial:ℝ)) := by
  have h : Summable (fun k : ℕ => (1 / (k:ℝ)^(n+2))) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  simpa only [Nat.cast_add, Nat.cast_one] using
    ((summable_nat_add_iff 1).mpr h).div_const ((n+2).factorial:ℝ)

lemma exp_remainder (x : ℝ) :
    (∑' n : ℕ, x^(n+2) / ((n+2).factorial:ℝ)) = Real.exp x-1-x := by
  have h := NormedSpace.expSeries_div_hasSum_exp x
  rw [← Real.exp_eq_exp_ℝ] at h
  have hs := h.summable.sum_add_tsum_nat_add 2
  rw [h.tsum_eq] at hs
  simp [Finset.sum_range_succ] at hs
  linarith

lemma whole : type_of% @OMA.S_mse_4507749.main := by
  unfold OMA.S_mse_4507749.zeta
  calc
    (∑' n : ℕ, ENNReal.ofReal ((∑' k : ℕ, 1/((k:ℝ)+1)^(n+2)) /
        ((n+2).factorial:ℝ))) =
      ∑' n : ℕ, ∑' k : ℕ, ENNReal.ofReal ((1/((k:ℝ)+1)^(n+2)) /
        ((n+2).factorial:ℝ)) := by
      apply tsum_congr
      intro n
      rw [← tsum_div_const, ENNReal.ofReal_tsum_of_nonneg]
      · intro k; positivity
      · exact inverse_summable n
    _ = ∑' k : ℕ, ∑' n : ℕ, ENNReal.ofReal ((1/((k:ℝ)+1)^(n+2)) /
        ((n+2).factorial:ℝ)) := ENNReal.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro k
      have hs : Summable (fun n : ℕ => (1/((k:ℝ)+1))^(n+2) /
          ((n+2).factorial:ℝ)) :=
        (summable_nat_add_iff 2).mpr (NormedSpace.expSeries_div_hasSum_exp (1/((k:ℝ)+1))).summable
      have he := exp_remainder (1/((k:ℝ)+1))
      rw [← he, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
      apply tsum_congr
      intro n
      rw [one_div_pow]

end D7ZetaFactor

theorem OMA.solution : type_of% @OMA.S_mse_4507749.main := D7ZetaFactor.whole
