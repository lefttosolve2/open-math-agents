import OMAStatements.S_mse_4507749
open OMA.S_mse_4507749
open scoped ENNReal
namespace OMAAux_S_mse_4507749
open scoped ENNReal
theorem main_aux :
    (∑' n : ℕ, ENNReal.ofReal (zeta (n+2)/(Nat.factorial (n+2):ℝ))) =
    ∑' k : ℕ, ENNReal.ofReal (Real.exp (1/((k:ℝ)+1))-1-1/((k:ℝ)+1))  := by
  have hz : ∀ n : ℕ, Summable (fun k : ℕ => (1/((k:ℝ)+1))^(n+2)) := by
    intro n
    have h := (Real.summable_one_div_nat_pow (p := n+2)).mpr (by omega)
    have := (summable_nat_add_iff 1).mpr h
    simpa [div_pow] using this
  have hexp : ∀ x : ℝ, HasSum (fun n : ℕ => x^(n+2)/(Nat.factorial (n+2):ℝ)) (Real.exp x - 1 - x) := by
    intro x
    have h : HasSum (fun n : ℕ => x^n/(Nat.factorial n:ℝ)) (Real.exp x) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp x
    have := (hasSum_nat_add_iff' 2).mpr h
    simpa [Finset.sum_range_succ, sub_sub] using this
  have h1 : ∀ n : ℕ, ENNReal.ofReal (zeta (n+2)/(Nat.factorial (n+2):ℝ))
      = ∑' k : ℕ, ENNReal.ofReal ((1/((k:ℝ)+1))^(n+2)/(Nat.factorial (n+2):ℝ)) := by
    intro n
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) ((hz n).div_const _)]
    congr 1
    rw [tsum_div_const]
    unfold zeta
    simp [div_pow]
  simp_rw [h1]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun k => ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hexp _).summable, (hexp _).tsum_eq]
end OMAAux_S_mse_4507749

theorem OMA.solution : type_of% @OMA.S_mse_4507749.main := by exact @OMAAux_S_mse_4507749.main_aux
