import OMAStatements.S_mse_4507749

namespace OMA.P_mse_4507749
open OMA.S_mse_4507749 
open scoped ENNReal

theorem solution :
    (∑' n : ℕ, ENNReal.ofReal (zeta (n+2)/(Nat.factorial (n+2):ℝ))) =
    ∑' k : ℕ, ENNReal.ofReal (Real.exp (1/((k:ℝ)+1))-1-1/((k:ℝ)+1)) := by
  have hterm : ∀ n : ℕ, ENNReal.ofReal (zeta (n + 2) / (Nat.factorial (n + 2) : ℝ)) =
      ∑' k : ℕ, ENNReal.ofReal ((1 / ((k : ℝ) + 1) ^ (n + 2)) / (Nat.factorial (n + 2) : ℝ)) := by
    intro n
    dsimp only [zeta]
    have hsum : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ (n + 2)) := by
      have hp : Summable (fun k : ℕ => 1 / (k : ℝ) ^ (n + 2)) :=
        Real.summable_one_div_nat_pow.mpr (by omega)
      have hshift := hp.comp_injective (Nat.succ_injective)
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using hshift
    rw [← tsum_div_const, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (hsum.div_const _)]
  simp_rw [hterm]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro k
  set x : ℝ := 1 / ((k : ℝ) + 1)
  have hexp : HasSum (fun m : ℕ => x ^ m / (m.factorial : ℝ)) (Real.exp x) := by
    simpa [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using
      (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x)
  have hshift : HasSum (fun n : ℕ => x ^ (n + 2) / ((n + 2).factorial : ℝ))
      (Real.exp x - 1 - x) := by
    have h1 := (hasSum_nat_add_iff' 2).mpr hexp
    have hsum2 : ∑ i ∈ Finset.range 2, x ^ i / (i.factorial : ℝ) = 1 + x := by
      simp [Finset.sum_range_succ]
    rw [hsum2] at h1
    have : Real.exp x - (1 + x) = Real.exp x - 1 - x := by ring
    rwa [this] at h1
  have hrew : (fun n : ℕ => (1 / ((k : ℝ) + 1) ^ (n + 2)) / ((n + 2).factorial : ℝ)) =
      fun n : ℕ => x ^ (n + 2) / ((n + 2).factorial : ℝ) := by
    ext n; dsimp only [x]; rw [one_div_pow]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (by rw [hrew]; exact hshift.summable)]
  rw [hrew, hshift.tsum_eq]

end OMA.P_mse_4507749

theorem OMA.solution : type_of% @OMA.S_mse_4507749.main := OMA.P_mse_4507749.solution
