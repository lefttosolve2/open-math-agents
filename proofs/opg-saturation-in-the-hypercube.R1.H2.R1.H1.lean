import OMAReductions.R_opg_saturation_in_the_hypercube_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_opg_saturation_in_the_hypercube_R1_H2_R1.H1 := by
  intro s C hstep
  let u : ℕ → ℝ := fun n => ((s n : ℝ) + (C : ℝ)) / (2 : ℝ) ^ n
  have hanti : Antitone u := antitone_nat_of_succ_le fun n => by
    dsimp only [u]
    have hnat : (s (n + 1) : ℝ) ≤ 2 * (s n : ℝ) + (C : ℝ) := by
      exact_mod_cast hstep n
    have hnum : (s (n + 1) : ℝ) + (C : ℝ) ≤ 2 * ((s n : ℝ) + (C : ℝ)) := by
      linarith
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [div_le_iff₀ hpos, pow_succ, ← mul_assoc, div_mul_cancel₀ _ hp]
    linarith
  have hbdd : BddBelow (Set.range u) := ⟨0, by rintro _ ⟨n, rfl⟩; dsimp only [u]; positivity⟩
  have hu : Filter.Tendsto u Filter.atTop (nhds (⨅ n, u n)) :=
    tendsto_atTop_ciInf hanti hbdd
  have hc : Filter.Tendsto (fun n : ℕ => (C : ℝ) * ((1 / 2 : ℝ) ^ n)) Filter.atTop
      (nhds ((C : ℝ) * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (C : ℝ)
  refine ⟨(⨅ n, u n) - (C : ℝ) * 0, (hu.sub hc).congr fun n => ?_⟩
  dsimp only [u]
  rw [div_pow, one_pow, mul_one_div, ← sub_div, add_sub_cancel_right]
