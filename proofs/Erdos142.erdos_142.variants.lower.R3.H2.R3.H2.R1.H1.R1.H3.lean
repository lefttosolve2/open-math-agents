import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1
import Mathlib

/-! Scalar inversion from OpenAI Progressions, commit 3344da59991e. Adapted to the
registry decay factor by Thomas Fredrickson with Codex. Apache-2.0. -/
namespace OAI.Erdos3
noncomputable def densityParameter (α : ℝ) : ℝ := max 2 (Real.log (2 / α))

theorem densityParameter_ge_two (α : ℝ) : 2 ≤ densityParameter α := le_max_left _ _

theorem density_le_exp_sub_parameter {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    α ≤ Real.exp (2 - densityParameter α) := by
  have hlogα : Real.log α ≤ 0 := Real.log_nonpos hα.le hα1
  have hlog2 : Real.log 2 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hp : densityParameter α ≤ 2 - Real.log α := by
    apply max_le (by linarith)
    rw [Real.log_div (by norm_num) hα.ne']
    linarith
  exact (Real.log_le_iff_le_exp hα).mp (by linarith)

theorem density_parameter_ge_of_invariant_failure {α A β C L : ℝ}
    (hA : 0 < A) (hβ : 0 < β) (hL : 0 ≤ L) (hC : 2 * C ≤ L)
    (hfail : L < A * densityParameter α ^ β + C) :
    (1 / (2 * A)) ^ (1 / β) * L ^ (1 / β) ≤ densityParameter α := by
  have hp : 0 < densityParameter α := by linarith [densityParameter_ge_two α]
  have hpower : L / (2 * A) ≤ densityParameter α ^ β := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hroot := Real.rpow_le_rpow (div_nonneg hL (by positivity)) hpower (by positivity : 0 ≤ 1 / β)
  have heq : (densityParameter α ^ β) ^ (1 / β) = densityParameter α := by
    rw [← Real.rpow_mul hp.le, mul_one_div_cancel hβ.ne', Real.rpow_one]
  rw [heq] at hroot
  have hleft : (L / (2 * A)) ^ (1 / β) = (1 / (2 * A)) ^ (1 / β) * L ^ (1 / β) := by
    rw [show L / (2 * A) = (1 / (2 * A)) * L by ring,
      Real.mul_rpow (by positivity) hL]
  rwa [hleft] at hroot

end OAI.Erdos3

open Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R1_H1_R1.H3 := by
  intro A β R hA hβ hβ1
  let B := 1 / β
  let c := (1 / (2*A)) ^ B
  have hB : 1 < B := (one_lt_div hβ).mpr (by simpa using hβ1)
  have hBpos : 0 < B := zero_lt_one.trans hB
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨B,c/2,hB,by positivity,?_⟩
  have hloglog : Tendsto (fun N : ℕ => log (log (N:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hpower := (tendsto_rpow_atTop hBpos).comp hloglog
  filter_upwards [hloglog.eventually_ge_atTop (max 0 (2*R)),
    hpower.eventually_ge_atTop (4/c)] with N hlarge hroom α hα hα1 hfail
  let L := log (log (N:ℝ))
  have hL : 0 ≤ L := (le_max_left _ _).trans hlarge
  have hR : 2*R ≤ L := (le_max_right _ _).trans hlarge
  have hdrop : c * L^B ≤ OAI.Erdos3.densityParameter α :=
    OAI.Erdos3.density_parameter_ge_of_invariant_failure hA hβ hL hR hfail
  have hroom' : 4 ≤ L^B*c := (div_le_iff₀ hc).mp hroom
  apply (OAI.Erdos3.density_le_exp_sub_parameter hα hα1).trans
  apply Real.exp_le_exp.mpr
  change 2 - OAI.Erdos3.densityParameter α ≤ -(c/2) * L^B
  nlinarith only [hdrop,hroom']
