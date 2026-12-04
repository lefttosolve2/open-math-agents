import OMAReductions.R_Erdos912_erdos_912_variants_tao_R2
import Mathlib.Tactic

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos912_erdos_912_variants_tao_R2.H3 := by
  intro hu hl
  let s : ℝ := Real.sqrt (2 * Real.pi)
  have hs : 0 < s := by dsimp [s]; positivity
  have hz : ∀ᶠ n : ℕ in atTop,
      s * ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < n := by linarith
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hbase : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos hnpos hlog
    have hscale : 0 < ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_pos_of_pos hbase _
    exact ne_of_gt (mul_pos hs hscale)
  rw [Asymptotics.isEquivalent_iff_tendsto_one hz]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := (ε / 2) * s
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [hu δ hδ, hl δ hδ, eventually_ge_atTop (3 : ℕ)] with n hU hL hn
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hbase : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos hnpos hlog
  have hscale : 0 < ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ) :=
    Real.rpow_pos_of_pos hbase _
  have hg : 0 < s * ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ) := mul_pos hs hscale
  rw [Real.dist_eq, abs_lt]
  have hLower : (1 - ε / 2) ≤ (Erdos912.h n : ℝ) / (s * ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) := by
    rw [le_div_iff₀ hg]
    have hEq : (s - δ) * ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ) =
        (1 - ε / 2) * (s * ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) := by
      dsimp [δ]; ring
    rw [← hEq]
    exact hL
  have hUpper : (Erdos912.h n : ℝ) / (s * ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) ≤ (1 + ε / 2) := by
    rw [div_le_iff₀ hg]
    have hEq : (s + δ) * ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ) =
        (1 + ε / 2) * (s * ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) := by
      dsimp [δ]; ring
    rw [← hEq]
    exact hU
  change -ε < (Erdos912.h n : ℝ) / (s * ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) - 1 ∧
    (Erdos912.h n : ℝ) / (s * ((n : ℝ) / Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) - 1 < ε
  constructor <;> linarith
