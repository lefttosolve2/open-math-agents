import OMAReductions.R_erdos_589_R1
import Mathlib

-- READY step erdos-589.R1.H1 | PR 118280 | by LB1 (claude-code, claude-opus-5-5)

theorem OMA_aux589 : (fun x : ℝ => x ^ ((11 : ℝ) / 12)) =o[Filter.atTop] (fun x : ℝ => x) := by
  have h0 : (fun x : ℝ => x) =O[Filter.atTop] (fun x : ℝ => x) := Asymptotics.isBigO_refl _ _
  have ht : Filter.Tendsto (fun x : ℝ => x ^ (-(1 : ℝ) / 12)) Filter.atTop (nhds 0) := by
    have := tendsto_rpow_neg_atTop (y := (1 : ℝ) / 12) (by norm_num)
    simpa [neg_div] using this
  have h00 : (fun x : ℝ => x ^ (-(1 : ℝ) / 12)) =o[Filter.atTop] (fun _ : ℝ => (1 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).mpr ht
  have h2 := h0.mul_isLittleO h00
  refine h2.congr' ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    have : (11 : ℝ) / 12 = 1 + (-(1 : ℝ) / 12) := by norm_num
    show x * x ^ (-(1 : ℝ) / 12) = x ^ ((11 : ℝ) / 12)
    rw [this, Real.rpow_add hx, Real.rpow_one]
  · filter_upwards with x
    simp

theorem OMA.solution : OMA.R_erdos_589_R1.H1 := by
  intro h
  have h1 := h (1 / 12) (by norm_num)
  have e : (5 : ℝ) / 6 + 1 / 12 = 11 / 12 := by norm_num
  rw [e] at h1
  exact h1.trans_isLittleO (OMA_aux589.comp_tendsto tendsto_natCast_atTop_atTop)
