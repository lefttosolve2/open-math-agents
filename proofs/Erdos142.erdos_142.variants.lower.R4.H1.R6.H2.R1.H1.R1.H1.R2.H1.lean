import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R1_H1_R2
import Mathlib
-- Step Erdos142.erdos_142.variants.lower.R4.H1.R6.H2.R1.H1.R1.H1.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R4.H1.R6.H2.R1.H1.R1.H1.R2
-- Credit: @weed1231

open Filter

noncomputable abbrev ex (c X : ℝ) : ℝ := Real.exp (-(c / 2) * X)
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R1_H1_R2.H1 := by
  intro C c A hc hA
  have hlog : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hX : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ)) ^ A) atTop atTop :=
    (tendsto_rpow_atTop hA).comp hlog
  have hY : Tendsto (fun N : ℕ => (c / 2) * Real.log (Real.log (N : ℝ)) ^ A) atTop atTop :=
    hX.const_mul_atTop (by positivity)
  have hE : Tendsto (fun N : ℕ => Real.exp ((c / 2) * Real.log (Real.log (N : ℝ)) ^ A)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hY
  filter_upwards [hE.eventually_ge_atTop (max C 1)] with N hN
  set X := Real.log (Real.log (N : ℝ)) ^ A
  have hp0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hsplit : Real.exp (-c * X) = ex c X * ex c X := by
    rw [← Real.exp_add]; ring_nf
  have hinv : ex c X * Real.exp ((c / 2) * X) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have hCle : C ≤ Real.exp ((c / 2) * X) := le_trans (le_max_left _ _) hN
  have hpos : 0 < ex c X := Real.exp_pos _
  have key : C * ex c X ≤ 1 := by
    calc C * ex c X ≤ Real.exp ((c / 2) * X) * ex c X :=
          mul_le_mul_of_nonneg_right hCle hpos.le
      _ = 1 := by rw [mul_comm]; exact hinv
  rw [hsplit]
  have hq : 0 ≤ (N : ℝ) * ex c X := mul_nonneg hp0 hpos.le
  calc C * (N : ℝ) * (ex c X * ex c X)
        = ((N : ℝ) * ex c X) * (C * ex c X) := by ring
    _ ≤ ((N : ℝ) * ex c X) * 1 := mul_le_mul_of_nonneg_left key hq
    _ = (N : ℝ) * ex c X := by ring
