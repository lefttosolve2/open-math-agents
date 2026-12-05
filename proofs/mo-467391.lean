import OMAStatements.S_mo_467391
import Mathlib

open MeasureTheory Filter

theorem OMA.solution : type_of% @OMA.S_mo_467391.main := by
  dsimp
  constructor
  · intro ξ
    calc
      _ = ∫ _x : ℝ, (0 : ℂ) := by
        apply integral_congr_ae
        have h : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
          rw [ae_iff]
          simp
        filter_upwards [h] with x hx
        simp [hx]
      _ = 0 := by simp
  · intro hc
    have hc' := Metric.continuousAt_iff.mp (hc.continuousAt (x := (0 : ℝ))) 1 zero_lt_one
    obtain ⟨δ, hd, hh⟩ := hc'
    have hn : δ / 2 ≠ 0 := by positivity
    have hdist : dist (δ / 2) 0 < δ := by
      rw [Real.dist_eq]
      simp [abs_of_pos (half_pos hd)]
      assumption
    have hb := @hh (δ / 2) hdist
    norm_num [hn, Real.dist_eq] at hb
