import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
import Mathlib

/-! # Finite occupation error under a radial cutoff -/
-- Credit: @carterleffen

open Filter Finset MeasureTheory Set Real
open scoped Classical Topology ENNReal

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H4 := by
  intro T a g i v C c n hC hn hv χ
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro s _
  by_cases h : (n:ℝ) < g s
  · have h0 : 0 ≤ χ (g s) := le_max_left _ _
    have h1 : χ (g s) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hv' := hv (g s) ((show (2:ℝ) ≤ n by exact_mod_cast hn).trans h.le) (i s)
    have he : a s*v (i s) (g s)-a s*(χ (g s)*v (i s) (g s)) =
        a s*((1-χ (g s))*v (i s) (g s)) := by ring
    change |a s*v (i s) (g s)-a s*(χ (g s)*v (i s) (g s))| ≤ _
    rw [he, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr h1),if_pos h]
    calc
      _ ≤ |a s| *(1*|v (i s) (g s)|) := by gcongr; linarith
      _ ≤ |a s| *(C*exp (-c*g s)) := by rw [one_mul]; gcongr
      _ = _ := by ring
  · have he : χ (g s) = 1 := by
      dsimp [χ]
      rw [min_eq_left (by linarith [le_of_not_gt h]),max_eq_right zero_le_one]
    change |a s*v (i s) (g s)-a s*(χ (g s)*v (i s) (g s))| ≤ _
    simp [he,h]
