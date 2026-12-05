import OMAStatements.S_mo_371955
import Mathlib
open MeasureTheory Set

private lemma avg (t : ℝ) (h : 1 ≤ t) : (∫ s in (0:ℝ)..t, (Iic (1:ℝ)).indicator (fun _ => (1:ℝ)) s) = 1 := by
  rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have he : Iic (1:ℝ) ∩ Ioc 0 t = Ioc 0 1 := by ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]; constructor <;> rintro ⟨a,b⟩ <;> grind
  simp [he, Real.volume_Ioc]

theorem OMA.solution : type_of% @OMA.S_mo_371955.main := by
  dsimp only
  refine ⟨avg, ?_, ?_⟩
  · calc
      _ = ∫ t in (0:ℝ)..1, t := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (by norm_num)] at hx
        have hm : x ∈ Iic (1:ℝ) := hx.2
        simp [hm] 
      _ = _ := by norm_num [integral_id]
  · intro hi
    have h : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ)) (Ioi 1) := hi.congr_fun (by
      intro x hx
      have hp : 1 < x := hx
      dsimp
      rw [avg x hp.le, Real.rpow_neg_one]
      field_simp) measurableSet_Ioi
    simpa [integrableOn_Ioi_rpow_iff (by norm_num : (0:ℝ) < 1)] using h
