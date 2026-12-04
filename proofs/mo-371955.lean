import OMAStatements.S_mo_371955
import Mathlib

open OMA.S_mo_371955
open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_371955.main := by
  intro f
  have hI : ∀ t ≥ (1:ℝ), ∫ s in (0:ℝ)..t, f s = 1 := by
    intro t ht
    rw [intervalIntegral.integral_of_le (by linarith)]
    simp only [f]
    rw [MeasureTheory.integral_indicator measurableSet_Iic,
      MeasureTheory.Measure.restrict_restrict measurableSet_Iic]
    have e : Iic (1:ℝ) ∩ Ioc 0 t = Ioc 0 1 := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1⟩
      · rintro ⟨h2, h1⟩; exact ⟨h1, h2, by linarith⟩
    rw [e]
    simp
  refine ⟨hI, ?_, ?_⟩
  · rw [intervalIntegral.integral_congr (g := fun t : ℝ => t)]
    · rw [integral_id]; norm_num
    · intro t ht
      simp only [uIcc_of_le zero_le_one, mem_Icc] at ht
      simp [f, ht.2]
  · intro h
    apply not_integrableOn_Ioi_inv (a := 1)
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [mem_Ioi] at ht
    have ht0 : t ≠ 0 := (by linarith : (0:ℝ) < t).ne'
    beta_reduce
    rw [hI t ht.le]
    field_simp
