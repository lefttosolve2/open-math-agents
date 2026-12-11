import OMAStatements.S_mo_75906
import Mathlib.Tactic

open OMA.S_mo_75906 MeasureTheory Finset Set
open scoped ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_mo_75906.main := by
  classical
  intro X _ μ m B hB a C hC
  have hd : Measurable (density B a) := by
    unfold density
    exact Finset.measurable_sum _ fun j _ => measurable_const.indicator (hB j)
  have hq : Measurable (fun x => (density B a x : ℝ≥0∞)) := hd.coe_nnreal_ennreal
  have hle (x) (hx : x ∈ C) : cover B a C ≤ density B a x := by
    apply Finset.sum_le_sum
    intro j _
    by_cases h : C ⊆ B j
    · simp [h,Set.indicator_of_mem (h hx)]
    · simp [h]
  refine ⟨?_,?_,?_⟩
  · intro x hx
    by_cases hz : density B a x = 0
    · simp [hz]
    · exact (div_le_one₀ (pos_iff_ne_zero.mpr hz)).mpr (hle x hx)
  · intro A hA
    rw [withDensity_apply _ hA]
    simp only [density,ENNReal.ofNNReal_finsetSum]
    rw [lintegral_finsetSum]
    · apply sum_congr rfl
      intro j _
      have eqf : (fun x => (((B j).indicator (fun _ => a j) x : ℝ≥0) : ℝ≥0∞)) =
          (B j).indicator (fun _ => (a j : ℝ≥0∞)) := by
        funext x
        by_cases hx : x ∈ B j <;> simp [hx]
      rw [eqf,lintegral_indicator (hB j),lintegral_const]
      simp [Measure.restrict_apply,hB,Set.inter_comm]
    · intro j _
      exact (measurable_const.indicator (hB j)).coe_nnreal_ennreal
  · intro A hA
    have hg : Measurable (fun x => ((cover B a C / density B a x : ℝ≥0) : ℝ≥0∞)) :=
      (measurable_const.div hd).coe_nnreal_ennreal
    rw [setLIntegral_withDensity_eq_setLIntegral_mul μ hq hg (hA.inter hC)]
    calc
      _ = ∫⁻ _ in A ∩ C, (cover B a C : ℝ≥0∞) ∂μ := by
        apply setLIntegral_congr_fun (hA.inter hC)
        intro x hx
        change (density B a x : ℝ≥0∞) * ↑(cover B a C / density B a x) = _
        rw [← ENNReal.coe_mul]
        congr 1
        by_cases hz : density B a x = 0
        · have hc := hle x hx.2
          rw [hz] at hc
          simp [hz,le_antisymm hc (by positivity)]
        · exact mul_div_cancel₀ _ hz
      _ = _ := by simp
