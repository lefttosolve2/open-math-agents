import OMAStatements.S_mo_409804
import Mathlib

open OMA.S_mo_409804

namespace OMA.P_mo_409804

open MeasureTheory ProbabilityTheory Set Filter Topology

theorem cdf_continuous : Continuous (cdf (gaussianReal 0 1)) := by
  set F := cdf (gaussianReal 0 1)
  rw [continuous_iff_continuousAt]
  intro x
  haveI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hleft : Function.leftLim F x = F x := by
    have h1 := F.measure_singleton x
    rw [measure_cdf, measure_singleton] at h1
    have h2 : F x - Function.leftLim F x ≤ 0 := by
      have := (ENNReal.ofReal_eq_zero.mp h1.symm); linarith
    have h3 : Function.leftLim F x ≤ F x := F.mono.leftLim_le le_rfl
    linarith
  have hl : ContinuousWithinAt F (Iio x) x :=
    (Monotone.continuousWithinAt_Iio_iff_leftLim_eq F.mono).2 hleft
  rw [continuousAt_iff_continuous_left_right]
  exact ⟨continuousWithinAt_Iio_iff_Iic.mp hl, F.right_continuous x⟩

theorem exists_quantile (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ t : ℝ, gaussianReal 0 1 (Iic t) = ENNReal.ofReal p := by
  have h1 : ∃ a, cdf (gaussianReal 0 1) a ≤ p := by
    obtain ⟨a, ha⟩ := ((tendsto_order.1 (tendsto_cdf_atBot (gaussianReal 0 1))).2 p hp0).exists
    exact ⟨a, ha.le⟩
  have h2 : ∃ b, p ≤ cdf (gaussianReal 0 1) b := by
    obtain ⟨b, hb⟩ := ((tendsto_order.1 (tendsto_cdf_atTop (gaussianReal 0 1))).1 p hp1).exists
    exact ⟨b, hb.le⟩
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge cdf_continuous h1 h2
  exact ⟨t, by rw [← ofReal_cdf, ht]⟩

end OMA.P_mo_409804

open OMA.P_mo_409804 MeasureTheory ProbabilityTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_409804.main := by
  intro n k hk ε hε
  refine ⟨fun V A => measure_mono fun x hx => ⟨x, hx, 0, V.zero_mem, by simp [hε], by simp⟩, ?_⟩
  intro p hp0 hp1
  obtain ⟨t, ht⟩ := exists_quantile p hp0 hp1
  let j : Fin n := ⟨n - 1, by omega⟩
  let φ : (Fin k → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun w i => if h : (i : ℕ) < k then w ⟨i, h⟩ else 0
      map_add' := fun w w' => by funext i; split_ifs <;> simp [*]
      map_smul' := fun c w => by funext i; split_ifs <;> simp [*] }
  have hφ : Function.Injective φ := by
    intro w w' h
    funext i
    have := congrFun h ⟨i, by omega⟩
    simpa [φ, i.2] using this
  refine ⟨LinearMap.range φ, by rw [LinearMap.finrank_range_of_inj hφ]; simp, ?_⟩
  refine ⟨Function.eval j ⁻¹' Iic t, measurable_pi_apply j measurableSet_Iic, ?_, ?_⟩
  · rw [gauss, (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) j).measure_preimage
      measurableSet_Iic.nullMeasurableSet, ht]
  · have hE : expand (LinearMap.range φ) (Function.eval j ⁻¹' Iic t) ε =
        Function.eval j ⁻¹' Iic t := by
      ext x
      constructor
      · rintro ⟨a, ha, v, ⟨w, rfl⟩, -, rfl⟩
        have : φ w j = 0 := by
          show (if h : (j : ℕ) < k then w ⟨j, h⟩ else 0) = 0
          rw [dif_neg (by simp [j]; omega)]
        simp only [mem_preimage, Function.eval, Pi.add_apply, this, zero_add] at ha ⊢
        exact ha
      · intro hx
        exact ⟨x, hx, 0, Submodule.zero_mem _, by simp [hε], by simp⟩
    rw [hE, gauss, (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) j).measure_preimage
      measurableSet_Iic.nullMeasurableSet, ht]
