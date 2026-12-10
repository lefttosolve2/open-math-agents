import OMAStatements.S_mo_100261
import Mathlib

open Set MeasureTheory in
open scoped Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_100261.main := by
  intro E _ _ _ _ _ _ μ _ B v hBc hBv hB1 hv0 hv1
  intro t
  have hd : 0 < Module.finrank ℝ E := Module.finrank_pos
  have ht0 : 0 < t := Real.rpow_pos_of_pos hv0 _
  have ht1 : t < 1 := Real.rpow_lt_one hv0.le hv1 (by positivity)
  have htd : t ^ Module.finrank ℝ E = v := by
    show (v ^ (1 / (Module.finrank ℝ E : ℝ))) ^ Module.finrank ℝ E = v
    rw [one_div, Real.rpow_inv_natCast_pow hv0.le hd.ne']
  have hBm : MeasurableSet B := hBc.isClosed.measurableSet
  refine ⟨⟨by rw [Measure.restrict_apply_univ]; exact hB1⟩, fun c hc => ⟨?_, ?_, ?_, ?_⟩, fun p hp => ?_⟩
  · unfold OMA.S_mo_100261.sample
    exact (hBc.smul t).vadd _
  · unfold OMA.S_mo_100261.sample
    exact (hBv.smul t).vadd _
  · unfold OMA.S_mo_100261.sample
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact hBv hc hx (by linarith) ht0.le (by ring)
  · unfold OMA.S_mo_100261.sample
    rw [measure_vadd, Measure.addHaar_smul, hB1, mul_one, htd, abs_of_pos hv0]
  · rw [Measure.restrict_apply' hBm, inter_comm]
    congr 1
    ext c
    simp only [mem_inter_iff, mem_setOf_eq, mem_image, OMA.S_mo_100261.sample, mem_vadd_set,
      mem_smul_set]
    have h1t : (1 - t) ≠ 0 := by linarith
    constructor
    · rintro ⟨hcB, _, ⟨x, hx, rfl⟩, hpx⟩
      refine ⟨hcB, x, hx, ?_⟩
      rw [← hpx, vadd_eq_add, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ h1t, one_smul]
    · rintro ⟨hcB, x, hx, hcx⟩
      refine ⟨hcB, _, ⟨x, hx, rfl⟩, ?_⟩
      rw [← hcx, vadd_eq_add, smul_smul, mul_inv_cancel₀ h1t, one_smul, sub_add_cancel]
