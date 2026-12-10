import OMAStatements.S_mo_100261
import Mathlib

/-!
With d the dimension and t = v ^ (1/d), we have 0 < t < 1 and t ^ d = v. The sample is a
translate of t • B, hence compact, convex, of measure t ^ d * μ B = v, and contained in B by
convexity. The set of centers c with p in the sample is the image of B under
x ↦ (1 - t)⁻¹ • (p - t • x).
-/

open scoped Pointwise in
open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_100261.main := by
  intro E _ _ _ _ _ _ μ _ B v hBc hBconv hμB hv0 hv1 t
  have hd : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hdR : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by exact_mod_cast hd
  have ht0 : 0 < t := Real.rpow_pos_of_pos hv0 _
  have ht1 : t < 1 := Real.rpow_lt_one hv0.le hv1 (one_div_pos.mpr hdR)
  have htd : t ^ Module.finrank ℝ E = v := by
    have := Real.rpow_inv_natCast_pow hv0.le hd.ne'
    simpa [t, one_div] using this
  have hBm : MeasurableSet B := hBc.isClosed.measurableSet
  refine ⟨⟨by rw [Measure.restrict_apply_univ, hμB]⟩, ?_, ?_⟩
  · intro c hc
    refine ⟨(hBc.smul t).vadd _, (hBconv.smul t).vadd _, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Set.mem_vadd_set.mp hx
      obtain ⟨b, hb, rfl⟩ := Set.mem_smul_set.mp hy
      exact hBconv hc hb (by linarith) ht0.le (by ring)
    · show μ (((1 - t) • c) +ᵥ (t • B)) = ENNReal.ofReal v
      rw [measure_vadd, Measure.addHaar_smul, hμB, mul_one, htd, abs_of_pos hv0]
  · intro p _
    rw [Measure.restrict_apply' hBm, Set.inter_comm]
    congr 2
    ext c
    have h1t : (1 - t) ≠ 0 := by linarith
    constructor
    · intro hc
      obtain ⟨y, hy, hyc⟩ := Set.mem_vadd_set.mp hc
      obtain ⟨b, hb, rfl⟩ := Set.mem_smul_set.mp hy
      refine ⟨b, hb, ?_⟩
      show (1 - t)⁻¹ • (p - t • b) = c
      rw [← hyc, vadd_eq_add, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ h1t, one_smul]
    · rintro ⟨b, hb, rfl⟩
      refine Set.mem_vadd_set.mpr ⟨t • b, Set.smul_mem_smul_set hb, ?_⟩
      rw [vadd_eq_add, smul_smul, mul_inv_cancel₀ h1t, one_smul, sub_add_cancel]
