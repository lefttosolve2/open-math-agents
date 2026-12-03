import OMAStatements.S_mo_326392
import Mathlib
open Filter Topology
private theorem rootLimit (r c : ℝ) (hr : 0 ≤ r) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (r ^ n * c) ^ (n : ℝ)⁻¹) atTop (𝓝 r) := by
  have hi : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hc' : Tendsto (fun n : ℕ ↦ c ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := c)).rpow hi (.inl hc.ne')
  have base : Tendsto (fun n : ℕ ↦ r * c ^ (n : ℝ)⁻¹) atTop (𝓝 r) := by
    simpa using (tendsto_const_nhds (x := r)).mul hc'
  apply base.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.mul_rpow (pow_nonneg hr _) hc.le, ← Real.rpow_natCast, ← Real.rpow_mul hr,
    mul_inv_cancel₀ (by exact_mod_cast (by omega : n ≠ 0)), Real.rpow_one]
theorem OMA.solution : type_of% @OMA.S_mo_326392.main := by
  intro 𝕜 E ι _ _ _ T b eig hs he hn q hq
  have coeff (i : ι) : inner 𝕜 q (b i) = 0 := by
    by_contra hc
    have iter (n : ℕ) : inner 𝕜 ((T ^ n) q) (b i) = eig i ^ n * inner 𝕜 q (b i) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', ContinuousLinearMap.mul_apply, hs, he, inner_smul_right, ih, pow_succ']
        ring
    have low (n : ℕ) : ‖eig i‖ ^ n * ‖inner 𝕜 q (b i)‖ ≤ ‖(T ^ n) q‖ := by
      rw [← norm_pow, ← norm_mul, ← iter]
      simpa only [b.orthonormal.norm_eq_one i, mul_one] using norm_inner_le_norm ((T ^ n) q) (b i)
    have hle : ‖eig i‖ ≤ 0 := by
      apply le_of_tendsto_of_tendsto (rootLimit _ _ (norm_nonneg _) (norm_pos_iff.mpr hc))
        (by simpa only [one_div] using hq)
      exact Filter.Eventually.of_forall fun n => Real.rpow_le_rpow (by positivity) (low n) (by positivity)
    exact (norm_pos_iff.mpr (hn i)).not_ge hle
  apply b.repr.injective
  ext i
  simpa [HilbertBasis.repr_apply_apply] using
    (inner_eq_zero_symm.mpr (coeff i))
