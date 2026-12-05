import OMAStatements.S_mo_326392
open OMA.S_mo_326392
open Filter Topology
namespace OMAAux_S_mo_326392
open Filter Topology
theorem main_aux : ∀ {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (T : E →L[𝕜] E) (b : HilbertBasis ι 𝕜 E) (eig : ι → 𝕜),
    (∀ x y, inner 𝕜 (T x) y = inner 𝕜 x (T y)) →
    (∀ i, T (b i) = eig i • b i) → (∀ i, eig i ≠ 0) →
    ∀ q : E, Tendsto (fun n : ℕ => ‖(T ^ n) q‖ ^ (1 / (n : ℝ))) atTop (𝓝 0) → q = 0  := by
  intro 𝕜 E ι _ _ _ T b eig hsa heig hne q hq
  have key : ∀ i, inner 𝕜 (b i) q = (0:𝕜) := by
    intro i
    by_contra hc
    have hpow : ∀ n : ℕ, (T ^ n) (b i) = (eig i)^n • b i := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', ContinuousLinearMap.mul_apply, ih, map_smul, heig, smul_smul, pow_succ]
    have hsym : ∀ n : ℕ, ∀ x y, inner 𝕜 ((T^n) x) y = inner 𝕜 x ((T^n) y) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro x y
        conv_lhs => rw [pow_succ', ContinuousLinearMap.mul_apply, hsa, ih]
        rw [pow_succ, ContinuousLinearMap.mul_apply]
    have hb : ‖b i‖ = 1 := b.orthonormal.1 i
    have hle : ∀ n : ℕ, ‖eig i‖^n * ‖inner 𝕜 (b i) q‖ ≤ ‖(T^n) q‖ := by
      intro n
      have h1 := norm_inner_le_norm (𝕜 := 𝕜) (b i) ((T^n) q)
      rw [← hsym, hpow, inner_smul_left, norm_mul, RCLike.norm_conj, norm_pow, hb, one_mul] at h1
      exact h1
    have hlim : Tendsto (fun n : ℕ => ‖eig i‖ * ‖inner 𝕜 (b i) q‖ ^ (1/(n:ℝ))) atTop (𝓝 (‖eig i‖ * 1)) := by
      apply Tendsto.const_mul
      have h0 : Tendsto (fun n : ℕ => (1/(n:ℝ))) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
      have := (Real.continuousAt_const_rpow (a := ‖inner 𝕜 (b i) q‖) (b := 0)
        (norm_ne_zero_iff.mpr hc)).tendsto.comp h0
      simpa [Function.comp_def] using this
    have : ‖eig i‖ * 1 ≤ 0 := by
      refine le_of_tendsto_of_tendsto hlim hq ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : n ≠ 0 := by omega
      have h2 := Real.rpow_le_rpow (by positivity) (hle n) (show (0:ℝ) ≤ 1/(n:ℝ) by positivity)
      rw [Real.mul_rpow (by positivity) (norm_nonneg _), one_div,
        Real.pow_rpow_inv_natCast (norm_nonneg _) hn0] at h2
      rw [one_div]
      exact h2
    have h3 : 0 < ‖eig i‖ := norm_pos_iff.mpr (hne i)
    linarith
  have := b.hasSum_repr q
  have h0 : (fun i => b.repr q i • b i) = fun _ => 0 := by
    funext i
    rw [b.repr_apply_apply, key, zero_smul]
  rw [h0] at this
  exact this.unique hasSum_zero
end OMAAux_S_mo_326392

theorem OMA.solution : type_of% @OMA.S_mo_326392.main := by exact @OMAAux_S_mo_326392.main_aux
