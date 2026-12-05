import OMAStatements.S_mo_326392
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_326392.main := by
  intro 𝕜 E ι _ _ _ T b eig hsym heig hne q hq
  -- Step 1: the coefficient of T^n q along b i has norm ‖eig i‖^n * ‖coefficient of q‖
  have h1 : ∀ (i : ι) (n : ℕ),
      ‖inner 𝕜 (b i) ((T ^ n) q)‖ = ‖eig i‖ ^ n * ‖inner 𝕜 (b i) q‖ := by
    intro i n
    induction n with
    | zero => simp
    | succ n ih =>
      have h : inner 𝕜 (b i) ((T ^ (n + 1)) q)
          = (starRingEnd 𝕜) (eig i) * inner 𝕜 (b i) ((T ^ n) q) := by
        rw [pow_succ', mul_apply_eq_comp, ← hsym, heig, inner_smul_left]
      rw [h, norm_mul, RCLike.norm_conj, ih, pow_succ]
      ring
  -- Step 2: Cauchy-Schwarz
  have h2 : ∀ (i : ι) (n : ℕ), ‖eig i‖ ^ n * ‖inner 𝕜 (b i) q‖ ≤ ‖(T ^ n) q‖ := by
    intro i n
    rw [← h1]
    calc ‖inner 𝕜 (b i) ((T ^ n) q)‖ ≤ ‖b i‖ * ‖(T ^ n) q‖ := norm_inner_le_norm _ _
      _ = ‖(T ^ n) q‖ := by rw [b.orthonormal.norm_eq_one i, one_mul]
  -- Step 3: every coefficient vanishes
  have h3 : ∀ i, inner 𝕜 (b i) q = 0 := by
    intro i
    by_contra hc
    have hc' : 0 < ‖inner 𝕜 (b i) q‖ := norm_pos_iff.mpr hc
    have he : 0 < ‖eig i‖ := norm_pos_iff.mpr (hne i)
    have hlim : Filter.Tendsto (fun n : ℕ => ‖eig i‖ * ‖inner 𝕜 (b i) q‖ ^ (1 / (n : ℝ)))
        Filter.atTop (nhds (‖eig i‖ * 1)) := by
      apply Filter.Tendsto.const_mul
      have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have h := (Real.continuousAt_const_rpow (a := ‖inner 𝕜 (b i) q‖) (b := 0)
        hc'.ne').tendsto.comp h0
      simpa [Function.comp_def] using h
    have hle : ∀ᶠ n : ℕ in Filter.atTop,
        ‖eig i‖ * ‖inner 𝕜 (b i) q‖ ^ (1 / (n : ℝ)) ≤ ‖(T ^ n) q‖ ^ (1 / (n : ℝ)) := by
      filter_upwards [Filter.eventually_gt_atTop 0] with n hn
      have hn' : n ≠ 0 := hn.ne'
      have h4 : (‖eig i‖ ^ n * ‖inner 𝕜 (b i) q‖) ^ (1 / (n : ℝ))
          ≤ ‖(T ^ n) q‖ ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow (by positivity) (h2 i n) (by positivity)
      rw [Real.mul_rpow (by positivity) hc'.le] at h4
      rwa [one_div, Real.pow_rpow_inv_natCast he.le hn', ← one_div] at h4
    have hfin := le_of_tendsto_of_tendsto hlim hq hle
    linarith
  -- Step 4: a vector with all coefficients zero is zero
  have h5 : b.repr q = 0 := by
    ext i
    rw [b.repr_apply_apply]
    simpa using h3 i
  simpa using h5
