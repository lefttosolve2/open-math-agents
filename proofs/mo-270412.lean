import OMAStatements.S_mo_270412

open Filter Set
open scoped Topology

namespace OMA.S_mo_270412

private theorem sinc_zero : sinc 0 = 1 := by
  simp [sinc, dslope_same]

private theorem sinc_of_ne_zero {z : ℂ} (hz : z ≠ 0) : sinc z = Complex.sin z / z := by
  simp [sinc, dslope_of_ne _ hz, slope_def_field]

private theorem sinc_differentiable : Differentiable ℂ sinc := by
  rw [← differentiableOn_univ, sinc, Complex.differentiableOn_dslope (by simp : Set.univ ∈ 𝓝 (0 : ℂ))]
  exact Complex.differentiable_sin.differentiableOn

private theorem exp_mul_I_bound (z : ℂ) : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
  rw [Complex.norm_exp, Complex.mul_I_re]
  exact Real.exp_le_exp.mpr (neg_le_abs _)

private theorem norm_sin_bound (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have hneg := exp_mul_I_bound (-z)
  rw [Complex.neg_im, abs_neg] at hneg
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  exact (norm_sub_le _ _).trans (by linarith [exp_mul_I_bound z])

private theorem norm_cos_bound (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  have hneg := exp_mul_I_bound (-z)
  rw [Complex.neg_im, abs_neg] at hneg
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  exact (norm_add_le _ _).trans (by linarith [exp_mul_I_bound z])

private theorem norm_sinc_bound (z : ℂ) : ‖sinc z‖ ≤ Real.exp |z.im| := by
  by_cases hz : z = 0
  · simp [hz, sinc_zero]
  rw [sinc_of_ne_zero hz, norm_div, div_le_iff₀ (norm_pos_iff.mpr hz)]
  have hb : ∀ w ∈ segment ℝ (0 : ℂ) z, ‖deriv Complex.sin w‖ ≤ Real.exp |z.im| := by
    intro w hw
    rw [Complex.deriv_sin]
    apply (norm_cos_bound w).trans (Real.exp_le_exp.mpr ?_)
    rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
    simp only [smul_zero, zero_add, Complex.smul_im, smul_eq_mul, abs_mul, abs_of_nonneg hb]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  simpa using (convex_segment (𝕜 := ℝ) (0 : ℂ) z).norm_image_sub_le_of_norm_deriv_le
    (fun w _ => Complex.differentiableAt_sin) hb
    (left_mem_segment ℝ (0 : ℂ) z) (right_mem_segment ℝ (0 : ℂ) z)

private theorem norm_sinc_mul_re (z : ℂ) : |z.re| * ‖sinc z‖ ≤ Real.exp |z.im| := by
  by_cases hz : z = 0
  · simp [hz]
  rw [sinc_of_ne_zero hz, norm_div]
  calc
    |z.re| * (‖Complex.sin z‖ / ‖z‖) ≤ ‖z‖ * (‖Complex.sin z‖ / ‖z‖) :=
      mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (by positivity)
    _ = ‖Complex.sin z‖ := by field_simp
    _ ≤ _ := norm_sin_bound z

private noncomputable def scale (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

private theorem scale_pos (k : ℕ) : 0 < scale k := by
  unfold scale
  positivity

private theorem norm_scaled (k : ℕ) (z : ℂ) : ‖(scale k : ℂ) * z‖ = scale k * ‖z‖ := by
  rw [norm_mul, Complex.norm_of_nonneg (scale_pos k).le]

private theorem abs_scaled_im (k : ℕ) (z : ℂ) :
    |((scale k : ℂ) * z).im| = scale k * |z.im| := by
  simp [Complex.mul_im, abs_mul, abs_of_nonneg (scale_pos k).le]

private theorem abs_scaled_re (k : ℕ) (z : ℂ) :
    |((scale k : ℂ) * z).re| = scale k * |z.re| := by
  simp [Complex.mul_re, abs_mul, abs_of_nonneg (scale_pos k).le]

private theorem scale_summable : Summable scale := by
  unfold scale
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

private theorem scale_sum_le (s : Finset ℕ) : ∑ k ∈ s, scale k ≤ 2 := by
  have hs := scale_summable.sum_le_tsum s (fun k _ => (scale_pos k).le)
  have ht : ∑' k, scale k = 2 := by
    unfold scale
    rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
    norm_num
  rwa [ht] at hs

-- On each compact set the factors differ from one by a summable geometric bound.
private theorem product_locally_uniform :
    HasProdLocallyUniformlyOn (fun k z => sinc ((scale k : ℂ) * z)) F Set.univ := by
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
  intro K _ hK
  have ho : (fun z => sinc z - 1) =O[𝓝 (0 : ℂ)] fun z => z := by
    simpa [sinc_zero] using (sinc_differentiable 0).hasDerivAt.isBigO_sub
  obtain ⟨c, hc, hloc⟩ := ho.exists_pos
  obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.mp hloc.bound
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  have ht : Tendsto (fun k => scale k * M) atTop (𝓝 0) := by
    simpa [scale] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_const M
  have hs := Summable.hasProdUniformlyOn_nat_one_add
    (f := fun k z => sinc ((scale k : ℂ) * z) - 1) hK
    (u := fun k => (c * M) * scale k) (scale_summable.mul_left (c * M)) ?_ ?_
  · change HasProdUniformlyOn (fun k z => sinc ((scale k : ℂ) * z))
      (fun z => ∏' k, sinc ((scale k : ℂ) * z)) K
    simpa [scale] using hs
  · filter_upwards [ht.eventually_lt_const hδ] with k hk z hz
    have hb : ‖(scale k : ℂ) * z‖ ≤ scale k * M := by
      rw [norm_scaled]
      exact mul_le_mul_of_nonneg_left (hM z hz) (scale_pos k).le
    exact (hδball (mem_ball_zero_iff.mpr (hb.trans_lt hk))).trans
      ((mul_le_mul_of_nonneg_left hb hc.le).trans_eq (by ring))
  · intro k
    exact ((sinc_differentiable.continuous.comp (continuous_const.mul continuous_id)).sub
      continuous_const).continuousOn

-- Use reciprocal decay on the first n factors and the exponential bound on the tail.
private theorem product_bound (n : ℕ) (z : ℂ) :
    |z.re| ^ n * ‖F z‖ ≤ (∏ k ∈ Finset.range n, (scale k)⁻¹) * Real.exp (2 * |z.im|) := by
  let f := fun k => sinc ((scale k : ℂ) * z)
  let s := Finset.range n
  let A := ∏ k ∈ s, (scale k)⁻¹
  have hA : 0 ≤ A := Finset.prod_nonneg fun k _ => (inv_pos.mpr (scale_pos k)).le
  have hs : ‖∏ k ∈ s, f k‖ * |z.re| ^ n ≤ A * Real.exp (∑ k ∈ s, scale k * |z.im|) := by
    change _ ≤ (∏ k ∈ s, (scale k)⁻¹) * Real.exp (∑ k ∈ s, scale k * |z.im|)
    rw [norm_prod, ← Finset.card_range n, ← Finset.prod_const, ← Finset.prod_mul_distrib,
      Real.exp_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro k _
    have h := norm_sinc_mul_re ((scale k : ℂ) * z)
    rw [abs_scaled_re] at h
    dsimp [f]
    rw [← div_eq_inv_mul, le_div_iff₀ (scale_pos k)]
    calc
      ‖sinc ((scale k : ℂ) * z)‖ * |z.re| * scale k =
          scale k * |z.re| * ‖sinc ((scale k : ℂ) * z)‖ := by ring
      _ ≤ _ := by rwa [abs_scaled_im] at h
  have ht (t : Finset ℕ) : ‖∏ k ∈ t, f k‖ ≤ Real.exp (∑ k ∈ t, scale k * |z.im|) := by
    rw [norm_prod, Real.exp_sum]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun k _ => by
      simpa only [f, abs_scaled_im] using norm_sinc_bound ((scale k : ℂ) * z))
  have hp : HasProd f (F z) := product_locally_uniform.hasProd (Set.mem_univ z)
  apply le_of_tendsto ((continuous_norm.continuousAt.tendsto.comp hp).const_mul _)
  filter_upwards [eventually_ge_atTop s] with t hst
  change s ⊆ t at hst
  change |z.re| ^ n * ‖∏ k ∈ t, f k‖ ≤ _
  rw [← Finset.prod_sdiff hst (f := f), norm_mul]
  calc
    _ = ‖∏ k ∈ t \ s, f k‖ * (‖∏ k ∈ s, f k‖ * |z.re| ^ n) := by ring
    _ ≤ Real.exp (∑ k ∈ t \ s, scale k * |z.im|) *
        (A * Real.exp (∑ k ∈ s, scale k * |z.im|)) :=
      mul_le_mul (ht _) hs (by positivity) (Real.exp_nonneg _)
    _ = A * Real.exp (∑ k ∈ t, scale k * |z.im|) := by
      rw [mul_comm _ (A * _), mul_assoc, ← Real.exp_add, add_comm,
        Finset.sum_sdiff hst]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (scale_sum_le t) (abs_nonneg _)

end OMA.S_mo_270412

open OMA.S_mo_270412

theorem OMA.solution : type_of% @OMA.S_mo_270412.main := by
  refine ⟨by simp [F, sinc_zero], ?_, 2, by norm_num, ?_⟩
  · rw [← differentiableOn_univ]
    apply (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp
      product_locally_uniform).differentiableOn _ isOpen_univ
    exact Filter.Eventually.of_forall fun s =>
      DifferentiableOn.fun_finsetProd (u := s) fun k _ =>
        (sinc_differentiable.comp (by fun_prop :
          Differentiable ℂ (fun z : ℂ => (scale k : ℂ) * z))).differentiableOn
  intro n
  let A := ∏ k ∈ Finset.range n, (scale k)⁻¹
  have hA : 0 ≤ A := Finset.prod_nonneg fun k _ => (inv_pos.mpr (scale_pos k)).le
  refine ⟨1 + A, by linarith, fun z => ?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  have h0 : ‖F z‖ ≤ Real.exp (2 * |z.im|) := by simpa using product_bound 0 z
  have hn := product_bound n z
  change |z.re| ^ n * ‖F z‖ ≤ A * _ at hn
  linear_combination h0 + hn
