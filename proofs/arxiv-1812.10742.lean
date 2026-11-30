import OMAStatements.S_arxiv_1812_10742

open OMA.S_arxiv_1812_10742
open Filter MeasureTheory Set
open scoped Topology

private lemma base_pos {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    0 < 1 + x ^ 2 / ν := by positivity

private lemma kernel_pos {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    0 < densityKernel ν x :=
  Real.rpow_pos_of_pos (base_pos hν x) _

private lemma kernel_cont {ν : ℝ} (hν : 0 < ν) : Continuous (densityKernel ν) := by
  unfold densityKernel
  exact (continuous_const.add ((continuous_id.pow 2).div_const ν)).rpow_const
    fun x => Or.inl (base_pos hν x).ne'

private lemma kernel_le_one {ν : ℝ} (hν : 0 < ν) (x : ℝ) : densityKernel ν x ≤ 1 := by
  unfold densityKernel
  exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity)) (by linarith)

private lemma kernel_integrable {ν : ℝ} (hν : 0 < ν) (a : ℝ) :
    IntegrableOn (densityKernel ν) (Ioi a) := by
  let c := max a 1
  have hc : 0 < c := zero_lt_one.trans_le (le_max_right _ _)
  have hIc : IntegrableOn (densityKernel ν) (Ioc a c) :=
    (kernel_cont hν).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hTail : IntegrableOn (densityKernel ν) (Ioi c) := by
    have hPow : IntegrableOn (fun x : ℝ => x ^ (-(ν + 1))) (Ioi c) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hc
    refine (hPow.const_mul (ν ^ ((ν + 1) / 2))).mono'
      (kernel_cont hν).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := hc.trans hx
    rw [Real.norm_eq_abs, abs_of_pos (kernel_pos hν x)]
    unfold densityKernel
    calc
      _ ≤ (x ^ (2 : ℕ) / ν) ^ (-(ν + 1) / 2) := by
        apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
        linarith
      _ = _ := by
        rw [Real.div_rpow (by positivity) hν.le, div_eq_mul_inv,
          ← Real.rpow_natCast_mul hx'.le, ← Real.rpow_neg hν.le]
        norm_num
        ring_nf
  have hu := hIc.union hTail
  rwa [Ioc_union_Ioi_eq_Ioi (le_max_left _ _)] at hu

private lemma tail_sub {ν : ℝ} (hν : 0 < ν) (a b : ℝ) :
    kernelTail ν a - kernelTail ν b = ∫ y in a..b, densityKernel ν y :=
  intervalIntegral.integral_Ioi_sub_Ioi' (kernel_integrable hν a) (kernel_integrable hν b)

private lemma tail_cont {ν : ℝ} (hν : 0 < ν) : Continuous (kernelTail ν) := by
  have hInt : Continuous (fun x : ℝ => ∫ y in 0..x, densityKernel ν y) := by
    apply intervalIntegral.continuous_primitive
    intro a b
    exact (kernel_cont hν).intervalIntegrable a b
  refine ((continuous_const (y := kernelTail ν 0)).sub hInt).congr ?_
  intro x
  change kernelTail ν 0 - (∫ y in 0..x, densityKernel ν y) = kernelTail ν x
  linarith [tail_sub hν 0 x]

private lemma tail_nonneg {ν : ℝ} (hν : 0 < ν) (x : ℝ) : 0 ≤ kernelTail ν x :=
  integral_nonneg fun _ => (kernel_pos hν _).le

private lemma tail_strictAnti {ν : ℝ} (hν : 0 < ν) : StrictAnti (kernelTail ν) := by
  intro a b hab
  have hp : 0 < ∫ y in a..b, densityKernel ν y := by
    apply intervalIntegral.integral_pos hab (kernel_cont hν).continuousOn
      (fun x _ => (kernel_pos hν x).le)
    exact ⟨(a+b)/2, ⟨by linarith, by linarith⟩, kernel_pos hν _⟩
  linarith [tail_sub hν a b]

private lemma tail_pos {ν : ℝ} (hν : 0 < ν) (x : ℝ) : 0 < kernelTail ν x :=
  (tail_nonneg hν (x + 1)).trans_lt (tail_strictAnti hν (by linarith))

/-- Multiplying the density kernel by `1 + x² / ν` gives the factor used in the
comparison for the integral on the upper tail. -/
private noncomputable def antiderivativeFactor (ν x : ℝ) : ℝ :=
  (1 + x ^ 2 / ν) ^ (-(ν - 1) / 2)

private lemma factor_eq {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    antiderivativeFactor ν x = densityKernel ν x * (1 + x ^ 2 / ν) := by
  unfold antiderivativeFactor densityKernel
  calc
    _ = (1 + x ^ 2 / ν) ^ (-(ν + 1) / 2 + 1) := by ring_nf
    _ = _ := by rw [Real.rpow_add (base_pos hν x), Real.rpow_one]

private lemma factor_deriv {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    HasDerivAt (antiderivativeFactor ν) (-((ν - 1) * x / ν) * densityKernel ν x) x := by
  have hbase : HasDerivAt (fun y : ℝ => 1 + y ^ 2 / ν) (2 * x / ν) x := by
    simpa using (((hasDerivAt_id x).pow 2).div_const ν).const_add 1
  have h := hbase.rpow_const (p := -(ν - 1) / 2) (Or.inl (base_pos hν x).ne')
  convert h using 1
  · rfl
  unfold densityKernel
  rw [show -(ν - 1) / 2 - 1 = -(ν + 1) / 2 by ring]
  ring

private lemma factor_le_one {ν : ℝ} (hν : 1 ≤ ν) (x : ℝ) :
    antiderivativeFactor ν x ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity)) (by linarith)

private lemma factor_pos {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    0 < antiderivativeFactor ν x :=
  Real.rpow_pos_of_pos (base_pos hν x) _

/-- Differentiating the factor divided by `x` gives the density kernel times
`-(1 + x⁻²)`. Integrating bounds the tail uniformly over the degrees of freedom. -/
private lemma tail_bounds {ν x : ℝ} (hν : 1 ≤ ν) (hx : 0 < x) :
    kernelTail ν x ≤ antiderivativeFactor ν x / x ∧
      antiderivativeFactor ν x / x ≤ (1 + 1 / x ^ 2) * kernelTail ν x := by
  have hν' : 0 < ν := zero_lt_one.trans_le hν
  let q (y : ℝ) := antiderivativeFactor ν y / y
  let f (y : ℝ) := densityKernel ν y * (1 + 1 / y ^ 2)
  have hderiv : ∀ y ∈ Ici x, HasDerivAt q (-f y) y := by
    intro y hy
    have hy' := hx.trans_le hy
    have h := (factor_deriv hν' y).div (hasDerivAt_id y) hy'.ne'
    refine h.congr_deriv ?_
    change _ = -(densityKernel ν y * (1 + 1 / y ^ 2))
    simp only [id_eq]
    rw [factor_eq hν']
    field_simp
    ring
  let K := 1 + 1 / x ^ 2
  have hK (y : ℝ) (hy : y ∈ Ioi x) : f y ≤ densityKernel ν y * K := by
    have hb : 1 / y ^ 2 ≤ 1 / x ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith [hy.out, hx])
    exact mul_le_mul_of_nonneg_left (add_le_add_right hb 1) (kernel_pos hν' y).le
  have hlow (y : ℝ) : densityKernel ν y ≤ f y := by
    change _ ≤ densityKernel ν y * (1 + 1 / y ^ 2)
    simpa using mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (a := (1 : ℝ)) (by positivity : 0 ≤ 1 / y ^ 2))
      (kernel_pos hν' y).le
  have hfi : IntegrableOn f (Ioi x) := by
    refine ((kernel_integrable hν' x).mul_const K).mono' ?_ ?_
    · exact ((kernel_cont hν').measurable.mul
        (measurable_const.add (measurable_const.div (measurable_id.pow_const 2)))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg ((kernel_pos hν' y).le.trans (hlow y))]
      exact hK y hy
  have hq₁ : Tendsto q atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_inv_atTop_zero ?_ ?_
    · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with y hy
      exact div_nonneg (factor_pos hν' y).le hy.out.le
    · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with y hy
      rw [← one_div]
      exact div_le_div_of_nonneg_right (factor_le_one hν y) hy.out.le
  have hInt := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hfi.neg hq₁
  rw [integral_neg, zero_sub, neg_inj] at hInt
  have hUpper := setIntegral_mono_on hfi ((kernel_integrable hν' x).mul_const K)
    measurableSet_Ioi hK
  have hLower := setIntegral_mono_on (kernel_integrable hν' x) hfi
    measurableSet_Ioi (fun y _ => hlow y)
  rw [integral_mul_const, hInt, mul_comm] at hUpper
  rw [hInt] at hLower
  exact ⟨hLower, hUpper⟩

private lemma tail_at_zero_le {ν : ℝ} (hν : 1 ≤ ν) : kernelTail ν 0 ≤ 2 := by
  have hν' : 0 < ν := zero_lt_one.trans_le hν
  have h1 : kernelTail ν 1 ≤ 1 := by
    simpa using (tail_bounds hν zero_lt_one).1.trans
      (show antiderivativeFactor ν 1 / 1 ≤ 1 by simpa using factor_le_one hν 1)
  have h01 : (∫ x in (0 : ℝ)..1, densityKernel ν x) ≤ 1 := by
    simpa using intervalIntegral.integral_mono_on zero_le_one
      ((kernel_cont hν').intervalIntegrable 0 1) (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
      (fun x _ => kernel_le_one hν' x)
  linarith [tail_sub hν' 0 1]

private lemma kernel_exp_le {ν : ℝ} (hν : 1 ≤ ν) (x : ℝ) :
    Real.exp (-(x ^ 2)) ≤ densityKernel ν x := by
  have hν' : 0 < ν := zero_lt_one.trans_le hν
  unfold densityKernel
  rw [Real.rpow_def_of_pos (base_pos hν' x)]
  apply Real.exp_le_exp.mpr
  have hlog : Real.log (1 + x ^ 2 / ν) ≤ x ^ 2 / ν := by
    simpa using Real.log_le_sub_one_of_pos (base_pos hν' x)
  have hA := mul_le_mul_of_nonneg_right hlog (show 0 ≤ (ν + 1) / 2 by positivity)
  have hB : (x ^ 2 / ν) * ((ν + 1) / 2) ≤ x ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hν']
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ ν - 1 by linarith)]
  linarith

private lemma tail_lower {ν B : ℝ} (hν : 1 ≤ ν) (hB : 0 ≤ B) :
    Real.exp (-((B + 1) ^ 2)) ≤ kernelTail ν B := by
  have hν' : 0 < ν := zero_lt_one.trans_le hν
  have hInt : Real.exp (-((B + 1) ^ 2)) ≤ ∫ x in B..B+1, densityKernel ν x := by
    have h := intervalIntegral.integral_mono_on (show B ≤ B+1 by linarith)
      (intervalIntegrable_const (μ := volume) (c := Real.exp (-((B + 1) ^ 2))))
      ((kernel_cont hν').intervalIntegrable B (B+1)) (fun x hx =>
        (Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2])).trans (kernel_exp_le hν x))
    simpa using h
  linarith [tail_sub hν' B (B+1), tail_nonneg hν' (B+1)]

private lemma exists_location {ν : ℝ} (hν : 0 < ν) {k : ℕ} (hk : 2 < k) :
    ∃ b : ℝ, 0 < b ∧ kernelTail ν b = (2 * kernelTail ν 0) / k := by
  let target := (2 * kernelTail ν 0) / (k : ℝ)
  have hk' : (2 : ℝ) < k := by exact_mod_cast hk
  have h0 := tail_pos hν 0
  have ht : 0 < target := by positivity
  have ht0 : target < kernelTail ν 0 := by
    apply (div_lt_iff₀ (by positivity : 0 < (k : ℝ))).2
    nlinarith
  have hLim : Tendsto (kernelTail ν) atTop (𝓝 0) := tendsto_integral_Ioi_zero tendsto_id
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 (hLim.eventually (gt_mem_nhds ht))
  let B := max b₀ 1
  have hB : 0 ≤ B := zero_le_one.trans (le_max_right _ _)
  obtain ⟨b, hb, he⟩ := intermediate_value_Icc' hB (tail_cont hν).continuousOn
    (show target ∈ Icc (kernelTail ν B) (kernelTail ν 0) from
      ⟨(hb₀ B (le_max_left _ _)).le, ht0.le⟩)
  exact ⟨b, (tail_strictAnti hν).lt_iff_gt.1 (he.trans_lt ht0), he⟩

private lemma location_tendsto {ν b : ℕ → ℝ} (hν : Tendsto ν atTop atTop)
    (hb : ∀ᶠ k in atTop, kernelTail (ν k) (b k) = (2 * kernelTail (ν k) 0) / k) :
    Tendsto b atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  let C := max B 0
  have hC : 0 ≤ C := le_max_right _ _
  let c := Real.exp (-((C + 1) ^ 2))
  have hc : 0 < c := Real.exp_pos _
  have hlim : Tendsto (fun k : ℕ => (4 : ℝ) / k) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 4
  filter_upwards [hb, hν.eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds hc)]
    with k hk hνk hsmall
  have hden : (2 * kernelTail (ν k) 0) / (k : ℝ) ≤ (4 : ℝ) / k :=
    div_le_div_of_nonneg_right (by linarith [tail_at_zero_le hνk]) (Nat.cast_nonneg k)
  have ht : kernelTail (ν k) (b k) < kernelTail (ν k) C :=
    hk.trans_lt ((hden.trans_lt hsmall).trans_le (tail_lower hνk hC))
  exact (le_max_left _ _).trans ((tail_strictAnti (zero_lt_one.trans_le hνk)).lt_iff_gt.1 ht).le

private lemma tail_correction {ν z : ℕ → ℝ} (hν : ∀ᶠ k in atTop, 1 ≤ ν k)
    (hz : Tendsto z atTop atTop) :
    Tendsto (fun k => (antiderivativeFactor (ν k) (z k) / z k) /
      kernelTail (ν k) (z k)) atTop (𝓝 1) := by
  have hsq : Tendsto (fun k => z k ^ 2) atTop atTop := by
    simpa only [pow_two] using hz.atTop_mul_atTop₀ hz
  have hInv : Tendsto (fun k => 1 / z k ^ 2) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hsq
  have hu : Tendsto (fun k => 1 + 1 / z k ^ 2) atTop (𝓝 1) := by
    simpa using hInv.const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hν, hz.eventually_gt_atTop 0] with k hk hkz
    have ht := tail_pos (zero_lt_one.trans_le hk) (z k)
    exact (le_div_iff₀ ht).2 (by simpa using (tail_bounds hk hkz).1)
  · filter_upwards [hν, hz.eventually_gt_atTop 0] with k hk hkz
    have ht := tail_pos (zero_lt_one.trans_le hk) (z k)
    exact (div_le_iff₀ ht).2 (tail_bounds hk hkz).2

private lemma log_linear_limit {u v : ℕ → ℝ} {c : ℝ}
    (hu : Tendsto u atTop (𝓝 0))
    (hv : Tendsto (fun k => v k * u k) atTop (𝓝 c)) :
    Tendsto (fun k => v k * Real.log (1 + u k)) atTop (𝓝 c) := by
  let L := Function.update (fun s : ℝ => Real.log (1 + s) / s) 0 1
  have hDeriv : HasDerivAt (fun s : ℝ => Real.log (1 + s)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
  have hCL : ContinuousAt L 0 := by
    simpa [L] using hDeriv.continuousAt_div
  have hL : Tendsto (fun k => L (u k)) atTop (𝓝 1) := by
    simpa [L, Function.comp_def] using hCL.tendsto.comp hu
  refine (show Tendsto (fun k => (v k * u k) * L (u k)) atTop (𝓝 c) by
    simpa using hv.mul hL).congr ?_
  intro k
  by_cases hk : u k = 0
  · simp [hk]
  · simp only [L, Function.update_of_ne hk]
    field_simp

private lemma relative_scale_tendsto {ν b a : ℕ → ℝ} (hν : Tendsto ν atTop atTop)
    (hb : Tendsto b atTop atTop)
    (ha : ∀ᶠ k in atTop, a k = (ν k + b k ^ 2) / ((ν k - 1) * b k)) :
    Tendsto (fun k => a k / b k) atTop (𝓝 0) := by
  have hν₁ : Tendsto (fun k => ν k - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) hν
  have hνi : Tendsto (fun k => (ν k - 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hν₁
  have hbi : Tendsto (fun k => (b k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hb
  have hR : Tendsto (fun k => (1 + (ν k - 1)⁻¹) * ((b k)⁻¹) ^ 2 + (ν k - 1)⁻¹)
      atTop (𝓝 0) := by
    simpa using ((hνi.const_add 1).mul (hbi.pow 2)).add hνi
  refine hR.congr' ?_
  filter_upwards [ha, hb.eventually_gt_atTop 0, hν.eventually_gt_atTop 1] with k hk hkb hkν
  rw [hk]
  field_simp [hkb.ne', sub_ne_zero.mpr hkν.ne']
  ring

private lemma shifted_factor_ratio {ν b a : ℕ → ℝ} (hν : Tendsto ν atTop atTop)
    (hb : Tendsto b atTop atTop)
    (ha : ∀ᶠ k in atTop, a k = (ν k + b k ^ 2) / ((ν k - 1) * b k)) (x : ℝ) :
    let z k := b k + a k * x
    Tendsto (fun k => antiderivativeFactor (ν k) (z k) / antiderivativeFactor (ν k) (b k))
      atTop (𝓝 (Real.exp (-x))) := by
  dsimp only
  let z k := b k + a k * x
  let u k := (z k ^ 2 - b k ^ 2) / (ν k + b k ^ 2)
  let v k := (ν k - 1) / 2
  have hrel := relative_scale_tendsto hν hb ha
  have huv : Tendsto (fun k => v k * u k) atTop (𝓝 x) := by
    have h := (((hrel.mul_const (x / 2)).const_add 1).const_mul x)
    simp only [zero_mul, add_zero, mul_one] at h
    refine h.congr' ?_
    filter_upwards [ha, hb.eventually_gt_atTop 0, hν.eventually_gt_atTop 1]
      with k hk hkb hkν
    have hn : 0 < ν k := by linarith
    have hden : 0 < ν k + b k ^ 2 := by positivity
    dsimp [u, v, z]
    rw [hk]
    field_simp [hkb.ne', hden.ne', sub_ne_zero.mpr hkν.ne']
    ring
  have hvT : Tendsto v atTop atTop := by
    exact (tendsto_atTop_add_const_right _ (-1) hν).atTop_div_const (by norm_num)
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := huv.mul (tendsto_inv_atTop_zero.comp hvT)
    simp only [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hvT.eventually_gt_atTop 0] with k hk
    change v k * u k * (v k)⁻¹ = u k
    field_simp
  have hLog := log_linear_limit hu huv
  have hExp := (Real.continuous_exp.tendsto (-x)).comp hLog.neg
  refine hExp.congr' ?_
  filter_upwards [hν.eventually_gt_atTop 1] with k hk
  have hkν : 0 < ν k := by linarith
  have hB := base_pos hkν (b k)
  have hZ := base_pos hkν (z k)
  have hbase : (1 + z k ^ 2 / ν k) / (1 + b k ^ 2 / ν k) = 1 + u k := by
    have hd : 0 < ν k + b k ^ 2 := by positivity
    dsimp [u]
    field_simp [hkν.ne', hd.ne']
    ring
  change Real.exp (-(v k * Real.log (1 + u k))) = _
  rw [← hbase, ← neg_mul, mul_comm (-v k), ← Real.rpow_def_of_pos (div_pos hZ hB) (-(v k))]
  rw [Real.div_rpow hZ.le hB.le]
  simp only [antiderivativeFactor, v, z, neg_div]

private lemma shifted_tail_ratio {ν b a : ℕ → ℝ} (hν : Tendsto ν atTop atTop)
    (hb : Tendsto b atTop atTop)
    (ha : ∀ᶠ k in atTop, a k = (ν k + b k ^ 2) / ((ν k - 1) * b k)) (x : ℝ) :
    Tendsto (fun k => kernelTail (ν k) (b k + a k * x) / kernelTail (ν k) (b k))
      atTop (𝓝 (Real.exp (-x))) := by
  let z k := b k + a k * x
  let q (k : ℕ) (y : ℝ) := (antiderivativeFactor (ν k) y / y) / kernelTail (ν k) y
  have hRel := relative_scale_tendsto hν hb ha
  have h₁ : Tendsto (fun k => 1 + a k / b k * x) atTop (𝓝 1) := by
    simpa using (hRel.mul_const x).const_add 1
  have hz : Tendsto z atTop atTop := by
    refine (hb.atTop_mul_pos zero_lt_one h₁).congr' ?_
    filter_upwards [hb.eventually_gt_atTop 0] with k hk
    dsimp [z]
    field_simp
  have hLocRatio : Tendsto (fun k => b k / z k) atTop (𝓝 1) := by
    have hi : Tendsto (fun k => (1 + a k / b k * x)⁻¹) atTop (𝓝 1) := by
      simpa using h₁.inv₀ one_ne_zero
    refine hi.congr' ?_
    filter_upwards [hb.eventually_gt_atTop 0, hz.eventually_gt_atTop 0] with k hkb hkz
    have he : 1 + a k / b k * x = z k / b k := by
      dsimp [z]
      field_simp
    rw [he, inv_div]
  have hcb : Tendsto (fun k => q k (b k)) atTop (𝓝 1) :=
    tail_correction (hν.eventually_ge_atTop 1) hb
  have hcz : Tendsto (fun k => q k (z k)) atTop (𝓝 1) :=
    tail_correction (hν.eventually_ge_atTop 1) hz
  have h := ((shifted_factor_ratio hν hb ha x).mul hLocRatio).mul (hcb.div hcz one_ne_zero)
  simp only [div_self one_ne_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [hν.eventually_gt_atTop 0, hb.eventually_gt_atTop 0, hz.eventually_gt_atTop 0]
    with k hkν hkb hkz
  change (antiderivativeFactor (ν k) (z k) / antiderivativeFactor (ν k) (b k)) *
    (b k / z k) * (q k (b k) / q k (z k)) = _
  dsimp [q]
  field_simp [(factor_pos hkν (z k)).ne', (factor_pos hkν (b k)).ne',
    (tail_pos hkν (z k)).ne', (tail_pos hkν (b k)).ne', hkb.ne', hkz.ne']
  rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_10742.main := by
  intro degrees _hdegreesPos hdegrees
  let ν (k : ℕ) : ℝ := degrees k
  have hν : Tendsto ν atTop atTop := tendsto_natCast_atTop_atTop.comp hdegrees
  have hChoose (k : ℕ) : ∃ b : ℝ, (2 < k ∧ 1 < ν k) →
      0 < b ∧ kernelTail (ν k) b = (2 * kernelTail (ν k) 0) / k := by
    by_cases h : 2 < k ∧ 1 < ν k
    · obtain ⟨b, hb⟩ := exists_location (zero_lt_one.trans h.2) h.1
      exact ⟨b, fun _ => hb⟩
    · exact ⟨1, fun hk => (h hk).elim⟩
  -- Choose the location so the probability of exceeding it in a single draw is `1 / k`.
  choose b hb using hChoose
  have hb' : ∀ᶠ k in atTop, kernelTail (ν k) (b k) = (2 * kernelTail (ν k) 0) / k := by
    filter_upwards [eventually_gt_atTop 2, hν.eventually_gt_atTop 1] with k hk hνk
    exact (hb k ⟨hk, hνk⟩).2
  have hbT := location_tendsto hν hb'
  let a (k : ℕ) := if 1 < ν k ∧ 0 < b k then (ν k + b k ^ 2) / ((ν k - 1) * b k) else 1
  have haPos (k : ℕ) : 0 < a k := by
    dsimp [a]
    split_ifs with h
    · have hn : 0 < ν k := zero_lt_one.trans h.1
      exact div_pos (by positivity) (mul_pos (sub_pos.mpr h.1) h.2)
    · norm_num
  have ha : ∀ᶠ k in atTop, a k = (ν k + b k ^ 2) / ((ν k - 1) * b k) := by
    filter_upwards [hν.eventually_gt_atTop 1, hbT.eventually_gt_atTop 0] with k hνk hbk
    exact if_pos ⟨hνk, hbk⟩
  refine ⟨b, a, haPos, fun x => ?_⟩
  let g (k : ℕ) := -(kernelTail (ν k) (b k + a k * x) / (2 * kernelTail (ν k) 0))
  have hg : Tendsto (fun k : ℕ => (k : ℝ) * g k) atTop (𝓝 (-Real.exp (-x))) := by
    refine (shifted_tail_ratio hν hbT ha x).neg.congr' ?_
    filter_upwards [hb', hν.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)]
      with k hbk hνk hk
    rw [hbk]
    dsimp [g]
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    field_simp [(tail_pos hνk 0).ne', hk'.ne']
  simpa only [studentCDF, sub_eq_add_neg, g, ν] using Real.tendsto_one_add_pow_exp_of_tendsto hg
