import OMAStatements.S_mo_467990

open OMA.S_mo_467990 Real Filter Topology MeasureTheory

lemma mo467990_xlim (t : ℝ) : Tendsto (fun d : ℕ => t / √(d:ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

lemma mo467990_cos_lim (t : ℝ) :
    Tendsto (fun d : ℕ => (d:ℝ) * (cos (t / √(d:ℝ)) - 1)) atTop (𝓝 (-(t ^ 2 / 2))) := by
  have key : Tendsto (fun d : ℕ => (d:ℝ) * (cos (t / √(d:ℝ)) - 1) - (-(t ^ 2 / 2))) atTop (𝓝 0) := by
    have hb : Tendsto (fun d : ℕ => 5 * t ^ 4 / (96 * (d:ℝ))) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := 5 * t ^ 4 / 96)).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ))
      refine this.congr (fun d => ?_)
      rw [div_div]
    refine squeeze_zero_norm' ?_ hb
    have hev : ∀ᶠ d : ℕ in atTop, t ^ 2 ≤ (d:ℝ) ∧ 1 ≤ d := by
      filter_upwards [eventually_ge_atTop (⌈t ^ 2⌉₊), eventually_ge_atTop 1] with d h1 h2
      exact ⟨le_trans (Nat.le_ceil _) (by exact_mod_cast h1), h2⟩
    filter_upwards [hev] with d ⟨h1, h2⟩
    have hd : (0:ℝ) < d := by exact_mod_cast h2
    have hsq : √(d:ℝ) ^ 2 = d := Real.sq_sqrt hd.le
    have hsp : 0 < √(d:ℝ) := Real.sqrt_pos.2 hd
    set x := t / √(d:ℝ) with hx
    have hx2 : x ^ 2 = t ^ 2 / d := by rw [hx, div_pow, hsq]
    have hxle : |x| ≤ 1 := by
      have : x ^ 2 ≤ 1 := by rw [hx2, div_le_one hd]; exact h1
      have h3 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith : x * x ≤ 1)
      exact h3
    have hcb := Real.cos_bound hxle
    have hx4 : |x| ^ 4 = t ^ 4 / (d:ℝ) ^ 2 := by
      have : |x| ^ 4 = (x ^ 2) ^ 2 := by
        rw [← sq_abs x]; ring
      rw [this, hx2]; field_simp
    have e : (d:ℝ) * (cos x - 1) - (-(t ^ 2 / 2)) = (d:ℝ) * (cos x - (1 - x ^ 2 / 2)) := by
      rw [hx2]; field_simp; ring
    rw [Real.norm_eq_abs, e, abs_mul, abs_of_pos hd]
    calc (d:ℝ) * |cos x - (1 - x ^ 2 / 2)| ≤ (d:ℝ) * (|x| ^ 4 * (5 / 96)) :=
          mul_le_mul_of_nonneg_left hcb hd.le
      _ = 5 * t ^ 4 / (96 * (d:ℝ)) := by rw [hx4]; field_simp
  have := key.add_const (-(t ^ 2 / 2))
  simpa using this

lemma mo467990_pw (t : ℝ) :
    Tendsto (fun d : ℕ => cos (t / √(d:ℝ)) ^ (d - 1)) atTop (𝓝 (exp (-(t ^ 2 / 2)))) := by
  have h1 := Real.tendsto_one_add_pow_exp_of_tendsto (g := fun d : ℕ => cos (t / √(d:ℝ)) - 1)
    (mo467990_cos_lim t)
  have h2 : Tendsto (fun d : ℕ => cos (t / √(d:ℝ))) atTop (𝓝 1) := by
    have := (Real.continuous_cos.tendsto 0).comp (mo467990_xlim t)
    rw [Real.cos_zero] at this
    exact this
  have h3 := h1.div h2 one_ne_zero
  rw [div_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1, (h2.eventually_ne one_ne_zero)] with d hd hne
  simp only [Pi.div_apply, add_sub_cancel]
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [pow_succ]
  field_simp

lemma mo467990_bound (d : ℕ) (hd : 2 ≤ d) (t : ℝ) (ht : |t| ≤ √(d:ℝ) * (π / 2)) :
    0 ≤ cos (t / √(d:ℝ)) ^ (d - 1) ∧ cos (t / √(d:ℝ)) ^ (d - 1) ≤ exp (-(1 / π ^ 2) * t ^ 2) := by
  have hdpos : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsp : 0 < √(d:ℝ) := Real.sqrt_pos.2 hdpos
  have hsq : √(d:ℝ) ^ 2 = d := Real.sq_sqrt hdpos.le
  set x := t / √(d:ℝ) with hx
  have hxa : |x| ≤ π / 2 := by
    rw [hx, abs_div, abs_of_pos hsp, div_le_iff₀ hsp]; linarith
  have hxa' : |x| ≤ π := by linarith [Real.pi_pos]
  have hc0 : 0 ≤ cos x := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> linarith [abs_le.1 hxa]
  refine ⟨pow_nonneg hc0 _, ?_⟩
  have h1 : cos x ≤ 1 - 2 / π ^ 2 * x ^ 2 := Real.cos_le_one_sub_mul_cos_sq hxa'
  have h2 : cos x ≤ exp (-(2 / π ^ 2 * x ^ 2)) :=
    h1.trans (by have := Real.one_sub_le_exp_neg (2 / π ^ 2 * x ^ 2); linarith)
  have h3 : cos x ^ (d - 1) ≤ exp (-(2 / π ^ 2 * x ^ 2)) ^ (d - 1) :=
    pow_le_pow_left₀ hc0 h2 _
  refine h3.trans ?_
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.2
  have hx2 : x ^ 2 = t ^ 2 / d := by rw [hx, div_pow, hsq]
  have hn : ((d - 1 : ℕ) : ℝ) = (d:ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hn, hx2]
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hpi : 0 < π ^ 2 := by positivity
  have key : (1:ℝ) / π ^ 2 * t ^ 2 ≤ ((d:ℝ) - 1) * (2 / π ^ 2 * (t ^ 2 / d)) := by
    have : ((d:ℝ) - 1) * (2 / π ^ 2 * (t ^ 2 / d)) = (2 * ((d:ℝ) - 1) / d) * (1 / π ^ 2 * t ^ 2) := by
      field_simp
    rw [this]
    have h5 : 1 ≤ 2 * ((d:ℝ) - 1) / d := by
      rw [le_div_iff₀ hdpos]; linarith
    have h6 : 0 ≤ 1 / π ^ 2 * t ^ 2 := by positivity
    nlinarith
  linarith

lemma mo467990_conv (h : ℝ → ℝ) (d : ℕ) (hd : 1 ≤ d) :
    √(d:ℝ) * ∫ r in (0:ℝ)..π, h (√(d:ℝ) * (r - π / 2)) * sin r ^ (d - 1) =
      ∫ t : ℝ, Set.indicator (Set.Ioc (√(d:ℝ) * (-(π / 2))) (√(d:ℝ) * (π / 2)))
        (fun t => h t * cos (t / √(d:ℝ)) ^ (d - 1)) t := by
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd
  have hs : 0 < √(d:ℝ) := Real.sqrt_pos.2 hdpos
  have e0 : (0:ℝ) = -(π / 2) + π / 2 := by ring
  have e1 : π = π / 2 + π / 2 := by ring
  have step1 : ∫ r in (0:ℝ)..π, h (√(d:ℝ) * (r - π / 2)) * sin r ^ (d - 1) =
      ∫ s in (-(π / 2))..(π / 2), h (√(d:ℝ) * s) * cos s ^ (d - 1) := by
    set f : ℝ → ℝ := fun r => h (√(d:ℝ) * (r - π / 2)) * sin r ^ (d - 1) with hf
    have a1 : ∫ r in (0:ℝ)..π, f r = ∫ r in (-(π / 2) + π / 2)..(π / 2 + π / 2), f r := by
      rw [← e0, ← e1]
    rw [a1, ← intervalIntegral.integral_comp_add_right f (π / 2)]
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    simp [hf, Real.sin_add_pi_div_two]
  rw [step1]
  set g : ℝ → ℝ := fun t => h t * cos (t / √(d:ℝ)) ^ (d - 1) with hg
  have step2 : ∫ s in (-(π / 2))..(π / 2), h (√(d:ℝ) * s) * cos s ^ (d - 1) =
      ∫ s in (-(π / 2))..(π / 2), g (√(d:ℝ) * s) := by
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    simp only [hg]
    rw [mul_div_cancel_left₀ _ hs.ne']
  rw [step2, intervalIntegral.mul_integral_comp_mul_left (f := g) (c := √(d:ℝ))]
  have hle : √(d:ℝ) * (-(π / 2)) ≤ √(d:ℝ) * (π / 2) := by
    have := Real.pi_pos
    nlinarith
  rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_indicator measurableSet_Ioc]

lemma mo467990_lim (h : ℝ → ℝ) (hc : Continuous h) (C : ℝ) (hC : ∀ x, |h x| ≤ C) :
    Tendsto (fun d : ℕ => √(d:ℝ) * ∫ r in (0:ℝ)..π, h (√(d:ℝ) * (r - π / 2)) * sin r ^ (d - 1))
      atTop (𝓝 (∫ x : ℝ, h x * exp (-(x ^ 2 / 2)))) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hsq : Tendsto (fun d : ℕ => √(d:ℝ) * (π / 2)) atTop atTop :=
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const (by positivity)
  have hF : Tendsto (fun d : ℕ => ∫ t : ℝ, Set.indicator
        (Set.Ioc (√(d:ℝ) * (-(π / 2))) (√(d:ℝ) * (π / 2)))
        (fun t => h t * cos (t / √(d:ℝ)) ^ (d - 1)) t) atTop
      (𝓝 (∫ x : ℝ, h x * exp (-(x ^ 2 / 2)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => C * exp (-(1 / π ^ 2) * t ^ 2)) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall (fun d => by
        refine Continuous.aestronglyMeasurable ?_ |>.indicator measurableSet_Ioc
        exact hc.mul ((Real.continuous_cos.comp (continuous_id.div_const _)).pow _))
    · filter_upwards [eventually_ge_atTop 2] with d hd
      refine Filter.Eventually.of_forall (fun t => ?_)
      by_cases hmem : t ∈ Set.Ioc (√(d:ℝ) * (-(π / 2))) (√(d:ℝ) * (π / 2))
      · rw [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_mul]
        have ht : |t| ≤ √(d:ℝ) * (π / 2) := by
          rw [abs_le]; constructor <;> nlinarith [hmem.1, hmem.2]
        obtain ⟨b0, b1⟩ := mo467990_bound d hd t ht
        rw [abs_of_nonneg b0]
        exact mul_le_mul (hC t) b1 b0 hC0
      · rw [Set.indicator_of_notMem hmem]
        simp only [norm_zero]
        positivity
    · exact (integrable_exp_neg_mul_sq (by positivity)).const_mul C
    · refine Filter.Eventually.of_forall (fun t => ?_)
      have hev : ∀ᶠ d : ℕ in atTop, t ∈ Set.Ioc (√(d:ℝ) * (-(π / 2))) (√(d:ℝ) * (π / 2)) := by
        filter_upwards [hsq.eventually_gt_atTop |t|] with d hd
        constructor <;> nlinarith [abs_le.1 (le_of_lt hd), neg_abs_le t, le_abs_self t]
      have := ((mo467990_pw t).const_mul (h t))
      refine this.congr' ?_
      filter_upwards [hev] with d hd
      rw [Set.indicator_of_mem hd]
  refine hF.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  exact (mo467990_conv h d hd).symm

theorem OMA.solution : type_of% @OMA.S_mo_467990.main := by
  rintro h hc ⟨C, hC⟩
  have hN := mo467990_lim h hc C hC
  have hD := mo467990_lim (fun _ => (1:ℝ)) continuous_const 1 (by simp)
  simp only [one_mul] at hD
  have hne : (∫ x : ℝ, exp (-(x ^ 2 / 2))) ≠ 0 := by
    have : (∫ x : ℝ, exp (-(x ^ 2 / 2))) = √(π / (1 / 2)) := by
      rw [← integral_gaussian (1 / 2)]
      congr 1; ext x; congr 1; ring
    rw [this]
    exact (Real.sqrt_pos.2 (by positivity)).ne'
  have hq := hN.div hD hne
  refine hq.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd
  have hs : 0 < √(d:ℝ) := Real.sqrt_pos.2 hdpos
  simp only [Pi.div_apply]
  exact mul_div_mul_left _ _ hs.ne'
