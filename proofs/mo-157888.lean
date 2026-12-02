import OMAStatements.S_mo_157888

open MeasureTheory Set Filter
open scoped Topology Real

namespace Task

noncomputable def fK : ℝ → ℝ := fun u => max (1 - u) 0
noncomputable def gK : ℝ → ℝ := fun u => max (1 - u ^ 2) 0
noncomputable def aK : ℝ → ℝ := fun t => Real.sin (max (Real.log t) 0) / t
noncomputable def AK : ℝ → ℝ := fun u => ∫ t in Set.Ioo 0 u, aK t ∂volume
noncomputable def FK : ℝ → ℝ := fun x => ∫ t in Set.Ioi 0, fK (x * t) * aK t ∂volume
noncomputable def GK : ℝ → ℝ := fun x => ∫ t in Set.Ioi 0, gK (x * t) * aK t ∂volume

lemma phase_exists {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < A ^ 2 + B ^ 2) :
    ∃ θ : ℝ, Real.cos θ = A / Real.sqrt (A ^ 2 + B ^ 2) ∧
      Real.sin θ = B / Real.sqrt (A ^ 2 + B ^ 2) := by
  set R := Real.sqrt (A ^ 2 + B ^ 2)
  have hR : 0 < R := Real.sqrt_pos.2 hB
  have hR2 : R ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt hB.le
  have habs : |B| ≤ R := Real.abs_le_sqrt (by nlinarith [sq_nonneg A])
  have hdivabs : |B / R| ≤ 1 := by
    rw [abs_div, abs_of_pos hR]
    exact div_le_one_of_le₀ habs hR.le
  obtain ⟨hlo, hhi⟩ := abs_le.mp hdivabs
  refine ⟨Real.arcsin (B / R), ?_, Real.sin_arcsin hlo hhi⟩
  rw [Real.cos_arcsin]
  have hrw : 1 - (B / R) ^ 2 = A ^ 2 / R ^ 2 := by
    have h1 : 1 - (B / R) ^ 2 = (R ^ 2 - B ^ 2) / R ^ 2 := by
      field_simp [hR.ne']
    rw [h1, hR2]
    congr 1
    ring
  rw [hrw, Real.sqrt_div (sq_nonneg A), Real.sqrt_sq hA, Real.sqrt_sq hR.le]

lemma liminf_trig_error {A B c d : ℝ} (hA : 0 ≤ A) (hAB : 0 < A ^ 2 + B ^ 2) (hd : 0 < d)
    {E : ℝ → ℝ} (hE : Tendsto E (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    liminf (fun x => c - (A * Real.cos (-Real.log x) + B * Real.sin (-Real.log x)) / d + E x)
        (𝓝[>] (0 : ℝ)) = c - Real.sqrt (A ^ 2 + B ^ 2) / d := by
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
  set R := Real.sqrt (A ^ 2 + B ^ 2) with hRdef
  have hR : 0 < R := Real.sqrt_pos.2 hAB
  have hnegdiv : -R / d = -(R / d) := by ring
  obtain ⟨θ, hθc, hθs⟩ := phase_exists hA hAB
  have hid : ∀ φ : ℝ, A * Real.cos φ + B * Real.sin φ = R * Real.cos (φ - θ) := by
    intro φ
    rw [Real.cos_sub, hθc, hθs]
    field_simp [hR.ne']
    rw [← hRdef]
  have hcomb_le : ∀ φ : ℝ, A * Real.cos φ + B * Real.sin φ ≤ R := by
    intro φ
    rw [hid]
    exact mul_le_of_le_one_right hR.le (Real.cos_le_one _)
  have hcomb_ge : ∀ φ : ℝ, -R ≤ A * Real.cos φ + B * Real.sin φ := by
    intro φ
    rw [hid]
    have h := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (φ - θ)) hR.le
    simpa [Pi.sub_apply, div_eq_mul_inv] using h
  set u : ℝ → ℝ := fun x => c - (A * Real.cos (-Real.log x) + B * Real.sin (-Real.log x)) / d + E x
  set L := c - R / d
  have hEabs : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝[>] (0 : ℝ), |E x| < ε := by
    intro ε hε
    have := (Metric.tendsto_nhds.mp hE) ε hε
    filter_upwards [this] with x hx
    simpa [dist_eq_norm] using hx
  have hbdd_ge : (𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≥ ·) u := by
    apply isBoundedUnder_of_eventually_ge (a := L - 1)
    filter_upwards [hEabs 1 zero_lt_one] with x hx
    have hc := hcomb_le (-Real.log x)
    have hdiv := div_le_div_of_nonneg_right hc hd.le
    have hE := abs_lt.mp hx
    dsimp [u, L]
    linarith [hnegdiv]
  have hbdd_le : (𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≤ ·) u := by
    apply isBoundedUnder_of_eventually_le (a := c + R / d + 1)
    filter_upwards [hEabs 1 zero_lt_one] with x hx
    have hc := hcomb_ge (-Real.log x)
    have hdiv := div_le_div_of_nonneg_right hc hd.le
    have hE := abs_lt.mp hx
    dsimp [u]
    linarith [hnegdiv]
  have hcobdd : (𝓝[>] (0 : ℝ)).IsCoboundedUnder (· ≥ ·) u := hbdd_le.isCoboundedUnder_ge
  have hlow : ∀ ε : ℝ, 0 < ε → L - ε ≤ liminf u (𝓝[>] (0 : ℝ)) := by
    intro ε hε
    apply le_liminf_of_le hcobdd
    filter_upwards [hEabs ε hε] with x hx
    have hc := hcomb_le (-Real.log x)
    have hdiv := div_le_div_of_nonneg_right hc hd.le
    have hE := abs_lt.mp hx
    dsimp [u, L]
    linarith [hnegdiv]
  have hupp : ∀ ε : ℝ, 0 < ε → liminf u (𝓝[>] (0 : ℝ)) ≤ L + ε := by
    intro ε hε
    apply liminf_le_of_frequently_le _ hbdd_ge
    let xseq : ℕ → ℝ := fun n => Real.exp (-(θ + n * (2 * Real.pi)))
    have hxseq : Tendsto xseq atTop (𝓝[>] (0 : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have h2 := h1.const_mul_atTop_of_neg (neg_lt_zero.mpr (mul_pos two_pos Real.pi_pos))
      have h3 := tendsto_atBot_add_const_right atTop (-θ) h2
      have h4 : Tendsto (fun n : ℕ => -(θ + n * (2 * Real.pi))) atTop atBot := by
        convert h3 using 1
        ext n
        ring
      exact Real.tendsto_exp_atBot_nhdsGT.comp h4
    have hEn : ∀ᶠ n in atTop, E (xseq n) < ε := by
      have hcomp := hE.comp hxseq
      have := (Metric.tendsto_nhds.mp hcomp) ε hε
      filter_upwards [this] with n hn
      have habs : |E (xseq n)| < ε := by
        simpa [dist_eq_norm, Function.comp_def] using hn
      exact (abs_lt.mp habs).2
    have hfreqTop : ∃ᶠ n in atTop, u (xseq n) ≤ L + ε := by
      apply Eventually.frequently
      filter_upwards [hEn] with n hn
      have hφ : -Real.log (xseq n) = θ + n * (2 * Real.pi) := by
        simp [xseq]
      have hcomb : A * Real.cos (-Real.log (xseq n)) + B * Real.sin (-Real.log (xseq n)) = R := by
        rw [hid, hφ]
        have : θ + n * (2 * Real.pi) - θ = n * (2 * Real.pi) := by ring
        rw [this, Real.cos_nat_mul_two_pi]
        ring
      dsimp [u, L]
      rw [hcomb]
      linarith
    exact hxseq.frequently hfreqTop
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    exact hupp ε hε
  · apply le_of_forall_pos_le_add
    intro ε hε
    have := hlow ε hε
    linarith

lemma aK_continuousOn : ContinuousOn aK (Set.Ioi 0) := by
  have hlog : ContinuousOn Real.log (Set.Ioi 0) :=
    Real.continuousOn_log.mono fun t ht => ne_of_gt ht
  have hmax : ContinuousOn (fun t => max (Real.log t) 0) (Set.Ioi 0) :=
    continuous_max.comp_continuousOn (hlog.prodMk continuousOn_const)
  unfold aK
  exact (Real.continuous_sin.comp_continuousOn hmax).div
    continuousOn_id fun t ht => ne_of_gt ht

lemma aK_eq_zero_of_le {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1) : aK t = 0 := by
  unfold aK
  rw [max_eq_right (Real.log_nonpos ht0.le ht), Real.sin_zero, zero_div]

lemma aK_eq_sin_div_of_one_le {t : ℝ} (ht : 1 ≤ t) : aK t = Real.sin (Real.log t) / t := by
  unfold aK
  rw [max_eq_left (Real.log_nonneg ht)]


lemma AK_eq_zero_of_le_one {u : ℝ} (hu : u ≤ 1) : AK u = 0 := by
  unfold AK
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  exact aK_eq_zero_of_le ht.1 (le_trans (le_of_lt ht.2) hu)

lemma AK_eq_one_sub_cos {u : ℝ} (hu : 1 ≤ u) : AK u = 1 - Real.cos (Real.log u) := by
  have hsplit : ∫ t in Set.Ioo 0 u, aK t ∂volume = ∫ t in Set.Ioo 1 u, aK t ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
    · exact fun t ht => ⟨zero_lt_one.trans ht.1, ht.2⟩
    · intro t ht
      apply aK_eq_zero_of_le ht.1.1
      by_contra h1
      exact ht.2 ⟨lt_of_not_ge h1, ht.1.2⟩
  have hset : ∫ t in Set.Ioo 1 u, aK t ∂volume = ∫ t in (1:ℝ)..u, aK t ∂volume := by
    rw [intervalIntegral.integral_of_le hu, integral_Ioc_eq_integral_Ioo]
  have hcont : ContinuousOn (fun t => 1 - Real.cos (Real.log t)) (Set.Icc 1 u) := by
    have hlog : ContinuousOn Real.log (Set.Icc 1 u) :=
      Real.continuousOn_log.mono fun t ht => ne_of_gt (zero_lt_one.trans_le ht.1)
    exact continuousOn_const.sub (Real.continuous_cos.comp_continuousOn hlog)
  have hderiv : ∀ t ∈ Set.Ioo 1 u,
      HasDerivAt (fun t => 1 - Real.cos (Real.log t)) (Real.sin (Real.log t) / t) t := by
    intro t ht
    have hpos : 0 < t := zero_lt_one.trans ht.1
    have hlog := Real.hasDerivAt_log (ne_of_gt hpos)
    have hcos := hlog.cos
    have h := hcos.const_sub 1
    simpa [Pi.sub_apply, div_eq_mul_inv] using h
  have hcont' : ContinuousOn (fun t => Real.sin (Real.log t) / t) (Set.Icc 1 u) := by
    have hlog : ContinuousOn Real.log (Set.Icc 1 u) :=
      Real.continuousOn_log.mono fun t ht => ne_of_gt (zero_lt_one.trans_le ht.1)
    exact (Real.continuous_sin.comp_continuousOn hlog).div continuousOn_id
      fun t ht => ne_of_gt (zero_lt_one.trans_le ht.1)
  have hint : IntervalIntegrable (fun t => Real.sin (Real.log t) / t) volume 1 u :=
    hcont'.intervalIntegrable_of_Icc hu
  have hFTC : ∫ t in (1:ℝ)..u, (Real.sin (Real.log t) / t) ∂volume =
      (1 - Real.cos (Real.log u)) - (1 - Real.cos (Real.log 1)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu hcont hderiv hint
  unfold AK
  rw [hsplit, hset]
  rw [intervalIntegral.integral_congr (fun t ht => aK_eq_sin_div_of_one_le (by
    rw [Set.uIcc_of_le hu] at ht
    exact ht.1))]
  rw [hFTC]
  simp

lemma AK_bound {u : ℝ} (_hu : 0 < u) : |AK u| ≤ 2 := by
  by_cases h : u ≤ 1
  · rw [AK_eq_zero_of_le_one h, abs_zero]
    norm_num
  · have h1 : 1 ≤ u := le_of_lt (lt_of_not_ge h)
    rw [AK_eq_one_sub_cos h1]
    have hnonneg : 0 ≤ 1 - Real.cos (Real.log u) := by
      linarith [Real.cos_le_one (Real.log u)]
    rw [abs_of_nonneg hnonneg]
    linarith [Real.neg_one_le_cos (Real.log u)]

lemma fK_kernel (x t : ℝ) (hx : 0 < x) (ht : 0 < t) :
    fK (x * t) = ∫ s in Set.Ioo 0 1, (if x * t < s then (1 : ℝ) else 0) ∂volume := by
  have hy : 0 < x * t := mul_pos hx ht
  by_cases h1 : x * t < 1
  · have hsplit : (∫ s in Set.Ioo 0 1, (if x * t < s then (1 : ℝ) else 0) ∂volume) =
        ∫ s in Set.Ioo (x * t) 1, (if x * t < s then (1 : ℝ) else 0) ∂volume := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
      · exact fun s hs => ⟨hy.trans hs.1, hs.2⟩
      · intro s hs
        exact if_neg fun h => hs.2 ⟨h, hs.1.2⟩
    have hcongr : (∫ s in Set.Ioo (x * t) 1, (if x * t < s then (1 : ℝ) else 0) ∂volume) =
        ∫ _ in Set.Ioo (x * t) 1, (1 : ℝ) ∂volume := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      exact if_pos hs.1
    unfold fK
    rw [max_eq_left (sub_nonneg.mpr h1.le), hsplit, hcongr, setIntegral_const]
    simp [Real.volume_real_Ioo_of_le h1.le]
  · have h1' : 1 ≤ x * t := le_of_not_gt h1
    have hzero : (∫ s in Set.Ioo 0 1, (if x * t < s then (1 : ℝ) else 0) ∂volume) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro s hs
      exact if_neg (not_lt.mpr (le_trans hs.2.le h1'))
    unfold fK
    rw [max_eq_right (sub_nonpos.mpr h1'), hzero]

lemma gK_kernel (x t : ℝ) (hx : 0 < x) (ht : 0 < t) :
    gK (x * t) = ∫ s in Set.Ioo 0 1, (if x * t < s then (2 * s) else 0) ∂volume := by
  have hy : 0 < x * t := mul_pos hx ht
  by_cases h1 : x * t < 1
  · have hsplit : (∫ s in Set.Ioo 0 1, (if x * t < s then (2 * s) else 0) ∂volume) =
        ∫ s in Set.Ioo (x * t) 1, (if x * t < s then (2 * s) else 0) ∂volume := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
      · exact fun s hs => ⟨hy.trans hs.1, hs.2⟩
      · intro s hs
        exact if_neg fun h => hs.2 ⟨h, hs.1.2⟩
    have hcongr : (∫ s in Set.Ioo (x * t) 1, (if x * t < s then (2 * s) else 0) ∂volume) =
        ∫ s in Set.Ioo (x * t) 1, (2 * s) ∂volume := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      exact if_pos hs.1
    have hset : (∫ s in Set.Ioo (x * t) 1, (2 * s) ∂volume) =
        ∫ s in (x * t)..1, (2 * s) ∂volume := by
      rw [intervalIntegral.integral_of_le h1.le, integral_Ioc_eq_integral_Ioo]
    have hFTC : ∫ s in (x * t)..1, (2 * s) ∂volume = (1:ℝ) ^ 2 - (x * t) ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h1.le
        ((continuous_pow 2).continuousOn)
        (fun s _ => by simpa using hasDerivAt_pow 2 s)
        ((continuous_const.mul continuous_id).continuousOn.intervalIntegrable_of_Icc h1.le)
    have hsq : (x * t) ^ 2 ≤ 1 := by nlinarith [hy.le]
    unfold gK
    rw [max_eq_left (sub_nonneg.mpr hsq), hsplit, hcongr, hset, hFTC]
    norm_num
  · have h1' : 1 ≤ x * t := le_of_not_gt h1
    have hsq : 1 ≤ (x * t) ^ 2 := by nlinarith [hy.le]
    have hzero : (∫ s in Set.Ioo 0 1, (if x * t < s then (2 * s) else 0) ∂volume) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro s hs
      exact if_neg (not_lt.mpr (le_trans hs.2.le h1'))
    unfold gK
    rw [max_eq_right (sub_nonpos.mpr hsq), hzero]

noncomputable def prodF (x : ℝ) (d : ℝ → ℝ) : ℝ → ℝ → ℝ := fun t s =>
  if t ∈ Set.Ioi 0 ∧ s ∈ Set.Ioo 0 1 then (if x * t < s then d s else 0) * aK t else 0

lemma AK_continuousOn : ContinuousOn AK (Set.Ioi 0) := by
  have hAfun : ContinuousOn (fun u => if u ≤ 1 then (0:ℝ) else 1 - Real.cos (Real.log u)) (Set.Ioi 0) := by
    apply ContinuousOn.if (s := Set.Ioi 0) (p := fun u => u ≤ 1)
      (f := fun _ => (0:ℝ)) (g := fun u => 1 - Real.cos (Real.log u))
    · intro a ha
      have ha1 : a = 1 := by
        have := ha.2
        change a ∈ frontier (Set.Iic 1) at this
        rw [frontier_Iic] at this
        exact Set.mem_singleton_iff.mp this
      simp [ha1]
    · exact continuousOn_const
    · have hlog : ContinuousOn Real.log (Set.Ioi 0 ∩ closure {a : ℝ | ¬ a ≤ 1}) :=
        Real.continuousOn_log.mono fun t ht => ne_of_gt ht.1
      exact continuousOn_const.sub (Real.continuous_cos.comp_continuousOn hlog)
  apply hAfun.congr
  intro u hu
  dsimp
  by_cases h : u ≤ 1
  · rw [if_pos h]
    exact AK_eq_zero_of_le_one h
  · rw [if_neg h]
    exact AK_eq_one_sub_cos (le_of_lt (lt_of_not_ge h))

lemma Fubini_kernel {d : ℝ → ℝ} {D : ℝ} (hdmeas : Measurable d)
    (hdD : ∀ s ∈ Set.Ioo 0 1, |d s| ≤ D) (hD : 0 ≤ D) (x : ℝ) (hx : 0 < x) :
    (∫ t in Set.Ioi 0, (∫ s in Set.Ioo 0 1, (if x * t < s then d s else 0) ∂volume) * aK t ∂volume) =
      ∫ s in Set.Ioo 0 1, d s * AK (s / x) ∂volume := by
  set B := max 1 (1 / x)
  set K := Set.Icc 1 B
  set L := Set.Icc (0:ℝ) 1
  have hKcomp : IsCompact K := isCompact_Icc
  obtain ⟨C, hC⟩ := hKcomp.exists_bound_of_continuousOn
    (aK_continuousOn.mono (fun t ht => zero_lt_one.trans_le ht.1))
  have hC0 : 0 ≤ C := le_trans (norm_nonneg (aK 1))
    (hC 1 ⟨le_refl 1, le_max_left _ _⟩)
  have hameas : Measurable aK := by
    unfold aK
    exact (Real.measurable_sin.comp (Real.measurable_log.max measurable_const)).div measurable_id
  have hsetlt : MeasurableSet {p : ℝ × ℝ | x * p.1 < p.2} :=
    measurableSet_lt (measurable_const.mul measurable_fst) measurable_snd
  have hdom : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Set.Ioi 0 ∧ p.2 ∈ Set.Ioo 0 1} :=
    (measurableSet_Ioi.preimage measurable_fst).inter (measurableSet_Ioo.preimage measurable_snd)
  have hind : Measurable (fun p : ℝ × ℝ => if x * p.1 < p.2 then d p.2 else 0) :=
    Measurable.ite hsetlt (hdmeas.comp measurable_snd) measurable_const
  have hmain : Measurable (fun p : ℝ × ℝ =>
      (if x * p.1 < p.2 then d p.2 else 0) * aK p.1) :=
    hind.mul (hameas.comp measurable_fst)
  have hfmeas : Measurable (prodF x d).uncurry := by
    unfold prodF Function.uncurry
    exact Measurable.ite hdom hmain measurable_const
  have hsupport : Function.support (prodF x d).uncurry ⊆ K ×ˢ L := by
    intro p hp
    have hne : (prodF x d).uncurry p ≠ 0 := Function.mem_support.mp hp
    rcases p with ⟨t, s⟩
    dsimp [Function.uncurry] at hne
    by_cases hdom' : t ∈ Set.Ioi 0 ∧ s ∈ Set.Ioo 0 1
    · have hne' : (if x * t < s then d s else 0) * aK t ≠ 0 := by
        simpa [prodF, hdom'] using hne
      have hindne : (if x * t < s then d s else 0) ≠ 0 := fun h => hne' (by rw [h, zero_mul])
      have hane : aK t ≠ 0 := fun h => hne' (by rw [h, mul_zero])
      have hts : x * t < s := by
        by_contra h
        exact hindne (if_neg h)
      have ht1 : 1 < t := by
        by_contra h
        exact hane (aK_eq_zero_of_le hdom'.1 (le_of_not_gt h))
      have htB : t < 1 / x := by
        have hlt : x * t < 1 := lt_trans hts hdom'.2.2
        exact (lt_div_iff₀' hx).mpr hlt
      exact ⟨⟨le_of_lt ht1, le_trans (le_of_lt htB) (le_max_right _ _)⟩,
        ⟨le_of_lt hdom'.2.1, le_of_lt hdom'.2.2⟩⟩
    · rw [prodF, if_neg hdom'] at hne
      exact absurd rfl hne
  have hbound : ∀ p ∈ K ×ˢ L, ‖(prodF x d).uncurry p‖ ≤ D * C := by
    intro p hp
    rcases p with ⟨t, s⟩
    dsimp [Function.uncurry]
    by_cases hdom' : t ∈ Set.Ioi 0 ∧ s ∈ Set.Ioo 0 1
    · have hindnorm : ‖if x * t < s then d s else 0‖ ≤ D := by
        by_cases h : x * t < s
        · rw [if_pos h]
          exact hdD s hdom'.2
        · rw [if_neg h]
          simpa using hD
      have hCt : ‖aK t‖ ≤ C := hC t hp.1
      have hprod : ‖(if x * t < s then d s else 0) * aK t‖ ≤ D * C :=
        (norm_mul _ _).trans_le (mul_le_mul hindnorm hCt (norm_nonneg _) hD)
      simpa [prodF, hdom'] using hprod
    · rw [prodF, if_neg hdom']
      simpa using mul_nonneg hD hC0
  have hsmeas : MeasurableSet (K ×ˢ L) := measurableSet_Icc.prod measurableSet_Icc
  have hsfin : (volume.prod volume) (K ×ˢ L) < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  have hIntOn : IntegrableOn (prodF x d).uncurry (K ×ˢ L) (volume.prod volume) :=
    IntegrableOn.of_bound hsfin hfmeas.aestronglyMeasurable.restrict (D * C)
      (ae_restrict_of_forall_mem hsmeas hbound)
  have hInt : Integrable (prodF x d).uncurry (volume.prod volume) :=
    (integrableOn_iff_integrable_of_support_subset hsupport).mp hIntOn
  have hinner_t : ∀ t ∈ Set.Ioi 0, ∫ s, prodF x d t s ∂volume =
      (∫ s in Set.Ioo 0 1, (if x * t < s then d s else 0) ∂volume) * aK t := by
    intro t ht
    have hfun : (fun s => prodF x d t s) = (Set.Ioo 0 1).indicator
        (fun s => (if x * t < s then d s else 0) * aK t) := by
      ext s
      by_cases hs : s ∈ Set.Ioo 0 1
      · simp [prodF, ht, hs, Set.indicator]
      · simp [prodF, ht, hs, Set.indicator]
    rw [hfun, integral_indicator measurableSet_Ioo, integral_mul_const]
  have hinner_s : ∀ s ∈ Set.Ioo 0 1, ∫ t, prodF x d t s ∂volume = d s * AK (s / x) := by
    intro s hs
    have hfun : (fun t => prodF x d t s) = (Set.Ioo 0 (s / x)).indicator (fun t => d s * aK t) := by
      ext t
      by_cases hmem : t ∈ Set.Ioo 0 (s / x)
      · have ht0 : t ∈ Set.Ioi 0 := hmem.1
        have hts : x * t < s := (lt_div_iff₀' hx).mp hmem.2
        simp [prodF, ht0, hs, hts, Set.indicator, hmem]
      · by_cases ht0 : t ∈ Set.Ioi 0
        · have hts : ¬ x * t < s := fun h => hmem ⟨ht0, (lt_div_iff₀' hx).mpr h⟩
          simp [prodF, ht0, hs, hts, Set.indicator, hmem]
        · simp [prodF, ht0, hs, Set.indicator, hmem]
    rw [hfun, integral_indicator measurableSet_Ioo, integral_const_mul]
    rfl
  have hzero_t : ∀ t, t ∉ Set.Ioi 0 → ∫ s, prodF x d t s ∂volume = 0 := by
    intro t ht
    have h : ∀ s, prodF x d t s = 0 := fun s => by simp [prodF, ht]
    simp [h]
  have hzero_s : ∀ s, s ∉ Set.Ioo 0 1 → ∫ t, prodF x d t s ∂volume = 0 := by
    intro s hs
    have h : ∀ t, prodF x d t s = 0 := fun t => by simp [prodF, hs]
    simp [h]
  calc
    (∫ t in Set.Ioi 0, (∫ s in Set.Ioo 0 1, (if x * t < s then d s else 0) ∂volume) * aK t ∂volume)
        = ∫ t in Set.Ioi 0, ∫ s, prodF x d t s ∂volume ∂volume :=
          setIntegral_congr_fun measurableSet_Ioi (fun t ht => (hinner_t t ht).symm)
    _ = ∫ t, ∫ s, prodF x d t s ∂volume ∂volume :=
          setIntegral_eq_integral_of_forall_compl_eq_zero hzero_t
    _ = ∫ s, ∫ t, prodF x d t s ∂volume ∂volume := integral_integral_swap hInt
    _ = ∫ s in Set.Ioo 0 1, ∫ t, prodF x d t s ∂volume ∂volume :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero hzero_s).symm
    _ = ∫ s in Set.Ioo 0 1, d s * AK (s / x) ∂volume :=
          setIntegral_congr_fun measurableSet_Ioo (fun s hs => hinner_s s hs)

lemma F_eq_integral (x : ℝ) (hx : 0 < x) :
    FK x = ∫ s in Set.Ioo 0 1, AK (s / x) ∂volume := by
  have hcongr : (∫ t in Set.Ioi 0, fK (x * t) * aK t ∂volume) =
      ∫ t in Set.Ioi 0, (∫ s in Set.Ioo 0 1, (if x * t < s then (1:ℝ) else 0) ∂volume) * aK t ∂volume := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp
    rw [fK_kernel x t hx ht]
  unfold FK
  rw [hcongr]
  have hF := Fubini_kernel (d := fun _ : ℝ => (1:ℝ)) (D := 1) measurable_const
    (fun s hs => by simp) zero_le_one x hx
  simpa using hF

lemma G_eq_integral (x : ℝ) (hx : 0 < x) :
    GK x = ∫ s in Set.Ioo 0 1, 2 * s * AK (s / x) ∂volume := by
  have hcongr : (∫ t in Set.Ioi 0, gK (x * t) * aK t ∂volume) =
      ∫ t in Set.Ioi 0, (∫ s in Set.Ioo 0 1, (if x * t < s then (2 * s) else 0) ∂volume) * aK t ∂volume := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp
    rw [gK_kernel x t hx ht]
  unfold GK
  rw [hcongr]
  have hG := Fubini_kernel (d := fun s : ℝ => 2 * s) (D := 2)
    (measurable_const.mul measurable_id)
    (fun s hs => by
      rw [abs_of_pos (mul_pos two_pos hs.1)]
      linarith [hs.2])
    (by norm_num) x hx
  simpa using hG

lemma integral_Ioo_zero_one_eq_sub {f f' : ℝ → ℝ} {fa fb : ℝ} {C : ℝ}
    (hderiv : ∀ x ∈ Set.Ioo 0 1, HasDerivAt f (f' x) x)
    (hmeas : Measurable f') (hbound : ∀ x ∈ Set.Ioc 0 1, ‖f' x‖ ≤ C)
    (ha : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 fa)) (hb : Tendsto f (𝓝[<] (1:ℝ)) (𝓝 fb)) :
    ∫ s in Set.Ioo 0 1, f' s ∂volume = fb - fa := by
  have hint : IntervalIntegrable f' volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (IntegrableOn.of_bound measure_Ioc_lt_top hmeas.aestronglyMeasurable.restrict C
        (ae_restrict_of_forall_mem measurableSet_Ioc hbound))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv hint ha hb
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  exact hFTC

lemma base_cos : ∫ s in Set.Ioo 0 1, Real.cos (Real.log s) ∂volume = 1 / 2 := by
  have h := integral_Ioo_zero_one_eq_sub
    (f := fun s => s * (Real.cos (Real.log s) + Real.sin (Real.log s)) / 2)
    (f' := fun s => Real.cos (Real.log s)) (fa := 0) (fb := 1 / 2) (C := 1)
    (by
      intro s hs
      have hs0 : s ≠ 0 := ne_of_gt hs.1
      have hlog := Real.hasDerivAt_log hs0
      have hcos := hlog.cos
      have hsin := hlog.sin
      have hadd := hcos.add hsin
      have hprod := (hasDerivAt_id s).mul hadd
      have h := hprod.div_const 2
      apply h.congr_deriv
      field_simp [hs0]
      dsimp
      ring)
    (Real.measurable_cos.comp Real.measurable_log)
    (by
      intro s hs
      simpa using Real.abs_cos_le_one (Real.log s))
    (by
      have habs0 : Tendsto (fun s : ℝ => |s|) (𝓝[>] (0:ℝ)) (𝓝 0) := by
        have hid := (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).abs
        simpa using hid
      apply squeeze_zero_norm (a := fun s : ℝ => |s|) _ habs0
      intro s
      rw [Real.norm_eq_abs]
      have hcs : |Real.cos (Real.log s) + Real.sin (Real.log s)| ≤ 2 :=
        (abs_add_le _ _).trans (by linarith [Real.abs_cos_le_one (Real.log s), Real.abs_sin_le_one (Real.log s)])
      calc
        |s * (Real.cos (Real.log s) + Real.sin (Real.log s)) / 2| =
            |s| * |Real.cos (Real.log s) + Real.sin (Real.log s)| / 2 := by
              rw [abs_div, abs_mul]
              norm_num
        _ ≤ |s| * 2 / 2 := by
              apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcs (abs_nonneg s)) (by norm_num)
        _ = |s| := by ring)
    (by
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      have hcont : ContinuousAt (fun s : ℝ => s * (Real.cos (Real.log s) + Real.sin (Real.log s)) / 2) 1 := by
        apply ContinuousAt.div
        · apply ContinuousAt.mul continuousAt_id
          apply ContinuousAt.add
          · exact Real.continuous_cos.continuousAt.comp (Real.continuousAt_log one_ne_zero)
          · exact Real.continuous_sin.continuousAt.comp (Real.continuousAt_log one_ne_zero)
        · exact continuousAt_const
        · norm_num
      simpa [Real.log_one] using hcont.tendsto)
  simpa using h

lemma base_sin : ∫ s in Set.Ioo 0 1, Real.sin (Real.log s) ∂volume = -1 / 2 := by
  have h := integral_Ioo_zero_one_eq_sub
    (f := fun s => s * (Real.sin (Real.log s) - Real.cos (Real.log s)) / 2)
    (f' := fun s => Real.sin (Real.log s)) (fa := 0) (fb := -1 / 2) (C := 1)
    (by
      intro s hs
      have hs0 : s ≠ 0 := ne_of_gt hs.1
      have hlog := Real.hasDerivAt_log hs0
      have hcos := hlog.cos
      have hsin := hlog.sin
      have hsub := hsin.sub hcos
      have hprod := (hasDerivAt_id s).mul hsub
      have h := hprod.div_const 2
      apply h.congr_deriv
      field_simp [hs0]
      dsimp
      ring)
    (Real.measurable_sin.comp Real.measurable_log)
    (by
      intro s hs
      simpa using Real.abs_sin_le_one (Real.log s))
    (by
      have habs0 : Tendsto (fun s : ℝ => |s|) (𝓝[>] (0:ℝ)) (𝓝 0) := by
        have hid := (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).abs
        simpa using hid
      apply squeeze_zero_norm (a := fun s : ℝ => |s|) _ habs0
      intro s
      rw [Real.norm_eq_abs]
      have hcs : |Real.sin (Real.log s) - Real.cos (Real.log s)| ≤ 2 := by
        have := abs_sub (Real.sin (Real.log s)) (Real.cos (Real.log s))
        linarith [Real.abs_cos_le_one (Real.log s), Real.abs_sin_le_one (Real.log s)]
      calc
        |s * (Real.sin (Real.log s) - Real.cos (Real.log s)) / 2| =
            |s| * |Real.sin (Real.log s) - Real.cos (Real.log s)| / 2 := by
              rw [abs_div, abs_mul]
              norm_num
        _ ≤ |s| * 2 / 2 := by
              apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcs (abs_nonneg s)) (by norm_num)
        _ = |s| := by ring)
    (by
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      have hcont : ContinuousAt (fun s : ℝ => s * (Real.sin (Real.log s) - Real.cos (Real.log s)) / 2) 1 := by
        apply ContinuousAt.div
        · apply ContinuousAt.mul continuousAt_id
          apply ContinuousAt.sub
          · exact Real.continuous_sin.continuousAt.comp (Real.continuousAt_log one_ne_zero)
          · exact Real.continuous_cos.continuousAt.comp (Real.continuousAt_log one_ne_zero)
        · exact continuousAt_const
        · norm_num
      simpa [Real.log_one] using hcont.tendsto)
  simpa using h

lemma base_weighted_general (A B : ℝ) :
    ∫ s in Set.Ioo 0 1,
      s * ((2 * A + B) * Real.cos (Real.log s) + (2 * B - A) * Real.sin (Real.log s)) ∂volume = A := by
  have h := integral_Ioo_zero_one_eq_sub
    (f := fun s => s ^ 2 * (A * Real.cos (Real.log s) + B * Real.sin (Real.log s)))
    (f' := fun s =>
      s * ((2 * A + B) * Real.cos (Real.log s) + (2 * B - A) * Real.sin (Real.log s)))
    (fa := 0) (fb := A) (C := |2 * A + B| + |2 * B - A|)
    (by
      intro s hs
      have hs0 : s ≠ 0 := ne_of_gt hs.1
      have hlog := Real.hasDerivAt_log hs0
      have hcos := hlog.cos
      have hsin := hlog.sin
      have hadd := (hcos.const_mul A).add (hsin.const_mul B)
      have hpow : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := by
        simpa using hasDerivAt_pow 2 s
      have hprod := hpow.mul hadd
      apply hprod.congr_deriv
      field_simp [hs0]
      dsimp
      ring)
    (by
      exact measurable_id.mul
        (((measurable_const.mul (Real.measurable_cos.comp Real.measurable_log)).add
          (measurable_const.mul (Real.measurable_sin.comp Real.measurable_log)))))
    (by
      intro s hs
      have hs0 : 0 < s := hs.1
      have hs1 : s ≤ 1 := hs.2
      have habs : |s| ≤ 1 := by rw [abs_of_pos hs0]; exact hs1
      have hcos := Real.abs_cos_le_one (Real.log s)
      have hsin := Real.abs_sin_le_one (Real.log s)
      have h1 : |(2 * A + B) * Real.cos (Real.log s)| ≤ |2 * A + B| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) hcos
      have h2 : |(2 * B - A) * Real.sin (Real.log s)| ≤ |2 * B - A| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) hsin
      have h3 : |(2 * A + B) * Real.cos (Real.log s) + (2 * B - A) * Real.sin (Real.log s)| ≤
          |2 * A + B| + |2 * B - A| := (abs_add_le _ _).trans (add_le_add h1 h2)
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul habs h3 (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
    (by
      have hsq0 : Tendsto (fun s : ℝ => s ^ 2 * (|A| + |B|)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
        have hcont := (continuous_pow 2).continuousAt (x := (0:ℝ))
        have := (hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).mul_const (|A| + |B|)
        simpa using this
      apply squeeze_zero_norm (a := fun s : ℝ => s ^ 2 * (|A| + |B|)) _ hsq0
      intro s
      rw [Real.norm_eq_abs]
      have hcos := Real.abs_cos_le_one (Real.log s)
      have hsin := Real.abs_sin_le_one (Real.log s)
      have h1 : |A * Real.cos (Real.log s)| ≤ |A| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) hcos
      have h2 : |B * Real.sin (Real.log s)| ≤ |B| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) hsin
      have h3 : |A * Real.cos (Real.log s) + B * Real.sin (Real.log s)| ≤ |A| + |B| :=
        (abs_add_le _ _).trans (add_le_add h1 h2)
      rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
      exact mul_le_mul_of_nonneg_left h3 (sq_nonneg s))
    (by
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      have hcont : ContinuousAt (fun s : ℝ =>
          s ^ 2 * (A * Real.cos (Real.log s) + B * Real.sin (Real.log s))) 1 := by
        apply ContinuousAt.mul (continuousAt_id.pow 2)
        apply ContinuousAt.add
        · exact continuousAt_const.mul (Real.continuous_cos.continuousAt.comp (Real.continuousAt_log one_ne_zero))
        · exact continuousAt_const.mul (Real.continuous_sin.continuousAt.comp (Real.continuousAt_log one_ne_zero))
      simpa [Real.log_one] using hcont.tendsto)
  simpa using h

lemma base_cos_weighted : ∫ s in Set.Ioo 0 1, 2 * s * Real.cos (Real.log s) ∂volume = 4 / 5 := by
  have h := base_weighted_general (4 / 5) (2 / 5)
  convert h using 1
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    ring

lemma base_sin_weighted : ∫ s in Set.Ioo 0 1, 2 * s * Real.sin (Real.log s) ∂volume = -2 / 5 := by
  have h := base_weighted_general (-2 / 5) (4 / 5)
  convert h using 1
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    ring

lemma kernel_asymptotic {w : ℝ → ℝ} {W : ℝ} (hwmeas : Measurable w)
    (hwbound : ∀ s ∈ Set.Ioo 0 1, |w s| ≤ W) (hW : 0 ≤ W) :
    Tendsto (fun x =>
      (∫ s in Set.Ioo 0 1, w s * AK (s / x) ∂volume) -
        ∫ s in Set.Ioo 0 1, w s * (1 - Real.cos (Real.log (s / x))) ∂volume)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hBbound : ∀ u : ℝ, |1 - Real.cos (Real.log u)| ≤ 2 := by
    intro u
    have h1 := Real.cos_le_one (Real.log u)
    have h2 := Real.neg_one_le_cos (Real.log u)
    rw [abs_le]
    constructor <;> linarith
  have hBcont : ContinuousOn (fun u => 1 - Real.cos (Real.log u)) (Set.Ioi 0) :=
    continuousOn_const.sub (Real.continuous_cos.comp_continuousOn
      (Real.continuousOn_log.mono fun t ht => ne_of_gt ht))
  have hIntFun : ∀ {u : ℝ → ℝ}, ContinuousOn u (Set.Ioi 0) → (∀ v, 0 < v → |u v| ≤ 2) →
      ∀ x, 0 < x → ∀ S, MeasurableSet S → S ⊆ Set.Ioo 0 1 →
        IntegrableOn (fun s => w s * u (s / x)) S volume := by
    intro u hucont hubound x hx S hS hsub
    have hdiv : ContinuousOn (fun s => s / x) (Set.Ioo 0 1) := continuousOn_id.div_const x
    have hcomp : ContinuousOn (fun s => u (s / x)) (Set.Ioo 0 1) :=
      hucont.comp' hdiv (fun s hs => div_pos hs.1 hx)
    have hAmeas : AEStronglyMeasurable (fun s => u (s / x)) (volume.restrict S) :=
      (hcomp.mono hsub).aestronglyMeasurable hS
    have hwmeas' : AEStronglyMeasurable w (volume.restrict S) := hwmeas.aestronglyMeasurable.restrict
    apply IntegrableOn.of_bound (lt_of_le_of_lt (measure_mono hsub) measure_Ioo_lt_top)
      (by
        have h := hwmeas'.mul hAmeas
        change AEStronglyMeasurable (fun s => w s * u (s / x)) (volume.restrict S) at h
        exact h) (W * 2)
    apply ae_restrict_of_forall_mem hS
    intro s hs
    dsimp [Pi.mul_apply]
    have hsI := hsub hs
    have hA := hubound (s / x) (div_pos hsI.1 hx)
    have hw := hwbound s hsI
    rw [abs_mul]
    exact mul_le_mul hw hA (abs_nonneg _) hW
  have hboundAll : ∀ x, 0 < x → x < 1 →
      ‖(∫ s in Set.Ioo 0 1, w s * AK (s / x) ∂volume) -
        ∫ s in Set.Ioo 0 1, w s * (1 - Real.cos (Real.log (s / x))) ∂volume‖ ≤ x * (W * 4) := by
    intro x hx hx1
    have hsubI : Set.Ioo 0 x ⊆ Set.Ioo 0 1 := fun s hs => ⟨hs.1, lt_trans hs.2 hx1⟩
    have hsubIco : Set.Ico x 1 ⊆ Set.Ioo 0 1 := fun s hs => ⟨hx.trans_le hs.1, hs.2⟩
    have hIntA := hIntFun AK_continuousOn (fun v hv => AK_bound hv) x hx
    have hIntB := hIntFun hBcont (fun v hv => hBbound v) x hx
    have hunion : Set.Ioo 0 x ∪ Set.Ico x 1 = Set.Ioo 0 1 := Set.Ioo_union_Ico_eq_Ioo hx hx1.le
    have hdisj : Disjoint (Set.Ioo 0 x) (Set.Ico x 1) :=
      Set.disjoint_left.mpr fun s hs1 hs2 => not_le_of_gt hs1.2 hs2.1
    have hFsplit : (∫ s in Set.Ioo 0 1, w s * AK (s / x) ∂volume) =
        (∫ s in Set.Ioo 0 x, w s * AK (s / x) ∂volume) +
          ∫ s in Set.Ico x 1, w s * AK (s / x) ∂volume := by
      rw [← hunion]
      exact setIntegral_union hdisj measurableSet_Ico (hIntA _ measurableSet_Ioo hsubI)
        (hIntA _ measurableSet_Ico hsubIco)
    have hSsplit : (∫ s in Set.Ioo 0 1, w s * (1 - Real.cos (Real.log (s / x))) ∂volume) =
        (∫ s in Set.Ioo 0 x, w s * (1 - Real.cos (Real.log (s / x))) ∂volume) +
          ∫ s in Set.Ico x 1, w s * (1 - Real.cos (Real.log (s / x))) ∂volume := by
      rw [← hunion]
      exact setIntegral_union hdisj measurableSet_Ico (hIntB _ measurableSet_Ioo hsubI)
        (hIntB _ measurableSet_Ico hsubIco)
    have hIcoEq : (∫ s in Set.Ico x 1, w s * AK (s / x) ∂volume) =
        ∫ s in Set.Ico x 1, w s * (1 - Real.cos (Real.log (s / x))) ∂volume := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro s hs
      dsimp
      have hge : 1 ≤ s / x := (le_div_iff₀ hx).mpr (by simpa using hs.1)
      rw [AK_eq_one_sub_cos hge]
    have hdiff : (∫ s in Set.Ioo 0 1, w s * AK (s / x) ∂volume) -
        ∫ s in Set.Ioo 0 1, w s * (1 - Real.cos (Real.log (s / x))) ∂volume =
          ∫ s in Set.Ioo 0 x, w s * (AK (s / x) - (1 - Real.cos (Real.log (s / x)))) ∂volume := by
      have hcongr : (∫ s in Set.Ioo 0 x, w s * (AK (s / x) - (1 - Real.cos (Real.log (s / x)))) ∂volume) =
          ∫ s in Set.Ioo 0 x, (w s * AK (s / x) - w s * (1 - Real.cos (Real.log (s / x)))) ∂volume := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro s hs
        ring
      have hsub := integral_sub (hIntA _ measurableSet_Ioo hsubI) (hIntB _ measurableSet_Ioo hsubI)
      rw [hFsplit, hSsplit, hIcoEq, hcongr, hsub]
      ring
    have hIntDiff : IntegrableOn
        (fun s => w s * (AK (s / x) - (1 - Real.cos (Real.log (s / x))))) (Set.Ioo 0 x) volume := by
      have h := (hIntA _ measurableSet_Ioo hsubI).sub (hIntB _ measurableSet_Ioo hsubI)
      apply h.congr_fun _ measurableSet_Ioo
      intro s hs
      dsimp
      ring
    have hIntAbs : IntegrableOn
        (fun s => ‖w s * (AK (s / x) - (1 - Real.cos (Real.log (s / x))))‖) (Set.Ioo 0 x) volume :=
      hIntDiff.norm
    have hIntConst : IntegrableOn (fun _ : ℝ => W * 4) (Set.Ioo 0 x) volume :=
      integrableOn_const (ne_of_lt measure_Ioo_lt_top)
    have hpoint : ∀ s ∈ Set.Ioo 0 x,
        ‖w s * (AK (s / x) - (1 - Real.cos (Real.log (s / x))))‖ ≤ W * 4 := by
      intro s hs
      have hsI := hsubI hs
      have hA := AK_bound (div_pos hsI.1 hx)
      have hB := hBbound (s / x)
      have hw := hwbound s hsI
      have hsub : |AK (s / x) - (1 - Real.cos (Real.log (s / x)))| ≤ 4 := by
        have := abs_sub (AK (s / x)) (1 - Real.cos (Real.log (s / x)))
        linarith
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul hw hsub (abs_nonneg _) hW
    have hnorm : ‖∫ s in Set.Ioo 0 x,
        w s * (AK (s / x) - (1 - Real.cos (Real.log (s / x)))) ∂volume‖ ≤
          ∫ s in Set.Ioo 0 x, ‖w s * (AK (s / x) - (1 - Real.cos (Real.log (s / x))))‖ ∂volume :=
      norm_integral_le_integral_norm _
    have hmono : (∫ s in Set.Ioo 0 x, ‖w s * (AK (s / x) - (1 - Real.cos (Real.log (s / x))))‖ ∂volume) ≤
        ∫ _ in Set.Ioo 0 x, (W * 4) ∂volume :=
      integral_mono_ae hIntAbs hIntConst
        (ae_restrict_of_forall_mem measurableSet_Ioo hpoint)
    have hconst : (∫ _ in Set.Ioo 0 x, (W * 4) ∂volume) = x * (W * 4) := by
      rw [setIntegral_const, Real.volume_real_Ioo_of_le hx.le]
      simp
    rw [hdiff]
    exact hnorm.trans (hmono.trans (le_of_eq hconst))
  have htend : Tendsto (fun x : ℝ => x * (W * 4)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ => x * (W * 4)) := continuous_id.mul continuous_const
    have ht := hcont.tendsto 0
    simpa using ht.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have hev : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x ∧ x < 1 := by
    have hlt : ∀ᶠ x in 𝓝[>] (0:ℝ), x < 1 :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, hlt] with x hx hx1
    exact ⟨hx, hx1⟩
  apply squeeze_zero_norm' _ htend
  filter_upwards [hev] with x hx
  exact hboundAll x hx.1 hx.2

lemma weighted_integral_eq {w : ℝ → ℝ} {W : ℝ} (hwmeas : Measurable w)
    (hwbound : ∀ s ∈ Set.Ioo 0 1, |w s| ≤ W) (hW : 0 ≤ W) {x : ℝ} (hx : 0 < x) :
    ∫ s in Set.Ioo 0 1, w s * (1 - Real.cos (Real.log (s / x))) ∂volume =
      (∫ s in Set.Ioo 0 1, w s ∂volume) -
        Real.cos (-Real.log x) * (∫ s in Set.Ioo 0 1, w s * Real.cos (Real.log s) ∂volume) +
        Real.sin (-Real.log x) * (∫ s in Set.Ioo 0 1, w s * Real.sin (Real.log s) ∂volume) := by
  have hcosmeas : Measurable (fun s => Real.cos (Real.log s)) :=
    Real.measurable_cos.comp Real.measurable_log
  have hsinmeas : Measurable (fun s => Real.sin (Real.log s)) :=
    Real.measurable_sin.comp Real.measurable_log
  have hwInt : IntegrableOn w (Set.Ioo 0 1) volume :=
    IntegrableOn.of_bound measure_Ioo_lt_top hwmeas.aestronglyMeasurable.restrict W
      (ae_restrict_of_forall_mem measurableSet_Ioo (fun s hs => by
        simpa [Real.norm_eq_abs] using hwbound s hs))
  have hwcosInt : IntegrableOn (fun s => w s * Real.cos (Real.log s)) (Set.Ioo 0 1) volume :=
    IntegrableOn.of_bound measure_Ioo_lt_top
      (hwmeas.mul hcosmeas).aestronglyMeasurable.restrict W
      (ae_restrict_of_forall_mem measurableSet_Ioo (fun s hs => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hwbound s hs) (Real.abs_cos_le_one _) (abs_nonneg _) hW).trans_eq (mul_one W)))
  have hwsinInt : IntegrableOn (fun s => w s * Real.sin (Real.log s)) (Set.Ioo 0 1) volume :=
    IntegrableOn.of_bound measure_Ioo_lt_top
      (hwmeas.mul hsinmeas).aestronglyMeasurable.restrict W
      (ae_restrict_of_forall_mem measurableSet_Ioo (fun s hs => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hwbound s hs) (Real.abs_sin_le_one _) (abs_nonneg _) hW).trans_eq (mul_one W)))
  have hpoint : ∀ s ∈ Set.Ioo 0 1,
      w s * (1 - Real.cos (Real.log (s / x))) =
        w s - Real.cos (-Real.log x) * (w s * Real.cos (Real.log s)) +
          Real.sin (-Real.log x) * (w s * Real.sin (Real.log s)) := by
    intro s hs
    have hs0 : s ≠ 0 := ne_of_gt hs.1
    have hlog : Real.log (s / x) = Real.log s + (-Real.log x) := by
      rw [Real.log_div hs0 (ne_of_gt hx)]
      ring
    rw [hlog, Real.cos_add]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo (fun s hs => hpoint s hs)]
  have hsub : (∫ s in Set.Ioo 0 1,
      (w - fun s => Real.cos (-Real.log x) * (w s * Real.cos (Real.log s))) s ∂volume) =
        (∫ s in Set.Ioo 0 1, w s ∂volume) -
          Real.cos (-Real.log x) * ∫ s in Set.Ioo 0 1, w s * Real.cos (Real.log s) ∂volume := by
    rw [integral_sub' hwInt (hwcosInt.const_mul _), integral_const_mul]
  change (∫ s in Set.Ioo 0 1,
      ((w - fun s => Real.cos (-Real.log x) * (w s * Real.cos (Real.log s))) +
        (fun s => Real.sin (-Real.log x) * (w s * Real.sin (Real.log s)))) s ∂volume) = _
  rw [integral_add' (hwInt.sub (hwcosInt.const_mul _)) (hwsinInt.const_mul _), hsub, integral_const_mul]

lemma weighted_asymptotic {w : ℝ → ℝ} {W : ℝ} (hwmeas : Measurable w)
    (hwbound : ∀ s ∈ Set.Ioo 0 1, |w s| ≤ W) (hW : 0 ≤ W) :
    Tendsto (fun x =>
      (∫ s in Set.Ioo 0 1, w s * AK (s / x) ∂volume) -
        ((∫ s in Set.Ioo 0 1, w s ∂volume) -
          Real.cos (-Real.log x) * (∫ s in Set.Ioo 0 1, w s * Real.cos (Real.log s) ∂volume) +
          Real.sin (-Real.log x) * (∫ s in Set.Ioo 0 1, w s * Real.sin (Real.log s) ∂volume)))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hk := kernel_asymptotic hwmeas hwbound hW
  apply hk.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [weighted_integral_eq hwmeas hwbound hW hx]

lemma F_asymptotic :
    Tendsto (fun x => FK x - (1 - (Real.cos (-Real.log x) + Real.sin (-Real.log x)) / 2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hwmeas : Measurable (fun _ : ℝ => (1:ℝ)) := measurable_const
  have hwbound : ∀ s : ℝ, s ∈ Set.Ioo 0 1 → |(1:ℝ)| ≤ 1 := fun s _ => by simp
  have hw1 : (∫ (s : ℝ) in Set.Ioo 0 1, (1:ℝ) ∂volume) = 1 := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one]
    simp
  have hwc : (∫ (s : ℝ) in Set.Ioo 0 1, (1:ℝ) * Real.cos (Real.log s) ∂volume) = 1 / 2 := by
    simpa using base_cos
  have hws : (∫ (s : ℝ) in Set.Ioo 0 1, (1:ℝ) * Real.sin (Real.log s) ∂volume) = -1 / 2 := by
    simpa using base_sin
  have h := weighted_asymptotic hwmeas hwbound zero_le_one
  rw [hw1, hwc, hws] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [F_eq_integral x hx]
  have hint : (∫ (s : ℝ) in Set.Ioo 0 1, (fun _ : ℝ => (1:ℝ)) s * AK (s / x) ∂volume) =
      ∫ (s : ℝ) in Set.Ioo 0 1, AK (s / x) ∂volume := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s _
    simp
  rw [hint]
  ring

lemma G_asymptotic :
    Tendsto (fun x => GK x - (1 - (4 * Real.cos (-Real.log x) + 2 * Real.sin (-Real.log x)) / 5))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hwmeas : Measurable (fun s : ℝ => 2 * s) := measurable_const.mul measurable_id
  have hwbound : ∀ s : ℝ, s ∈ Set.Ioo 0 1 → |2 * s| ≤ 2 := by
    intro s hs
    rw [abs_of_pos (mul_pos two_pos hs.1)]
    linarith [hs.2]
  have hw1 : (∫ (s : ℝ) in Set.Ioo 0 1, 2 * s ∂volume) = 1 := by
    have h := integral_Ioo_zero_one_eq_sub
      (f := fun s : ℝ => s ^ 2) (f' := fun s : ℝ => 2 * s) (fa := 0) (fb := 1) (C := 2)
      (by
        intro s _
        simpa using hasDerivAt_pow 2 s)
      (measurable_const.mul measurable_id)
      (by
        intro s hs
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos two_pos hs.1)]
        linarith [hs.2])
      (by
        have hcont : ContinuousAt (fun s : ℝ => s ^ 2) 0 := (continuous_pow 2).continuousAt
        have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
        simpa using ht)
      (by
        have hcont : ContinuousAt (fun s : ℝ => s ^ 2) 1 := (continuous_pow 2).continuousAt
        have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ) ≤ 𝓝 1)
        simpa using ht)
    simpa using h
  have h := weighted_asymptotic hwmeas hwbound (by norm_num)
  rw [hw1, base_cos_weighted, base_sin_weighted] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [G_eq_integral x hx]
  ring

lemma kernel_integrable {k : ℝ → ℝ} (hkcont : Continuous k)
    (hkbound : ∀ u ∈ Set.Ioo 0 1, |k u| ≤ 1) (hkzero : ∀ u, 1 ≤ u → k u = 0) :
    IntegrableOn k (Set.Ioi 0) volume := by
  have hf : IntegrableOn k (Set.Ioo 0 1) volume :=
    IntegrableOn.of_bound measure_Ioo_lt_top hkcont.aestronglyMeasurable.restrict 1
      (ae_restrict_of_forall_mem measurableSet_Ioo (fun u hu => by
        simpa [Real.norm_eq_abs] using hkbound u hu))
  exact hf.of_forall_sdiff_eq_zero measurableSet_Ioi (fun u hu => hkzero u (by
    rcases hu with ⟨huIoi, hunot⟩
    by_contra h
    exact hunot ⟨huIoi, lt_of_not_ge h⟩))

lemma kernel_product_integrable {k : ℝ → ℝ} (hkcont : Continuous k)
    (hkzero : ∀ u, 1 ≤ u → k u = 0) (x : ℝ) (hx : 0 < x) :
    IntegrableOn (fun t => k (x * t) * aK t) (Set.Ioi 0) volume := by
  set B := max 1 (1 / x)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBx : 1 / x ≤ B := le_max_right _ _
  have hcont : ContinuousOn (fun t => k (x * t) * aK t) (Set.Icc 1 B) := by
    have h1 : ContinuousOn (fun t => k (x * t)) (Set.Icc 1 B) :=
      hkcont.comp_continuousOn (continuousOn_const.mul continuousOn_id)
    exact h1.mul (aK_continuousOn.mono (fun t ht => zero_lt_one.trans_le ht.1))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hf : IntegrableOn (fun t => k (x * t) * aK t) (Set.Icc 1 B) volume :=
    IntegrableOn.of_bound measure_Icc_lt_top (hcont.aestronglyMeasurable measurableSet_Icc) C
      (ae_restrict_of_forall_mem measurableSet_Icc hC)
  apply hf.of_forall_sdiff_eq_zero measurableSet_Ioi
  intro t ht
  rcases ht with ⟨htIoi, htnot⟩
  by_cases ht1 : t < 1
  · exact mul_eq_zero_of_right _ (aK_eq_zero_of_le htIoi (le_of_lt ht1))
  · have h1t : 1 ≤ t := le_of_not_gt ht1
    have htB : B < t := by
      by_contra h
      exact htnot ⟨h1t, le_of_not_gt h⟩
    have hxt : 1 ≤ x * t := by
      have hdiv : 1 / x < t := lt_of_le_of_lt hBx htB
      have := (div_lt_iff₀ hx).mp hdiv
      rw [mul_comm] at this
      exact le_of_lt this
    rw [hkzero _ hxt, zero_mul]

lemma weighted_integral_bound {w : ℝ → ℝ} {W : ℝ} (hwmeas : Measurable w)
    (hwbound : ∀ s ∈ Set.Ioo 0 1, |w s| ≤ W) (hW : 0 ≤ W) {x : ℝ} (hx : 0 < x) :
    |∫ (s : ℝ) in Set.Ioo 0 1, w s * AK (s / x) ∂volume| ≤ W * 2 := by
  have hcomp : ContinuousOn (fun s => AK (s / x)) (Set.Ioo 0 1) :=
    AK_continuousOn.comp' (continuousOn_id.div_const x) (fun s hs => div_pos hs.1 hx)
  have hAmeas : AEStronglyMeasurable (fun s => AK (s / x)) (volume.restrict (Set.Ioo 0 1)) :=
    hcomp.aestronglyMeasurable measurableSet_Ioo
  have hwmeas' : AEStronglyMeasurable w (volume.restrict (Set.Ioo 0 1)) :=
    hwmeas.aestronglyMeasurable.restrict
  have hInt : IntegrableOn (fun s => w s * AK (s / x)) (Set.Ioo 0 1) volume := by
    apply IntegrableOn.of_bound measure_Ioo_lt_top
      (by
        have h := hwmeas'.mul hAmeas
        change AEStronglyMeasurable (fun s => w s * AK (s / x)) (volume.restrict (Set.Ioo 0 1)) at h
        exact h) (W * 2)
    apply ae_restrict_of_forall_mem measurableSet_Ioo
    intro s hs
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hwbound s hs) (AK_bound (div_pos hs.1 hx)) (abs_nonneg _) hW
  calc
    |∫ (s : ℝ) in Set.Ioo 0 1, w s * AK (s / x) ∂volume| ≤
        ∫ (s : ℝ) in Set.Ioo 0 1, |w s * AK (s / x)| ∂volume := abs_integral_le_integral_abs
    _ ≤ ∫ (_ : ℝ) in Set.Ioo 0 1, W * 2 ∂volume := by
        apply integral_mono_ae hInt.abs (integrableOn_const (ne_of_lt measure_Ioo_lt_top))
        apply ae_restrict_of_forall_mem measurableSet_Ioo
        intro s hs
        dsimp
        rw [abs_mul]
        exact mul_le_mul (hwbound s hs) (AK_bound (div_pos hs.1 hx)) (abs_nonneg _) hW
    _ = W * 2 := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one]
        simp

theorem claim_fails : ¬ OMA.S_mo_157888.Claim := by
  intro h
  have hfcont : Continuous fK := by
    unfold fK
    exact (continuous_const.sub continuous_id).max continuous_const
  have hgcont : Continuous gK := by
    unfold gK
    exact (continuous_const.sub (continuous_pow 2)).max continuous_const
  have hfnn : ∀ u ∈ Set.Ici (0:ℝ), 0 ≤ fK u := fun u _ => le_max_right _ _
  have hgnn : ∀ u ∈ Set.Ici (0:ℝ), 0 ≤ gK u := fun u _ => le_max_right _ _
  have hfant : AntitoneOn fK (Set.Ici 0) := by
    intro u _ v _ huv
    unfold fK
    exact max_le_max (by linarith) le_rfl
  have hgant : AntitoneOn gK (Set.Ici 0) := by
    intro u hu v _ huv
    unfold gK
    apply max_le_max _ le_rfl
    have hu0 : (0:ℝ) ≤ u := hu
    have hsq : u ^ 2 ≤ v ^ 2 := by nlinarith [hu0, huv]
    linarith
  have hf0 : fK 0 = 1 := by simp [fK]
  have hg0 : gK 0 = 1 := by simp [gK]
  have hfb : ∀ u ∈ Set.Ioo 0 1, |fK u| ≤ 1 := by
    intro u hu
    unfold fK
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le_iff.mpr ⟨by linarith [hu.1], zero_le_one⟩
  have hgb : ∀ u ∈ Set.Ioo 0 1, |gK u| ≤ 1 := by
    intro u _
    unfold gK
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le_iff.mpr ⟨by nlinarith [sq_nonneg u], zero_le_one⟩
  have hfzero : ∀ u, 1 ≤ u → fK u = 0 := by
    intro u hu
    unfold fK
    exact max_eq_right (sub_nonpos.mpr hu)
  have hgzero : ∀ u, 1 ≤ u → gK u = 0 := by
    intro u hu
    unfold gK
    apply max_eq_right
    have : (1:ℝ) ≤ u ^ 2 := by nlinarith [hu]
    linarith
  have hfint : IntegrableOn fK (Set.Ioi 0) volume := kernel_integrable hfcont hfb hfzero
  have hgint : IntegrableOn gK (Set.Ioi 0) volume := kernel_integrable hgcont hgb hgzero
  have hloc : LocallyIntegrableOn aK (Set.Ioi 0) volume :=
    aK_continuousOn.locallyIntegrableOn measurableSet_Ioi
  have hintF : ∀ x : ℝ, 0 < x → IntegrableOn (fun t => fK (x * t) * aK t) (Set.Ioi 0) volume :=
    fun x hx => kernel_product_integrable hfcont hfzero x hx
  have hintG : ∀ x : ℝ, 0 < x → IntegrableOn (fun t => gK (x * t) * aK t) (Set.Ioi 0) volume :=
    fun x hx => kernel_product_integrable hgcont hgzero x hx
  have hwmeasF : Measurable (fun _ : ℝ => (1:ℝ)) := measurable_const
  have hwboundF : ∀ s : ℝ, s ∈ Set.Ioo 0 1 → |(1:ℝ)| ≤ 1 := fun s _ => by simp
  have hwmeasG : Measurable (fun s : ℝ => 2 * s) := measurable_const.mul measurable_id
  have hwboundG : ∀ s : ℝ, s ∈ Set.Ioo 0 1 → |2 * s| ≤ 2 := by
    intro s hs
    rw [abs_of_pos (mul_pos two_pos hs.1)]
    linarith [hs.2]
  have hFbdd : BddAbove (Set.image (fun x => |FK x|) (Set.Ioi 0)) := by
    refine ⟨1 * 2, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    dsimp
    rw [F_eq_integral x hx]
    have hint : (∫ (s : ℝ) in Set.Ioo 0 1, (fun _ : ℝ => (1:ℝ)) s * AK (s / x) ∂volume) =
        ∫ (s : ℝ) in Set.Ioo 0 1, AK (s / x) ∂volume := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s _
      simp
    rw [← hint]
    exact weighted_integral_bound hwmeasF hwboundF zero_le_one hx
  have hGbdd : BddAbove (Set.image (fun x => |GK x|) (Set.Ioi 0)) := by
    refine ⟨2 * 2, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    dsimp
    rw [G_eq_integral x hx]
    exact weighted_integral_bound hwmeasG hwboundG (by norm_num) hx
  have hclaim := h fK gK aK hfnn hgnn hfant hgant hfcont.continuousOn hgcont.continuousOn
    hfint hgint hf0 hg0 hloc aK_continuousOn hintF hintG
  have heq : Filter.liminf FK (𝓝[>] (0:ℝ)) = Filter.liminf GK (𝓝[>] (0:ℝ)) :=
    hclaim hFbdd hGbdd
  have hfunF : (fun x => 1 - ((1:ℝ) * Real.cos (-Real.log x) + (1:ℝ) * Real.sin (-Real.log x)) / 2 +
      (FK x - (1 - (Real.cos (-Real.log x) + Real.sin (-Real.log x)) / 2))) = FK := by
    ext x
    ring
  have hfunG : (fun x => 1 - ((4:ℝ) * Real.cos (-Real.log x) + (2:ℝ) * Real.sin (-Real.log x)) / 5 +
      (GK x - (1 - (4 * Real.cos (-Real.log x) + 2 * Real.sin (-Real.log x)) / 5))) = GK := by
    ext x
    ring
  have hFl : Filter.liminf FK (𝓝[>] (0:ℝ)) = 1 - Real.sqrt (1 ^ 2 + 1 ^ 2) / 2 := by
    rw [← hfunF]
    exact liminf_trig_error (by norm_num) (by norm_num) (by norm_num) F_asymptotic
  have hGl : Filter.liminf GK (𝓝[>] (0:ℝ)) = 1 - Real.sqrt (4 ^ 2 + 2 ^ 2) / 5 := by
    rw [← hfunG]
    exact liminf_trig_error (by norm_num) (by norm_num) (by norm_num) G_asymptotic
  rw [hFl, hGl] at heq
  have hsq : Real.sqrt (1 ^ 2 + 1 ^ 2) / 2 ≠ Real.sqrt (4 ^ 2 + 2 ^ 2) / 5 := by
    intro hh
    have := congrArg (fun z : ℝ => z ^ 2) hh
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at this
    norm_num at this
  exact hsq (by linarith)

end Task

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157888.main) := Task.claim_fails
