import OMAStatements.S_mo_421680

namespace OMA.S_mo_421680

private lemma hasDerivAt_sqrt_id {a : ℝ} (ha : 0 < a) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt a)) a := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  rw [hasDerivAt_iff_tendsto_slope]
  have hcont : Filter.Tendsto (fun y : ℝ => (Real.sqrt y + Real.sqrt a)⁻¹)
      (nhdsWithin a {a}ᶜ) (nhds (Real.sqrt a + Real.sqrt a)⁻¹) := by
    have h1 : ContinuousAt (fun y : ℝ => (Real.sqrt y + Real.sqrt a)⁻¹) a := by
      refine ContinuousAt.inv₀ (Real.continuous_sqrt.continuousAt.add continuousAt_const) ?_
      positivity
    exact h1.tendsto.mono_left nhdsWithin_le_nhds
  have heq : (fun y : ℝ => (Real.sqrt y + Real.sqrt a)⁻¹) =ᶠ[nhdsWithin a {a}ᶜ]
      slope Real.sqrt a := by
    have hpos : ∀ᶠ y in nhdsWithin a {a}ᶜ, 0 < y :=
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ha)
    have hne : ∀ᶠ y in nhdsWithin a {a}ᶜ, y ≠ a := self_mem_nhdsWithin
    filter_upwards [hpos, hne] with y hy hyne
    rw [slope_def_field]
    have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
    have hdiff : y - a = (Real.sqrt y - Real.sqrt a) * (Real.sqrt y + Real.sqrt a) := by
      have h1 : Real.sqrt y ^ 2 = y := Real.sq_sqrt (le_of_lt hy)
      have h2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
      nlinarith
    have hsub_ne : y - a ≠ 0 := sub_ne_zero.mpr hyne
    have hsum_ne : Real.sqrt y + Real.sqrt a ≠ 0 := by positivity
    have hsqrt_sub_ne : Real.sqrt y - Real.sqrt a ≠ 0 := by
      intro h
      apply hsub_ne
      rw [hdiff, h, zero_mul]
    rw [hdiff]
    field_simp [hsqrt_sub_ne, hsum_ne]
  have hlim : (Real.sqrt a + Real.sqrt a)⁻¹ = 1 / (2 * Real.sqrt a) := by
    have : Real.sqrt a + Real.sqrt a = 2 * Real.sqrt a := by ring
    rw [this, one_div]
  rw [← hlim]
  exact hcont.congr' heq

private lemma hasDerivAt_sqrt_pos {g : ℝ → ℝ} {g' x : ℝ}
    (hg : HasDerivAt g g' x) (hpos : 0 < g x) :
    HasDerivAt (fun y => Real.sqrt (g y)) (g' / (2 * Real.sqrt (g x))) x := by
  have h := (hasDerivAt_sqrt_id hpos).comp x hg
  refine h.congr_deriv ?_
  ring

private lemma normal_deform_variations :
    ∀ (κ₁ κ₂ f f₁ f₂ : ℝ),
      (∀ s : ℝ, normalDeformMetricDet κ₁ κ₂ f f₁ f₂ s =
        (1 - s * f * κ₁) ^ 2 * (1 - s * f * κ₂) ^ 2 +
        s ^ 2 * f₁ ^ 2 * (1 - s * f * κ₂) ^ 2 +
        s ^ 2 * f₂ ^ 2 * (1 - s * f * κ₁) ^ 2) ∧
      HasDerivAt (normalAreaElement κ₁ κ₂ f f₁ f₂) (-(f * (κ₁ + κ₂))) 0 ∧
      ∃ (J' : ℝ → ℝ) (δ : ℝ), 0 < δ ∧
        (∀ s : ℝ, |s| < δ → HasDerivAt (normalAreaElement κ₁ κ₂ f f₁ f₂) (J' s) s) ∧
        HasDerivAt J' (f₁ ^ 2 + f₂ ^ 2 + 2 * κ₁ * κ₂ * f ^ 2) 0 := by
  intro κ₁ κ₂ f f₁ f₂
  have halg : ∀ s : ℝ, normalDeformMetricDet κ₁ κ₂ f f₁ f₂ s =
      (1 - s * f * κ₁) ^ 2 * (1 - s * f * κ₂) ^ 2 +
      s ^ 2 * f₁ ^ 2 * (1 - s * f * κ₂) ^ 2 +
      s ^ 2 * f₂ ^ 2 * (1 - s * f * κ₁) ^ 2 := by
    intro s
    unfold normalDeformMetricDet
    ring
  set g : ℝ → ℝ := normalDeformMetricDet κ₁ κ₂ f f₁ f₂
  set g' : ℝ → ℝ := fun s =>
    (-2 * f * κ₁ * (1 - s * f * κ₁)) * (1 - s * f * κ₂) ^ 2 +
      (1 - s * f * κ₁) ^ 2 * (-2 * f * κ₂ * (1 - s * f * κ₂)) +
    (2 * s * f₁ ^ 2 * (1 - s * f * κ₂) ^ 2 +
      s ^ 2 * f₁ ^ 2 * (-2 * f * κ₂ * (1 - s * f * κ₂))) +
    (2 * s * f₂ ^ 2 * (1 - s * f * κ₁) ^ 2 +
      s ^ 2 * f₂ ^ 2 * (-2 * f * κ₁ * (1 - s * f * κ₁)))
  have hdg : ∀ s : ℝ, HasDerivAt g (g' s) s := by
    intro s
    have hfun : g = fun s =>
        (1 - s * f * κ₁) ^ 2 * (1 - s * f * κ₂) ^ 2 +
        s ^ 2 * f₁ ^ 2 * (1 - s * f * κ₂) ^ 2 +
        s ^ 2 * f₂ ^ 2 * (1 - s * f * κ₁) ^ 2 := funext halg
    rw [hfun]
    have h1 : HasDerivAt (fun s : ℝ => 1 - s * f * κ₁) (-(f * κ₁)) s := by
      have h := (hasDerivAt_const s (1 : ℝ)).sub
        (((hasDerivAt_id s).mul_const f).mul_const κ₁)
      exact h.congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ => 1 - s * f * κ₂) (-(f * κ₂)) s := by
      have h := (hasDerivAt_const s (1 : ℝ)).sub
        (((hasDerivAt_id s).mul_const f).mul_const κ₂)
      exact h.congr_deriv (by ring)
    have h1sq : HasDerivAt (fun s : ℝ => (1 - s * f * κ₁) ^ 2)
        (-2 * f * κ₁ * (1 - s * f * κ₁)) s :=
      (h1.pow 2).congr_deriv (by ring)
    have h2sq : HasDerivAt (fun s : ℝ => (1 - s * f * κ₂) ^ 2)
        (-2 * f * κ₂ * (1 - s * f * κ₂)) s :=
      (h2.pow 2).congr_deriv (by ring)
    have hs2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s :=
      ((hasDerivAt_id s).pow 2).congr_deriv (by dsimp only [id]; ring)
    have ht1 := h1sq.mul h2sq
    have ht2 := (hs2.mul_const (f₁ ^ 2)).mul h2sq
    have ht3 := (hs2.mul_const (f₂ ^ 2)).mul h1sq
    exact ((ht1.add ht2).add ht3).congr_deriv (by dsimp only [g'])
  have hg0 : g 0 = 1 := by
    rw [halg]
    ring
  have hg'0 : g' 0 = -2 * f * (κ₁ + κ₂) := by
    dsimp only [g']
    ring
  have hdJ0 : HasDerivAt (normalAreaElement κ₁ κ₂ f f₁ f₂) (-(f * (κ₁ + κ₂))) 0 := by
    unfold normalAreaElement
    have h := hasDerivAt_sqrt_pos (hdg 0) (by rw [hg0]; norm_num)
    refine h.congr_deriv ?_
    rw [hg0, hg'0, Real.sqrt_one]
    ring
  have hcont_g : ContinuousAt g 0 := (hdg 0).continuousAt
  have hev_pos : ∀ᶠ s in nhds (0 : ℝ), 0 < g s :=
    hcont_g.eventually (isOpen_Ioi.mem_nhds (by rw [hg0]; norm_num))
  obtain ⟨δ, hδ, hδ_pos⟩ := Metric.eventually_nhds_iff.mp hev_pos
  let J' : ℝ → ℝ := fun s => g' s / (2 * normalAreaElement κ₁ κ₂ f f₁ f₂ s)
  have hdg'0 : HasDerivAt g'
      (2 * (f₁ ^ 2 + f₂ ^ 2 + f ^ 2 * (κ₁ ^ 2 + κ₂ ^ 2 + 4 * κ₁ * κ₂))) 0 := by
    dsimp only [g']
    have h1 : HasDerivAt (fun s : ℝ => 1 - s * f * κ₁) (-(f * κ₁)) 0 :=
      ((hasDerivAt_const 0 (1 : ℝ)).sub (((hasDerivAt_id 0).mul_const f).mul_const κ₁)).congr_deriv
        (by ring)
    have h2 : HasDerivAt (fun s : ℝ => 1 - s * f * κ₂) (-(f * κ₂)) 0 :=
      ((hasDerivAt_const 0 (1 : ℝ)).sub (((hasDerivAt_id 0).mul_const f).mul_const κ₂)).congr_deriv
        (by ring)
    have h1sq : HasDerivAt (fun s : ℝ => (1 - s * f * κ₁) ^ 2) (-2 * f * κ₁) 0 :=
      (h1.pow 2).congr_deriv (by ring)
    have h2sq : HasDerivAt (fun s : ℝ => (1 - s * f * κ₂) ^ 2) (-2 * f * κ₂) 0 :=
      (h2.pow 2).congr_deriv (by ring)
    have hs1 : HasDerivAt (fun s : ℝ => s) 1 0 := hasDerivAt_id 0
    have hs2 : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := ((hasDerivAt_id 0).pow 2).congr_deriv (by ring)
    have ha := (h1.const_mul (-2 * f * κ₁)).mul h2sq
    have hb := h1sq.mul (h2.const_mul (-2 * f * κ₂))
    have hc := ((hs1.const_mul 2).mul_const (f₁ ^ 2)).mul h2sq
    have hd := (hs2.mul_const (f₁ ^ 2)).mul (h2.const_mul (-2 * f * κ₂))
    have he := ((hs1.const_mul 2).mul_const (f₂ ^ 2)).mul h1sq
    have hf := (hs2.mul_const (f₂ ^ 2)).mul (h1.const_mul (-2 * f * κ₁))
    have hall := ((ha.add hb).add (hc.add hd)).add (he.add hf)
    refine hall.congr_deriv ?_
    ring
  have hdJ'0 : HasDerivAt J' (f₁ ^ 2 + f₂ ^ 2 + 2 * κ₁ * κ₂ * f ^ 2) 0 := by
    have hJ0 : normalAreaElement κ₁ κ₂ f f₁ f₂ 0 = 1 := by
      change Real.sqrt (g 0) = 1
      rw [hg0, Real.sqrt_one]
    have hden : HasDerivAt (fun s => 2 * normalAreaElement κ₁ κ₂ f f₁ f₂ s)
        (2 * -(f * (κ₁ + κ₂))) 0 := hdJ0.const_mul 2
    have hq := hdg'0.div hden (by rw [hJ0]; norm_num)
    refine hq.congr_deriv ?_
    rw [hJ0, hg'0]
    ring
  refine ⟨halg, hdJ0, J', δ, hδ, ?_, hdJ'0⟩
  intro s hs
  have hs' : dist s 0 < δ := by simpa [Real.dist_eq] using hs
  exact hasDerivAt_sqrt_pos (hdg s) (hδ_pos hs')

private lemma hasDerivAt_eq_zero_of_min_on_Icc {A : ℝ → ℝ} {a b ξ d : ℝ}
    (hA : HasDerivAt A d ξ) (ha : a < ξ) (hb : ξ < b)
    (hmin : ∀ y ∈ Set.Icc a b, A ξ ≤ A y) : d = 0 := by
  by_contra hd
  have hslope := hasDerivAt_iff_tendsto_slope.mp hA
  rcases lt_or_gt_of_ne hd with hd_neg | hd_pos
  · have hev1 : ∀ᶠ y in nhdsWithin ξ {ξ}ᶜ, slope A ξ y < 0 :=
      hslope.eventually (isOpen_Iio.mem_nhds hd_neg)
    have hev2 : ∀ᶠ y in nhdsWithin ξ {ξ}ᶜ, y ∈ Set.Ioo a b :=
      nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨ha, hb⟩)
    obtain ⟨ε, hε, hε_ball⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hev1.and hev2))
    let y : ℝ := ξ + ε / 2
    have hdist : dist y ξ < ε := by
      rw [Real.dist_eq]
      have : y - ξ = ε / 2 := by dsimp only [y]; ring
      rw [this, abs_of_pos (by linarith)]
      linarith
    have hyne : y ≠ ξ := by dsimp only [y]; linarith
    have ⟨hsl, hy_mem⟩ := hε_ball hdist hyne
    rw [slope_def_field] at hsl
    have hy_sub : 0 < y - ξ := by dsimp only [y]; linarith
    have hnum : A y - A ξ < 0 := (div_neg_iff.mp hsl).resolve_left (fun h => by linarith [h.2]) |>.1
    have hle := hmin y ⟨le_of_lt hy_mem.1, le_of_lt hy_mem.2⟩
    linarith
  · have hev1 : ∀ᶠ y in nhdsWithin ξ {ξ}ᶜ, 0 < slope A ξ y :=
      hslope.eventually (isOpen_Ioi.mem_nhds hd_pos)
    have hev2 : ∀ᶠ y in nhdsWithin ξ {ξ}ᶜ, y ∈ Set.Ioo a b :=
      nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨ha, hb⟩)
    obtain ⟨ε, hε, hε_ball⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hev1.and hev2))
    let y : ℝ := ξ - ε / 2
    have hdist : dist y ξ < ε := by
      rw [Real.dist_eq]
      have : y - ξ = -(ε / 2) := by dsimp only [y]; ring
      rw [this, abs_neg, abs_of_pos (by linarith)]
      linarith
    have hyne : y ≠ ξ := by dsimp only [y]; linarith
    have ⟨hsl, hy_mem⟩ := hε_ball hdist hyne
    rw [slope_def_field] at hsl
    have hy_sub : y - ξ < 0 := by dsimp only [y]; linarith
    have hnum : A y - A ξ < 0 := (div_pos_iff.mp hsl).resolve_left (fun h => by linarith [h.2]) |>.1
    have hle := hmin y ⟨le_of_lt hy_mem.1, le_of_lt hy_mem.2⟩
    linarith

private lemma exists_hasDerivAt_zero_of_eq {A A' : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hA : ∀ x : ℝ, HasDerivAt A (A' x) x) (heq : A a = A b) :
    ∃ ξ : ℝ, a < ξ ∧ ξ < b ∧ A' ξ = 0 := by
  have hcont : ContinuousOn A (Set.Icc a b) :=
    fun x _ => (hA x).continuousAt.continuousWithinAt
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr (le_of_lt hab)
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  by_cases hlt : A xmin < A a
  · have h1 : a < xmin := lt_of_le_of_ne hxmin_mem.1 (by rintro rfl; linarith)
    have h2 : xmin < b := lt_of_le_of_ne hxmin_mem.2 (by rintro rfl; linarith)
    exact ⟨xmin, h1, h2, hasDerivAt_eq_zero_of_min_on_Icc (hA xmin) h1 h2 hxmin⟩
  · by_cases hgt : A a < A xmax
    · have h1 : a < xmax := lt_of_le_of_ne hxmax_mem.1 (by rintro rfl; linarith)
      have h2 : xmax < b := lt_of_le_of_ne hxmax_mem.2 (by rintro rfl; linarith)
      have hmin_neg : ∀ y ∈ Set.Icc a b, (-A) xmax ≤ (-A) y := by
        intro y hy
        exact neg_le_neg (hxmax hy)
      have hneg := hasDerivAt_eq_zero_of_min_on_Icc (hA xmax).neg h1 h2 hmin_neg
      exact ⟨xmax, h1, h2, by linarith⟩
    · let ξ : ℝ := (a + b) / 2
      have h1 : a < ξ := by dsimp only [ξ]; linarith
      have h2 : ξ < b := by dsimp only [ξ]; linarith
      have hmin_const : ∀ y ∈ Set.Icc a b, A ξ ≤ A y := by
        intro y hy
        have hξ_mem : ξ ∈ Set.Icc a b := ⟨le_of_lt h1, le_of_lt h2⟩
        have hle1 : A ξ ≤ A xmax := hxmax hξ_mem
        have hle2 : A xmin ≤ A y := hxmin hy
        linarith
      exact ⟨ξ, h1, h2, hasDerivAt_eq_zero_of_min_on_Icc (hA ξ) h1 h2 hmin_const⟩

private lemma second_variation_obstruction :
    ∀ (A A' : ℝ → ℝ) (c : ℝ),
      (∀ s : ℝ, HasDerivAt A (A' s) s) →
      A' 0 = 0 → c ≠ 0 → HasDerivAt A' c 0 →
      ∃ η : ℝ, 0 < η ∧
        (∀ s : ℝ, |s| < η → s ≠ 0 → A s ≠ A 0) ∧
        (∀ (β : ℝ → ℝ) (t : ℝ), |t * β t| < η → A (t * β t) = A 0 → t ≠ 0 → β t = 0) := by
  intro A A' c hA hA'0 hc hA''
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hA''
  have hev := (Metric.tendsto_nhds.mp hslope) (|c| / 2) (by positivity)
  obtain ⟨η, hη, hη_ball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  have hA'_ne : ∀ ξ : ℝ, |ξ| < η → ξ ≠ 0 → A' ξ ≠ 0 := by
    intro ξ hξ hξne hzero
    have h1 := hη_ball (y := ξ) (by simpa [Real.dist_eq] using hξ) hξne
    have h2 : |ξ⁻¹ * A' ξ - c| < |c| / 2 := by simpa [Real.dist_eq, hA'0] using h1
    rw [hzero, mul_zero, zero_sub, abs_neg] at h2
    have hpos : 0 < |c| := abs_pos.mpr hc
    linarith
  have hne : ∀ s : ℝ, |s| < η → s ≠ 0 → A s ≠ A 0 := by
    intro s hs hsne heq
    rcases lt_or_gt_of_ne hsne with hs_neg | hs_pos
    · obtain ⟨ξ, hξ1, hξ2, hξ0⟩ := exists_hasDerivAt_zero_of_eq hs_neg hA heq
      have hξ_abs : |ξ| < η := by
        rw [abs_lt] at hs ⊢
        constructor <;> linarith
      exact hA'_ne ξ hξ_abs (ne_of_lt hξ2) hξ0
    · obtain ⟨ξ, hξ1, hξ2, hξ0⟩ := exists_hasDerivAt_zero_of_eq hs_pos hA heq.symm
      have hξ_abs : |ξ| < η := by
        rw [abs_lt] at hs ⊢
        constructor <;> linarith
      exact hA'_ne ξ hξ_abs (ne_of_gt hξ1) hξ0
  refine ⟨η, hη, hne, ?_⟩
  intro β t hlt heq ht
  by_contra hβ
  exact hne (t * β t) hlt (mul_ne_zero ht hβ) heq

private lemma sphere_deform_geom :
    (∫ θ in (0 : ℝ)..Real.pi, 2 * Real.cos θ * Real.sin θ) = 0 ∧
      ∀ (s θ φ : ℝ),
        (∀ i : Fin 3, HasDerivAt (fun θ' => sphereDeform s θ' φ i) (sphereDeformDθ s θ φ i) θ) ∧
        (∀ i : Fin 3, HasDerivAt (fun φ' => sphereDeform s θ φ' i) (sphereDeformDφ s θ φ i) φ) ∧
        vecDot3 (sphereDeformDθ s θ φ) (sphereDeformDθ s θ φ) *
          vecDot3 (sphereDeformDφ s θ φ) (sphereDeformDφ s θ φ) -
          vecDot3 (sphereDeformDθ s θ φ) (sphereDeformDφ s θ φ) ^ 2 =
          (1 + s * Real.cos θ) ^ 2 * (1 + 2 * s * Real.cos θ + s ^ 2) * Real.sin θ ^ 2 := by
  constructor
  · have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun x => -(Real.cos x ^ 2)) (2 * Real.cos θ * Real.sin θ) θ := by
      intro θ _
      exact (((Real.hasDerivAt_cos θ).pow 2).neg).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun θ => 2 * Real.cos θ * Real.sin θ)
        MeasureTheory.volume 0 Real.pi := by
      refine Continuous.intervalIntegrable ?_ 0 Real.pi
      exact ((continuous_const.mul Real.continuous_cos).mul Real.continuous_sin)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp
  · intro s θ φ
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have hf : HasDerivAt (fun θ' => 1 + s * Real.cos θ') (-(s * Real.sin θ)) θ :=
        ((hasDerivAt_const θ (1 : ℝ)).add ((Real.hasDerivAt_cos θ).const_mul s)).congr_deriv
          (by ring)
      fin_cases i
      · change HasDerivAt (fun θ' => (1 + s * Real.cos θ') * Real.sin θ' * Real.cos φ)
          (((1 + s * Real.cos θ) * Real.cos θ - s * Real.sin θ ^ 2) * Real.cos φ) θ
        exact ((hf.mul (Real.hasDerivAt_sin θ)).mul_const (Real.cos φ)).congr_deriv (by ring)
      · change HasDerivAt (fun θ' => (1 + s * Real.cos θ') * Real.sin θ' * Real.sin φ)
          (((1 + s * Real.cos θ) * Real.cos θ - s * Real.sin θ ^ 2) * Real.sin φ) θ
        exact ((hf.mul (Real.hasDerivAt_sin θ)).mul_const (Real.sin φ)).congr_deriv (by ring)
      · change HasDerivAt (fun θ' => (1 + s * Real.cos θ') * Real.cos θ')
          (-(1 + 2 * s * Real.cos θ) * Real.sin θ) θ
        exact (hf.mul (Real.hasDerivAt_cos θ)).congr_deriv (by ring)
    · intro i
      fin_cases i
      · change HasDerivAt (fun φ' => (1 + s * Real.cos θ) * Real.sin θ * Real.cos φ')
          (-((1 + s * Real.cos θ) * Real.sin θ * Real.sin φ)) φ
        exact ((Real.hasDerivAt_cos φ).const_mul ((1 + s * Real.cos θ) * Real.sin θ)).congr_deriv
          (by ring)
      · change HasDerivAt (fun φ' => (1 + s * Real.cos θ) * Real.sin θ * Real.sin φ')
          ((1 + s * Real.cos θ) * Real.sin θ * Real.cos φ) φ
        exact ((Real.hasDerivAt_sin φ).const_mul ((1 + s * Real.cos θ) * Real.sin θ)).congr_deriv
          (by ring)
      · change HasDerivAt (fun _ => (1 + s * Real.cos θ) * Real.cos θ) 0 φ
        exact hasDerivAt_const φ _
    · have hF : vecDot3 (sphereDeformDθ s θ φ) (sphereDeformDφ s θ φ) = 0 := by
        unfold vecDot3 sphereDeformDθ sphereDeformDφ
        change (((1 + s * Real.cos θ) * Real.cos θ - s * Real.sin θ ^ 2) * Real.cos φ) *
            (-((1 + s * Real.cos θ) * Real.sin θ * Real.sin φ)) +
          (((1 + s * Real.cos θ) * Real.cos θ - s * Real.sin θ ^ 2) * Real.sin φ) *
            ((1 + s * Real.cos θ) * Real.sin θ * Real.cos φ) +
          (-(1 + 2 * s * Real.cos θ) * Real.sin θ) * 0 = 0
        ring
      have hG : vecDot3 (sphereDeformDφ s θ φ) (sphereDeformDφ s θ φ) =
          (1 + s * Real.cos θ) ^ 2 * Real.sin θ ^ 2 := by
        unfold vecDot3 sphereDeformDφ
        change (-((1 + s * Real.cos θ) * Real.sin θ * Real.sin φ)) *
            (-((1 + s * Real.cos θ) * Real.sin θ * Real.sin φ)) +
          ((1 + s * Real.cos θ) * Real.sin θ * Real.cos φ) *
            ((1 + s * Real.cos θ) * Real.sin θ * Real.cos φ) + 0 * 0 = _
        have hsφ := Real.sin_sq_add_cos_sq φ
        calc
          (-((1 + s * Real.cos θ) * Real.sin θ * Real.sin φ)) *
              (-((1 + s * Real.cos θ) * Real.sin θ * Real.sin φ)) +
            ((1 + s * Real.cos θ) * Real.sin θ * Real.cos φ) *
              ((1 + s * Real.cos θ) * Real.sin θ * Real.cos φ) + 0 * 0
            = (1 + s * Real.cos θ) ^ 2 * Real.sin θ ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by
                ring
          _ = (1 + s * Real.cos θ) ^ 2 * Real.sin θ ^ 2 * 1 := by rw [hsφ]
          _ = (1 + s * Real.cos θ) ^ 2 * Real.sin θ ^ 2 := by ring
      have hE : vecDot3 (sphereDeformDθ s θ φ) (sphereDeformDθ s θ φ) =
          1 + 2 * s * Real.cos θ + s ^ 2 := by
        unfold vecDot3 sphereDeformDθ
        change (((1 + s * Real.cos θ) * Real.cos θ - s * Real.sin θ ^ 2) * Real.cos φ) *
            (((1 + s * Real.cos θ) * Real.cos θ - s * Real.sin θ ^ 2) * Real.cos φ) +
          (((1 + s * Real.cos θ) * Real.cos θ - s * Real.sin θ ^ 2) * Real.sin φ) *
            (((1 + s * Real.cos θ) * Real.cos θ - s * Real.sin θ ^ 2) * Real.sin φ) +
          (-(1 + 2 * s * Real.cos θ) * Real.sin θ) * (-(1 + 2 * s * Real.cos θ) * Real.sin θ) = _
        have hsφ := Real.sin_sq_add_cos_sq φ
        have hsθ := Real.sin_sq_add_cos_sq θ
        have hstep1 :
            (((1 + s * Real.cos θ) * Real.cos θ - s * Real.sin θ ^ 2) * Real.cos φ) *
                (((1 + s * Real.cos θ) * Real.cos θ - s * Real.sin θ ^ 2) * Real.cos φ) +
              (((1 + s * Real.cos θ) * Real.cos θ - s * Real.sin θ ^ 2) * Real.sin φ) *
                (((1 + s * Real.cos θ) * Real.cos θ - s * Real.sin θ ^ 2) * Real.sin φ) =
            ((1 + s * Real.cos θ) * Real.cos θ - s * Real.sin θ ^ 2) ^ 2 := by
          calc
            _ = ((1 + s * Real.cos θ) * Real.cos θ - s * Real.sin θ ^ 2) ^ 2 *
                  (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
            _ = ((1 + s * Real.cos θ) * Real.cos θ - s * Real.sin θ ^ 2) ^ 2 * 1 := by rw [hsφ]
            _ = ((1 + s * Real.cos θ) * Real.cos θ - s * Real.sin θ ^ 2) ^ 2 := by ring
        rw [hstep1]
        have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith
        have h1 : ((1 + s * Real.cos θ) * Real.cos θ - s * Real.sin θ ^ 2) ^ 2 +
            (-(1 + 2 * s * Real.cos θ) * Real.sin θ) * (-(1 + 2 * s * Real.cos θ) * Real.sin θ) =
            ((1 + s * Real.cos θ) * Real.cos θ - s * (1 - Real.cos θ ^ 2)) ^ 2 +
            (1 + 2 * s * Real.cos θ) ^ 2 * (1 - Real.cos θ ^ 2) := by
          rw [← hsin2]
          ring
        rw [h1]
        ring
      rw [hE, hG, hF]
      ring

private lemma sphere_deform_area_exact :
    (∀ s : ℝ, |s| < 1 →
      sphereDeformArea s = 4 * Real.pi * (1 + (2 / 3) * s ^ 2 - (1 / 15) * s ^ 4)) ∧
    (∀ s : ℝ, |s| < 1 → s ≠ 0 → sphereDeformArea 0 < sphereDeformArea s) ∧
    (∀ (β : ℝ → ℝ) (t : ℝ), |t * β t| < 1 →
      sphereDeformArea (t * β t) = sphereDeformArea 0 → t ≠ 0 → β t = 0) := by
  have hformula : ∀ s : ℝ, |s| < 1 →
      sphereDeformArea s = 4 * Real.pi * (1 + (2 / 3) * s ^ 2 - (1 / 15) * s ^ 4) := by
    intro s hs
    unfold sphereDeformArea
    by_cases hs0 : s = 0
    · subst hs0
      have hint_eq : (∫ θ in (0 : ℝ)..Real.pi,
          (1 + 0 * Real.cos θ) * Real.sqrt (1 + 2 * 0 * Real.cos θ + 0 ^ 2) * Real.sin θ) =
          ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ := by
        refine intervalIntegral.integral_congr ?_
        intro θ _
        simp
      rw [hint_eq]
      have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
          HasDerivAt (fun x => -Real.cos x) (Real.sin θ) θ := by
        intro θ _
        exact (Real.hasDerivAt_cos θ).neg.congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Real.continuous_sin.intervalIntegrable 0 Real.pi)]
      simp
      ring
    · have hrad_pos : ∀ θ : ℝ, 0 < 1 + 2 * s * Real.cos θ + s ^ 2 := by
        intro θ
        have hc1 : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
        have hc2 : Real.cos θ ≤ 1 := Real.cos_le_one θ
        have hs1 : -1 < s := (abs_lt.mp hs).1
        have hs2 : s < 1 := (abs_lt.mp hs).2
        have hmul : -|s| ≤ s * Real.cos θ := by
          rcases le_or_gt 0 s with hsp | hsn
          · rw [abs_of_nonneg hsp]
            nlinarith
          · rw [abs_of_neg hsn]
            nlinarith
        have hsq : |s| ^ 2 = s ^ 2 := sq_abs s
        have h1 : 0 < (1 - |s|) ^ 2 := sq_pos_of_pos (by linarith)
        nlinarith
      let w : ℝ → ℝ := fun θ => Real.sqrt (1 + 2 * s * Real.cos θ + s ^ 2)
      let F : ℝ → ℝ := fun θ => -(1 / (2 * s)) * (w θ ^ 5 / 5 + (1 - s ^ 2) * w θ ^ 3 / 3)
      have hdw : ∀ θ : ℝ, HasDerivAt w (-(s * Real.sin θ) / w θ) θ := by
        intro θ
        have hinner : HasDerivAt (fun x => 1 + 2 * s * Real.cos x + s ^ 2)
            (-(2 * s * Real.sin θ)) θ := by
          have h := ((hasDerivAt_const θ (1 : ℝ)).add
            ((Real.hasDerivAt_cos θ).const_mul (2 * s))).add (hasDerivAt_const θ (s ^ 2))
          exact h.congr_deriv (by ring)
        exact (hasDerivAt_sqrt_pos hinner (hrad_pos θ)).congr_deriv (by
          dsimp only [w]
          have hw_ne : Real.sqrt (1 + 2 * s * Real.cos θ + s ^ 2) ≠ 0 :=
            ne_of_gt (Real.sqrt_pos.mpr (hrad_pos θ))
          field_simp)
      have hdF : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
          HasDerivAt F ((1 + s * Real.cos θ) * w θ * Real.sin θ) θ := by
        intro θ _
        have hw_pos : 0 < w θ := Real.sqrt_pos.mpr (hrad_pos θ)
        have hw_ne : w θ ≠ 0 := ne_of_gt hw_pos
        have hw_sq : w θ ^ 2 = 1 + 2 * s * Real.cos θ + s ^ 2 :=
          Real.sq_sqrt (le_of_lt (hrad_pos θ))
        have h5 : HasDerivAt (fun x => w x ^ 5 / 5) (w θ ^ 4 * (-(s * Real.sin θ) / w θ)) θ :=
          (((hdw θ).pow 5).div_const 5).congr_deriv (by ring)
        have h3 : HasDerivAt (fun x => (1 - s ^ 2) * w x ^ 3 / 3)
            ((1 - s ^ 2) * w θ ^ 2 * (-(s * Real.sin θ) / w θ)) θ :=
          ((((hdw θ).pow 3).const_mul (1 - s ^ 2)).div_const 3).congr_deriv (by ring)
        have hall := (h5.add h3).const_mul (-(1 / (2 * s)))
        refine hall.congr_deriv ?_
        have h2 : w θ ^ 2 + (1 - s ^ 2) = 2 * (1 + s * Real.cos θ) := by linarith [hw_sq]
        field_simp [hs0, hw_ne]
        have h3' : -w θ ^ 2 + -(1 - s ^ 2) = -(2 * (1 + s * Real.cos θ)) := by linarith [h2]
        rw [h3']
        ring
      have hint : IntervalIntegrable (fun θ => (1 + s * Real.cos θ) * w θ * Real.sin θ)
          MeasureTheory.volume 0 Real.pi := by
        refine Continuous.intervalIntegrable ?_ 0 Real.pi
        have hc1 : Continuous (fun θ => 1 + s * Real.cos θ) :=
          continuous_const.add (continuous_const.mul Real.continuous_cos)
        have hc2 : Continuous w :=
          Real.continuous_sqrt.comp
            ((continuous_const.add (continuous_const.mul Real.continuous_cos)).add continuous_const)
        exact (hc1.mul hc2).mul Real.continuous_sin
      have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hdF hint
      have hs1 : 0 < 1 + s := by linarith [(abs_lt.mp hs).1]
      have hs2 : 0 < 1 - s := by linarith [(abs_lt.mp hs).2]
      have hw0 : w 0 = 1 + s := by
        dsimp only [w]
        rw [Real.cos_zero]
        have hsq : 1 + 2 * s * 1 + s ^ 2 = (1 + s) ^ 2 := by ring
        rw [hsq, Real.sqrt_sq (le_of_lt hs1)]
      have hwpi : w Real.pi = 1 - s := by
        dsimp only [w]
        rw [Real.cos_pi]
        have hsq : 1 + 2 * s * (-1) + s ^ 2 = (1 - s) ^ 2 := by ring
        rw [hsq, Real.sqrt_sq (le_of_lt hs2)]
      change 2 * Real.pi * (∫ θ in (0 : ℝ)..Real.pi, (1 + s * Real.cos θ) * w θ * Real.sin θ) = _
      rw [hval]
      dsimp only [F]
      rw [hwpi, hw0]
      field_simp [hs0]
      ring
  have hgt : ∀ s : ℝ, |s| < 1 → s ≠ 0 → sphereDeformArea 0 < sphereDeformArea s := by
    intro s hs hsne
    rw [hformula 0 (by norm_num), hformula s hs]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hs2_pos : 0 < s ^ 2 := sq_pos_of_ne_zero hsne
    have hs2_lt : s ^ 2 < 1 := by
      have := (abs_lt.mp hs)
      nlinarith
    have hdiff : 0 < (2 / 3 : ℝ) * s ^ 2 - (1 / 15 : ℝ) * s ^ 4 := by nlinarith
    nlinarith
  refine ⟨hformula, hgt, ?_⟩
  intro β t hlt heq ht
  by_contra hβ
  have hstrict := hgt (t * β t) hlt (mul_ne_zero ht hβ)
  linarith

end OMA.S_mo_421680

theorem OMA.solution : type_of% @OMA.S_mo_421680.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact OMA.S_mo_421680.normal_deform_variations
  · exact OMA.S_mo_421680.second_variation_obstruction
  · exact OMA.S_mo_421680.sphere_deform_geom
  · exact OMA.S_mo_421680.sphere_deform_area_exact
