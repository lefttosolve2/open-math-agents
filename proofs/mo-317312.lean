import OMAStatements.S_mo_317312

-- Problem: Second order necessary and sufficient conditions for convex nonsmooth optimization
-- Upstream: formal-conjectures statements/mo-317312.lean:0 (declaration OMA.S_mo_317312.main)
-- Credit: @pasta-paul (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_317312

/-! ### Part 1 -/

/-- A local minimum of a convex function on a convex set is a global minimum on that set. -/
lemma mo317312_globalMin_of_localMinOn {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ C) (hconv : ConvexOn ℝ C f) (hmin : IsLocalMinOn f C x) :
    ∀ y ∈ C, f x ≤ f y := by
  intro y hy
  by_cases hxy : y = x
  · subst hxy; exact le_rfl
  · obtain ⟨ε, hε, hU⟩ : ∃ ε > 0, ∀ z ∈ C, dist z x < ε → f x ≤ f z := by
      rw [IsLocalMinOn, IsMinFilter] at hmin
      rw [Metric.eventually_nhdsWithin_iff] at hmin
      obtain ⟨ε, hε, h⟩ := hmin
      exact ⟨ε, hε, fun z hz hd => h z hd hz⟩
    by_cases hclose : dist y x < ε
    · exact hU y hy hclose
    · -- far: cut the segment at a point within the local radius
      set t : ℝ := ε / (2 * dist y x) with htd
      have hdpos : 0 < dist y x := by
        have h0 : dist y x ≠ 0 := by
          intro h0; exact hxy (dist_eq_zero.mp h0)
        exact lt_of_le_of_ne dist_nonneg h0
      have htpos : 0 < t := by rw [htd]; positivity
      have htle : t ≤ 1 := by
        rw [htd]
        have h1 : ε ≤ dist y x := le_of_not_gt hclose
        nlinarith [h1, hdpos]
      have hmem : (1 - t) • x + t • y ∈ C :=
        hconv.1 hx hy (Set.mem_Icc.mpr ⟨by linarith, htle⟩)
      have hseg : f ((1 - t) • x + t • y) ≤ (1 - t) * f x + t * f y :=
        hconv.2 hx hy (Set.mem_Icc.mpr ⟨by linarith, htle⟩)
      have heq : (1 - t) • x + t • y = x + t • (y - x) := by
        module
      rw [heq] at hmem hseg
      have hzdist : dist (x + t • (y - x)) x < ε := by
        rw [dist_eq_norm]
        have h1 : x + t • (y - x) - x = t • (y - x) := by
          simp [sub_smul, one_smul]
        rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
        rw [htd]
        have h2 : ‖y - x‖ = dist y x := (dist_eq_norm _ _).symm
        rw [h2]
        nlinarith [hdpos, hε]
      have h1 := hU _ hmem hzdist
      nlinarith

/-- A subgradient at 0 gives a global minimum on `C`, hence a local minimum. -/
lemma mo317312_localMinOn_of_subdiff {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hsub : (0 : EuclideanSpace ℝ (Fin n)) ∈ constrainedSubdiff f C x) :
    IsLocalMinOn f C x := by
  have hglob : ∀ y ∈ C, f x ≤ f y := by
    intro y hy
    have h0 := hsub y hy
    have hzi : inner ℝ (0 : EuclideanSpace ℝ (Fin n)) (y - x) = 0 := inner_zero_left _
    linarith
  have hCmem : C ∈ 𝓝[C] x := by
    rw [nhdsWithin_def]
    have h : (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ∩ C ∈ 𝓝 x ⊓ 𝓟 C :=
      Filter.inter_mem Filter.univ_mem (Filter.mem_principal_self C)
    rwa [Set.univ_inter] at h
  rw [IsLocalMinOn, IsMinFilter]
  exact Filter.eventually_of_mem hCmem (fun z hz => hglob z hz)

/-! ### Part 2 -/

/-- Every constrained subgradient has a nonnegative second subderivative in every direction. -/
lemma mo317312_secondSubderiv_nonneg {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x g : EuclideanSpace ℝ (Fin n)}
    (hsub : g ∈ constrainedSubdiff f C x) (d : EuclideanSpace ℝ (Fin n)) :
    (0 : EReal) ≤ secondSubderiv f C x g d := by
  have hint : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin n) in
      ((nhdsWithin (0 : ℝ) (Set.Ioi 0) ×ˢ nhds d) ⊓
        Filter.principal {p : ℝ × EuclideanSpace ℝ (Fin n) | x + p.1 • p.2 ∈ C}),
      (0 : EReal) ≤
        (((f (x + p.1 • p.2) - f x - p.1 * inner ℝ g p.2) / (p.1 ^ 2 / 2) : ℝ) : EReal) := by
    have hQmem : ((Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) ∩
        {p : ℝ × EuclideanSpace ℝ (Fin n) | x + p.1 • p.2 ∈ C}) ∈
        ((nhdsWithin (0 : ℝ) (Set.Ioi 0) ×ˢ nhds d) ⊓
          Filter.principal {p : ℝ × EuclideanSpace ℝ (Fin n) | x + p.1 • p.2 ∈ C}) := by
      refine Filter.inter_mem ?_ (Filter.mem_principal_self _)
      exact Filter.prod_mem_prod self_mem_nhdsWithin Filter.univ_mem
    refine Filter.eventually_of_mem hQmem ?_
    rintro ⟨t, v⟩ ⟨⟨ht, -⟩, hvC⟩
    have htpos : 0 < t := ht
    have hyC : x + t • v ∈ C := hvC
    have hsub' := hsub (x + t • v) hyC
    have hsm : inner ℝ g (t • v) = t * inner ℝ g v := by
      rw [inner_smul_right]; ring
    have hden : 0 < t ^ 2 / 2 := by positivity
    have hnum : 0 ≤ f (x + t • v) - f x - t * inner ℝ g v := by
      have hkey : f x + t * inner ℝ g v ≤ f (x + t • v) := by
        rw [← hsm]; exact hsub'
      linarith
    have hreal : (0 : ℝ) ≤ (f (x + t • v) - f x - t * inner ℝ g v) / (t ^ 2 / 2) :=
      div_nonneg hnum hden.le
    exact_mod_cast hreal
  exact Filter.le_liminf_of_le (by isBoundedDefault) hint

/-! ### Part 3 (→) -/

/-- Quadratic growth gives the subgradient at 0 and positive second subderivatives. -/
lemma mo317312_subdiff_pos_of_growth {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ C) (hconv : ConvexOn ℝ C f) (hgrowth : HasQuadraticGrowthOn f C x) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ constrainedSubdiff f C x ∧
      ∀ d : EuclideanSpace ℝ (Fin n), d ≠ 0 → (0 : EReal) < secondSubderiv f C x 0 d := by
  obtain ⟨α, hα, δ, hδ, hgrowth⟩ := hgrowth
  constructor
  · -- 0 ∈ subdiff: growth ⟹ local min ⟹ (Part 1) global min ⟹ 0 is a subgradient
    have hlocmin : IsLocalMinOn f C x := by
      have hCmem : (Metric.ball x (δ / 2) ∩ C) ∈ 𝓝[C] x := by
        rw [nhdsWithin_def]
        exact Filter.inter_mem (Metric.ball_mem_nhds x (δ / 2) (by positivity))
          (Filter.mem_principal_self C)
      rw [IsLocalMinOn, IsMinFilter]
      refine Filter.eventually_of_mem hCmem ?_
      rintro z ⟨hzball, hzC⟩
      rw [Metric.mem_ball] at hzball
      have hzdist : dist z x < δ := by linarith [hzball, hδ]
      have h1 := hgrowth z hzC hzdist
      have hsq : 0 ≤ ‖z - x‖ ^ 2 := sq_nonneg _
      nlinarith [h1, hsq, hα]
    have hglob := mo317312_globalMin_of_localMinOn hx hconv hlocmin
    intro y hy
    have h0 := hglob y hy
    have hzi : inner ℝ (0 : EuclideanSpace ℝ (Fin n)) (y - x) = 0 := inner_zero_left _
    linarith
  · intro d hd
    have hdnorm : 0 < ‖d‖ := by
      have h0 : ‖d‖ ≠ 0 := by
        intro h0; exact hd (norm_eq_zero.mp h0)
      exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    -- the integrand is ≥ α‖d‖²/4 on a neighborhood of (0, d) intersected with the principal part
    have hint : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin n) in
        ((nhdsWithin (0 : ℝ) (Set.Ioi 0) ×ˢ nhds d) ⊓
          Filter.principal {p : ℝ × EuclideanSpace ℝ (Fin n) | x + p.1 • p.2 ∈ C}),
        (((α * ‖d‖ ^ 2 / 4 : ℝ) : EReal) ≤
          (((f (x + p.1 • p.2) - f x - p.1 * inner ℝ (0 : EuclideanSpace ℝ (Fin n)) p.2) /
            (p.1 ^ 2 / 2) : ℝ) : EReal)) := by
      set t₀ : ℝ := δ / (3 * ‖d‖) with ht₀
      have ht₀pos : 0 < t₀ := by rw [ht₀]; positivity
      have hQmem : ((Set.Ioo 0 t₀ ×ˢ Metric.ball d (‖d‖ / 2)) ∩
          {p : ℝ × EuclideanSpace ℝ (Fin n) | x + p.1 • p.2 ∈ C}) ∈
          ((nhdsWithin (0 : ℝ) (Set.Ioi 0) ×ˢ nhds d) ⊓
            Filter.principal {p : ℝ × EuclideanSpace ℝ (Fin n) | x + p.1 • p.2 ∈ C}) := by
        refine Filter.inter_mem ?_ ?_
        · refine Filter.prod_mem_prod ?_ (Metric.ball_mem_nhds d (‖d‖ / 2) (by positivity))
          have hsub : Set.Ioo (0 : ℝ) t₀ ⊆ Set.Ioi (0 : ℝ) := fun z hz => hz.1
          exact Filter.mem_nhdsWithin_of_mem_nhdsWithin (Filter.eventually_of_mem
            (Metric.ball_mem_nhds (0 : ℝ) t₀ (by positivity)) (fun z hz => ⟨hz, hsub hz⟩))
        · exact Filter.mem_principal_self
            {p : ℝ × EuclideanSpace ℝ (Fin n) | x + p.1 • p.2 ∈ C}
      refine Filter.eventually_of_mem hQmem ?_
      rintro ⟨t, v⟩ ⟨⟨ht, hball⟩, hvC⟩
      -- ‖v‖ ≥ ‖d‖/2 (reverse triangle) and ‖t • v‖ = t * ‖v‖ < δ
      have hbd : dist v d < ‖d‖ / 2 := by
        rw [Metric.mem_ball] at hball; exact hball
      have hvd : dist v d = ‖v - d‖ := dist_eq_norm _ _
      have htri : ‖d‖ ≤ ‖v‖ + ‖v - d‖ := by
        have h := norm_sub_le v (v - d)
        rw [sub_sub_cancel] at h
        linarith [h]
      have hvnorm : ‖d‖ / 2 < ‖v‖ := by
        linarith [htri, hvd ▸ hbd]
      have hvpos : 0 < ‖v‖ := by linarith [norm_nonneg d, hvnorm]
      have htnorm : ‖t • v‖ = t * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
      have hclose : dist (x + t • v) x < δ := by
        rw [dist_eq_norm]
        have h1 : x + t • v - x = t • v := by
          simp [sub_smul, one_smul]
        rw [h1, htnorm]
        have h3 : ‖v‖ < ‖d‖ + ‖d‖ / 2 := by
          have h4 : ‖v‖ ≤ ‖d‖ + ‖v - d‖ := by
            have h := norm_add_le (v - d) d
            rw [sub_add_cancel] at h
            linarith [h]
          linarith [h4, hvd ▸ hbd]
        rw [ht₀] at ht
        rw [ht₀] at ht₀pos
        have hmul : t * ‖v‖ < (δ / (3 * ‖d‖)) * ‖v‖ :=
          mul_lt_mul_of_pos_right ht.2 hvpos
        have hmul2 : (δ / (3 * ‖d‖)) * ‖v‖ < (δ / (3 * ‖d‖)) * (‖d‖ + ‖d‖ / 2) :=
          mul_lt_mul_of_pos_left h3 ht₀pos
        have hval : (δ / (3 * ‖d‖)) * (‖d‖ + ‖d‖ / 2) = δ / 2 := by
          field_simp
          norm_num
        linarith [hmul, hmul2, hval]
      have h1 := hgrowth (x + t • v) hvC hclose
      have hnorm : ‖x + t • v - x‖ = ‖t • v‖ := by simp
      rw [hnorm] at h1
      have hsq2 : ‖t • v‖ ^ 2 = (t * ‖v‖) ^ 2 := by rw [htnorm]
      have hlow : (α / 2) * (t * ‖v‖) ^ 2 ≥ (α * ‖d‖ ^ 2 / 4) * (t ^ 2 / 2) := by
        have h5 : ‖d‖ / 2 ≤ ‖v‖ := le_of_lt hvnorm
        have h5sq : (‖d‖ / 2) ^ 2 ≤ ‖v‖ ^ 2 := by
          nlinarith [h5]
        have htsq : 0 ≤ t ^ 2 := sq_nonneg t
        have hnonneg : 0 ≤ α / 2 := by linarith
        have h1 : (t * ‖v‖) ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
          rw [mul_pow]
        have h2 : (‖d‖ / 2) ^ 2 * t ^ 2 ≤ ‖v‖ ^ 2 * t ^ 2 :=
          mul_le_mul_of_nonneg_right h5sq htsq
        have h3 : (α / 2) * ((‖d‖ / 2) ^ 2 * t ^ 2) ≤ (α / 2) * (‖v‖ ^ 2 * t ^ 2) :=
          mul_le_mul_of_nonneg_left h2 hnonneg
        have hR : (α * ‖d‖ ^ 2 / 4) * (t ^ 2 / 2) = (α / 2) * ((‖d‖ / 2) ^ 2 * t ^ 2) := by ring
        have hL : (α / 2) * (t ^ 2 * ‖v‖ ^ 2) = (α / 2) * (‖v‖ ^ 2 * t ^ 2) := by ring
        rw [h1, hR, hL]; exact h3
      have hnum : 0 ≤ f (x + t • v) - f x - t * inner ℝ (0 : EuclideanSpace ℝ (Fin n)) v := by
        have hzi : inner ℝ (0 : EuclideanSpace ℝ (Fin n)) v = 0 := inner_zero_left _
        rw [hzi, mul_zero, sub_zero]
        have hsq : 0 ≤ α / 2 * ‖t • v‖ ^ 2 := by positivity
        linarith [h1, hsq]
      have hden : 0 < t ^ 2 / 2 := by
        have ht1 : (0 : ℝ) < t := ht.1
        positivity
      have hreal : (α * ‖d‖ ^ 2 / 4 : ℝ) ≤
          (f (x + t • v) - f x - t * inner ℝ (0 : EuclideanSpace ℝ (Fin n)) v) / (t ^ 2 / 2) := by
        rw [le_div_iff₀ hden]
        have hzi2 : inner ℝ (0 : EuclideanSpace ℝ (Fin n)) v = 0 := inner_zero_left _
        rw [hzi2, mul_zero, sub_zero]
        have hA : α / 2 * ‖t • v‖ ^ 2 ≤ f (x + t • v) - f x := by linarith [h1]
        have hB : (α * ‖d‖ ^ 2 / 4) * (t ^ 2 / 2) ≤ α / 2 * ‖t • v‖ ^ 2 := by
          rw [hsq2]
          exact hlow
        linarith [hA, hB]
      exact_mod_cast hreal
    have hli : ((α * ‖d‖ ^ 2 / 4 : ℝ) : EReal) ≤ secondSubderiv f C x 0 d := by
      exact Filter.le_liminf_of_le (by isBoundedDefault) hint
    have hpos : (0 : ℝ) < α * ‖d‖ ^ 2 / 4 := by positivity
    exact lt_of_lt_of_le (EReal.coe_pos.mpr hpos) hli

/-! ### Part 3 (←) -/

/-- From a positive liminf, extract a uniform lower bound on the integrand over a product
neighborhood intersected with the principal set. -/
lemma mo317312_extract_bound {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x d : EuclideanSpace ℝ (Fin n)} (hd : d ≠ 0)
    (hpos : (0 : EReal) < secondSubderiv f C x 0 d) :
    ∃ (t₀ r ε : ℝ), 0 < t₀ ∧ 0 < r ∧ 0 < ε ∧
      ∀ t : ℝ, 0 < t → t < t₀ → ∀ v : EuclideanSpace ℝ (Fin n), dist v d < r →
        x + t • v ∈ C → (ε : EReal) ≤
          (((f (x + t • v) - f x - t * inner ℝ (0 : EuclideanSpace ℝ (Fin n)) v) /
            (t ^ 2 / 2) : ℝ) : EReal) := by
  rw [secondSubderiv] at hpos
  -- from liminf > 0: ∃ a > 0 eventually ≤ integrand
  have hex : ∃ a : EReal, (0 : EReal) < a ∧ ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin n) in
      ((nhdsWithin (0 : ℝ) (Set.Ioi 0) ×ˢ nhds d) ⊓
        Filter.principal {p : ℝ × EuclideanSpace ℝ (Fin n) | x + p.1 • p.2 ∈ C}),
      a ≤ (((f (x + p.1 • p.2) - f x - p.1 * inner ℝ (0 : EuclideanSpace ℝ (Fin n)) p.2) /
        (p.1 ^ 2 / 2) : ℝ) : EReal) := by
    rw [Filter.liminf_eq] at hpos
    obtain ⟨a, ha, hapos⟩ := lt_sSup_iff.mp hpos
    exact ⟨a, hapos, ha⟩
  obtain ⟨a, hapos, haev⟩ := hex
  -- a > 0 gives a real ε with 0 < ε and ↑ε ≤ a
  obtain ⟨ε, hεpos, hεle⟩ : ∃ ε : ℝ, 0 < ε ∧ (ε : EReal) ≤ a := by
    cases a with
    | bot => exact absurd hapos (by simp)
    | coe r => exact ⟨r, EReal.coe_lt_coe_iff.mp hapos, le_rfl⟩
    | top => exact ⟨1, by positivity, le_top⟩
  -- unpack the filter membership into a product neighborhood
  rw [Filter.eventually_inf] at haev
  obtain ⟨s, hs, t, htS, hall⟩ := haev
  rw [Filter.mem_prod_iff] at hs
  obtain ⟨U, hU, V, hV, hUV⟩ := hs
  rw [Metric.mem_nhdsWithin_iff] at hU
  obtain ⟨U', hU', hU2⟩ := hU
  rw [Metric.mem_nhds_iff] at hV
  obtain ⟨r, hr, hV2⟩ := hV
  -- extract t₀ from U' ∈ nhds 0
  obtain ⟨t₀, ht₀, hU3⟩ : ∃ t₀ > 0, Metric.ball 0 t₀ ⊆ U' := by
    rw [Metric.mem_nhds_iff] at hU'
    obtain ⟨t₀, ht₀, h⟩ := hU'
    exact ⟨t₀, ht₀, h⟩
  refine ⟨t₀, r, ε, ht₀, hr, hεpos, ?_⟩
  intro t' ht1 ht2 v hv hC
  -- t' ∈ ball 0 t₀ (since 0 < t' < t₀) and v ∈ ball d r
  have htin : t' ∈ Metric.ball (0 : ℝ) t₀ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht1]
    exact ht2
  have hvin : v ∈ Metric.ball d r := hv
  have hmem : (t', v) ∈ U ×ˢ Metric.ball d r := ⟨hU3 htin, hV2 hvin⟩
  have hmem2 : (t', v) ∈ s := hUV hmem
  have hmem3 : (t', v) ∈ t := htS hC
  have h1 := hall ⟨hmem2, hmem3⟩
  exact le_trans hεle h1

/-- The uniform quadratic growth from pointwise positivity: per-direction bounds + a finite
subcover of the unit sphere. -/
set_option maxHeartbeats 800000 in
lemma mo317312_growth_of_subdiff_pos {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hsub : (0 : EuclideanSpace ℝ (Fin n)) ∈ constrainedSubdiff f C x)
    (hpos : ∀ d : EuclideanSpace ℝ (Fin n), d ≠ 0 → (0 : EReal) < secondSubderiv f C x 0 d) :
    HasQuadraticGrowthOn f C x := by
  have hsphere : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_sphere 0 1
  have hbounds : ∀ d : EuclideanSpace ℝ (Fin n), d ≠ 0 →
      ∃ (t₀ r ε : ℝ), 0 < t₀ ∧ 0 < r ∧ 0 < ε ∧
        ∀ t : ℝ, 0 < t → t < t₀ → ∀ v : EuclideanSpace ℝ (Fin n), dist v d < r →
          x + t • v ∈ C → (ε : EReal) ≤
            (((f (x + t • v) - f x - t * inner ℝ (0 : EuclideanSpace ℝ (Fin n)) v) /
              (t ^ 2 / 2) : ℝ) : EReal) := fun d hd =>
    mo317312_extract_bound hd (hpos d hd)
  choose t₀f rf εf hb using hbounds
  have hnz : ∀ i : {d : EuclideanSpace ℝ (Fin n) // d ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1},
      i.val ≠ 0 := by
    intro i
    have hmem : i.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := i.property
    rw [Metric.mem_sphere] at hmem
    intro h0
    rw [h0, dist_self] at hmem
    exact zero_ne_one hmem
  have hcover : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ⊆
      ⋃ i : {d : EuclideanSpace ℝ (Fin n) // d ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1},
        Metric.ball i.val (rf i.val (hnz i) / 2) := by
    intro z hz
    exact Set.mem_iUnion.2 ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hb z (hnz ⟨z, hz⟩)).2.1)⟩
  obtain ⟨t, htcov⟩ := hsphere.elim_finite_subcover
    (fun i : {d : EuclideanSpace ℝ (Fin n) // d ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} =>
      Metric.ball i.val (rf i.val (hnz i) / 2)) (fun i => Metric.isOpen_ball) hcover
  have htnz : ∀ i ∈ t, i.val ≠ 0 := fun i _ => hnz i
  by_cases hne : t.Nonempty
  case neg =>
    have htEmpty : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hsphereEmpty : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) = ∅ := by
      apply Set.eq_empty_of_subset_empty
      intro z hz
      have h1 : z ∈ ⋃ i ∈ t, Metric.ball i.val (rf i.val (hnz i) / 2) := htcov hz
      rw [htEmpty, Set.mem_iUnion₂] at h1
      obtain ⟨i, hi, -⟩ := h1
      exact absurd hi (Finset.notMem_empty i)
    refine ⟨1, zero_lt_one, 1, zero_lt_one, ?_⟩
    intro y hy _
    by_cases hxy : y = x
    · subst hxy; simp
    · exfalso
      have hynz : ‖y - x‖ ≠ 0 := by
        intro h0; exact hxy (sub_eq_zero.mp (norm_eq_zero.mp h0))
      have hunit : ((‖y - x‖)⁻¹ • (y - x)) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [Metric.mem_sphere, dist_eq_norm, sub_zero]
        have hnorm : ‖(‖y - x‖)⁻¹ • (y - x)‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hynz)))]
          exact inv_mul_cancel₀ hynz
        rw [hnorm]
      rw [hsphereEmpty] at hunit
      exact absurd hunit (Set.notMem_empty _)
  case pos =>
    obtain ⟨i₀, hi₀⟩ := hne
    have ht₀pos : ∀ i ∈ t, 0 < t₀f i.val (hnz i) := fun i hi => (hb i.val (htnz i hi)).1
    have hεpos : ∀ i ∈ t, 0 < εf i.val (hnz i) := fun i hi => (hb i.val (htnz i hi)).2.2.1
    have himg₀ : (t.image (fun i : {d : EuclideanSpace ℝ (Fin n) // d ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} => t₀f i.val (hnz i))).Nonempty := hne.image _
    have himgε : (t.image (fun i : {d : EuclideanSpace ℝ (Fin n) // d ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} => εf i.val (hnz i))).Nonempty := hne.image _
    set T0 := (t.image (fun i : {d : EuclideanSpace ℝ (Fin n) // d ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} => t₀f i.val (hnz i))).min' himg₀ with hT0def
    set eps := (t.image (fun i : {d : EuclideanSpace ℝ (Fin n) // d ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} => εf i.val (hnz i))).min' himgε with hepsdef
    have hT0pos : 0 < T0 := (Finset.lt_min'_iff _ himg₀).mpr (fun z hz => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz; exact ht₀pos i hi)
    have hepspos : 0 < eps := (Finset.lt_min'_iff _ himgε).mpr (fun z hz => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz; exact hεpos i hi)
    refine ⟨eps, hepspos, min T0 1, lt_min hT0pos zero_lt_one, ?_⟩
    intro y hy hyball
    by_cases hxy : y = x
    · subst hxy; simp
    · have hynz : ‖y - x‖ ≠ 0 := by
        intro h0; exact hxy (sub_eq_zero.mp (norm_eq_zero.mp h0))
      have htpos : 0 < ‖y - x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hynz)
      have hvnorm : ‖(‖y - x‖)⁻¹ • (y - x)‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr htpos)]
        exact inv_mul_cancel₀ hynz
      have hv : ((‖y - x‖)⁻¹ • (y - x)) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [Metric.mem_sphere, dist_eq_norm, sub_zero]; exact hvnorm
      obtain ⟨i, hi, hvi⟩ := (htcov hv : ((‖y - x‖)⁻¹ • (y - x)) ∈ ⋃ i ∈ t, Metric.ball i.val (rf i.val (hnz i) / 2))
      have hdist : dist ((‖y - x‖)⁻¹ • (y - x)) i.val < rf i.val (hnz i) := by
        rw [Metric.mem_ball] at hvi
        exact lt_of_lt_of_le hvi (le_of_lt (half_lt_self_iff.mpr (hb i.val (htnz i hi)).2.1))
      have htlt : ‖y - x‖ < t₀f i.val (hnz i) := by
        have h1 : ‖y - x‖ < min T0 1 := hyball
        exact lt_of_lt_of_le (lt_of_lt_of_le h1 (min_le_left _ _))
          (Finset.min'_le _ himg₀ _ (Finset.mem_image_of_mem _ hi))
      have hadd : x + ‖y - x‖ • ((‖y - x‖)⁻¹ • (y - x)) = y := by
        rw [smul_smul, mul_inv_cancel₀ hynz, one_smul, add_sub_cancel]
      have hbound := hb i.val (htnz i hi) ‖y - x‖ htpos htlt ((‖y - x‖)⁻¹ • (y - x)) hdist (by rw [hadd]; exact hy)
      rw [hadd] at hbound
      have hzi : inner ℝ (0 : EuclideanSpace ℝ (Fin n)) ((‖y - x‖)⁻¹ • (y - x)) = 0 := inner_zero_left _
      rw [hzi, mul_zero, sub_zero] at hbound
      have hkey : εf i.val (hnz i) ≤ (f y - f x) / (‖y - x‖ ^ 2 / 2) := EReal.coe_le_coe_iff.mp hbound
      have hminε : eps ≤ εf i.val (hnz i) := Finset.min'_le _ himgε _ (Finset.mem_image_of_mem _ hi)
      have hden : 0 < ‖y - x‖ ^ 2 / 2 := by positivity
      have hfinal : eps * (‖y - x‖ ^ 2 / 2) ≤ f y - f x := by
        have h2 : εf i.val (hnz i) * (‖y - x‖ ^ 2 / 2) ≤ f y - f x := (le_div_iff₀ hden).mp hkey
        exact le_trans (mul_le_mul_of_nonneg_right hminε (le_of_lt hden)) h2
      have hmul : (eps / 2) * ‖y - x‖ ^ 2 = eps * (‖y - x‖ ^ 2 / 2) := by ring
      linarith

theorem OMA.solution : type_of% @OMA.S_mo_317312.main := by
  intro n C f x hx hconv
  constructor
  · constructor
    · intro hmin
      have hglob := mo317312_globalMin_of_localMinOn hx hconv hmin
      intro y hy
      have h0 := hglob y hy
      have hzi : inner ℝ (0 : EuclideanSpace ℝ (Fin n)) (y - x) = 0 := inner_zero_left _
      linarith
    · intro hsub; exact mo317312_localMinOn_of_subdiff hsub
  constructor
  · intro g hg d; exact mo317312_secondSubderiv_nonneg hg d
  · constructor
    · intro hgrowth; exact mo317312_subdiff_pos_of_growth hx hconv hgrowth
    · rintro ⟨hsub, hpos⟩; exact mo317312_growth_of_subdiff_pos hsub hpos
