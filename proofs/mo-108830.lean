import OMAStatements.S_mo_108830

open scoped ContDiff Manifold Topology

namespace OMA.P_mo_108830

private abbrev CounterexSpace : Type :=
  {p : Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
    (p.1 : ℂ).re * p.2.1 0 - (p.1 : ℂ).im * p.2.1 1 = p.2.1 0 ∧
    (p.1 : ℂ).im * p.2.1 0 + (p.1 : ℂ).re * p.2.1 1 = p.2.1 1}

private lemma mem_counterex_iff
    (p : Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ((p.1 : ℂ).re * p.2.1 0 - (p.1 : ℂ).im * p.2.1 1 = p.2.1 0 ∧
     (p.1 : ℂ).im * p.2.1 0 + (p.1 : ℂ).re * p.2.1 1 = p.2.1 1) ↔
    (p.1 = 1 ∨ (p.2.1 0 = 0 ∧ p.2.1 1 = 0)) := by
  let w : ℂ := ⟨p.2.1 0, p.2.1 1⟩
  have hmul : ((p.1 : ℂ) - 1) * w = 0 ↔
      (p.1 : ℂ).re * p.2.1 0 - (p.1 : ℂ).im * p.2.1 1 = p.2.1 0 ∧
      (p.1 : ℂ).im * p.2.1 0 + (p.1 : ℂ).re * p.2.1 1 = p.2.1 1 := by
    rw [Complex.ext_iff]
    simp [w, sub_mul, sub_eq_zero, add_comm]
  rw [← hmul, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (hz | hw)
    · exact Or.inl (Subtype.ext hz)
    · rw [Complex.ext_iff] at hw
      exact Or.inr ⟨hw.1, hw.2⟩
  · rintro (hz | ⟨h0, h1⟩)
    · exact Or.inl (congrArg Subtype.val hz)
    · exact Or.inr (Complex.ext h0 h1)

private lemma no_continuous_inj_ball_two_to_real {r : ℝ} (hr : 0 < r)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hcont : ContinuousOn g (Metric.ball 0 r))
    (hinj : Set.InjOn g (Metric.ball 0 r)) : False := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ =>
    WithLp.toLp 2 ![r / 2 * Real.cos θ, r / 2 * Real.sin θ]
  have hγ_norm : ∀ θ : ℝ, ‖γ θ‖ = r / 2 := by
    intro θ
    rw [EuclideanSpace.norm_eq]
    simp only [γ, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    have hsq : (r / 2 * Real.cos θ) ^ 2 + (r / 2 * Real.sin θ) ^ 2 = (r / 2) ^ 2 := by
      have hsc := Real.cos_sq_add_sin_sq θ
      nlinarith
    rw [hsq, Real.sqrt_sq (by linarith)]
  have hγ_mem : ∀ θ : ℝ, γ θ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    intro θ
    rw [Metric.mem_ball, dist_zero_right, hγ_norm]
    linarith
  have hγ_cont : Continuous γ := by
    rw [continuous_iff_continuousAt]
    intro θ
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).continuousAt.comp ?_
    refine continuousAt_pi.mpr fun i => ?_
    fin_cases i
    · exact ContinuousAt.mul continuousAt_const Real.continuous_cos.continuousAt
    · exact ContinuousAt.mul continuousAt_const Real.continuous_sin.continuousAt
  have hγ_per : ∀ θ : ℝ, γ (θ + 2 * Real.pi) = γ θ := by
    intro θ
    ext i
    fin_cases i
    · simp [γ, Real.cos_add_two_pi]
    · simp [γ, Real.sin_add_two_pi]
  have hγ_inj : ∀ θ₁ θ₂ : ℝ, θ₁ < θ₂ → θ₂ - θ₁ < 2 * Real.pi → γ θ₁ ≠ γ θ₂ := by
    intro θ₁ θ₂ hlt hdiff heq
    have hc : Real.cos θ₁ = Real.cos θ₂ := by
      have h0 : (γ θ₁) 0 = (γ θ₂) 0 := congrArg (fun v => v 0) heq
      simp only [γ, Matrix.cons_val_zero] at h0
      exact mul_left_cancel₀ (by linarith : r / 2 ≠ 0) h0
    have hs : Real.sin θ₁ = Real.sin θ₂ := by
      have h1 : (γ θ₁) 1 = (γ θ₂) 1 := congrArg (fun v => v 1) heq
      simp only [γ, Matrix.cons_val_one] at h1
      exact mul_left_cancel₀ (by linarith : r / 2 ≠ 0) h1
    have hcos_sub : Real.cos (θ₂ - θ₁) = 1 := by
      rw [Real.cos_sub, hc, hs]
      simpa [sq] using Real.cos_sq_add_sin_sq θ₂
    have hsin_sub : Real.sin (θ₂ - θ₁) = 0 := by
      rw [Real.sin_sub, hc, hs]
      ring
    have hexp : Complex.exp ((θ₂ - θ₁ : ℝ) * Complex.I) = 1 := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_sub, hsin_sub]
      simp
    rw [Complex.exp_eq_one_iff] at hexp
    rcases hexp with ⟨n, hn⟩
    have hn_real : θ₂ - θ₁ = n * (2 * Real.pi) := by
      have him := congrArg Complex.im hn
      simp [Complex.mul_im] at him
      linarith
    have hpos : (0 : ℝ) < θ₂ - θ₁ := sub_pos.mpr hlt
    have hn_pos : (0 : ℤ) < n := by
      by_contra hle
      push Not at hle
      have : (n : ℝ) ≤ 0 := Int.cast_nonpos.mpr hle
      have hpi : 0 < 2 * Real.pi := by positivity
      nlinarith
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    have hpi : 0 < 2 * Real.pi := by positivity
    nlinarith
  let f : ℝ → ℝ := fun θ => g (γ θ)
  have hf_cont : Continuous f :=
    hcont.comp_continuous hγ_cont hγ_mem
  have hf_per : ∀ θ : ℝ, f (θ + 2 * Real.pi) = f θ := fun θ => by
    simp only [f, hγ_per]
  have hf_inj : ∀ θ₁ θ₂ : ℝ, θ₁ < θ₂ → θ₂ - θ₁ < 2 * Real.pi → f θ₁ ≠ f θ₂ := by
    intro θ₁ θ₂ hlt hdiff heq
    exact hγ_inj θ₁ θ₂ hlt hdiff (hinj (hγ_mem θ₁) (hγ_mem θ₂) heq)
  have hpi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty := Set.nonempty_Icc.mpr hpi_nonneg
  rcases isCompact_Icc.exists_isMinOn hne hf_cont.continuousOn with ⟨a₀, ha₀_mem, ha₀_min⟩
  rcases isCompact_Icc.exists_isMaxOn hne hf_cont.continuousOn with ⟨b₀, hb₀_mem, hb₀_max⟩
  let a : ℝ := if a₀ = 2 * Real.pi then 0 else a₀
  let b : ℝ := if b₀ = 2 * Real.pi then 0 else b₀
  have ha_mem : a ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
    dsimp [a]
    split_ifs with h
    · exact ⟨le_rfl, by positivity⟩
    · exact ⟨ha₀_mem.1, lt_of_le_of_ne ha₀_mem.2 h⟩
  have hb_mem : b ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
    dsimp [b]
    split_ifs with h
    · exact ⟨le_rfl, by positivity⟩
    · exact ⟨hb₀_mem.1, lt_of_le_of_ne hb₀_mem.2 h⟩
  have hfa : f a = f a₀ := by
    dsimp [a]
    split_ifs with h
    · rw [h, ← zero_add (2 * Real.pi), hf_per]
    · rfl
  have hfb : f b = f b₀ := by
    dsimp [b]
    split_ifs with h
    · rw [h, ← zero_add (2 * Real.pi), hf_per]
    · rfl
  have hlt_ab_val : f a < f b := by
    have hle : f a ≤ f b := by
      rw [hfa, hfb]
      exact ha₀_min hb₀_mem
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hne_val : f 0 ≠ f Real.pi := hf_inj 0 Real.pi Real.pi_pos (by linarith [Real.pi_pos])
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 (2 * Real.pi) := ⟨le_rfl, hpi_nonneg⟩
    have hpi_mem : Real.pi ∈ Set.Icc 0 (2 * Real.pi) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
    have h0_ge : f a ≤ f 0 := hfa ▸ ha₀_min h0_mem
    have h0_le : f 0 ≤ f b := hfb ▸ hb₀_max h0_mem
    have hpi_ge : f a ≤ f Real.pi := hfa ▸ ha₀_min hpi_mem
    have hpi_le : f Real.pi ≤ f b := hfb ▸ hb₀_max hpi_mem
    exact hne_val (by linarith)
  let m : ℝ := (f a + f b) / 2
  have hm_gt : f a < m := by dsimp [m]; linarith
  have hm_lt : m < f b := by dsimp [m]; linarith
  have hab_ne : a ≠ b := fun h => ne_of_lt hlt_ab_val (congrArg f h)
  rcases lt_or_gt_of_ne hab_ne with hab | hba
  · have hmem1 : m ∈ Set.Icc (f a) (f b) := ⟨hm_gt.le, hm_lt.le⟩
    rcases intermediate_value_Icc hab.le hf_cont.continuousOn hmem1 with ⟨u, hu_mem, hfu⟩
    have hu_gt : a < u := lt_of_le_of_ne hu_mem.1 (by intro h; linarith [h ▸ hfu])
    have hu_lt : u < b := lt_of_le_of_ne hu_mem.2 (by intro h; linarith [h ▸ hfu])
    have hba2 : b ≤ a + 2 * Real.pi := by linarith [ha_mem.1, hb_mem.2]
    have hmem2 : m ∈ Set.Icc (f (a + 2 * Real.pi)) (f b) := by
      rw [hf_per]; exact ⟨hm_gt.le, hm_lt.le⟩
    rcases intermediate_value_Icc' hba2 hf_cont.continuousOn hmem2 with ⟨v, hv_mem, hfv⟩
    have hv_gt : b < v := lt_of_le_of_ne hv_mem.1 (by intro h; linarith [h ▸ hfv])
    have hv_lt : v < a + 2 * Real.pi :=
      lt_of_le_of_ne hv_mem.2 (by intro h; rw [h, hf_per] at hfv; linarith)
    exact hf_inj u v (by linarith) (by linarith) (hfu.trans hfv.symm)
  · have hmem1 : m ∈ Set.Icc (f a) (f b) := ⟨hm_gt.le, hm_lt.le⟩
    rcases intermediate_value_Icc' hba.le hf_cont.continuousOn hmem1 with ⟨u, hu_mem, hfu⟩
    have hu_gt : b < u := lt_of_le_of_ne hu_mem.1 (by intro h; linarith [h ▸ hfu])
    have hu_lt : u < a := lt_of_le_of_ne hu_mem.2 (by intro h; linarith [h ▸ hfu])
    have hab2 : a ≤ b + 2 * Real.pi := by linarith [hb_mem.1, ha_mem.2]
    have hmem2 : m ∈ Set.Icc (f a) (f (b + 2 * Real.pi)) := by
      rw [hf_per]; exact ⟨hm_gt.le, hm_lt.le⟩
    rcases intermediate_value_Icc hab2 hf_cont.continuousOn hmem2 with ⟨v, hv_mem, hfv⟩
    have hv_gt : a < v := lt_of_le_of_ne hv_mem.1 (by intro h; linarith [h ▸ hfv])
    have hv_lt : v < b + 2 * Real.pi :=
      lt_of_le_of_ne hv_mem.2 (by intro h; rw [h, hf_per] at hfv; linarith)
    exact hf_inj u v (by linarith) (by linarith) (hfu.trans hfv.symm)

private def northPole : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 ![(0 : ℝ), 0, 1], by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]⟩

private def eastPole : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 ![(1 : ℝ), 0, 0], by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]⟩

private lemma counterex_not_manifold (d : ℕ) :
    IsEmpty (ChartedSpace (EuclideanSpace ℝ (Fin d)) CounterexSpace) := by
  classical
  refine ⟨fun hcs => ?_⟩
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) CounterexSpace := hcs
  by_cases hd0 : d = 0
  · subst hd0
    let p₀ : CounterexSpace := ⟨(1, northPole), (mem_counterex_iff _).mpr (Or.inl rfl)⟩
    let φ := chartAt (EuclideanSpace ℝ (Fin 0)) p₀
    let path : ℝ → CounterexSpace := fun t =>
      ⟨(Circle.exp t, northPole),
        (mem_counterex_iff _).mpr (Or.inr ⟨by simp [northPole], by simp [northPole]⟩)⟩
    have hpath_cont : Continuous path := by
      refine Continuous.subtype_mk ?_ _
      exact Circle.exp.continuous.prodMk continuous_const
    have h0_mem : path 0 ∈ φ.source := by
      have : path 0 = p₀ := by
        apply Subtype.ext
        ext1
        · exact Circle.exp_zero
        · rfl
      rw [this]
      exact mem_chart_source _ p₀
    have hopen : IsOpen (path ⁻¹' φ.source) := φ.open_source.preimage hpath_cont
    rcases Metric.isOpen_iff.mp hopen 0 h0_mem with ⟨ε, hε, hball⟩
    let t : ℝ := min (ε / 2) Real.pi
    have ht_pos : 0 < t := lt_min (by linarith) Real.pi_pos
    have ht_mem : path t ∈ φ.source := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have heq : path t = p₀ := by
      apply φ.injOn ht_mem (mem_chart_source _ p₀)
      exact Subsingleton.elim _ _
    have hcexp : Circle.exp t = 1 := congrArg (fun q : CounterexSpace => q.1.1) heq
    have hexp : Complex.exp ((t : ℂ) * Complex.I) = 1 := congrArg Subtype.val hcexp
    rw [Complex.exp_eq_one_iff] at hexp
    rcases hexp with ⟨n, hn⟩
    have hn_real : t = n * (2 * Real.pi) := by
      have him := congrArg Complex.im hn
      simp [Complex.mul_im] at him
      linarith
    have hn_pos : (0 : ℤ) < n := by
      by_contra hle
      push Not at hle
      have : (n : ℝ) ≤ 0 := Int.cast_nonpos.mpr hle
      have hpi : 0 < 2 * Real.pi := by positivity
      nlinarith
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    have ht_le : t ≤ Real.pi := min_le_right _ _
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  · by_cases hd1 : d = 1
    · subst hd1
      let p₁ : CounterexSpace := ⟨(1, eastPole), (mem_counterex_iff _).mpr (Or.inl rfl)⟩
      let φ := chartAt (EuclideanSpace ℝ (Fin 1)) p₁
      let embVec : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun u =>
        WithLp.toLp 2 ![Real.sqrt (max 0 (1 - (u 0) ^ 2 - (u 1) ^ 2)), u 0, u 1]
      have hemb_norm : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
          ‖embVec u‖ = 1 := by
        intro u hu
        rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq] at hu
        simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at hu
        have hsq_lt : (u 0) ^ 2 + (u 1) ^ 2 < 1 / 4 := by
          have hlt := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 2)).mp hu
          nlinarith
        have hpos : 0 ≤ 1 - (u 0) ^ 2 - (u 1) ^ 2 := by linarith
        rw [EuclideanSpace.norm_eq]
        simp only [embVec, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          Real.norm_eq_abs, sq_abs, max_eq_right hpos, Real.sq_sqrt hpos]
        have hsum1 : 1 - (u 0) ^ 2 - (u 1) ^ 2 + (u 0) ^ 2 + (u 1) ^ 2 = 1 := by ring
        rw [hsum1, Real.sqrt_one]
      let emb : EuclideanSpace ℝ (Fin 2) → CounterexSpace := fun u =>
        if hu : u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) then
          ⟨(1, ⟨embVec u, by rw [Metric.mem_sphere, dist_zero_right]; exact hemb_norm u hu⟩),
            (mem_counterex_iff _).mpr (Or.inl rfl)⟩
        else p₁
      have hemb_cont : ContinuousOn emb (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) := by
        have hcont_vec : Continuous embVec := by
          refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
          refine continuous_pi fun i => ?_
          fin_cases i
          · change Continuous fun u : EuclideanSpace ℝ (Fin 2) =>
              Real.sqrt (max 0 (1 - (u 0) ^ 2 - (u 1) ^ 2))
            have h0 : Continuous fun u : EuclideanSpace ℝ (Fin 2) => u 0 :=
              PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
            have h1 : Continuous fun u : EuclideanSpace ℝ (Fin 2) => u 1 :=
              PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
            exact Real.continuous_sqrt.comp (continuous_const.max
              ((continuous_const.sub (h0.pow 2)).sub (h1.pow 2)))
          · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
          · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
        rw [continuousOn_iff_continuous_domRestrict]
        have hval : Continuous (fun v : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) =>
            (Set.domRestrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) emb v).1) := by
          have h1 : Continuous (fun _ : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) =>
              (1 : Circle)) := continuous_const
          have h2 : Continuous (fun v : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) =>
              (⟨embVec v.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hemb_norm v.1 v.2⟩ :
                Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
            (hcont_vec.comp continuous_subtype_val).subtype_mk _
          have heq : (fun v : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) =>
              (Set.domRestrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) emb v).1) =
              fun v => ((1 : Circle),
                ⟨embVec v.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hemb_norm v.1 v.2⟩) := by
            funext v
            dsimp [Set.domRestrict, emb]
            rw [dif_pos v.2]
          rw [heq]
          exact h1.prodMk h2
        exact hval.subtype_mk _
      have hemb0 : emb 0 = p₁ := by
        have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) :=
          Metric.mem_ball_self (by norm_num)
        apply Subtype.ext
        ext1
        · dsimp [emb]
          rw [dif_pos h0]
        · apply Subtype.ext
          ext i
          dsimp [emb]
          rw [dif_pos h0]
          fin_cases i <;> simp [embVec, p₁, eastPole]
      have hemb_inj : Set.InjOn emb (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) := by
        intro u hu v hv heq
        have hval : embVec u = embVec v := by
          have h := congrArg (fun q : CounterexSpace => q.1.2.1) heq
          dsimp [emb] at h
          rwa [dif_pos hu, dif_pos hv] at h
        ext i
        fin_cases i
        · have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) hval
          simpa [embVec] using h1
        · have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) hval
          simpa [embVec] using h2
      have hpre_open : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ∩ emb ⁻¹' φ.source) :=
        hemb_cont.isOpen_inter_preimage Metric.isOpen_ball φ.open_source
      have h0_in : (0 : EuclideanSpace ℝ (Fin 2)) ∈
          Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ∩ emb ⁻¹' φ.source := by
        refine ⟨Metric.mem_ball_self (by norm_num), ?_⟩
        show emb 0 ∈ φ.source
        rw [hemb0]
        exact mem_chart_source _ p₁
      rcases Metric.isOpen_iff.mp hpre_open 0 h0_in with ⟨r, hr, hball_r⟩
      let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun u => (φ (emb u)) 0
      have hg_cont : ContinuousOn g (Metric.ball 0 r) := by
        have h1 : ContinuousOn emb (Metric.ball 0 r) :=
          hemb_cont.mono fun u hu => (hball_r hu).1
        have h2 : ContinuousOn (fun u => φ (emb u)) (Metric.ball 0 r) :=
          φ.continuousOn_toFun.comp h1 fun u hu => (hball_r hu).2
        exact (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp_continuousOn h2
      have hg_inj : Set.InjOn g (Metric.ball 0 r) := by
        intro u hu v hv heq
        have hφ_eq : φ (emb u) = φ (emb v) := by
          ext i
          fin_cases i
          exact heq
        have hemb_eq : emb u = emb v := φ.injOn (hball_r hu).2 (hball_r hv).2 hφ_eq
        exact hemb_inj (hball_r hu).1 (hball_r hv).1 hemb_eq
      exact no_continuous_inj_ball_two_to_real hr g hg_cont hg_inj
    · have hd2 : 2 ≤ d := by omega
      let p₂ : CounterexSpace := ⟨(-1, northPole),
        (mem_counterex_iff _).mpr (Or.inr ⟨by simp [northPole], by simp [northPole]⟩)⟩
      let φ := chartAt (EuclideanSpace ℝ (Fin d)) p₂
      let U : Set CounterexSpace := {q | q.1.1 ≠ 1 ∧ 0 < q.1.2.1 2}
      have hU_open : IsOpen U := by
        have h1 : IsOpen {q : CounterexSpace | q.1.1 ≠ 1} :=
          isOpen_ne.preimage (continuous_fst.comp continuous_subtype_val)
        have h2 : IsOpen {q : CounterexSpace | (0 : ℝ) < q.1.2.1 2} :=
          isOpen_lt continuous_const
            ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp
              (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
        exact h1.inter h2
      have hp₂_mem : p₂ ∈ U := by
        refine ⟨?_, by simp [p₂, northPole]⟩
        intro h
        have hval : (-1 : ℂ) = 1 := congrArg Subtype.val h
        norm_num at hval
      have hU_pole : ∀ q ∈ U, q.1.2 = northPole := by
        intro q hq
        have hxy : q.1.2.1 0 = 0 ∧ q.1.2.1 1 = 0 := by
          rcases (mem_counterex_iff q.1).mp q.2 with h1 | hxy
          · exact False.elim (hq.1 h1)
          · exact hxy
        have hnorm : ‖q.1.2.1‖ = 1 := by
          have hs := q.1.2.2
          rwa [Metric.mem_sphere, dist_zero_right] at hs
        rw [EuclideanSpace.norm_eq] at hnorm
        simp only [Fin.sum_univ_three, hxy.1, hxy.2, zero_pow two_ne_zero, zero_add,
          Real.norm_eq_abs, sq_abs] at hnorm
        have h2 : q.1.2.1 2 = 1 := by
          rw [Real.sqrt_sq hq.2.le] at hnorm
          exact hnorm
        apply Subtype.ext
        ext i
        fin_cases i
        · simpa [northPole] using hxy.1
        · simpa [northPole] using hxy.2
        · simpa [northPole] using h2
      let W : Set (EuclideanSpace ℝ (Fin d)) := φ.target ∩ φ.symm ⁻¹' (U ∩ φ.source)
      have hW_open : IsOpen W :=
        φ.continuousOn_invFun.isOpen_inter_preimage φ.open_target (hU_open.inter φ.open_source)
      have hφp₂_mem : φ p₂ ∈ W := by
        refine ⟨φ.map_source (mem_chart_source _ p₂), ?_⟩
        show φ.symm (φ p₂) ∈ U ∩ φ.source
        rw [φ.left_inv (mem_chart_source _ p₂)]
        exact ⟨hp₂_mem, mem_chart_source _ p₂⟩
      rcases Metric.isOpen_iff.mp hW_open (φ p₂) hφp₂_mem with ⟨r, hr, hball_r⟩
      let ι : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin d) := fun u =>
        φ p₂ + WithLp.toLp 2 (fun i : Fin d =>
          if i.1 = 0 then u 0 else if i.1 = 1 then u 1 else 0)
      have hι_norm : ∀ u : EuclideanSpace ℝ (Fin 2), ‖ι u - φ p₂‖ = ‖u‖ := by
        intro u
        have hsub : ι u - φ p₂ = WithLp.toLp 2 (fun i : Fin d =>
            if i.1 = 0 then u 0 else if i.1 = 1 then u 1 else 0) := add_sub_cancel_left _ _
        rw [hsub, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        let i0 : Fin d := ⟨0, by omega⟩
        let i1 : Fin d := ⟨1, by omega⟩
        have hi01 : i0 ≠ i1 := by
          intro h
          have := congrArg Fin.val h
          simp [i0, i1] at this
        have hsum_eq :
            ∑ i : Fin d, ‖(if i.1 = 0 then u 0 else if i.1 = 1 then u 1 else 0)‖ ^ 2 =
            ∑ i ∈ ({i0, i1} : Finset (Fin d)),
              ‖(if i.1 = 0 then u 0 else if i.1 = 1 then u 1 else 0)‖ ^ 2 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
          have hne0 : i.1 ≠ 0 := fun h => hi (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
          have hne1 : i.1 ≠ 1 := fun h =>
            hi (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h))))
          simp [hne0, hne1]
        rw [hsum_eq, Finset.sum_pair hi01, Fin.sum_univ_two]
        simp [i0, i1]
      have hι_mem : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, ι u ∈ W := by
        intro u hu
        apply hball_r
        rw [Metric.mem_ball, dist_eq_norm, hι_norm]
        rwa [Metric.mem_ball, dist_zero_right] at hu
      have hι_cont : Continuous ι := by
        refine continuous_const.add ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp ?_)
        refine continuous_pi fun i => ?_
        by_cases h0 : i.1 = 0
        · simp only [h0, ↓reduceIte]
          exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
        · by_cases h1 : i.1 = 1
          · simp only [h1, ↓reduceIte]
            exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
          · simp only [h0, h1, ↓reduceIte]
            exact continuous_const
      have hι_inj : Function.Injective ι := by
        intro u v heq
        have hsub : ι u - φ p₂ = ι v - φ p₂ := congrArg (fun z => z - φ p₂) heq
        simp only [ι, add_sub_cancel_left] at hsub
        ext j
        fin_cases j
        · have h := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z ⟨0, by omega⟩) hsub
          simpa using h
        · have h := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z ⟨1, by omega⟩) hsub
          simpa using h
      let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun u => Complex.arg (-(φ.symm (ι u)).1.1 : ℂ)
      have hg_cont : ContinuousOn g (Metric.ball 0 r) := by
        intro u hu
        have huW := hι_mem u hu
        have hφu : ContinuousAt (fun v => φ.symm (ι v)) u :=
          (φ.continuousOn_invFun.continuousAt (φ.open_target.mem_nhds huW.1)).comp hι_cont.continuousAt
        have hproj : Continuous (fun q : CounterexSpace => (-(q.1.1 : ℂ))) :=
          continuous_neg.comp (continuous_subtype_val.comp
            (continuous_fst.comp (continuous_subtype_val : Continuous (Subtype.val : CounterexSpace → _))))
        have hz_cont : ContinuousAt (fun v => (-(φ.symm (ι v)).1.1 : ℂ)) u :=
          hproj.continuousAt.comp hφu
        have hslit : (-(φ.symm (ι u)).1.1 : ℂ) ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff]
          by_contra hnot
          push Not at hnot
          rcases hnot with ⟨hre, him⟩
          have hnorm : ‖(-(φ.symm (ι u)).1.1 : ℂ)‖ = 1 := by
            rw [norm_neg]
            exact Circle.norm_coe (φ.symm (ι u)).1.1
          have hre_eq : (-(φ.symm (ι u)).1.1 : ℂ).re = -1 := by
            rw [Complex.norm_eq_sqrt_sq_add_sq, him] at hnorm
            have habs : |(-(φ.symm (ι u)).1.1 : ℂ).re| = 1 := by
              simpa [Real.sqrt_sq_eq_abs] using hnorm
            rw [abs_of_nonpos hre] at habs
            linarith
          have hneg1 : (-(φ.symm (ι u)).1.1 : ℂ) = -1 :=
            Complex.ext (by simpa using hre_eq) (by simpa using him)
          have h1 : (φ.symm (ι u)).1.1 = 1 := Subtype.ext (by simpa using congrArg Neg.neg hneg1)
          exact huW.2.1.1 h1
        exact ((Complex.continuousAt_arg hslit).comp (f := fun v => (-(φ.symm (ι v)).1.1 : ℂ))
          hz_cont).continuousWithinAt
      have hg_inj : Set.InjOn g (Metric.ball 0 r) := by
        intro u hu v hv heq
        have huW := hι_mem u hu
        have hvW := hι_mem v hv
        have hz_eq : (-(φ.symm (ι u)).1.1 : ℂ) = (-(φ.symm (ι v)).1.1 : ℂ) := by
          have h1 := Complex.norm_mul_exp_arg_mul_I (-(φ.symm (ι u)).1.1 : ℂ)
          have h2 := Complex.norm_mul_exp_arg_mul_I (-(φ.symm (ι v)).1.1 : ℂ)
          have hn1 : ‖(-(φ.symm (ι u)).1.1 : ℂ)‖ = 1 := by
            rw [norm_neg]; exact Circle.norm_coe (φ.symm (ι u)).1.1
          have hn2 : ‖(-(φ.symm (ι v)).1.1 : ℂ)‖ = 1 := by
            rw [norm_neg]; exact Circle.norm_coe (φ.symm (ι v)).1.1
          rw [hn1, Complex.ofReal_one, one_mul] at h1
          rw [hn2, Complex.ofReal_one, one_mul] at h2
          rw [← h1, ← h2]
          exact congrArg (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I)) heq
        have hc_eq : (φ.symm (ι u)).1.1 = (φ.symm (ι v)).1.1 :=
          Subtype.ext (neg_inj.mp hz_eq)
        have hs_eq : (φ.symm (ι u)).1.2 = (φ.symm (ι v)).1.2 :=
          (hU_pole _ huW.2.1).trans (hU_pole _ hvW.2.1).symm
        have hq_eq : φ.symm (ι u) = φ.symm (ι v) := Subtype.ext (Prod.ext hc_eq hs_eq)
        have hι_eq : ι u = ι v := by
          calc ι u = φ (φ.symm (ι u)) := (φ.right_inv huW.1).symm
            _ = φ (φ.symm (ι v)) := congrArg φ hq_eq
            _ = ι v := φ.right_inv hvW.1
        exact hι_inj hι_eq
      exact no_continuous_inj_ball_two_to_real hr g hg_cont hg_inj

/-! ### Unified smooth manifold theorem for k-sectors via submersions -/

private lemma kSector_manifold_of_submersion
    {E₀ E₁ E_N H_N F G₀ G₁ N : Type}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E_N] [NormedSpace ℝ E_N]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G₀] [ChartedSpace E₀ G₀] [IsManifold 𝓘(ℝ, E₀) ∞ G₀]
    [TopologicalSpace G₁] [ChartedSpace E₁ G₁] [IsManifold 𝓘(ℝ, E₁) ∞ G₁]
    [TopologicalSpace H_N] [TopologicalSpace N] [ChartedSpace H_N N]
    {I_N : ModelWithCorners ℝ E_N H_N} [IsManifold I_N ∞ N]
    (α : G₁ → N) (Δ : G₀ → N) (π : N → G₀)
    (hα : Manifold.IsSubmersionOfComplement F 𝓘(ℝ, E₁) I_N ∞ α)
    (hΔ_diff : ContMDiff 𝓘(ℝ, E₀) I_N ∞ Δ)
    (hπ_cont : Continuous π)
    (hπΔ : ∀ x : G₀, π (Δ x) = x)
    (k : ℕ) :
    ∃ (_ : ChartedSpace (E₀ × (Fin (k + 1) → F))
        {g : Fin (k + 1) → G₁ | ∃ x : G₀, ∀ i, α (g i) = Δ x}),
      IsManifold 𝓘(ℝ, E₀ × (Fin (k + 1) → F)) ∞
        {g : Fin (k + 1) → G₁ | ∃ x : G₀, ∀ i, α (g i) = Δ x} := by
  classical
  let X : Type := {g : Fin (k + 1) → G₁ | ∃ x : G₀, ∀ i, α (g i) = Δ x}
  let H : Type := E₀ × (Fin (k + 1) → F)
  have hα_cont : Continuous α := hα.contMDiff.continuous
  have hΔ_cont : Continuous Δ := hΔ_diff.continuous
  let base : X → G₀ := fun a => π (α (a.1 0))
  have hbase_cont : Continuous base :=
    hπ_cont.comp (hα_cont.comp ((continuous_apply 0).comp continuous_subtype_val))
  have hbase_eq : ∀ (a : X) (i : Fin (k + 1)), α (a.1 i) = Δ (base a) := by
    intro a i
    rcases a.2 with ⟨x, hx⟩
    have hbx : base a = x := by
      dsimp [base]
      rw [hx 0, hπΔ]
    rw [hbx, hx i]
  let χOf : X → OpenPartialHomeomorph G₀ E₀ := fun g => chartAt E₀ (base g)
  let φOf : X → Fin (k + 1) → OpenPartialHomeomorph G₁ E₁ := fun g i => (hα (g.1 i)).domChart
  let ψOf : X → Fin (k + 1) → OpenPartialHomeomorph N H_N := fun g i => (hα (g.1 i)).codChart
  let ψEOf : X → Fin (k + 1) → N → E_N := fun g i z => I_N (ψOf g i z)
  let eOf : X → Fin (k + 1) → (E₁ ≃L[ℝ] E_N × F) := fun g i => (hα (g.1 i)).equiv
  have hwrittenOf : ∀ (g : X) (i : Fin (k + 1)) {y : E₁}, y ∈ (φOf g i).target →
      ψEOf g i (α ((φOf g i).symm y)) = (eOf g i y).1 := by
    intro g i y hy
    have hy' : y ∈ ((φOf g i).extend 𝓘(ℝ, E₁)).target := by
      simpa [OpenPartialHomeomorph.extend_target] using hy
    have hw := (hα (g.1 i)).writtenInCharts hy'
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe_symm, id_eq] at hw
    exact hw
  let U₀Of : X → Set E₀ := fun g =>
    (χOf g).target ∩ ⋂ i : Fin (k + 1), (fun w => Δ ((χOf g).symm w)) ⁻¹' (ψOf g i).source
  have hU₀_open : ∀ g : X, IsOpen (U₀Of g) := by
    intro g
    have hcont_Δχ : ContinuousOn (fun w => Δ ((χOf g).symm w)) (χOf g).target :=
      hΔ_cont.comp_continuousOn (χOf g).continuousOn_invFun
    have hset : U₀Of g = ⋂ i : Fin (k + 1),
        ((χOf g).target ∩ (fun w => Δ ((χOf g).symm w)) ⁻¹' (ψOf g i).source) := by
      ext w
      simp [U₀Of, forall_and]
    rw [hset]
    exact isOpen_iInter_of_finite fun i =>
      hcont_Δχ.isOpen_inter_preimage (χOf g).open_target (ψOf g i).open_source
  have hU₀_mem : ∀ g : X, χOf g (base g) ∈ U₀Of g := by
    intro g
    refine ⟨(χOf g).map_source (mem_chart_source E₀ (base g)), Set.mem_iInter.mpr fun i => ?_⟩
    simp only [Set.mem_preimage]
    rw [(χOf g).left_inv (mem_chart_source E₀ (base g)), ← hbase_eq g i]
    exact (hα (g.1 i)).mem_codChart_source
  let TOf : X → Set H := fun g =>
    {p : H | p.1 ∈ U₀Of g ∧
      ∀ i : Fin (k + 1), (eOf g i).symm (ψEOf g i (Δ ((χOf g).symm p.1)), p.2 i) ∈ (φOf g i).target}
  have hT_open : ∀ g : X, IsOpen (TOf g) := by
    intro g
    have hset : TOf g = ⋂ i : Fin (k + 1),
        ((U₀Of g ×ˢ (Set.univ : Set (Fin (k + 1) → F))) ∩
          (fun p : H => (eOf g i).symm (ψEOf g i (Δ ((χOf g).symm p.1)), p.2 i)) ⁻¹'
            (φOf g i).target) := by
      ext ⟨w, v⟩
      simp only [TOf, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨hw, hv⟩ i
        exact ⟨⟨hw, Set.mem_univ v⟩, hv i⟩
      · intro h
        exact ⟨(h 0).1.1, fun i => (h i).2⟩
    rw [hset]
    refine isOpen_iInter_of_finite fun i => ?_
    have hopen_prod : IsOpen (U₀Of g ×ˢ (Set.univ : Set (Fin (k + 1) → F))) :=
      (hU₀_open g).prod isOpen_univ
    have hcont_i : ContinuousOn
        (fun p : H => (eOf g i).symm (ψEOf g i (Δ ((χOf g).symm p.1)), p.2 i))
        (U₀Of g ×ˢ (Set.univ : Set (Fin (k + 1) → F))) := by
      have h1 : ContinuousOn (fun p : H => Δ ((χOf g).symm p.1))
          (U₀Of g ×ˢ (Set.univ : Set (Fin (k + 1) → F))) :=
        hΔ_cont.comp_continuousOn
          ((χOf g).continuousOn_invFun.comp continuous_fst.continuousOn fun p hp => hp.1.1)
      have h2 : ContinuousOn (fun p : H => ψEOf g i (Δ ((χOf g).symm p.1)))
          (U₀Of g ×ˢ (Set.univ : Set (Fin (k + 1) → F))) :=
        I_N.continuous.comp_continuousOn
          ((ψOf g i).continuousOn_toFun.comp h1 fun p hp => Set.mem_iInter.mp hp.1.2 i)
      have h3 : ContinuousOn (fun p : H => p.2 i)
          (U₀Of g ×ˢ (Set.univ : Set (Fin (k + 1) → F))) :=
        ((continuous_apply i).comp continuous_snd).continuousOn
      exact (eOf g i).symm.continuous.comp_continuousOn (h2.prodMk h3)
    exact hcont_i.isOpen_inter_preimage hopen_prod (φOf g i).open_target
  let SOf : X → Set X := fun g =>
    {a : X | base a ∈ (χOf g).source ∧ χOf g (base a) ∈ U₀Of g ∧
      ∀ i : Fin (k + 1), a.1 i ∈ (φOf g i).source}
  have hS_open : ∀ g : X, IsOpen (SOf g) := by
    intro g
    have h1 : IsOpen {a : X | base a ∈ (χOf g).source ∧ χOf g (base a) ∈ U₀Of g} := by
      have hsub : {a : X | base a ∈ (χOf g).source ∧ χOf g (base a) ∈ U₀Of g} =
          base ⁻¹' ((χOf g).source ∩ χOf g ⁻¹' U₀Of g) := rfl
      rw [hsub]
      exact ((χOf g).continuousOn_toFun.isOpen_inter_preimage
        (χOf g).open_source (hU₀_open g)).preimage hbase_cont
    have h2 : IsOpen {a : X | ∀ i : Fin (k + 1), a.1 i ∈ (φOf g i).source} := by
      have hset : {a : X | ∀ i : Fin (k + 1), a.1 i ∈ (φOf g i).source} =
          ⋂ i : Fin (k + 1), (fun a : X => a.1 i) ⁻¹' (φOf g i).source := by
        ext a; simp
      rw [hset]
      exact isOpen_iInter_of_finite fun i =>
        (φOf g i).open_source.preimage ((continuous_apply i).comp continuous_subtype_val)
    have hS : SOf g = {a : X | base a ∈ (χOf g).source ∧ χOf g (base a) ∈ U₀Of g} ∩
        {a : X | ∀ i : Fin (k + 1), a.1 i ∈ (φOf g i).source} := by
      ext a; simp [SOf, and_assoc]
    rw [hS]
    exact h1.inter h2
  have hS_mem : ∀ g : X, g ∈ SOf g := fun g =>
    ⟨mem_chart_source E₀ (base g), hU₀_mem g, fun i => (hα (g.1 i)).mem_domChart_source⟩
  let toFunOf : X → X → H := fun g a =>
    (χOf g (base a), fun i => (eOf g i (φOf g i (a.1 i))).2)
  have hinv_eq : ∀ (g : X) (p : H), p ∈ TOf g → ∀ i : Fin (k + 1),
      α ((φOf g i).symm ((eOf g i).symm (ψEOf g i (Δ ((χOf g).symm p.1)), p.2 i))) =
        Δ ((χOf g).symm p.1) := by
    intro g p hp i
    set y := (eOf g i).symm (ψEOf g i (Δ ((χOf g).symm p.1)), p.2 i)
    have hy : y ∈ (φOf g i).target := hp.2 i
    have hψE_eq : ψEOf g i (α ((φOf g i).symm y)) = ψEOf g i (Δ ((χOf g).symm p.1)) := by
      rw [hwrittenOf g i hy]
      simp [y]
    have hψ_eq : ψOf g i (α ((φOf g i).symm y)) = ψOf g i (Δ ((χOf g).symm p.1)) :=
      I_N.injective hψE_eq
    have hsrc1 : α ((φOf g i).symm y) ∈ (ψOf g i).source :=
      (hα (g.1 i)).source_subset_preimage_source ((φOf g i).map_target hy)
    have hsrc2 : Δ ((χOf g).symm p.1) ∈ (ψOf g i).source :=
      Set.mem_iInter.mp hp.1.2 i
    exact (ψOf g i).injOn hsrc1 hsrc2 hψ_eq
  let invFunOf : X → H → X := fun g p =>
    if hp : p ∈ TOf g then
      ⟨fun i => (φOf g i).symm ((eOf g i).symm (ψEOf g i (Δ ((χOf g).symm p.1)), p.2 i)),
        ⟨(χOf g).symm p.1, hinv_eq g p hp⟩⟩
    else g
  have hbase_inv : ∀ (g : X) (p : H), p ∈ TOf g → base (invFunOf g p) = (χOf g).symm p.1 := by
    intro g p hp
    dsimp [base, invFunOf]
    rw [dif_pos hp, hinv_eq g p hp 0, hπΔ]
  have hmap_src : ∀ (g : X) (a : X), a ∈ SOf g → toFunOf g a ∈ TOf g := by
    intro g a ha
    refine ⟨ha.2.1, fun i => ?_⟩
    have hφa : φOf g i (a.1 i) ∈ (φOf g i).target := (φOf g i).map_source (ha.2.2 i)
    have hw := hwrittenOf g i hφa
    rw [(φOf g i).left_inv (ha.2.2 i)] at hw
    have hfst : (eOf g i (φOf g i (a.1 i))).1 = ψEOf g i (Δ ((χOf g).symm (χOf g (base a)))) := by
      rw [← hw, (χOf g).left_inv ha.1, hbase_eq a i]
    change (eOf g i).symm (ψEOf g i (Δ ((χOf g).symm (χOf g (base a)))),
      (eOf g i (φOf g i (a.1 i))).2) ∈ (φOf g i).target
    rw [← hfst, Prod.mk.eta, (eOf g i).symm_apply_apply]
    exact hφa
  let chartOf : X → OpenPartialHomeomorph X H := fun g =>
    { toFun := toFunOf g
      invFun := invFunOf g
      source := SOf g
      target := TOf g
      map_source' := fun {a} ha => hmap_src g a ha
      map_target' := by
        intro p hp
        refine ⟨?_, ?_, ?_⟩
        · rw [hbase_inv g p hp]
          exact (χOf g).map_target hp.1.1
        · rw [hbase_inv g p hp, (χOf g).right_inv hp.1.1]
          exact hp.1
        · intro i
          dsimp [invFunOf]
          rw [dif_pos hp]
          exact (φOf g i).map_target (hp.2 i)
      left_inv' := by
        intro a ha
        have hmemT : toFunOf g a ∈ TOf g := hmap_src g a ha
        apply Subtype.ext
        funext i
        dsimp [invFunOf, toFunOf]
        rw [dif_pos hmemT]
        dsimp only
        have hφa : φOf g i (a.1 i) ∈ (φOf g i).target := (φOf g i).map_source (ha.2.2 i)
        have hw := hwrittenOf g i hφa
        rw [(φOf g i).left_inv (ha.2.2 i)] at hw
        have hfst : ψEOf g i (Δ ((χOf g).symm (χOf g (base a)))) = (eOf g i (φOf g i (a.1 i))).1 := by
          rw [(χOf g).left_inv ha.1, ← hbase_eq a i, hw]
        rw [hfst, Prod.mk.eta, (eOf g i).symm_apply_apply, (φOf g i).left_inv (ha.2.2 i)]
      right_inv' := by
        intro p hp
        ext1
        · change χOf g (base (invFunOf g p)) = p.1
          rw [hbase_inv g p hp, (χOf g).right_inv hp.1.1]
        · funext i
          dsimp [toFunOf, invFunOf]
          rw [dif_pos hp, (φOf g i).right_inv (hp.2 i), (eOf g i).apply_symm_apply]
      open_source := hS_open g
      open_target := hT_open g
      continuousOn_toFun := by
        have h1 : ContinuousOn (fun a : X => χOf g (base a)) (SOf g) :=
          (χOf g).continuousOn_toFun.comp hbase_cont.continuousOn fun a ha => ha.1
        have h2 : ContinuousOn (fun a : X => fun i => (eOf g i (φOf g i (a.1 i))).2) (SOf g) := by
          refine continuousOn_pi.mpr fun i => ?_
          have hφi : ContinuousOn (fun a : X => φOf g i (a.1 i)) (SOf g) :=
            (φOf g i).continuousOn_toFun.comp
              ((continuous_apply i).comp continuous_subtype_val).continuousOn fun a ha => ha.2.2 i
          exact (continuous_snd.comp (eOf g i).continuous).comp_continuousOn hφi
        exact h1.prodMk h2
      continuousOn_invFun := by
        have hcont_val : ContinuousOn (fun p : H => (invFunOf g p).1) (TOf g) := by
          refine continuousOn_pi.mpr fun i => ?_
          have hcont_i : ContinuousOn
              (fun p : H => (φOf g i).symm ((eOf g i).symm (ψEOf g i (Δ ((χOf g).symm p.1)), p.2 i)))
              (TOf g) := by
            have h1 : ContinuousOn (fun p : H => Δ ((χOf g).symm p.1)) (TOf g) :=
              hΔ_cont.comp_continuousOn
                ((χOf g).continuousOn_invFun.comp continuous_fst.continuousOn fun p hp => hp.1.1)
            have h2 : ContinuousOn (fun p : H => ψEOf g i (Δ ((χOf g).symm p.1))) (TOf g) :=
              I_N.continuous.comp_continuousOn
                ((ψOf g i).continuousOn_toFun.comp h1 fun p hp => Set.mem_iInter.mp hp.1.2 i)
            have h3 : ContinuousOn (fun p : H => p.2 i) (TOf g) :=
              ((continuous_apply i).comp continuous_snd).continuousOn
            have h4 : ContinuousOn
                (fun p : H => (eOf g i).symm (ψEOf g i (Δ ((χOf g).symm p.1)), p.2 i)) (TOf g) :=
              (eOf g i).symm.continuous.comp_continuousOn (h2.prodMk h3)
            exact (φOf g i).continuousOn_invFun.comp h4 fun p hp => hp.2 i
          refine hcont_i.congr fun p hp => ?_
          dsimp [invFunOf]
          rw [dif_pos hp]
        rw [continuousOn_iff_continuous_domRestrict] at hcont_val ⊢
        exact hcont_val.subtype_mk _ }
  let hcs : ChartedSpace H X :=
    { atlas := Set.range chartOf
      chartAt := chartOf
      mem_chart_source := hS_mem
      chart_mem_atlas := fun g => ⟨g, rfl⟩ }
  refine ⟨hcs, ?_⟩
  let _ : ChartedSpace H X := hcs
  refine isManifold_of_contDiffOn 𝓘(ℝ, H) ∞ X fun c₁ c₂ hc₁ hc₂ => ?_
  rcases hc₁ with ⟨g₁, rfl⟩
  rcases hc₂ with ⟨g₂, rfl⟩
  intro p hp
  have hp_src : p ∈ ((chartOf g₁).symm.trans (chartOf g₂)).source := hp.1
  have hp_T1 : p ∈ TOf g₁ := hp_src.1
  have hp_S2 : invFunOf g₁ p ∈ SOf g₂ := hp_src.2
  have hopen_src : IsOpen ((chartOf g₁).symm.trans (chartOf g₂)).source :=
    ((chartOf g₁).symm.trans (chartOf g₂)).open_source
  have hnhds : ((chartOf g₁).symm.trans (chartOf g₂)).source ∈ 𝓝 p :=
    hopen_src.mem_nhds hp_src
  have hfst_diff : ContDiffAt ℝ ∞ (fun q : H => χOf g₂ ((χOf g₁).symm q.1)) p := by
    have hχ₁_mem : χOf g₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E₀) ∞ G₀ :=
      IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E₀)) (n := ∞) (base g₁)
    have hχ₂_mem : χOf g₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E₀) ∞ G₀ :=
      IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E₀)) (n := ∞) (base g₂)
    have hmem_src2 : (χOf g₁).symm p.1 ∈ (χOf g₂).source :=
      (hbase_inv g₁ p hp_T1) ▸ hp_S2.1
    have h1 : ContMDiffAt 𝓘(ℝ, E₀) 𝓘(ℝ, E₀) ∞ (χOf g₁).symm p.1 :=
      contMDiffAt_symm_of_mem_maximalAtlas hχ₁_mem hp_T1.1.1
    have h2 : ContMDiffAt 𝓘(ℝ, E₀) 𝓘(ℝ, E₀) ∞ (χOf g₂) ((χOf g₁).symm p.1) :=
      contMDiffAt_of_mem_maximalAtlas hχ₂_mem hmem_src2
    exact (h2.comp p.1 h1).contDiffAt.comp p contDiffAt_fst
  have hsnd_diff : ContDiffAt ℝ ∞
      (fun q : H => fun i : Fin (k + 1) =>
        (eOf g₂ i (φOf g₂ i ((φOf g₁ i).symm
          ((eOf g₁ i).symm (ψEOf g₁ i (Δ ((χOf g₁).symm q.1)), q.2 i))))).2) p := by
    refine contDiffAt_pi.mpr fun i => ?_
    have hχ₁_mem : χOf g₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E₀) ∞ G₀ :=
      IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E₀)) (n := ∞) (base g₁)
    have hψ₁_mem : ψOf g₁ i ∈ IsManifold.maximalAtlas I_N ∞ N :=
      (hα (g₁.1 i)).codChart_mem_maximalAtlas
    have hφ₁_mem : φOf g₁ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E₁) ∞ G₁ :=
      (hα (g₁.1 i)).domChart_mem_maximalAtlas
    have hφ₂_mem : φOf g₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E₁) ∞ G₁ :=
      (hα (g₂.1 i)).domChart_mem_maximalAtlas
    have h1 : ContMDiffAt 𝓘(ℝ, E₀) 𝓘(ℝ, E₀) ∞ (χOf g₁).symm p.1 :=
      contMDiffAt_symm_of_mem_maximalAtlas hχ₁_mem hp_T1.1.1
    have h2 : ContMDiffAt 𝓘(ℝ, E₀) I_N ∞ Δ ((χOf g₁).symm p.1) :=
      hΔ_diff.contMDiffAt
    have h3 : ContMDiffAt I_N I_N ∞ (ψOf g₁ i) (Δ ((χOf g₁).symm p.1)) :=
      contMDiffAt_of_mem_maximalAtlas hψ₁_mem (Set.mem_iInter.mp hp_T1.1.2 i)
    have h321 : ContMDiffAt 𝓘(ℝ, E₀) I_N ∞ (fun w : E₀ => ψOf g₁ i (Δ ((χOf g₁).symm w))) p.1 :=
      h3.comp p.1 (h2.comp p.1 h1)
    have h321_diff : ContDiffAt ℝ ∞ (fun w : E₀ => ψEOf g₁ i (Δ ((χOf g₁).symm w))) p.1 :=
      (I_N.contMDiff.contMDiffAt.comp p.1 h321).contDiffAt
    have hψΔχ : ContDiffAt ℝ ∞ (fun q : H => ψEOf g₁ i (Δ ((χOf g₁).symm q.1))) p :=
      h321_diff.comp p contDiffAt_fst
    have hvi : ContDiffAt ℝ ∞ (fun q : H => q.2 i) p :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => F) i).contDiff.contDiffAt).comp
        p contDiffAt_snd
    have hy : ContDiffAt ℝ ∞
        (fun q : H => (eOf g₁ i).symm (ψEOf g₁ i (Δ ((χOf g₁).symm q.1)), q.2 i)) p :=
      (eOf g₁ i).symm.contDiff.contDiffAt.comp p (hψΔχ.prodMk hvi)
    set y₀ := (eOf g₁ i).symm (ψEOf g₁ i (Δ ((χOf g₁).symm p.1)), p.2 i)
    have h4 : ContMDiffAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) ∞ (φOf g₁ i).symm y₀ :=
      contMDiffAt_symm_of_mem_maximalAtlas hφ₁_mem (hp_T1.2 i)
    have hmem_φ₂ : (φOf g₁ i).symm y₀ ∈ (φOf g₂ i).source := by
      have hi := hp_S2.2.2 i
      dsimp [invFunOf] at hi
      rwa [dif_pos hp_T1] at hi
    have h5 : ContMDiffAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) ∞ (φOf g₂ i) ((φOf g₁ i).symm y₀) :=
      contMDiffAt_of_mem_maximalAtlas hφ₂_mem hmem_φ₂
    have htrans_i : ContDiffAt ℝ ∞ (fun z : E₁ => φOf g₂ i ((φOf g₁ i).symm z)) y₀ :=
      (h5.comp y₀ h4).contDiffAt
    have hcomp_i : ContDiffAt ℝ ∞
        (fun q : H => φOf g₂ i ((φOf g₁ i).symm
          ((eOf g₁ i).symm (ψEOf g₁ i (Δ ((χOf g₁).symm q.1)), q.2 i)))) p :=
      htrans_i.comp (g := fun z : E₁ => φOf g₂ i ((φOf g₁ i).symm z)) p hy
    have he2_snd : ContDiff ℝ ∞ (fun z : E₁ => (eOf g₂ i z).2) :=
      ((ContinuousLinearMap.snd ℝ E_N F).comp (eOf g₂ i : E₁ →L[ℝ] E_N × F)).contDiff
    exact he2_snd.contDiffAt.comp p hcomp_i
  have hpair : ContDiffAt ℝ ∞
      (fun q : H => (χOf g₂ ((χOf g₁).symm q.1),
        fun i : Fin (k + 1) =>
          (eOf g₂ i (φOf g₂ i ((φOf g₁ i).symm
            ((eOf g₁ i).symm (ψEOf g₁ i (Δ ((χOf g₁).symm q.1)), q.2 i))))).2)) p :=
    hfst_diff.prodMk hsnd_diff
  have hev : (fun q : H => (chartOf g₂) ((chartOf g₁).symm q)) =ᶠ[𝓝 p]
      (fun q : H => (χOf g₂ ((χOf g₁).symm q.1),
        fun i : Fin (k + 1) =>
          (eOf g₂ i (φOf g₂ i ((φOf g₁ i).symm
            ((eOf g₁ i).symm (ψEOf g₁ i (Δ ((χOf g₁).symm q.1)), q.2 i))))).2)) := by
    filter_upwards [hnhds] with q hq
    have hqT1 : q ∈ TOf g₁ := hq.1
    ext1
    · change χOf g₂ (base (invFunOf g₁ q)) = χOf g₂ ((χOf g₁).symm q.1)
      rw [hbase_inv g₁ q hqT1]
    · funext i
      change (eOf g₂ i (φOf g₂ i ((invFunOf g₁ q).1 i))).2 = _
      dsimp [invFunOf]
      rw [dif_pos hqT1]
  have hfinal : ContDiffAt ℝ ∞ (fun q : H => (chartOf g₂) ((chartOf g₁).symm q)) p :=
    hpair.congr_of_eventuallyEq hev
  simpa [Function.comp_def, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm]
    using hfinal.contDiffWithinAt

end OMA.P_mo_108830

theorem OMA.solution : type_of% @OMA.S_mo_108830.main := by
  refine ⟨OMA.P_mo_108830.counterex_not_manifold, ?_, ?_⟩
  · intro E₀ E₁ F G₀ G₁ _ _ _ _ _ _ _ _ _ _ _ _ s t hsub k
    have hset :
        {g : Fin (k + 1) → G₁ | ∀ i, s (g i) = t (g i) ∧ s (g i) = s (g 0)} =
        {g : Fin (k + 1) → G₁ | ∃ x : G₀, ∀ i, (s (g i), t (g i)) = (x, x)} := by
      ext g
      constructor
      · intro hg
        refine ⟨s (g 0), fun i => Prod.ext (hg i).2 ((hg i).1.symm.trans (hg i).2)⟩
      · rintro ⟨x, hx⟩ i
        have hi := hx i
        have h0 := hx 0
        have hsi : s (g i) = x := congrArg Prod.fst hi
        have hti : t (g i) = x := congrArg Prod.snd hi
        have hs0 : s (g 0) = x := congrArg Prod.fst h0
        exact ⟨hsi.trans hti.symm, hsi.trans hs0.symm⟩
    rw [hset]
    exact OMA.P_mo_108830.kSector_manifold_of_submersion
      (E₀ := E₀) (E₁ := E₁) (E_N := E₀ × E₀) (H_N := ModelProd E₀ E₀) (F := F)
      (G₀ := G₀) (G₁ := G₁) (N := G₀ × G₀)
      (I_N := 𝓘(ℝ, E₀).prod 𝓘(ℝ, E₀))
      (fun a => (s a, t a)) (fun x => (x, x)) Prod.fst
      hsub (contMDiff_id.prodMk contMDiff_id) continuous_fst (fun _ => rfl) k
  · intro E₀ E₁ F G₀ G₁ _ _ _ _ _ _ _ _ _ _ _ _ s t hst hsub k
    subst hst
    have hset :
        {g : Fin (k + 1) → G₁ | ∀ i, s (g i) = s (g i) ∧ s (g i) = s (g 0)} =
        {g : Fin (k + 1) → G₁ | ∃ x : G₀, ∀ i, s (g i) = x} := by
      ext g
      constructor
      · intro hg
        exact ⟨s (g 0), fun i => (hg i).2⟩
      · rintro ⟨x, hx⟩ i
        exact ⟨rfl, (hx i).trans (hx 0).symm⟩
    rw [hset]
    exact OMA.P_mo_108830.kSector_manifold_of_submersion
      (E₀ := E₀) (E₁ := E₁) (E_N := E₀) (H_N := E₀) (F := F)
      (G₀ := G₀) (G₁ := G₁) (N := G₀)
      (I_N := 𝓘(ℝ, E₀))
      s id id hsub contMDiff_id continuous_id (fun _ => rfl) k
