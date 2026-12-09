import OMAStatements.S_mo_109237

open OMA.S_mo_109237
open scoped ContDiff

noncomputable def Apot (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-(x 1) * ((1 - ((x 0) ^ 2 + (x 1) ^ 2)) ^ 2 / 2),
    (x 0) * ((1 - ((x 0) ^ 2 + (x 1) ^ 2)) ^ 2 / 2),
    -((x 0) ^ 2 + (x 1) ^ 2) / 2]

lemma pd_eq (F : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (hF : DifferentiableAt ℝ F x) (i : Fin 3) :
    pd F i x = deriv (fun t : ℝ => F (Function.update x i t)) (x i) := by
  have h1 : HasDerivAt (Function.update x i) (Pi.single i (1 : ℝ)) (x i) := hasDerivAt_update x i (x i)
  have h2 : HasFDerivAt F (fderiv ℝ F x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]; exact hF.hasFDerivAt
  have := h2.comp_hasDerivAt (x i) h1
  exact this.deriv.symm

lemma Apot_contDiff : ContDiff ℝ ∞ Apot := by
  unfold Apot
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp <;> fun_prop

lemma curl_Apot (x : Fin 3 → ℝ) :
    curl Apot x = ![-(x 1), x 0, (1 - ((x 0) ^ 2 + (x 1) ^ 2)) * (1 - 3 * ((x 0) ^ 2 + (x 1) ^ 2))] := by
  have hd : ∀ j : Fin 3, Differentiable ℝ (fun y => Apot y j) := by
    intro j
    have := (Apot_contDiff.differentiable (by simp))
    exact (differentiable_pi.mp this) j
  unfold curl
  rw [pd_eq _ x (hd 2).differentiableAt, pd_eq _ x (hd 1).differentiableAt,
    pd_eq _ x (hd 0).differentiableAt, pd_eq _ x (hd 2).differentiableAt,
    pd_eq _ x (hd 1).differentiableAt, pd_eq _ x (hd 0).differentiableAt]
  ext k
  fin_cases k
  · simp [Apot]
    ring
  · simp [Apot]
    ring
  · simp [Apot]
    have h0 : HasDerivAt (fun t : ℝ => t * ((1 - (t ^ 2 + x 1 ^ 2)) ^ 2 / 2))
        (1 * ((1 - (x 0 ^ 2 + x 1 ^ 2)) ^ 2 / 2) + x 0 * (2 * (1 - (x 0 ^ 2 + x 1 ^ 2)) * (-(2 * x 0)) / 2)) (x 0) := by
      refine (hasDerivAt_id (x 0)).mul ?_
      have := (((hasDerivAt_pow 2 (x 0)).add_const (x 1 ^ 2)).const_sub 1).pow 2 |>.div_const 2
      convert this using 1
      all_goals norm_num
    have h1 : HasDerivAt (fun t : ℝ => t * ((1 - (x 0 ^ 2 + t ^ 2)) ^ 2 / 2))
        (1 * ((1 - (x 0 ^ 2 + x 1 ^ 2)) ^ 2 / 2) + x 1 * (2 * (1 - (x 0 ^ 2 + x 1 ^ 2)) * (-(2 * x 1)) / 2)) (x 1) := by
      refine (hasDerivAt_id (x 1)).mul ?_
      have := (((hasDerivAt_pow 2 (x 1)).const_add (x 0 ^ 2)).const_sub 1).pow 2 |>.div_const 2
      convert this using 1
      all_goals norm_num
    rw [h0.deriv, h1.deriv]
    ring

noncomputable def PP (t θ : ℝ) : Fin 3 → ℝ := ![t * Real.cos θ, t * Real.sin θ, 0]
noncomputable def Pt (θ : ℝ) : Fin 3 → ℝ := ![Real.cos θ, Real.sin θ, 0]
noncomputable def Pth (t θ : ℝ) : Fin 3 → ℝ := ![-(t * Real.sin θ), t * Real.cos θ, 0]

lemma hasDerivAt_PP_t (θ t : ℝ) : HasDerivAt (fun t => PP t θ) (Pt θ) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [PP, Pt] using (hasDerivAt_id t).mul_const (Real.cos θ)
  · simpa [PP, Pt] using (hasDerivAt_id t).mul_const (Real.sin θ)
  · simpa [PP, Pt] using hasDerivAt_const t (0 : ℝ)

lemma hasDerivAt_PP_th (t θ : ℝ) : HasDerivAt (fun θ => PP t θ) (Pth t θ) θ := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [PP, Pth] using (Real.hasDerivAt_cos θ).const_mul t
  · simpa [PP, Pth] using (Real.hasDerivAt_sin θ).const_mul t
  · simpa [PP, Pth] using hasDerivAt_const θ (0 : ℝ)

lemma clm_plane (L : (Fin 3 → ℝ) →L[ℝ] ℝ) (v : Fin 3 → ℝ) (hv : v 2 = 0) :
    L v = v 0 * L (Pi.single 0 1) + v 1 * L (Pi.single 1 1) := by
  have : v = v 0 • (Pi.single 0 1 : Fin 3 → ℝ) + v 1 • (Pi.single 1 1 : Fin 3 → ℝ) := by
    ext i
    fin_cases i <;> simp [hv]
  conv_lhs => rw [this]
  simp [map_add, map_smul]

lemma circle_zero (s0 s1 : (Fin 3 → ℝ) → ℝ) (h0 : ContDiff ℝ 1 s0) (h1 : ContDiff ℝ 1 s1)
    (hcl : ∀ x, fderiv ℝ s1 x (Pi.single 0 1) = fderiv ℝ s0 x (Pi.single 1 1)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (s0 (PP 1 θ) * (-(Real.sin θ)) + s1 (PP 1 θ) * Real.cos θ) = 0 := by
  -- the one-form pulled back to the (t, θ)-plane
  set b : ℝ → ℝ → ℝ := fun t θ => s0 (PP t θ) * (-(t * Real.sin θ)) + s1 (PP t θ) * (t * Real.cos θ) with hb
  set a : ℝ → ℝ → ℝ := fun t θ => s0 (PP t θ) * Real.cos θ + s1 (PP t θ) * Real.sin θ with ha
  set db : ℝ → ℝ → ℝ := fun t θ =>
    fderiv ℝ s0 (PP t θ) (Pt θ) * (-(t * Real.sin θ)) + s0 (PP t θ) * (-Real.sin θ)
    + (fderiv ℝ s1 (PP t θ) (Pt θ) * (t * Real.cos θ) + s1 (PP t θ) * Real.cos θ) with hdb
  set da : ℝ → ℝ → ℝ := fun t θ =>
    fderiv ℝ s0 (PP t θ) (Pth t θ) * Real.cos θ + s0 (PP t θ) * (-Real.sin θ)
    + (fderiv ℝ s1 (PP t θ) (Pth t θ) * Real.sin θ + s1 (PP t θ) * Real.cos θ) with hda
  have hPc : Continuous (fun p : ℝ × ℝ => PP p.1 p.2) := by
    unfold PP
    rw [continuous_pi_iff]
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hd0 : Differentiable ℝ s0 := h0.differentiable (by simp)
  have hd1 : Differentiable ℝ s1 := h1.differentiable (by simp)
  have hdb_has : ∀ t θ, HasDerivAt (fun t => b t θ) (db t θ) t := by
    intro t θ
    have e0 := (hd0 (PP t θ)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_PP_t θ t)
    have e1 := (hd1 (PP t θ)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_PP_t θ t)
    have f0 : HasDerivAt (fun t : ℝ => -(t * Real.sin θ)) (-Real.sin θ) t := by
      refine (((hasDerivAt_id' t).mul_const (Real.sin θ)).neg).congr_deriv ?_
      simp
    have f1 : HasDerivAt (fun t : ℝ => t * Real.cos θ) (Real.cos θ) t := by
      simpa using (hasDerivAt_id t).mul_const (Real.cos θ)
    have := (e0.mul f0).add (e1.mul f1)
    refine this.congr_deriv ?_
    simp only [hdb, Function.comp_def]
  have hda_has : ∀ t θ, HasDerivAt (fun θ => a t θ) (da t θ) θ := by
    intro t θ
    have e0 := (hd0 (PP t θ)).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_PP_th t θ)
    have e1 := (hd1 (PP t θ)).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_PP_th t θ)
    have := (e0.mul (Real.hasDerivAt_cos θ)).add (e1.mul (Real.hasDerivAt_sin θ))
    simp only [Function.comp_def] at this
    refine this.congr_deriv ?_
    simp only [hda]
  have hdd : ∀ t θ, db t θ = da t θ := by
    intro t θ
    simp only [hdb, hda]
    rw [clm_plane _ (Pt θ) (by simp [Pt]), clm_plane _ (Pt θ) (by simp [Pt]),
      clm_plane _ (Pth t θ) (by simp [Pth]), clm_plane _ (Pth t θ) (by simp [Pth]), hcl]
    simp [Pt, Pth]
    ring
  have hdbc : Continuous (fun p : ℝ × ℝ => db p.1 p.2) := by
    have c0 := h0.continuous_fderiv (by simp)
    have c1 := h1.continuous_fderiv (by simp)
    have cPt : Continuous (fun p : ℝ × ℝ => Pt p.2) := by
      unfold Pt
      rw [continuous_pi_iff]
      intro i
      fin_cases i <;> simp <;> fun_prop
    have x0 : Continuous (fun p : ℝ × ℝ => fderiv ℝ s0 (PP p.1 p.2) (Pt p.2)) :=
      (c0.comp hPc).clm_apply cPt
    have x1 : Continuous (fun p : ℝ × ℝ => fderiv ℝ s1 (PP p.1 p.2) (Pt p.2)) :=
      (c1.comp hPc).clm_apply cPt
    have y0 : Continuous (fun p : ℝ × ℝ => s0 (PP p.1 p.2)) := h0.continuous.comp hPc
    have y1 : Continuous (fun p : ℝ × ℝ => s1 (PP p.1 p.2)) := h1.continuous.comp hPc
    simp only [hdb]
    fun_prop
  have hb0 : ∀ θ, b 0 θ = 0 := by
    intro θ; simp [hb]
  have step1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), b 1 θ
      = ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..1, db t θ := by
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    have hcont : Continuous (fun t : ℝ => db t θ) :=
      hdbc.comp (by fun_prop : Continuous fun t : ℝ => (t, θ))
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (f := fun t => b t θ)
      (f' := fun t => db t θ) (fun t _ => hdb_has t θ) (hcont.intervalIntegrable 0 1)
    rw [this, hb0]; ring
  have step2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..1, db t θ
      = ∫ t in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi), db t θ := by
    refine MeasureTheory.intervalIntegral_intervalIntegral_swap (F := fun θ t => db t θ) ?_
    have hc : Continuous (Function.uncurry fun θ t => db t θ) := by
      have : (Function.uncurry fun θ t => db t θ) = fun p : ℝ × ℝ => db p.2 p.1 := rfl
      rw [this]
      exact hdbc.comp continuous_swap
    have hsub : Set.uIoc (0 : ℝ) (2 * Real.pi) ×ˢ Set.uIoc (0 : ℝ) 1
        ⊆ Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le (by positivity), Set.uIoc_of_le (by norm_num)]
      exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  have step3 : ∀ t : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi), db t θ = 0 := by
    intro t
    have hcont : Continuous (fun θ : ℝ => da t θ) := by
      have : (fun θ : ℝ => da t θ) = fun θ => db t θ := funext (fun θ => (hdd t θ).symm)
      rw [this]
      exact hdbc.comp (by fun_prop : Continuous fun θ : ℝ => (t, θ))
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * Real.pi)
      (f := fun θ => a t θ) (f' := fun θ => da t θ) (fun θ _ => hda_has t θ)
      (hcont.intervalIntegrable 0 (2 * Real.pi))
    rw [intervalIntegral.integral_congr (fun θ _ => hdd t θ), this]
    simp [ha, PP]
  calc ∫ θ in (0 : ℝ)..(2 * Real.pi), (s0 (PP 1 θ) * (-(Real.sin θ)) + s1 (PP 1 θ) * Real.cos θ)
      = ∫ θ in (0 : ℝ)..(2 * Real.pi), b 1 θ := by
        refine intervalIntegral.integral_congr (fun θ _ => ?_)
        simp [hb]
    _ = 0 := by
        rw [step1, step2]
        simp [step3]


lemma pos_case (k : ℝ → ℝ) (hk : Continuous k) (hne : ∀ θ, k θ ≠ 0) (h0 : 0 < k 0)
    (hint : ∫ θ in (0 : ℝ)..(2 * Real.pi), k θ = 0) : False := by
  have hpos : ∀ θ, 0 ≤ θ → 0 < k θ := by
    intro θ hθ
    by_contra hneg
    push Not at hneg
    have hmem : (0 : ℝ) ∈ Set.Icc (k θ) (k 0) := ⟨hneg, h0.le⟩
    obtain ⟨c, _, hc⟩ := intermediate_value_Icc' hθ hk.continuousOn hmem
    exact hne c hc
  have := intervalIntegral.intervalIntegral_pos_of_pos_on (hk.intervalIntegrable 0 (2 * Real.pi))
    (fun x hx => hpos x hx.1.le) (by positivity)
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_109237.main := by
  refine ⟨Apot, Apot_contDiff, ?_, ?_⟩
  · intro x h
    rw [curl_Apot] at h
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    have e2 := congrFun h 2
    simp at e0 e1 e2
    rw [e0, e1] at e2
    norm_num at e2
  · intro s hs hc
    by_contra hne
    push Not at hne
    have hs0 : ContDiff ℝ 1 (fun y => s y 0) := contDiff_pi.mp hs 0
    have hs1 : ContDiff ℝ 1 (fun y => s y 1) := contDiff_pi.mp hs 1
    have hcl : ∀ x, fderiv ℝ (fun y => s y 1) x (Pi.single 0 1)
        = fderiv ℝ (fun y => s y 0) x (Pi.single 1 1) := fun x => hc x 0 1
    have hcirc := circle_zero _ _ hs0 hs1 hcl
    have hPc : Continuous (fun θ : ℝ => PP 1 θ) := by
      unfold PP
      rw [continuous_pi_iff]
      intro i
      fin_cases i <;> simp <;> fun_prop
    set h : ℝ → ℝ := fun θ => s (PP 1 θ) 0 * (-(Real.sin θ)) + s (PP 1 θ) 1 * Real.cos θ with hh
    have hcont : Continuous h := by
      have y0 : Continuous (fun θ : ℝ => s (PP 1 θ) 0) := (contDiff_pi.mp hs 0).continuous.comp hPc
      have y1 : Continuous (fun θ : ℝ => s (PP 1 θ) 1) := (contDiff_pi.mp hs 1).continuous.comp hPc
      simp only [hh]
      fun_prop
    have hhne : ∀ θ, h θ ≠ 0 := by
      intro θ
      have := hne (PP 1 θ)
      have hu := Real.cos_sq_add_sin_sq θ
      have e : ∑ i, (Apot (PP 1 θ) i + s (PP 1 θ) i) * curl Apot (PP 1 θ) i = h θ := by
        simp [Fin.sum_univ_three, curl_Apot, Apot, PP, hh]
      rwa [e] at this
    have hint : ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ = 0 := hcirc
    rcases lt_or_gt_of_ne (hhne 0) with hlt | hgt
    · refine pos_case (fun θ => - h θ) hcont.neg (fun θ => neg_ne_zero.mpr (hhne θ)) (by simpa using hlt) ?_
      simp [intervalIntegral.integral_neg, hint]
    · exact pos_case h hcont hhne hgt hint
