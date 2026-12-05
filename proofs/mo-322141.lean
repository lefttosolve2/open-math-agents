import OMAStatements.S_mo_322141

open Set OMA.S_mo_322141

theorem OMA.solution : type_of% @OMA.S_mo_322141.main := by
  intro n m hn M sphere q
  let v : Space n := EuclideanSpace.single ⟨0, hn⟩ 1
  have hv : ‖v‖ = 1 := by simp [v, PiLp.norm_single]
  have hvs : v ∈ sphere := by simp [sphere, normSquare, hv]
  have hnv : -v ∈ sphere := by simp [sphere, normSquare, hv]
  have hs : sphere = Metric.sphere (0 : Space n) 1 := by
    ext x
    simp only [sphere, normSquare, mem_ofPred_eq, Metric.mem_sphere, dist_zero_right]
    constructor
    · intro h
      nlinarith [norm_nonneg x]
    · intro h
      simp [h]
  have hc : ¬ Convex ℝ sphere := by
    intro h
    have hmid := h hvs hnv (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
    have zero_mem : (0 : Space n) ∈ sphere := by simpa [smul_neg] using hmid
    simp [sphere, normSquare] at zero_mem
  have hq : ContDiff ℝ ⊤ q := by
    unfold q quartic
    fun_prop
  have hsq : ContDiff ℝ ⊤ (normSquare n) := contDiff_norm_sq ℝ
  have hcompact : IsCompact sphere := hs.symm ▸ isCompact_sphere _ _
  obtain ⟨x, hx, hmax⟩ := hcompact.exists_isMaxOn ⟨v, hvs⟩ hq.continuous.continuousOn
  have hstat : ∃ c : ℝ, fderiv ℝ q x = c • fderiv ℝ (normSquare n) x := by
    have hx' : normSquare n x = 1 := hx
    have hloc : IsLocalExtrOn q {y | normSquare n y = normSquare n x} x := by
      rw [hx']
      exact .inr (IsMaxOn.localize hmax)
    obtain ⟨a, b, hab, hrel⟩ := hloc.exists_multipliers_of_hasStrictFDerivAt_1d
      (hsq.contDiffAt.hasStrictFDerivAt (by simp))
      (hq.contDiffAt.hasStrictFDerivAt (by simp))
    have hnorm : fderiv ℝ (normSquare n) x x = 2 := by
      change fderiv ℝ (fun y : Space n => ‖y‖ ^ 2) x x = _
      rw [fderiv_norm_sq_apply]
      simpa [real_inner_self_eq_norm_sq, normSquare] using congrArg (fun t : ℝ => 2 * t) hx'
    have hb : b ≠ 0 := by
      intro h
      have hr := congrArg (fun l : Space n →L[ℝ] ℝ => l x) hrel
      have ha : a = 0 := by simpa [h, hnorm, smul_eq_mul] using hr
      exact hab (by simp [ha, h])
    refine ⟨-a / b, ?_⟩
    ext1 y
    have hr := congrArg (fun l : Space n →L[ℝ] ℝ => l y) hrel
    simp only [add_apply, smul_apply,
      zero_apply, smul_eq_mul] at hr ⊢
    field_simp
    nlinarith
  refine ⟨hc, x, hx, ⟨⟨x, hx, rfl⟩, ?_⟩, ⟨⟨x, ⟨hx, hstat⟩, rfl⟩, ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hmax hy
  · rintro _ ⟨y, hy, rfl⟩
    exact hmax hy.1
