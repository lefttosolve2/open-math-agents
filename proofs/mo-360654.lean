import OMAStatements.S_mo_360654

theorem OMA.solution : type_of% @OMA.S_mo_360654.main := by
  intro 𝕜 _ X _ _ _ _ U hU ε hε
  set δ : ℝ := ε / (1 + ε) with hδ
  have hδpos : 0 < δ := by positivity
  have hδ1 : (1 - δ) * (1 + ε) = 1 := by
    rw [hδ]; field_simp; ring
  have : ProperSpace U := FiniteDimensional.proper_rclike 𝕜 U
  obtain ⟨t, hts, htf, hcov⟩ :=
    (isCompact_sphere (0 : U) 1).finite_cover_balls hδpos
  have : Finite t := htf.to_subtype
  have hex : ∀ i : t, ∃ g : StrongDual 𝕜 X, ‖g‖ = 1 ∧ g (i.1 : U) = ‖(i.1 : U)‖ := by
    intro i
    have hi := hts i.2
    have hne : ((i.1 : U) : X) ≠ 0 := by
      intro h
      have : (i.1 : U) = 0 := Subtype.ext h
      rw [this] at hi
      simp at hi
    exact exists_dual_vector 𝕜 _ (norm_ne_zero_iff.mpr hne)
  choose g hg1 hg2 using hex
  let Φ : X →ₗ[𝕜] (t → 𝕜) :=
    { toFun := fun x i => g i x
      map_add' := by intro x y; ext i; simp
      map_smul' := by intro c x; ext i; simp }
  have key : ∀ u ∈ U, ∀ v ∈ LinearMap.ker Φ, ‖u‖ ≤ (1 + ε) * ‖u + v‖ := by
    intro u hu v hv
    by_cases hu0 : u = 0
    · subst hu0; simp; positivity
    have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let w : U := ((‖u‖⁻¹ : ℝ) : 𝕜) • (⟨u, hu⟩ : U)
    have hw : w ∈ Metric.sphere (0 : U) 1 := by
      simp only [mem_sphere_iff_norm, sub_zero, w, norm_smul, RCLike.norm_ofReal, abs_inv,
        abs_norm]
      change ‖u‖⁻¹ * ‖u‖ = 1
      field_simp
    have hwc := hcov hw
    simp only [Set.mem_iUnion, Metric.mem_ball] at hwc
    obtain ⟨i, hit, hdist⟩ := hwc
    let j : t := ⟨i, hit⟩
    have hvj : g j v = 0 := by
      have := congrFun (LinearMap.mem_ker.mp hv) j
      simpa [Φ] using this
    -- key estimate: ‖g j u‖ ≥ ‖u‖ (1 - δ)
    have hdw : ‖w - i‖ < δ := by
      rw [← dist_eq_norm]; exact hdist
    have hu_eq : ((u : X)) = ((‖u‖ : ℝ) : 𝕜) • ((w : U) : X) := by
      simp only [w]
      rw [Submodule.coe_smul, smul_smul]
      have : ((‖u‖ : ℝ) : 𝕜) * ((‖u‖⁻¹ : ℝ) : 𝕜) = 1 := by
        rw [← RCLike.ofReal_mul]; rw [mul_inv_cancel₀ hunorm.ne']; simp
      rw [this, one_smul]
    have h1 : ‖g j (((w : U) : X)) - g j ((i : U) : X)‖ ≤ ‖w - i‖ := by
      rw [← map_sub]
      calc ‖g j (((w : U) : X) - ((i : U) : X))‖ ≤ ‖g j‖ * ‖((w : U) : X) - ((i : U) : X)‖ :=
            (g j).le_opNorm _
        _ = ‖w - i‖ := by rw [hg1 j]; simp
    have hgi : g j ((i : U) : X) = 1 := by
      have := hg2 j
      have hn : ‖(i : U)‖ = 1 := by
        have := hts hit
        simpa using this
      rw [hn] at this
      simpa using this
    have h2 : 1 - δ ≤ ‖g j (((w : U) : X))‖ := by
      have : ‖g j ((i : U) : X)‖ - ‖g j (((w : U) : X)) - g j ((i : U) : X)‖ ≤
          ‖g j (((w : U) : X))‖ := by
        have := norm_sub_norm_le (g j ((i : U) : X)) (g j (((w : U) : X)) - g j ((i : U) : X))
        have h3 := norm_sub_norm_le (g j ((i : U) : X)) (g j ((i : U) : X) - g j (((w : U) : X)))
        rw [norm_sub_rev] at h3
        simpa [norm_sub_rev] using h3
      rw [hgi] at this
      simp only [norm_one] at this
      rw [hgi] at h1
      linarith
    have h4 : ‖u‖ * (1 - δ) ≤ ‖g j (u + v)‖ := by
      rw [map_add, hvj, add_zero]
      have : g j u = ((‖u‖ : ℝ) : 𝕜) * g j (((w : U) : X)) := by
        conv_lhs => rw [hu_eq]
        rw [map_smul, smul_eq_mul]
      rw [this, norm_mul]
      simp only [RCLike.norm_ofReal, abs_norm]
      nlinarith
    have h5 : ‖g j (u + v)‖ ≤ ‖u + v‖ := by
      calc ‖g j (u + v)‖ ≤ ‖g j‖ * ‖u + v‖ := (g j).le_opNorm _
        _ = ‖u + v‖ := by rw [hg1 j, one_mul]
    nlinarith [norm_nonneg (u + v)]
  refine ⟨LinearMap.ker Φ, ?_, ?_, key⟩
  · exact LinearEquiv.finiteDimensional (Φ.quotKerEquivRange.symm)
  · rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨hxU, hxV⟩ := hx
    have := key x hxU (-x) (Submodule.neg_mem _ hxV)
    simp at this
    exact this
