import OMAStatements.S_mo_21598

theorem OMA.solution : type_of% @OMA.S_mo_21598.main := by
  -- Define φ : UnitCircle × UnitCircle → Horn by (z, w) ↦ ((1 + z.re) • w, z.im)
  let φ : OMA.S_mo_21598.UnitCircle × OMA.S_mo_21598.UnitCircle → OMA.S_mo_21598.Horn :=
    fun p =>
      ⟨((1 + p.1.1.re : ℝ) • p.2.1, p.1.1.im), by
        have hnorm1 : ‖p.1.1‖ = 1 := p.1.2
        have hnorm2 : ‖p.2.1‖ = 1 := p.2.2
        have hre_ge : -1 ≤ p.1.1.re := by
          have := Complex.abs_re_le_norm p.1.1
          rw [hnorm1] at this
          linarith [abs_le.mp this]
        have hnn : 0 ≤ 1 + p.1.1.re := by linarith
        have hnorm_smul : ‖(1 + p.1.1.re : ℝ) • p.2.1‖ = 1 + p.1.1.re := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn, hnorm2, mul_one]
        rw [hnorm_smul]
        have hsq : p.1.1.re ^ 2 + p.1.1.im ^ 2 = 1 := by
          have h1 : Complex.normSq p.1.1 = ‖p.1.1‖ ^ 2 := Complex.normSq_eq_norm_sq p.1.1
          rw [hnorm1, one_pow, Complex.normSq_apply] at h1
          nlinarith
        nlinarith⟩
  have hφ_cont : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_const.add
        (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst))).smul
        (continuous_subtype_val.comp continuous_snd)
    · exact Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)
  have hφ_resp : ∀ p q : OMA.S_mo_21598.UnitCircle × OMA.S_mo_21598.UnitCircle,
      OMA.S_mo_21598.collapse.r p q → φ p = φ q := by
    intro p q ⟨hpq1, hpq2⟩
    apply Subtype.ext
    rcases hpq2 with hre | hpq2
    · apply Prod.ext
      · change (1 + p.1.1.re : ℝ) • p.2.1 = (1 + q.1.1.re : ℝ) • q.2.1
        rw [← hpq1, hre]
        simp
      · change p.1.1.im = q.1.1.im
        rw [hpq1]
    · have : p = q := Prod.ext hpq1 hpq2
      rw [this]
  let ψ : Quotient OMA.S_mo_21598.collapse → OMA.S_mo_21598.Horn :=
    Quotient.lift φ hφ_resp
  have hψ_cont : Continuous ψ := hφ_cont.quotient_lift hφ_resp
  have hψ_bij : Function.Bijective ψ := by
    constructor
    · -- Injective
      intro x y hxy
      obtain ⟨p, rfl⟩ := Quotient.exists_rep x
      obtain ⟨q, rfl⟩ := Quotient.exists_rep y
      apply Quotient.sound
      change φ p = φ q at hxy
      have h1 : (1 + p.1.1.re : ℝ) • p.2.1 = (1 + q.1.1.re : ℝ) • q.2.1 :=
        congrArg (fun h : OMA.S_mo_21598.Horn => h.1.1) hxy
      have h2 : p.1.1.im = q.1.1.im :=
        congrArg (fun h : OMA.S_mo_21598.Horn => h.1.2) hxy
      have hp_nn : 0 ≤ 1 + p.1.1.re := by
        have := Complex.abs_re_le_norm p.1.1
        rw [p.1.2] at this
        linarith [abs_le.mp this]
      have hq_nn : 0 ≤ 1 + q.1.1.re := by
        have := Complex.abs_re_le_norm q.1.1
        rw [q.1.2] at this
        linarith [abs_le.mp this]
      have hre_eq : p.1.1.re = q.1.1.re := by
        have hn := congrArg norm h1
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hp_nn, abs_of_nonneg hq_nn, p.2.2, q.2.2, mul_one, mul_one] at hn
        linarith
      have hz_eq : p.1 = q.1 := Subtype.ext (Complex.ext hre_eq h2)
      refine ⟨hz_eq, ?_⟩
      by_cases hre : p.1.1.re = -1
      · exact Or.inl hre
      · right
        apply Subtype.ext
        have hne : (1 + p.1.1.re : ℝ) ≠ 0 := by intro h0; apply hre; linarith
        rw [← hz_eq] at h1
        exact smul_right_injective ℂ hne h1
    · -- Surjective
      rintro ⟨⟨u, y⟩, hhorn⟩
      let z : OMA.S_mo_21598.UnitCircle :=
        ⟨⟨‖u‖ - 1, y⟩, by
          have hns : Complex.normSq (⟨‖u‖ - 1, y⟩ : ℂ) = 1 := by
            rw [Complex.normSq_apply]
            nlinarith
          have hsq : ‖(⟨‖u‖ - 1, y⟩ : ℂ)‖ ^ 2 = 1 := by
            rw [← Complex.normSq_eq_norm_sq, hns]
          nlinarith [norm_nonneg (⟨‖u‖ - 1, y⟩ : ℂ)]⟩
      by_cases hu : u = 0
      · let w : OMA.S_mo_21598.UnitCircle := ⟨1, norm_one⟩
        refine ⟨⟦(z, w)⟧, ?_⟩
        apply Subtype.ext
        apply Prod.ext
        · change (1 + (‖u‖ - 1) : ℝ) • (1 : ℂ) = u
          rw [hu, norm_zero]; simp
        · rfl
      · have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
        let w : OMA.S_mo_21598.UnitCircle :=
          ⟨(‖u‖⁻¹ : ℝ) • u, by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
              inv_mul_cancel₀ hnu]⟩
        refine ⟨⟦(z, w)⟧, ?_⟩
        apply Subtype.ext
        apply Prod.ext
        · change (1 + (‖u‖ - 1) : ℝ) • ((‖u‖⁻¹ : ℝ) • u) = u
          rw [add_sub_cancel, smul_smul, mul_inv_cancel₀ hnu, one_smul]
        · rfl
  -- CompactSpace (Quotient collapse) + T2Space Horn → Continuous.homeoOfEquivCompactToT2!
  haveI : CompactSpace OMA.S_mo_21598.UnitCircle := by
    have hcomp : IsCompact {z : ℂ | ‖z‖ = 1} := by
      have : {z : ℂ | ‖z‖ = 1} = Metric.sphere (0 : ℂ) 1 := by
        ext z; simp [Metric.mem_sphere, dist_zero_right]
      rw [this]
      exact isCompact_sphere 0 1
    exact isCompact_iff_compactSpace.mp hcomp
  haveI : CompactSpace (Quotient OMA.S_mo_21598.collapse) := Quotient.compactSpace
  exact ⟨hψ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ hψ_bij)⟩
