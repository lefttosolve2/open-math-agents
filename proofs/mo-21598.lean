import OMAStatements.S_mo_21598
import Mathlib

-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_mo_21598.main := by
  have : CompactSpace OMA.S_mo_21598.UnitCircle := by
    change CompactSpace {z : ℂ // z ∈ {z : ℂ | ‖z‖ = 1}}
    rw [← isCompact_iff_compactSpace]
    have hset : {z : ℂ | ‖z‖ = 1} = Metric.sphere (0 : ℂ) 1 := by
      ext z
      simp
    rw [hset]
    exact isCompact_sphere (0 : ℂ) 1
  let Φ : OMA.S_mo_21598.UnitCircle × OMA.S_mo_21598.UnitCircle → OMA.S_mo_21598.Horn :=
    fun p => ⟨(((1 + p.1.1.re : ℝ) : ℂ) * p.2.1, p.1.1.im), by
      have hre : 0 ≤ 1 + p.1.1.re := by
        have h1 : |p.1.1.re| ≤ 1 := by
          have h := Complex.abs_re_le_norm p.1.1
          rwa [p.1.2] at h
        linarith [(abs_le.mp h1).1]
      have hnorm : ‖((1 + p.1.1.re : ℝ) : ℂ) * p.2.1‖ = 1 + p.1.1.re := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre, p.2.2, mul_one]
      rw [hnorm]
      have hsq : p.1.1.re ^ 2 + p.1.1.im ^ 2 = 1 := by
        have h1 : ‖p.1.1‖ ^ 2 = Complex.normSq p.1.1 := Complex.sq_norm p.1.1
        rw [p.1.2, one_pow, Complex.normSq_apply] at h1
        linear_combination -h1
      linear_combination hsq⟩
  have hrespect : ∀ p q, OMA.S_mo_21598.collapse.r p q → Φ p = Φ q := by
    intro p q ⟨h1, h2⟩
    apply Subtype.ext
    apply Prod.ext
    · rcases h2 with hre | h2
      · have hp : 1 + p.1.1.re = 0 := by linarith
        have hq : 1 + q.1.1.re = 0 := by rw [← h1]; linarith
        simp [Φ, hp, hq]
      · simp [Φ, h1, h2]
    · simp [Φ, h1]
  let f : Quotient OMA.S_mo_21598.collapse → OMA.S_mo_21598.Horn :=
    @Quotient.lift _ _ OMA.S_mo_21598.collapse Φ hrespect
  have hΦ_cont : Continuous Φ := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · have hre : Continuous (fun p : OMA.S_mo_21598.UnitCircle × OMA.S_mo_21598.UnitCircle =>
          ((1 + p.1.1.re : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (continuous_const.add
            (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst)))
      exact hre.mul (continuous_subtype_val.comp continuous_snd)
    · exact Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)
  have hf_cont : Continuous f := continuous_coinduced_dom.mpr hΦ_cont
  have hf_inj : Function.Injective f := by
    intro a b
    refine Quotient.inductionOn₂ a b fun p q h => ?_
    apply Quotient.sound
    have hval := congrArg Subtype.val h
    have hfst : ((1 + p.1.1.re : ℝ) : ℂ) * p.2.1 = ((1 + q.1.1.re : ℝ) : ℂ) * q.2.1 :=
      congrArg Prod.fst hval
    have him : p.1.1.im = q.1.1.im := congrArg Prod.snd hval
    have hp_nonneg : 0 ≤ 1 + p.1.1.re := by
      have h1 : |p.1.1.re| ≤ 1 := by
        have h := Complex.abs_re_le_norm p.1.1
        rwa [p.1.2] at h
      linarith [(abs_le.mp h1).1]
    have hq_nonneg : 0 ≤ 1 + q.1.1.re := by
      have h1 : |q.1.1.re| ≤ 1 := by
        have h := Complex.abs_re_le_norm q.1.1
        rwa [q.1.2] at h
      linarith [(abs_le.mp h1).1]
    have hnorm_eq : 1 + p.1.1.re = 1 + q.1.1.re := by
      have hn := congrArg norm hfst
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp_nonneg, abs_of_nonneg hq_nonneg,
        p.2.2, q.2.2, mul_one, mul_one] at hn
      exact hn
    have hre : p.1.1.re = q.1.1.re := by linarith
    have hp1 : p.1 = q.1 := Subtype.ext (Complex.ext hre him)
    refine ⟨hp1, ?_⟩
    by_cases hzero : p.1.1.re = -1
    · exact Or.inl hzero
    · right
      apply Subtype.ext
      have hne : ((1 + p.1.1.re : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (show 1 + p.1.1.re ≠ 0 by intro h; apply hzero; linarith)
      rw [← hnorm_eq] at hfst
      exact mul_left_cancel₀ hne hfst
  have hf_surj : Function.Surjective f := by
    rintro ⟨⟨u, y⟩, h⟩
    let z : ℂ := ⟨‖u‖ - 1, y⟩
    have hz : ‖z‖ = 1 := by
      have hsq : ‖z‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        change (‖u‖ - 1) * (‖u‖ - 1) + y * y = 1
        linear_combination h
      have hnonneg : 0 ≤ ‖z‖ := norm_nonneg z
      nlinarith
    by_cases hu : u = 0
    · refine ⟨Quotient.mk OMA.S_mo_21598.collapse (⟨z, hz⟩, ⟨1, norm_one⟩), ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · simp [f, Φ, z, hu]
      · simp [f, Φ, z]
    · have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
      let w : ℂ := ((‖u‖ : ℂ)⁻¹) * u
      have hw : ‖w‖ = 1 := by
        dsimp only [w]
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg u)]
        exact inv_mul_cancel₀ hun
      refine ⟨Quotient.mk OMA.S_mo_21598.collapse (⟨z, hz⟩, ⟨w, hw⟩), ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · change ((1 + (‖u‖ - 1) : ℝ) : ℂ) * (((‖u‖ : ℂ)⁻¹) * u) = u
        have h1 : (1 + (‖u‖ - 1) : ℝ) = ‖u‖ := by ring
        have hnc : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast hun
        rw [h1, ← mul_assoc, mul_inv_cancel₀ hnc, one_mul]
      · rfl
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩) hf_cont⟩
