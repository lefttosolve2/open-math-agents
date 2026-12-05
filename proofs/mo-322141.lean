import OMAStatements.S_mo_322141

-- Problem: mo-322141
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_322141.main := by
  intro n m hn M sphere q
  have hsph : ∀ y : OMA.S_mo_322141.Space n, y ∈ sphere ↔ ‖y‖ = 1 := by
    intro y
    show ‖y‖ ^ 2 = 1 ↔ ‖y‖ = 1
    constructor
    · intro h
      have h0 : 0 ≤ ‖y‖ := norm_nonneg y
      nlinarith
    · intro h
      rw [h]
      norm_num
  have hseq : sphere = Metric.sphere (0 : OMA.S_mo_322141.Space n) 1 := by
    ext y
    rw [hsph]
    simp
  have he : ‖(EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ))‖ = 1 := by simp
  have h1 : EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) ∈ sphere := (hsph _).mpr he
  refine ⟨?_, ?_⟩
  · intro hconv
    have h2 : -EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) ∈ sphere :=
      (hsph _).mpr (by rw [norm_neg]; exact he)
    have h3 := hconv h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have h4 : (1 / 2 : ℝ) • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) +
        (1 / 2 : ℝ) • (-EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) = 0 := by
      rw [smul_neg, add_neg_cancel]
    rw [h4] at h3
    have h5 := (hsph 0).mp h3
    simp at h5
  · have hqc : ContDiff ℝ 1 q := by
      show ContDiff ℝ 1 (OMA.S_mo_322141.quartic n m M)
      unfold OMA.S_mo_322141.quartic
      fun_prop
    have hcomp : IsCompact sphere := by
      rw [hseq]
      exact isCompact_sphere 0 1
    obtain ⟨x, hx, hmax⟩ := hcomp.exists_isMaxOn ⟨_, h1⟩ hqc.continuous.continuousOn
    refine ⟨x, hx, ⟨⟨x, hx, rfl⟩, ?_⟩, ⟨⟨x, ⟨hx, ?_⟩, rfl⟩, ?_⟩⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact hmax hy
    · have hx1 : ‖x‖ = 1 := (hsph x).mp hx
      have hset : {y : OMA.S_mo_322141.Space n | OMA.S_mo_322141.normSquare n y = OMA.S_mo_322141.normSquare n x} = sphere := by
        ext y
        show OMA.S_mo_322141.normSquare n y = OMA.S_mo_322141.normSquare n x ↔ OMA.S_mo_322141.normSquare n y = 1
        have hxx : OMA.S_mo_322141.normSquare n x = 1 := hx
        rw [hxx]
      have hext : IsLocalExtrOn q {y : OMA.S_mo_322141.Space n | OMA.S_mo_322141.normSquare n y = OMA.S_mo_322141.normSquare n x} x := by
        rw [hset]
        exact Or.inr hmax.localize
      obtain ⟨f', hf', hfx⟩ : ∃ f' : OMA.S_mo_322141.Space n →L[ℝ] ℝ,
          HasStrictFDerivAt (OMA.S_mo_322141.normSquare n) f' x ∧ f' x = 2 := by
        refine ⟨_, hasStrictFDerivAt_norm_sq x, ?_⟩
        simp [hx1]
      have hφ' : HasStrictFDerivAt q (fderiv ℝ q x) x := hqc.hasStrictFDerivAt one_ne_zero
      obtain ⟨a, b, hab, hsum⟩ := hext.exists_multipliers_of_hasStrictFDerivAt_1d hf' hφ'
      have hb : b ≠ 0 := by
        intro hb0
        rw [hb0, zero_smul, add_zero] at hsum
        have h := congrArg (fun L : OMA.S_mo_322141.Space n →L[ℝ] ℝ => L x) hsum
        simp only [FunLike.coe_smul, Pi.smul_apply, hfx, smul_eq_mul,
          zero_apply] at h
        have ha0 : a = 0 := by linarith
        exact hab (by rw [ha0, hb0]; rfl)
      refine ⟨-a / b, ?_⟩
      have hfd : fderiv ℝ (OMA.S_mo_322141.normSquare n) x = f' := hf'.hasFDerivAt.fderiv
      rw [hfd]
      have hbq : b • fderiv ℝ q x = -(a • f') := eq_neg_of_add_eq_zero_right hsum
      calc fderiv ℝ q x = b⁻¹ • (b • fderiv ℝ q x) := by
            rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
        _ = (-a / b) • f' := by
            rw [hbq, smul_neg, smul_smul, ← neg_smul]
            congr 1
            field_simp
    · rintro _ ⟨y, ⟨hy, _⟩, rfl⟩
      exact hmax hy
