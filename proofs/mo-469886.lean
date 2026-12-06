import OMAStatements.S_mo_469886
import Mathlib

open unitInterval in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469886.main) := by
  intro hmain
  have hsdr : OMA.S_mo_469886.IsStrongDeformationRetract
      (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) :=
    ⟨⟨fun p => p.2, continuous_snd⟩, fun x => rfl, fun x => Set.mem_univ _, fun t a _ => rfl⟩
  obtain ⟨D, hD, hCD, -, hloop⟩ := hmain 2 Set.univ hsdr (Metric.closedBall 0 1)
    (isCompact_closedBall 0 1) (Set.subset_univ _)
  obtain ⟨R0, hR0⟩ := hD.isBounded.subset_ball 0
  set R : ℝ := max R0 2 with hRdef
  have hR2 : 2 ≤ R := le_max_right _ _
  have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by linarith)
  let ψ := Complex.orthonormalBasisOneI.repr
  let c : ℝ → ℂ := fun t => (R : ℂ) * Complex.exp (2 * Real.pi * (t : ℂ) * Complex.I)
  have hc : Continuous c := by fun_prop
  have hc0 : c 0 = R := by simp [c]
  have hc1 : c 1 = R := by
    simp only [c, Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I]
  have hcne : ∀ t, c t ≠ 0 := fun t => mul_ne_zero hRne (Complex.exp_ne_zero _)
  have hcn : ∀ t : ℝ, ‖c t‖ = R := fun t => by
    simp only [c, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [show (2 * Real.pi * (t : ℂ) * Complex.I) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one, abs_of_pos (by linarith)]
  let γ : Path (ψ (R : ℂ)) (ψ (R : ℂ)) :=
    { toFun := fun t => ψ (c t)
      continuous_toFun := ψ.continuous.comp (hc.comp continuous_subtype_val)
      source' := by simp only [Set.Icc.coe_zero, hc0]
      target' := by simp only [Set.Icc.coe_one, hc1] }
  have hγD : ∀ t, γ t ∈ Set.univ \ D := fun t => ⟨trivial, fun h => by
    have h1 := hR0 h
    rw [Metric.mem_ball, dist_zero_right] at h1
    have h2 : ‖γ t‖ = R := by
      show ‖ψ (c t)‖ = R
      rw [LinearIsometryEquiv.norm_map, hcn]
    linarith [le_max_left R0 2]⟩
  obtain ⟨F, hF⟩ := hloop _ γ hγD
  have hFne : ∀ p, ψ.symm (F p) ≠ 0 := fun p h => by
    have h1 := (hF p).2
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at h1
    have h2 : ‖ψ.symm (F p)‖ = ‖F p‖ := ψ.symm.norm_map _
    rw [h, norm_zero] at h2
    linarith
  let γ0 : C(I, {z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨c t, hcne t⟩, (hc.comp continuous_subtype_val).subtype_mk _⟩
  let γ1 : C(I, {z : ℂ // z ≠ 0}) := ContinuousMap.const I ⟨(R : ℂ), hRne⟩
  have hFc : Continuous fun p => ψ.symm (F p) := ψ.symm.continuous.comp F.continuous
  have hrel : γ0.HomotopicRel γ1 {0, 1} := ⟨{
      toFun := fun p => ⟨ψ.symm (F p), hFne p⟩
      continuous_toFun := hFc.subtype_mk _
      map_zero_left := fun x => by
        apply Subtype.ext
        show ψ.symm (F (0, x)) = c x
        rw [F.apply_zero]
        exact ψ.symm_apply_apply _
      map_one_left := fun x => by
        apply Subtype.ext
        show ψ.symm (F (1, x)) = R
        rw [F.apply_one]
        exact ψ.symm_apply_apply _
      prop' := fun t x hx => by
        apply Subtype.ext
        show ψ.symm (F (t, x)) = c x
        rcases hx with hx | hx
        · rw [hx, F.source]
          rw [ψ.symm_apply_apply]; simp [hc0]
        · rw [Set.mem_singleton_iff] at hx
          rw [hx, F.target, ψ.symm_apply_apply]; simp [hc1] }⟩
  have cov := Complex.isCoveringMap_exp
  have hp0 : γ0 0 = (fun z : ℂ => (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) (Real.log R : ℂ) := by
    apply Subtype.ext
    show c 0 = Complex.exp (Real.log R : ℂ)
    rw [hc0, ← Complex.ofReal_exp, Real.exp_log (by linarith)]
  have hp1 : γ1 0 = (fun z : ℂ => (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) (Real.log R : ℂ) := by
    apply Subtype.ext
    show (R : ℂ) = Complex.exp (Real.log R : ℂ)
    rw [← Complex.ofReal_exp, Real.exp_log (by linarith)]
  have heq := cov.liftPath_apply_one_eq_of_homotopicRel hrel _ hp0 hp1
  let Γ : C(I, ℂ) := ⟨fun t => (Real.log R : ℂ) + 2 * Real.pi * ((t : ℝ) : ℂ) * Complex.I,
    by fun_prop⟩
  have hΓ : Γ = cov.liftPath γ0 _ hp0 := by
    rw [IsCoveringMap.eq_liftPath_iff']
    refine ⟨?_, ?_⟩
    · funext t
      apply Subtype.ext
      show Complex.exp ((Real.log R : ℂ) + 2 * Real.pi * ((t : ℝ) : ℂ) * Complex.I) = c t
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by linarith)]
    · show (Real.log R : ℂ) + 2 * Real.pi * (((0 : I) : ℝ) : ℂ) * Complex.I = _
      simp
  have hconst : cov.liftPath γ1 _ hp1 = ContinuousMap.const I (Real.log R : ℂ) :=
    cov.liftPath_const hp1
  rw [← hΓ, hconst] at heq
  have : (2 * Real.pi : ℂ) * Complex.I = 0 := by
    have h := heq
    simp only [Γ, ContinuousMap.coe_mk, ContinuousMap.const_apply, Set.Icc.coe_one,
      Complex.ofReal_one, mul_one] at h
    linear_combination h
  simp [Real.pi_ne_zero, Complex.I_ne_zero] at this
