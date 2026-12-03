import OMAStatements.S_mo_469886

open unitInterval

namespace OMA.X_mo_469886

noncomputable def ι : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr

abbrev X0 := {z : ℂ // z ≠ 0}

noncomputable def pexp : ℂ → X0 := fun z : ℂ ↦ (⟨_, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})

theorem cov : IsCoveringMap pexp := Complex.isCoveringMap_exp

theorem ne1 (R : ℝ) (hR : 0 < R) (t : ℝ) : (R : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) ≠ 0 :=
  mul_ne_zero (by exact_mod_cast hR.ne') (Complex.exp_ne_zero _)

theorem cont1 (R : ℝ) : Continuous fun t : ℝ ↦ (R : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t) := by
  fun_prop

noncomputable def loop (R : ℝ) : Path (ι (R : ℂ)) (ι (R : ℂ)) where
  toFun t := ι ((R : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)))
  continuous_toFun := ι.continuous.comp ((cont1 R).comp continuous_subtype_val)
  source' := by simp
  target' := by
    simp only [Set.Icc.coe_one, Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I]

noncomputable def g0 (R : ℝ) (hR : 0 < R) : C(I, X0) :=
  ⟨fun t ↦ ⟨(R : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)), ne1 R hR t⟩,
    ((cont1 R).comp continuous_subtype_val).subtype_mk _⟩

theorem not_null (R : ℝ) (hR : 0 < R) (F : Path.Homotopy (loop R) (Path.refl (ι (R : ℂ))))
    (hF : ∀ p, F p ≠ 0) : False := by
  have hne : ∀ p, ι.symm (F p) ≠ 0 := fun p h ↦ hF p (by rw [← ι.symm.map_zero] at h; exact ι.symm.injective h)
  have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  let x1 : X0 := ⟨(R : ℂ), hR0⟩
  let G : (g0 R hR).HomotopyRel (ContinuousMap.const I x1) {0, 1} :=
    { toFun := fun p ↦ ⟨ι.symm (F p), hne p⟩
      continuous_toFun := (ι.symm.continuous.comp F.continuous).subtype_mk _
      map_zero_left := fun t ↦ by
        apply Subtype.ext
        show ι.symm (F (0, t)) = _
        rw [F.apply_zero]
        show ι.symm (ι _) = _
        rw [ι.symm_apply_apply]
        rfl
      map_one_left := fun t ↦ by
        apply Subtype.ext
        show ι.symm (F (1, t)) = _
        rw [F.apply_one]
        show ι.symm (ι _) = _
        rw [ι.symm_apply_apply]
        rfl
      prop' := fun t x hx ↦ by
        apply Subtype.ext
        show ι.symm (F (t, x)) = _
        rw [F.eq_fst t hx]
        show ι.symm (ι _) = _
        rw [ι.symm_apply_apply]
        rfl }
  have e0 : (g0 R hR) 0 = pexp (Real.log R : ℂ) := by
    apply Subtype.ext
    simp [g0, pexp, ← Complex.ofReal_exp, Real.exp_log hR]
  have e1 : (ContinuousMap.const I x1) 0 = pexp (Real.log R : ℂ) := by
    apply Subtype.ext
    simp [x1, pexp, ← Complex.ofReal_exp, Real.exp_log hR]
  have key := cov.liftPath_apply_one_eq_of_homotopicRel ⟨G⟩ (Real.log R : ℂ) e0 e1
  let Γ : C(I, ℂ) := ⟨fun t ↦ (Real.log R : ℂ) + 2 * Real.pi * Complex.I * (t : ℝ), by fun_prop⟩
  have hΓ : Γ = cov.liftPath (g0 R hR) (Real.log R : ℂ) e0 := by
    rw [IsCoveringMap.eq_liftPath_iff']
    refine ⟨?_, by simp [Γ]⟩
    funext t
    apply Subtype.ext
    simp [Γ, g0, pexp, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR]
  have hc : cov.liftPath (ContinuousMap.const I x1) (Real.log R : ℂ) e1
      = ContinuousMap.const I (Real.log R : ℂ) := cov.liftPath_const e1
  rw [← hΓ, hc] at key
  simp [Γ, Real.pi_ne_zero] at key

theorem X_main : ¬ (∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))),
    OMA.S_mo_469886.IsStrongDeformationRetract X → OMA.S_mo_469886.IsSimplyConnectedAtInfinity X) := by
  intro h
  have hsdr : OMA.S_mo_469886.IsStrongDeformationRetract (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) :=
    ⟨ContinuousMap.snd, fun _ ↦ rfl, fun _ ↦ Set.mem_univ _, fun _ _ _ ↦ rfl⟩
  obtain ⟨D, hD, -, -, hloops⟩ := h 2 _ hsdr {0} isCompact_singleton (Set.subset_univ _)
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hD.isBounded
  have hR : 0 < |r| + 1 := by positivity
  set R := |r| + 1
  have hnorm : ∀ t : I, ‖loop R t‖ = R := by
    intro t
    simp only [loop, Path.coe_mk_mk, LinearIsometryEquiv.norm_map, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hR]
    rw [Complex.norm_exp]
    simp
  obtain ⟨F, hF⟩ := hloops _ (loop R) (fun t ↦ by
    refine ⟨Set.mem_univ _, fun hd ↦ ?_⟩
    have := hr hd
    rw [Metric.mem_closedBall, dist_zero_right, hnorm] at this
    have := le_abs_self r
    linarith)
  exact not_null R hR F (fun p hp ↦ (hF p).2 (by simp [hp]))

end OMA.X_mo_469886

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469886.main) := OMA.X_mo_469886.X_main
