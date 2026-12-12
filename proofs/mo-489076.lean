import OMAStatements.S_mo_489076

noncomputable section

private theorem rotateBall {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (f : A →L[ℂ] ℂ) {c : ℝ} (hc : 0 < c) (h : c < ‖f‖) :
    ∃ b : A, ‖b‖ ≤ 1 ∧ c ≤ (f b).re := by
  have he : ∃ a : A, ‖a‖ = 1 ∧ c < ‖f a‖ := by
    by_contra! hn
    exact (not_le.mpr h) (ContinuousLinearMap.opNorm_le_of_unit_norm hc.le hn)
  obtain ⟨a, ha, hfa⟩ := he
  have hp := hc.trans hfa
  refine ⟨((starRingEnd ℂ) (f a) / (‖f a‖ : ℂ)) • a, ?_, ?_⟩
  · rw [norm_smul, norm_div, Complex.norm_conj, Complex.norm_of_nonneg hp.le,
      div_self hp.ne', ha, one_mul]
  · rw [map_smul, smul_eq_mul, div_mul_eq_mul_div, mul_comm _ (f a),
      Complex.mul_conj, Complex.div_ofReal_re, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, sq, mul_div_cancel_right₀ _ hp.ne']
    exact hfa.le

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem uniformLower (e : E ≃L[ℂ] F) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : E, ‖z‖ = 1 → c < ‖e z‖ := by
    let g := e.symm.toContinuousLinearMap
    let c := (‖g‖ + 1)⁻¹
    have hc : 0 < c := by unfold c; positivity
    refine ⟨c, hc, ?_⟩
    intro z hx
    have hl : 1 ≤ ‖g‖ * ‖e z‖ := by
      have hg := g.le_opNorm (e z)
      rw [show g (e z) = z from e.symm_apply_apply z, show ‖z‖ = 1 from hx] at hg
      exact hg
    have hp : 0 < ‖e z‖ := norm_pos_iff.mpr (fun h => by
      rw [h, norm_zero, mul_zero] at hl
      norm_num at hl)
    change (‖g‖ + 1)⁻¹ < ‖e z‖
    rw [inv_lt_iff_one_lt_mul₀ (by positivity : 0 < ‖g‖ + 1)]
    nlinarith

private theorem ontoRange [CompleteSpace E] [CompleteSpace F] (T : E →L[ℂ] F)
    (u : ℝ) (hu : 0 < u) (bound : ∀ z, ‖z‖ ≤ u⁻¹ * ‖T z‖) :
    ∃ (S : Submodule ℂ F) (e : E ≃L[ℂ] S), ∀ z, (e z).val = T z := by
    have anti := T.antilipschitz_of_bound (K := ⟨u⁻¹, by positivity⟩) bound
    let S := LinearMap.range T.toLinearMap
    have hclosed : IsClosed (S : Set F) := anti.isClosed_range T.uniformContinuous
    let _ : CompleteSpace S := hclosed.completeSpace_coe
    let e : E ≃L[ℂ] S :=
      (LinearEquiv.ofInjective T.toLinearMap anti.injective).toContinuousLinearEquivOfContinuous
        T.rangeRestrict.continuous
    exact ⟨S, e, fun _ => rfl⟩

end

theorem OMA.solution : type_of% @OMA.S_mo_489076.main := by
  intro A _ _ _ sep I _
  constructor
  · rintro ⟨S, e, he⟩
    obtain ⟨c, hc, hl⟩ := uniformLower (E := A ⧸ I) (F := S) e
    let L : (A ⧸ I) →L[ℂ] ℂ :=
      (ContinuousLinearMap.apply ℂ ℂ (1 : A)).comp
        (S.subtypeL.comp e.toContinuousLinearMap)
    let R := Complex.reCLM.comp (L.restrictScalars ℝ)
    refine ⟨{z | c ≤ R z}, isClosed_le continuous_const R.continuous,
      convex_halfSpace_ge R.toLinearMap.isLinear c, ?_, ?_⟩
    · change ¬ c ≤ R 0
      rw [map_zero]
      exact not_le.mpr hc
    intro x hx
    let z := Ideal.Quotient.mk I x
    have hlt : c < ‖(e z).val‖ := hl z hx
    obtain ⟨b, hb, hr⟩ := rotateBall _ hc hlt
    refine ⟨b, x*b, hb, fun χ => map_mul χ x b, ?_⟩
    change c ≤ ((e (Ideal.Quotient.mk I (x*b))).val 1).re
    rw [map_mul (Ideal.Quotient.mk I) x b, mul_comm (Ideal.Quotient.mk I x), he, mul_one]
    exact hr
  · rintro ⟨C, hcl, hcv, h0, hhit⟩
    obtain ⟨L, u, hu, hL⟩ :=
      RCLike.geometric_hahn_banach_point_closed (𝕜 := ℂ) hcv hcl h0
    rw [map_zero, map_zero] at hu
    let q : A →L[ℂ] (A ⧸ I) :=
      (Ideal.Quotient.mkₐ ℂ I).toLinearMap.mkContinuous 1 (fun x => by
        rw [one_mul]
        exact Ideal.Quotient.norm_mk_le I x)
    let T : (A ⧸ I) →L[ℂ] A →L[ℂ] ℂ :=
      (q.precomp ℂ).comp ((L.postcomp (A ⧸ I)).comp
        (ContinuousLinearMap.mul ℂ (A ⧸ I)))
    have hunit (z : A ⧸ I) (hz : ‖z‖ = 1) : u ≤ ‖T z‖ := by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨b, y, hb, hy, hmem⟩ := hhit x hz
      have eq := sep y (x*b) (fun χ => (hy χ).trans (map_mul χ x b).symm)
      rw [eq, map_mul] at hmem
      have h : u < ((T (Ideal.Quotient.mk I x)) b).re := hL _ hmem
      exact h.le.trans ((Complex.re_le_norm _).trans
        (((T _).le_opNorm b).trans (mul_le_of_le_one_right (norm_nonneg _) hb)))
    have bound (z : A ⧸ I) : ‖z‖ ≤ u⁻¹ * ‖T z‖ := by
      by_cases hz : z = 0
      · simp [hz]
      have h := hunit _ (norm_smul_inv_norm (𝕜 := ℂ) hz)
      rw [map_smul, norm_smul, norm_inv, RCLike.norm_coe_norm,
        le_inv_mul_iff₀ (norm_pos_iff.mpr hz), mul_comm] at h
      exact (le_inv_mul_iff₀ hu).mpr h
    obtain ⟨S, e, he⟩ := ontoRange T u hu bound
    refine ⟨S, e, ?_⟩
    intro a z b
    rw [he, he]
    change L ((Ideal.Quotient.mk I a * z) * Ideal.Quotient.mk I b) =
      L (z * Ideal.Quotient.mk I (a*b))
    rw [map_mul (Ideal.Quotient.mk I) a b, mul_comm (Ideal.Quotient.mk I a) z, mul_assoc]
