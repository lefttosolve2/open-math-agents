import OMAStatements.S_mo_337163
import Mathlib


open UpperHalfPlane MatrixGroups ModularForm

noncomputable def OMA.jj (γ : SL(2, ℤ)) (τ : ℍ) : ℂ :=
  (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ (1 / 2 : ℂ)

noncomputable def OMA.GG (γ : SL(2, ℤ)) (τ : ℍ) : ℂ :=
  ModularForm.eta ((γ • τ : ℍ) : ℂ) / (OMA.jj γ τ * ModularForm.eta (τ : ℂ))

lemma OMA.hDelta (γ : SL(2, ℤ)) (τ : ℍ) :
    ModularForm.eta ((γ • τ : ℍ) : ℂ) ^ 24 =
      (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ 12 * ModularForm.eta (τ : ℂ) ^ 24 := by
  have h := congr_fun (SlashInvariantFormClass.slash_action_eq CuspForm.discriminant
    (γ : GL (Fin 2) ℝ) ⟨γ, rfl⟩) τ
  rw [CuspForm.coe_discriminant] at h
  erw [ModularForm.SL_slash_apply] at h
  have hd : denom γ τ ≠ 0 := denom_ne_zero _ _
  simp only [ModularForm.discriminant] at h
  rw [zpow_neg, mul_inv_eq_iff_eq_mul₀ (zpow_ne_zero _ hd)] at h
  rw [h, mul_comm]
  simp [denom]

lemma OMA.hz (γ : SL(2, ℤ)) (τ : ℍ) :
    ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
  have h : denom γ τ ≠ 0 := denom_ne_zero _ _
  simpa [denom] using h

lemma OMA.sqrt24 (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 24 = z ^ 12 := by
  have h := Complex.cpow_nat_mul z 24 (1 / 2 : ℂ)
  rw [← h]
  have h2 : ((24 : ℕ) : ℂ) * (1 / 2 : ℂ) = ((12 : ℕ) : ℂ) := by norm_num
  rw [h2, Complex.cpow_natCast]

lemma OMA.jj24 (γ : SL(2, ℤ)) (τ : ℍ) :
    OMA.jj γ τ ^ 24 = (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ 12 :=
  OMA.sqrt24 _

lemma OMA.jj_ne (γ : SL(2, ℤ)) (τ : ℍ) : OMA.jj γ τ ≠ 0 := by
  intro h
  have h2 := OMA.jj24 γ τ
  rw [h] at h2
  exact pow_ne_zero 12 (OMA.hz γ τ) (by simpa using h2.symm)

lemma OMA.eta_ne (τ : ℍ) : ModularForm.eta (τ : ℂ) ≠ 0 := ModularForm.eta_ne_zero τ.2

lemma OMA.GG24 (γ : SL(2, ℤ)) (τ : ℍ) : OMA.GG γ τ ^ 24 = 1 := by
  unfold OMA.GG
  rw [div_pow, mul_pow, OMA.jj24, OMA.hDelta]
  exact div_self (mul_ne_zero (pow_ne_zero _ (OMA.hz γ τ)) (pow_ne_zero _ (OMA.eta_ne τ)))

lemma OMA.cont_eta_smul (γ : SL(2, ℤ)) :
    Continuous fun τ : ℍ => ModularForm.eta ((γ • τ : ℍ) : ℂ) := by
  have h1 : Continuous fun τ : ℍ => ((γ • τ : ℍ) : ℂ) :=
    UpperHalfPlane.continuous_coe.comp (continuous_const_smul (γ : GL (Fin 2) ℝ))
  refine continuous_iff_continuousAt.2 fun τ => ?_
  exact ContinuousAt.comp (g := ModularForm.eta)
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet (γ • τ).2).continuousAt
    h1.continuousAt

lemma OMA.cont_jj (γ : SL(2, ℤ)) : Continuous fun τ : ℍ => OMA.jj γ τ := by
  unfold OMA.jj
  by_cases hc : γ 1 0 = 0
  · simp only [hc, Int.cast_zero, zero_mul, zero_add]
    exact continuous_const
  · refine continuous_iff_continuousAt.2 fun τ => ?_
    have hf : ContinuousAt (fun τ : ℍ => ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) τ :=
      ((continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const).continuousAt
    refine ContinuousAt.cpow hf continuousAt_const ?_
    rw [Complex.mem_slitPlane_iff]
    right
    have him : (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)).im = (γ 1 0 : ℤ) * τ.im := by
      simp
    rw [him]
    exact mul_ne_zero (by exact_mod_cast hc) τ.im_pos.ne'

lemma OMA.cont_GG (γ : SL(2, ℤ)) : Continuous fun τ : ℍ => OMA.GG γ τ := by
  unfold OMA.GG
  have h2 : Continuous fun τ : ℍ => ModularForm.eta (τ : ℂ) := by
    refine continuous_iff_continuousAt.2 fun τ => ?_
    exact ContinuousAt.comp (g := ModularForm.eta)
      (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet τ.2).continuousAt
      UpperHalfPlane.continuous_coe.continuousAt
  exact (OMA.cont_eta_smul γ).div ((OMA.cont_jj γ).mul h2)
    (fun τ => mul_ne_zero (OMA.jj_ne γ τ) (OMA.eta_ne τ))

lemma OMA.GG_const (γ : SL(2, ℤ)) (τ τ' : ℍ) : OMA.GG γ τ = OMA.GG γ τ' := by
  have hfin : {z : ℂ | z ^ 24 = 1}.Finite := by
    refine Set.Finite.subset (Finset.finite_toSet (Polynomial.nthRootsFinset 24 (1 : ℂ))) ?_
    intro z hz
    simpa [Polynomial.mem_nthRootsFinset] using hz
  exact IsPreconnected.constant_of_mapsTo (S := (Set.univ : Set ℍ)) isPreconnected_univ
    (T := {z : ℂ | z ^ 24 = 1}) hfin.isDiscrete (OMA.cont_GG γ).continuousOn
    (fun τ _ => OMA.GG24 γ τ) (Set.mem_univ τ) (Set.mem_univ τ')

lemma OMA.eta_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    ModularForm.eta ((γ • τ : ℍ) : ℂ) =
      OMA.GG γ UpperHalfPlane.I * OMA.jj γ τ * ModularForm.eta (τ : ℂ) := by
  rw [OMA.GG_const γ UpperHalfPlane.I τ]
  unfold OMA.GG
  have h1 := OMA.jj_ne γ τ
  have h2 := OMA.eta_ne τ
  field_simp

lemma OMA.cocycle (γ γ' : SL(2, ℤ)) (τ : ℍ) :
    OMA.GG (γ * γ') UpperHalfPlane.I * OMA.jj (γ * γ') τ =
      OMA.GG γ' UpperHalfPlane.I * OMA.jj γ' τ *
        (OMA.GG γ UpperHalfPlane.I * OMA.jj γ (γ' • τ)) := by
  have h1 := OMA.eta_smul (γ * γ') τ
  rw [mul_smul, OMA.eta_smul γ (γ' • τ), OMA.eta_smul γ' τ] at h1
  apply mul_right_cancel₀ (OMA.eta_ne τ)
  rw [← h1]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_337163.main := by
  refine ⟨fun m => ?_, fun m hm => ?_⟩
  · refine ⟨fun γ => OMA.GG γ UpperHalfPlane.I ^ (-m), fun γ => ?_, fun f γ γ' => ?_⟩
    · rw [← zpow_natCast, zpow_comm, zpow_natCast, OMA.GG24, one_zpow]
    · funext τ
      simp only [OMA.S_mo_337163.hslash]
      rw [mul_smul]
      change OMA.GG γ' UpperHalfPlane.I ^ (-m) * OMA.jj γ' τ ^ (-m) *
          (OMA.GG γ UpperHalfPlane.I ^ (-m) * OMA.jj γ (γ' • τ) ^ (-m) * f (γ • γ' • τ)) =
        OMA.GG (γ * γ') UpperHalfPlane.I ^ (-m) * OMA.jj (γ * γ') τ ^ (-m) * f (γ • γ' • τ)
      rw [← mul_zpow (OMA.GG (γ * γ') UpperHalfPlane.I), OMA.cocycle, mul_zpow, mul_zpow,
        mul_zpow]
      ring
  · rintro ⟨v, hv, h⟩
    set s : ℂ := (-1 : ℂ) ^ (1 / 2 : ℂ) with hs
    have hs2 : s ^ 2 = -1 := by
      have h := Complex.cpow_nat_mul (-1 : ℂ) 2 (1 / 2 : ℂ)
      rw [hs, ← h]
      norm_num
    have hsm : (s ^ (-m)) ^ 2 = -1 := by
      rw [← zpow_natCast, zpow_comm, zpow_natCast, hs2]
      exact hm.neg.neg_one_zpow
    have e1 := congr_fun (h (fun _ => 1) 1 1) UpperHalfPlane.I
    have e2 := congr_fun (h (fun _ => 1) (-1) (-1)) UpperHalfPlane.I
    simp only [OMA.S_mo_337163.hslash] at e1 e2
    simp at e1 e2
    have hs' : (-1 : ℂ) ^ (2⁻¹ : ℂ) = s := by rw [hs]; norm_num
    rw [hs', ← zpow_neg] at e2
    have e3 : (v (-1)) ^ 2 * (s ^ (-m)) ^ 2 = v 1 := by rw [← e2]; ring
    rw [hsm] at e3
    rcases hv 1 with h1 | h1 <;> rcases hv (-1) with h2 | h2 <;> rw [h1] at e1 e3 <;>
      rw [h2] at e3 <;>
      first | (norm_num at e1; done) | norm_num at e3
