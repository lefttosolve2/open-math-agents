import OMAStatements.S_mo_337163
import Mathlib

open UpperHalfPlane MatrixGroups ModularForm OMA.S_mo_337163

-- Part 1: v is a power of the multiplier of the Dedekind eta function.
-- Part 2: evaluate the action property at (-1, -1) and at (1, 1).

noncomputable def OMA.Jf (γ : SL(2, ℤ)) (τ : ℍ) : ℂ :=
  (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ^ (1 / 2 : ℂ)

theorem OMA.aux_denom (γ : SL(2, ℤ)) (τ : ℍ) :
    denom γ τ = ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ) :=
  ModularGroup.denom_apply γ τ

theorem OMA.aux_Jsq (γ : SL(2, ℤ)) (τ : ℍ) : OMA.Jf γ τ ^ 2 = denom γ τ := by
  rw [OMA.aux_denom, OMA.Jf, show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]
  exact Complex.cpow_nat_inv_pow _ two_ne_zero

theorem OMA.aux_Jne (γ : SL(2, ℤ)) (τ : ℍ) : OMA.Jf γ τ ≠ 0 := by
  intro h
  have h2 := OMA.aux_Jsq γ τ
  rw [h] at h2
  exact denom_ne_zero γ τ (by rw [← h2]; simp)

theorem OMA.aux_disc (γ : SL(2, ℤ)) (τ : ℍ) :
    η ((γ • τ : ℍ) : ℂ) ^ 24 = denom γ τ ^ 12 * η (τ : ℂ) ^ 24 := by
  have h := congrFun (SlashInvariantForm.slash_action_generators_SL2Z discriminant_S_invariant
    discriminant_T_invariant γ) τ
  rw [SL_slash_apply] at h
  have hd : denom γ τ ≠ 0 := denom_ne_zero γ τ
  have h12 : denom γ τ ^ (-(12 : ℤ)) = (denom γ τ ^ 12)⁻¹ := by
    rw [zpow_neg, zpow_ofNat]
  rw [h12] at h
  simp only [discriminant] at h
  rw [← h]
  field_simp

theorem OMA.aux_contJ (γ : SL(2, ℤ)) : Continuous fun τ : ℍ => OMA.Jf γ τ := by
  by_cases hc : (γ 1 0 : ℤ) = 0
  · have h : (fun τ : ℍ => OMA.Jf γ τ) = fun _ => ((γ 1 1 : ℤ) : ℂ) ^ (1 / 2 : ℂ) := by
      funext τ
      simp [OMA.Jf, hc]
    rw [h]
    exact continuous_const
  · refine continuous_iff_continuousAt.2 fun τ => ?_
    have him : (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)).im = ((γ 1 0 : ℤ) : ℝ) * τ.im := by
      simp
    have him' : (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)).im ≠ 0 := by
      rw [him]
      exact mul_ne_zero (Int.cast_ne_zero.2 hc) τ.im_pos.ne'
    have hre : 0 < (1 / 2 : ℂ).re := by norm_num
    exact ContinuousAt.comp (g := fun x : ℂ => x ^ (1 / 2 : ℂ))
      (f := fun τ : ℍ => ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ))
      (Complex.continuousAt_cpow_const_of_re_pos (Or.inr him') hre)
      ((continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const).continuousAt

theorem OMA.aux_contEta0 : Continuous fun τ : ℍ => η (τ : ℂ) :=
  continuous_iff_continuousAt.2 fun τ =>
    ContinuousAt.comp (g := η) (f := fun τ : ℍ => (τ : ℂ))
      (differentiableAt_eta_of_mem_upperHalfPlaneSet τ.2).continuousAt
      UpperHalfPlane.continuous_coe.continuousAt

theorem OMA.aux_contEta (γ : SL(2, ℤ)) : Continuous fun τ : ℍ => η ((γ • τ : ℍ) : ℂ) := by
  have hsm : Continuous fun τ : ℍ => γ • τ :=
    continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ γ)
  exact OMA.aux_contEta0.comp hsm

theorem OMA.aux_mult (γ : SL(2, ℤ)) :
    ∃ w : ℂ, w ^ 24 = 1 ∧ ∀ τ : ℍ, η ((γ • τ : ℍ) : ℂ) = w * OMA.Jf γ τ * η (τ : ℂ) := by
  let W : ℍ → ℂ := fun τ => η ((γ • τ : ℍ) : ℂ) / (OMA.Jf γ τ * η (τ : ℂ))
  have hη : ∀ τ : ℍ, η (τ : ℂ) ≠ 0 := fun τ => eta_ne_zero τ.2
  have hW24 : ∀ τ, W τ ^ 24 = 1 := by
    intro τ
    have hJ : OMA.Jf γ τ ^ 24 = denom γ τ ^ 12 := by
      rw [← OMA.aux_Jsq γ τ]
      ring
    show (η ((γ • τ : ℍ) : ℂ) / (OMA.Jf γ τ * η (τ : ℂ))) ^ 24 = 1
    rw [div_pow, mul_pow, OMA.aux_disc, hJ]
    exact div_self (mul_ne_zero (pow_ne_zero _ (denom_ne_zero γ τ)) (pow_ne_zero _ (hη τ)))
  have hcont : Continuous W :=
    (OMA.aux_contEta γ).div ((OMA.aux_contJ γ).mul OMA.aux_contEta0)
      (fun τ => mul_ne_zero (OMA.aux_Jne γ τ) (hη τ))
  have hfin : {z : ℂ | z ^ 24 = 1}.Finite := by
    refine (Polynomial.nthRoots 24 (1 : ℂ)).toFinset.finite_toSet.subset ?_
    intro z hz
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_nthRoots (by norm_num)).2 hz
  have hconst : ∀ τ : ℍ, W τ = W UpperHalfPlane.I := fun τ =>
    isPreconnected_univ.constant_of_mapsTo hfin.isDiscrete hcont.continuousOn
      (fun τ _ => hW24 τ) (Set.mem_univ τ) (Set.mem_univ _)
  refine ⟨W UpperHalfPlane.I, hW24 _, fun τ => ?_⟩
  rw [← hconst τ]
  show η ((γ • τ : ℍ) : ℂ) =
    η ((γ • τ : ℍ) : ℂ) / (OMA.Jf γ τ * η (τ : ℂ)) * OMA.Jf γ τ * η (τ : ℂ)
  rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (OMA.aux_Jne γ τ) (hη τ))]

theorem OMA.solution : type_of% @OMA.S_mo_337163.main := by
  constructor
  · intro m
    choose w hw24 hw using OMA.aux_mult
    refine ⟨fun γ => w γ ^ (-m), fun γ => ?_, fun f γ γ' => ?_⟩
    · show (w γ ^ (-m)) ^ 24 = 1
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hw24, one_zpow]
    · funext τ
      have key : w (γ * γ') * OMA.Jf (γ * γ') τ =
          w γ' * OMA.Jf γ' τ * (w γ * OMA.Jf γ (γ' • τ)) := by
        have h1 := hw (γ * γ') τ
        rw [mul_smul, hw γ (γ' • τ), hw γ' τ] at h1
        have h2 : η (τ : ℂ) ≠ 0 := eta_ne_zero τ.2
        apply mul_right_cancel₀ h2
        rw [← h1]
        ring
      show w γ' ^ (-m) * OMA.Jf γ' τ ^ (-m) *
          (w γ ^ (-m) * OMA.Jf γ (γ' • τ) ^ (-m) * f (γ • γ' • τ)) =
        w (γ * γ') ^ (-m) * OMA.Jf (γ * γ') τ ^ (-m) * f ((γ * γ') • τ)
      rw [mul_smul, ← mul_zpow (w (γ * γ')), key, mul_zpow, mul_zpow, mul_zpow]
      ring
  · rintro m hm ⟨v, hv, hact⟩
    have hx2 : ((-1 : ℂ) ^ (1 / 2 : ℂ)) ^ 2 = -1 := by
      rw [show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]
      exact Complex.cpow_nat_inv_pow _ two_ne_zero
    have hxm : ((-1 : ℂ) ^ (1 / 2 : ℂ)) ^ (-m) * ((-1 : ℂ) ^ (1 / 2 : ℂ)) ^ (-m) = -1 := by
      rw [← mul_zpow, ← sq, hx2]
      exact Odd.neg_one_zpow hm.neg
    have h10 : ((-1 : SL(2, ℤ)) 1 0 : ℤ) = 0 := by simp
    have h11 : ((-1 : SL(2, ℤ)) 1 1 : ℤ) = -1 := by simp
    have g10 : ((1 : SL(2, ℤ)) 1 0 : ℤ) = 0 := by simp
    have g11 : ((1 : SL(2, ℤ)) 1 1 : ℤ) = 1 := by simp
    have hmm : (-1 : SL(2, ℤ)) * (-1) = 1 := by simp
    have e1 := congrFun (hact (fun _ => 1) (-1) (-1)) UpperHalfPlane.I
    have e2 := congrFun (hact (fun _ => 1) 1 1) UpperHalfPlane.I
    simp only [hslash, hmm, h10, h11, g10, g11, mul_one, Int.cast_zero, zero_mul, zero_add,
      Int.cast_neg, Int.cast_one, Complex.one_cpow, one_zpow] at e1 e2
    have e1' : v 1 = -(v (-1)) ^ 2 := by
      rw [← e1]
      linear_combination (v (-1)) ^ 2 * hxm
    rcases hv (-1) with h | h
    · rw [e1', h] at e2
      norm_num at e2
    · rw [e1', h] at e2
      norm_num at e2
