import OMAStatements.S_mo_348091
import Mathlib

-- Problem: mo-348091
-- Upstream: https://mathoverflow.net/questions/348091
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_348091
open OMA.S_mo_348091

theorem ne0 {K L : Type} [Field K] [Field L] [Algebra K L] (n : ℕ) [NeZero n] (π : K) (ϖ : L)
    (hπ : π ≠ 0) (h : ϖ ^ n = algebraMap K L π) : ϖ ≠ 0 := by
  rintro rfl
  rw [zero_pow (NeZero.ne n)] at h
  exact hπ ((algebraMap K L).injective (by rw [← h, map_zero]))

theorem fixroot {K L : Type} [Field K] [Field L] [Algebra K L] (n : ℕ) [NeZero n]
    (I : Subgroup (L ≃ₐ[K] L)) (hI : FixesRootsOfUnity n I) (τ : L ≃ₐ[K] L) (hτ : τ ∈ I)
    (z : L) (hz : z ^ n = 1) : τ z = z := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne n)] at hz
    exact zero_ne_one hz
  have hmem : Units.mk0 z hz0 ∈ rootsOfUnity n L := by
    rw [mem_rootsOfUnity]
    ext
    simp [hz]
  exact hI τ hτ ⟨_, hmem⟩

theorem char_pow {K L : Type} [Field K] [Field L] [Algebra K L] (n : ℕ) (π : K) (ϖ : L)
    (hπ : π ≠ 0) (h : ϖ ^ n = algebraMap K L π) (τ : L ≃ₐ[K] L) :
    (tameCharVal ϖ τ) ^ n = 1 := by
  unfold tameCharVal
  rw [div_pow, ← map_pow, h, τ.commutes, div_self ((map_ne_zero (algebraMap K L)).mpr hπ)]

theorem apply_eq {K L : Type} [Field K] [Field L] [Algebra K L] (ϖ : L) (hϖ : ϖ ≠ 0)
    (τ : L ≃ₐ[K] L) : τ ϖ = tameCharVal ϖ τ * ϖ := by
  unfold tameCharVal
  rw [div_mul_cancel₀ _ hϖ]

theorem indep {K L : Type} [Field K] [Field L] [Algebra K L] (n : ℕ) [NeZero n]
    (π : K) (ϖ ϖ' : L) (I : Subgroup (L ≃ₐ[K] L)) (hπ : π ≠ 0)
    (h : ϖ ^ n = algebraMap K L π) (h' : ϖ' ^ n = algebraMap K L π) (hI : FixesRootsOfUnity n I)
    (τ : L ≃ₐ[K] L) (hτ : τ ∈ I) : tameCharVal ϖ' τ = tameCharVal ϖ τ := by
  have h0 := ne0 n π ϖ hπ h
  have h0' := ne0 n π ϖ' hπ h'
  have hu : (ϖ' / ϖ) ^ n = 1 := by
    rw [div_pow, h', h, div_self ((map_ne_zero (algebraMap K L)).mpr hπ)]
  have hfix := fixroot n I hI τ hτ _ hu
  have e : ϖ' = (ϖ' / ϖ) * ϖ := by rw [div_mul_cancel₀ _ h0]
  unfold tameCharVal
  rw [e, map_mul, hfix]
  have hu0 : ϖ' / ϖ ≠ 0 := div_ne_zero h0' h0
  field_simp

theorem conj_eq {K L : Type} [Field K] [Field L] [Algebra K L] (n : ℕ) [NeZero n]
    (π : K) (ϖ : L) (I : Subgroup (L ≃ₐ[K] L)) (hπ : π ≠ 0)
    (h : ϖ ^ n = algebraMap K L π) (hI : FixesRootsOfUnity n I)
    (g τ : L ≃ₐ[K] L) (hτ : τ ∈ I) :
    tameCharVal ϖ (g * τ * g⁻¹) = g (tameCharVal ϖ τ) := by
  have h0 := ne0 n π ϖ hπ h
  have h1 : (g.symm ϖ) ^ n = algebraMap K L π := by rw [← map_pow, h, AlgEquiv.commutes]
  have h10 := ne0 n π _ hπ h1
  have e1 : τ (g.symm ϖ) = tameCharVal ϖ τ * g.symm ϖ := by
    rw [apply_eq _ h10 τ, indep n π ϖ (g.symm ϖ) I hπ h h1 hI τ hτ]
  show (g * τ * g⁻¹) ϖ / ϖ = g (tameCharVal ϖ τ)
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, e1, map_mul,
    AlgEquiv.apply_symm_apply, mul_div_cancel_right₀ _ h0]

noncomputable def ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

theorem hω : ω ^ 2 + ω + 1 = 0 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [ω, pow_two] <;> nlinarith

theorem hωc : (starRingEnd ℂ) ω = -1 - ω := by
  apply Complex.ext
  · simp [ω]; norm_num
  · simp [ω]

theorem hω0 : ω ≠ 0 := by
  intro h
  have := hω
  rw [h] at this
  norm_num at this

open Polynomial in
noncomputable def eT : ℂ[X] ≃+* ℂ[X] :=
  (algEquivOfCompEqX (C ω * X) (C ω⁻¹ * X)
    (by rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hω0, C_1, one_mul])
    (by rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hω0, C_1, one_mul])).toRingEquiv

open Polynomial in
noncomputable def eG : ℂ[X] ≃+* ℂ[X] := Polynomial.mapEquiv Complex.conjAe.toRingEquiv

noncomputable def T : RatFunc ℂ ≃+* RatFunc ℂ := IsFractionRing.ringEquivOfRingEquiv eT
noncomputable def G : RatFunc ℂ ≃+* RatFunc ℂ := IsFractionRing.ringEquivOfRingEquiv eG

noncomputable def K' : Subfield (RatFunc ℂ) :=
  T.toRingHom.eqLocusField (RingHom.id _) ⊓ G.toRingHom.eqLocusField (RingHom.id _)

noncomputable def τ' : RatFunc ℂ ≃ₐ[K'] RatFunc ℂ :=
  AlgEquiv.ofRingEquiv (f := T) (fun x => (Subfield.mem_inf.mp x.2).1)

noncomputable def G' : RatFunc ℂ ≃ₐ[K'] RatFunc ℂ :=
  AlgEquiv.ofRingEquiv (f := G) (fun x => (Subfield.mem_inf.mp x.2).2)

noncomputable def xx : RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X
noncomputable def ww : RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C ω)

theorem T_x : T xx = ww * xx := by
  rw [T, xx, ww, IsFractionRing.ringEquivOfRingEquiv_algebraMap, ← map_mul]
  congr 1
  simp [eT]

theorem T_w : T ww = ww := by
  rw [T, ww, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  congr 1
  simp [eT]

theorem G_x : G xx = xx := by
  rw [G, xx, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  congr 1
  simp [eG]

theorem G_w : G ww = -1 - ww := by
  simp only [G, ww, IsFractionRing.ringEquivOfRingEquiv_algebraMap, eG, Polynomial.mapEquiv_apply,
    Polynomial.map_C]
  have : (Complex.conjAe.toRingEquiv : ℂ →+* ℂ) ω = -1 - ω := hωc
  rw [this, Polynomial.C_sub, Polynomial.C_neg, Polynomial.C_1, map_sub, map_neg, map_one]

theorem hw : ww ^ 2 + ww + 1 = 0 := by
  have : algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.C (ω ^ 2 + ω + 1)) = 0 := by
    rw [hω, Polynomial.C_0, map_zero]
  rw [Polynomial.C_add, Polynomial.C_add, Polynomial.C_pow, Polynomial.C_1, map_add, map_add,
    map_pow, map_one] at this
  exact this

theorem x_ne : xx ≠ 0 := by
  intro h
  have hinj := IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ)
  exact Polynomial.X_ne_zero (hinj (by rw [map_zero]; exact h))

end OMA.Aux_mo_348091

theorem OMA.solution : type_of% @OMA.S_mo_348091.main := by
  open OMA.S_mo_348091 OMA.Aux_mo_348091 in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K L _ _ _ n _ π ϖ I hπ h hI
    have h0 := ne0 n π ϖ hπ h
    refine ⟨fun τ _ => char_pow n π ϖ hπ h τ, fun τ₁ h₁ τ₂ h₂ => ?_,
      fun ϖ' h' τ hτ => indep n π ϖ ϖ' I hπ h h' hI τ hτ, fun u v hu hv hvτ τ hτ => ?_⟩
    · have hc2 := fixroot n I hI τ₁ h₁ _ (char_pow n π ϖ hπ h τ₂)
      show (τ₁ * τ₂) ϖ / ϖ = tameCharVal ϖ τ₁ * tameCharVal ϖ τ₂
      rw [AlgEquiv.mul_apply, apply_eq ϖ h0 τ₂, map_mul, hc2, apply_eq ϖ h0 τ₁]
      field_simp
    · have hv0 : v ≠ 0 := ne0 n u v hu hv
      unfold tameCharVal
      rw [map_mul, hvτ τ hτ]
      field_simp
  · intro K L _ _ _ n _ π ϖ I hπ h hI
    refine ⟨fun g τ hτ => conj_eq n π ϖ I hπ h hI g τ hτ, fun g₁ g₂ τ hg hτ => ?_⟩
    have hfix := fixroot n I hI _ hg _ (char_pow n π ϖ hπ h τ)
    rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq] at hfix
    exact hfix.symm
  · intro K L _ _ _ m n _ _ π ϖ I hπ h hI τ hτ
    unfold tameCharVal
    rw [div_pow, map_pow]
  · intro K L _ _ _ n q _ π ϖ I g hπ h hI hg τ hτ
    rw [conj_eq n π ϖ I hπ h hI g τ hτ]
    have hc := char_pow n π ϖ hπ h τ
    have hc0 : tameCharVal ϖ τ ≠ 0 := by
      rintro h'
      rw [h', zero_pow (NeZero.ne n)] at hc
      exact zero_ne_one hc
    have hmem : Units.mk0 _ hc0 ∈ rootsOfUnity n L := by
      rw [mem_rootsOfUnity]
      ext
      simp [hc]
    exact hg ⟨_, hmem⟩
  · -- witness
    have hw3 : ww ^ 3 = 1 := by linear_combination (ww - 1) * hw
    have hw0 : ww ≠ 0 := by
      intro h0
      have := hw
      rw [h0] at this
      norm_num at this
    have hxmem : xx ^ 3 ∈ K' := by
      refine Subfield.mem_inf.mpr ⟨?_, ?_⟩
      · show T (xx ^ 3) = xx ^ 3
        rw [map_pow, T_x, mul_pow, hw3, one_mul]
      · show G (xx ^ 3) = xx ^ 3
        rw [map_pow, G_x]
    let I : Subgroup (RatFunc ℂ ≃ₐ[K'] RatFunc ℂ) :=
      { carrier := {σ | ∀ ζ : rootsOfUnity 3 (RatFunc ℂ), σ ((ζ : (RatFunc ℂ)ˣ) : RatFunc ℂ) =
          ((ζ : (RatFunc ℂ)ˣ) : RatFunc ℂ)}
        mul_mem' := by
          intro a b ha hb ζ
          rw [AlgEquiv.mul_apply, hb ζ, ha ζ]
        one_mem' := by
          intro ζ
          rfl
        inv_mem' := by
          intro a ha ζ
          rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, ha ζ] }
    have hGinv : G'⁻¹ xx = xx := by
      rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
      exact G_x.symm
    have hconj : (G' * τ' * G'⁻¹) xx = (-1 - ww) * xx := by
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hGinv]
      show G (T xx) = _
      rw [T_x, map_mul, G_w, G_x]
    have hτx : τ' xx = ww * xx := T_x
    refine ⟨K', ⟨xx ^ 3, hxmem⟩, I, G', τ', ?_, rfl, fun σ hσ ζ => hσ ζ, ?_, ?_, ?_⟩
    · intro h0
      have := congrArg Subtype.val h0
      simp only [ZeroMemClass.coe_zero] at this
      exact pow_ne_zero 3 x_ne this
    · intro ζ
      set z : RatFunc ℂ := ((ζ : (RatFunc ℂ)ˣ) : RatFunc ℂ) with hzdef
      have hz : z ^ 3 = 1 := by
        have := (mem_rootsOfUnity 3 (ζ : (RatFunc ℂ)ˣ)).mp ζ.2
        rw [hzdef, ← Units.val_pow_eq_pow_val, this, Units.val_one]
      have hprod : (z - 1) * (z - ww) * (z - ww ^ 2) = 0 := by
        linear_combination (-z ^ 2 + ww * z - ww + 1) * hw + hz
      show T z = z
      rcases mul_eq_zero.mp hprod with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · rw [sub_eq_zero.mp h2, map_one]
        · rw [sub_eq_zero.mp h2, T_w]
      · rw [sub_eq_zero.mp h1, map_pow, T_w]
    · intro h0
      have := congrArg (fun σ => σ xx) h0
      rw [hconj, hτx] at this
      have h1 : (1 + 2 * ww) * xx = 0 := by linear_combination -this
      have h2 := (mul_eq_zero.mp h1).resolve_right x_ne
      have h3 : (3 : RatFunc ℂ) = 0 := by linear_combination -(1 + 2 * ww) * h2 + 4 * hw
      exact three_ne_zero h3
    · show (G' * τ' * G'⁻¹) xx / xx = (τ' xx / xx)⁻¹
      rw [hconj, hτx, mul_div_cancel_right₀ _ x_ne, mul_div_cancel_right₀ _ x_ne]
      exact eq_inv_of_mul_eq_one_left (by linear_combination -hw)
