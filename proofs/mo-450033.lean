import OMAStatements.S_mo_450033

namespace OMA.P_mo_450033

open OMA.S_mo_450033
open scoped Manifold ContDiff Topology

private noncomputable def bumpShift (x : ℝ) : ℝ :=
  x + expNegInvGlue (x - 1)

private lemma contDiff_bumpShift : ContDiff ℝ ∞ bumpShift := by
  unfold bumpShift
  exact contDiff_id.add (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const))

private lemma deriv_expNegInvGlue_nonneg (t : ℝ) :
    0 ≤ deriv expNegInvGlue t := by
  by_cases ht : t ≤ 0
  · by_cases ht0 : t < 0
    · have hev : expNegInvGlue =ᶠ[nhds t] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds ht0] with s hs
        exact expNegInvGlue.zero_of_nonpos (le_of_lt hs)
      rw [hev.deriv_eq, deriv_const]
    · have hteq : t = 0 := le_antisymm ht (not_lt.mp ht0)
      subst hteq
      -- At 0, expNegInvGlue is 0 on (-∞, 0] and ≥ 0 everywhere, so deriv at 0 is 0
      have hmin : IsLocalMin expNegInvGlue 0 := by
        filter_upwards with s
        rw [expNegInvGlue.zero_of_nonpos le_rfl]
        exact expNegInvGlue.nonneg s
      rw [hmin.deriv_eq_zero]
  · push Not at ht
    have hev : expNegInvGlue =ᶠ[nhds t] fun s => Real.exp (-s⁻¹) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      have hspos : (0 : ℝ) < s := hs
      simp [expNegInvGlue, not_le.mpr hspos]
    have hd : HasDerivAt (fun s => Real.exp (-s⁻¹)) (Real.exp (-t⁻¹) * (t ^ 2)⁻¹) t := by
      have h1 : HasDerivAt (fun s : ℝ => -s⁻¹) ((t ^ 2)⁻¹) t := by
        have := (hasDerivAt_inv (ne_of_gt ht)).neg
        exact this.congr_deriv (by ring)
      exact h1.exp
    rw [hev.deriv_eq, hd.deriv]
    positivity

private lemma deriv_bumpShift_ge_one (x : ℝ) : 1 ≤ deriv bumpShift x := by
  have hd1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have hd2 : HasDerivAt (fun t : ℝ => expNegInvGlue (t - 1))
      (deriv expNegInvGlue (x - 1)) x := by
    have hg : DifferentiableAt ℝ expNegInvGlue (x - 1) :=
      ((expNegInvGlue.contDiff (n := (1 : ℕ∞))).differentiable (by simp)).differentiableAt
    have hcomp := hg.hasDerivAt.comp x ((hasDerivAt_id x).sub_const 1)
    exact hcomp.congr_deriv (by ring)
  have hsum : HasDerivAt bumpShift (1 + deriv expNegInvGlue (x - 1)) x := hd1.add hd2
  rw [hsum.deriv]
  linarith [deriv_expNegInvGlue_nonneg (x - 1)]

private lemma strictMono_bumpShift : StrictMono bumpShift := by
  refine strictMono_of_deriv_pos fun x => ?_
  linarith [deriv_bumpShift_ge_one x]

private lemma surjective_bumpShift : Function.Surjective bumpShift := by
  have hcont : Continuous bumpShift := contDiff_bumpShift.continuous
  have htop : Filter.Tendsto bumpShift Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun x => ?_) Filter.tendsto_id
    dsimp only [bumpShift, id_eq]
    linarith [expNegInvGlue.nonneg (x - 1)]
  have hbot : Filter.Tendsto bumpShift Filter.atBot Filter.atBot := by
    have hev : bumpShift =ᶠ[Filter.atBot] id := by
      filter_upwards [Filter.eventually_le_atBot (1 : ℝ)] with x hx
      dsimp only [bumpShift, id_eq]
      rw [expNegInvGlue.zero_of_nonpos (by linarith), add_zero]
    exact Filter.tendsto_id.congr' hev.symm
  exact hcont.surjective htop hbot

theorem solution : type_of% @OMA.S_mo_450033.main := by
  intro hall
  let e : ℝ ≃ ℝ := Equiv.ofBijective bumpShift ⟨strictMono_bumpShift.injective, surjective_bumpShift⟩
  have he_toFun : (e : ℝ → ℝ) = bumpShift := rfl
  have hinv_contDiff : ContDiff ℝ ∞ (e.symm : ℝ → ℝ) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    set x := e.symm y
    have hfx : bumpShift x = y := e.apply_symm_apply y
    have hderiv_ne : deriv bumpShift x ≠ 0 := by linarith [deriv_bumpShift_ge_one x]
    let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.equivOfInverse
      (deriv bumpShift x • ContinuousLinearMap.id ℝ ℝ)
      ((deriv bumpShift x)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      (fun v => by simp only [FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]; field_simp [hderiv_ne])
      (fun v => by simp only [FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]; field_simp [hderiv_ne])
    have hstrict : HasStrictFDerivAt bumpShift (L : ℝ →L[ℝ] ℝ) x := by
      have hd := (contDiff_bumpShift.contDiffAt (x := x)).hasStrictFDerivAt (by simp)
      have h1 : fderiv ℝ bumpShift x = (L : ℝ →L[ℝ] ℝ) := by
        apply ContinuousLinearMap.ext
        intro v
        have hd' : HasDerivAt bumpShift (deriv bumpShift x) x :=
          (contDiff_bumpShift.differentiable (by simp)).differentiableAt.hasDerivAt
        rw [hd'.hasFDerivAt.fderiv]
        simp [L, smul_eq_mul, mul_comm]
      rwa [h1] at hd
    have hloc := (contDiff_bumpShift.contDiffAt (x := x)).to_localInverse hstrict.hasFDerivAt (by simp)
    have hloc_eq : (hstrict.localInverse bumpShift L x) =ᶠ[nhds y] e.symm := by
      have hev := hstrict.eventually_right_inverse
      rw [hfx] at hev
      filter_upwards [hev] with z hz
      exact e.injective (by
        change bumpShift (hstrict.localInverse bumpShift L x z) = e (e.symm z)
        rw [hz, e.apply_symm_apply])
    rw [hfx] at hloc
    exact hloc.congr_of_eventuallyEq hloc_eq.symm
  let f : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ :=
    { toEquiv := e
      contMDiff_toFun := contDiff_bumpShift.contMDiff
      contMDiff_invFun := hinv_contDiff.contMDiff }
  have hf0 : f 0 = 0 := by
    change bumpShift 0 = 0
    simp [bumpShift, expNegInvGlue.zero_of_nonpos]
  have hjet : ∀ n : ℕ,
      iteratedFDeriv ℝ n (writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (0 : ℝ) f)
        (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ) (0 : ℝ)) =
      iteratedFDeriv ℝ n (writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (0 : ℝ) id)
        (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ) (0 : ℝ)) := by
    intro n
    have hev : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (0 : ℝ) f =ᶠ[nhds (0 : ℝ)]
        writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (0 : ℝ) id := by
      filter_upwards [Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with x hx
      have hxlt : x < 1 := hx
      change bumpShift x = x
      simp only [bumpShift]
      rw [expNegInvGlue.zero_of_nonpos (by linarith), add_zero]
    have h0 : extChartAt 𝓘(ℝ, ℝ) (0 : ℝ) (0 : ℝ) = 0 := rfl
    rw [h0]
    exact (Filter.EventuallyEq.iteratedFDeriv ℝ hev n).eq_of_nhds
  have hfix := hall ℝ ℝ 0 f hf0 hjet 2
  have hf2 : f 2 = 2 + Real.exp (-1) := by
    change bumpShift 2 = 2 + Real.exp (-1)
    simp only [bumpShift]
    have h1 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [h1]
    simp [expNegInvGlue]
  rw [hf2] at hfix
  have hpos : 0 < Real.exp (-1) := Real.exp_pos _
  linarith

end OMA.P_mo_450033

theorem OMA.solution : type_of% @OMA.S_mo_450033.main :=
  OMA.P_mo_450033.solution
