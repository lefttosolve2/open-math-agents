import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2

/-!
Reduction `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R1` of step
`WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2`.

Modularity + cusp vanishing reduction for rapid decay at every rational cusp:
* `H1` (Modularity): the `L`-series `q`-expansion of `E` defines a holomorphic, weight-2
  slash-invariant form on some finite-index subgroup `Γ ≤ SL(2, ℤ)`.
* `H2` (Cusp vanishing): at every cusp `γ • ∞` (`γ ∈ SL(2, ℤ)`), the weight-2 slash transform
  of the `q`-expansion vanishes as `Im z → ∞`.

From `H1` and `H2` we assemble a `CuspForm Γ 2`, translate it to the cusp `r ∈ ℚ` via an element
`γ ∈ SL(2, ℤ)` with `γ • ∞ = r`, apply Mathlib's exponential decay at `∞` for cusp forms, and pull
back along `z ↦ γ⁻¹ • (r + i y)` to deduce rapid decay `O(y ^ N)` as `y → 0+`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R1

open Complex Filter Asymptotics Set Topology UpperHalfPlane ModularForm Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm Manifold Pointwise

private lemma exp_neg_div_isBigO_rpow (β : ℝ) (hβ : 0 < β) (N : ℕ) :
    (fun y : ℝ => y ^ (-2 : ℝ) * Real.exp (-β / y)) =O[𝓝[>] 0] fun y : ℝ => y ^ (N : ℝ) := by
  refine IsBigO.of_bound ((Nat.factorial (N + 2) : ℝ) / β ^ (N + 2)) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy0 : (0 : ℝ) < y := hy
  have hterm : (β / y) ^ (N + 2) / (Nat.factorial (N + 2) : ℝ) ≤ Real.exp (β / y) := by
    have hnonneg : 0 ≤ β / y := div_nonneg hβ.le hy0.le
    have hsum := Real.sum_le_exp_of_nonneg hnonneg (N + 3)
    have hle : (β / y) ^ (N + 2) / (Nat.factorial (N + 2) : ℝ) ≤
        ∑ k ∈ Finset.range (N + 3), (β / y) ^ k / (Nat.factorial k : ℝ) :=
      Finset.single_le_sum (f := fun k => (β / y) ^ k / (Nat.factorial k : ℝ))
        (fun k _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self (N + 2)))
    exact hle.trans hsum
  have hexp_pos : 0 < Real.exp (β / y) := Real.exp_pos _
  have hfac_pos : (0 : ℝ) < (Nat.factorial (N + 2) : ℝ) := by positivity
  have hpow_pos : 0 < (β / y) ^ (N + 2) := by positivity
  have hexp_bound : Real.exp (-β / y) ≤
      ((Nat.factorial (N + 2) : ℝ) / β ^ (N + 2)) * y ^ (N + 2) := by
    have h1 : Real.exp (-β / y) = (Real.exp (β / y))⁻¹ := by
      rw [← Real.exp_neg, neg_div]
    rw [h1]
    calc (Real.exp (β / y))⁻¹
        ≤ ((β / y) ^ (N + 2) / (Nat.factorial (N + 2) : ℝ))⁻¹ :=
          inv_anti₀ (div_pos hpow_pos hfac_pos) hterm
      _ = ((Nat.factorial (N + 2) : ℝ) / β ^ (N + 2)) * y ^ (N + 2) := by
          rw [div_pow, inv_div]
          field_simp
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc y ^ (-2 : ℝ) * Real.exp (-β / y)
      ≤ y ^ (-2 : ℝ) * (((Nat.factorial (N + 2) : ℝ) / β ^ (N + 2)) * y ^ (N + 2)) :=
        mul_le_mul_of_nonneg_left hexp_bound (by positivity)
    _ = ((Nat.factorial (N + 2) : ℝ) / β ^ (N + 2)) * (y ^ (-2 : ℝ) * y ^ ((N + 2 : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast]; ring
    _ = ((Nat.factorial (N + 2) : ℝ) / β ^ (N + 2)) * y ^ (N : ℝ) := by
        congr 1
        rw [← Real.rpow_add hy0]
        push_cast
        ring_nf

private lemma cusp_gamma_params (r : ℚ) :
    ∃ γ : SL(2, ℤ), (γ 1 0 : ℝ) ≠ 0 ∧ (γ 0 0 : ℝ) = (γ 1 0 : ℝ) * (r : ℝ) := by
  obtain ⟨γ, hγ⟩ := OnePoint.exists_mem_SL2 ℤ (r : OnePoint ℚ)
  refine ⟨γ, ?_⟩
  rw [OnePoint.smul_infty_eq_ite] at hγ
  split_ifs at hγ with hc
  · exact absurd hγ (OnePoint.infty_ne_coe r)
  · have hq : (γ 0 0 : ℚ) / (γ 1 0 : ℚ) = r := by
      simpa using OnePoint.coe_eq_coe.mp hγ
    have hc' : (γ 1 0 : ℚ) ≠ 0 := by simpa using hc
    have hmul : (γ 0 0 : ℚ) = (γ 1 0 : ℚ) * r := by
      rw [mul_comm]
      exact (div_eq_iff hc').mp hq
    refine ⟨?_, ?_⟩
    · exact_mod_cast hc'
    · exact_mod_cast hmul

private lemma denom_inv_cusp (γ : SL(2, ℤ)) (r y : ℝ) (hy : 0 < y)
    (hca : (γ 0 0 : ℝ) = (γ 1 0 : ℝ) * r) :
    denom (mapGL ℝ γ⁻¹) (⟨(r : ℂ) + Complex.I * y, by simp [hy]⟩ : ℍ) =
      -Complex.I * (γ 1 0 : ℝ) * y := by
  have h10' : (γ⁻¹ : SL(2, ℤ)) 1 0 = -(γ 1 0) := by
    change (γ⁻¹).1 1 0 = -(γ.1 1 0)
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    rfl
  have h11' : (γ⁻¹ : SL(2, ℤ)) 1 1 = γ 0 0 := by
    change (γ⁻¹).1 1 1 = γ.1 0 0
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    rfl
  have h10 : (mapGL ℝ γ⁻¹) 1 0 = -(γ 1 0 : ℝ) := by
    change ((γ⁻¹ : SL(2, ℤ)) 1 0 : ℝ) = -((γ 1 0 : ℤ) : ℝ)
    rw [h10', Int.cast_neg]
  have h11 : (mapGL ℝ γ⁻¹) 1 1 = (γ 0 0 : ℝ) := by
    change ((γ⁻¹ : SL(2, ℤ)) 1 1 : ℝ) = ((γ 0 0 : ℤ) : ℝ)
    rw [h11']
  have hcaC : ((γ 0 0 : ℤ) : ℂ) = ((γ 1 0 : ℤ) : ℂ) * (r : ℂ) := by
    have h := congrArg (Complex.ofReal) hca
    simpa using h
  rw [denom, UpperHalfPlane.coe_mk, h10, h11]
  push_cast
  rw [hcaC]
  ring

private lemma im_inv_smul_cusp (γ : SL(2, ℤ)) (r y : ℝ) (hy : 0 < y)
    (hca : (γ 0 0 : ℝ) = (γ 1 0 : ℝ) * r) :
    ((mapGL ℝ γ⁻¹ • (⟨(r : ℂ) + Complex.I * y, by simp [hy]⟩ : ℍ)) : ℍ).im =
      1 / ((γ 1 0 : ℝ) ^ 2 * y) := by
  rw [im_smul_eq_div_normSq, denom_inv_cusp γ r y hy hca]
  have hdet : |(mapGL ℝ γ⁻¹).det.val| = 1 := by simp
  have him : (⟨(r : ℂ) + Complex.I * y, by simp [hy]⟩ : ℍ).im = y := by simp
  rw [hdet, one_mul, him]
  have hns : Complex.normSq (-Complex.I * (γ 1 0 : ℝ) * y) = ((γ 1 0 : ℝ) * y) ^ 2 := by
    have hEq : -Complex.I * (γ 1 0 : ℝ) * (y : ℂ) = (((-((γ 1 0 : ℝ) * y) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hEq, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_I, mul_one]
    ring
  rw [hns]
  have hy0 : y ≠ 0 := hy.ne'
  field_simp

private lemma cusp_slash_eval {Γ : Subgroup (GL (Fin 2) ℝ)} (g : CuspForm Γ 2)
    (γ : SL(2, ℤ)) (r y : ℝ) (hy : 0 < y) (hca : (γ 0 0 : ℝ) = (γ 1 0 : ℝ) * r) :
    g ⟨(r : ℂ) + Complex.I * y, by simp [hy]⟩ =
      (CuspForm.translate g (mapGL ℝ γ))
        (mapGL ℝ γ⁻¹ • (⟨(r : ℂ) + Complex.I * y, by simp [hy]⟩ : ℍ)) *
        (-Complex.I * (γ 1 0 : ℝ) * y) ^ (-2 : ℤ) := by
  set z : ℍ := ⟨(r : ℂ) + Complex.I * y, by simp [hy]⟩
  set τ : ℍ := mapGL ℝ γ⁻¹ • z
  have hsmul : mapGL ℝ γ • τ = z := by
    simp only [τ, ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  have hcoc : denom (mapGL ℝ γ) τ * denom (mapGL ℝ γ⁻¹) z = 1 := by
    have h := denom_cocycle_σ (mapGL ℝ γ) (mapGL ℝ γ⁻¹) z
    rw [← map_mul, mul_inv_cancel, map_one, denom_one] at h
    have hσ : σ (mapGL ℝ γ⁻¹) (denom (mapGL ℝ γ) ↑τ) = denom (mapGL ℝ γ) ↑τ := by
      simp [σ]
    rw [hσ] at h
    exact h.symm
  have hden_eq : denom (mapGL ℝ γ) τ = (-Complex.I * (γ 1 0 : ℝ) * y)⁻¹ := by
    rw [← denom_inv_cusp γ r y hy hca]
    exact eq_inv_of_mul_eq_one_left hcoc
  have htrans : (CuspForm.translate g (mapGL ℝ γ)) τ =
      g z * (-Complex.I * (γ 1 0 : ℝ) * y) ^ (2 : ℤ) := by
    change (⇑g ∣[(2 : ℤ)] mapGL ℝ γ) τ = _
    rw [slash_apply, hsmul, hden_eq, zpow_neg, inv_zpow, inv_inv]
    simp [σ]
  rw [htrans, mul_assoc, ← zpow_add₀ (by
    have := denom_ne_zero (mapGL ℝ γ⁻¹) z
    rw [denom_inv_cusp γ r y hy hca] at this
    exact this)]
  simp

private lemma cusp_exponential_decay_of_cuspForm {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    (g : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) 2) (r : ℚ) (N : ℕ) :
    (fun y : ℝ => if hy : 0 < y then g ⟨(r : ℝ) + Complex.I * y, by simp [hy]⟩ else 0)
      =O[𝓝[>] 0] fun t : ℝ => t ^ (N : ℝ) := by
  obtain ⟨γ, hc0, hca⟩ := cusp_gamma_params r
  let g' : CuspForm (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • (Γ : Subgroup (GL (Fin 2) ℝ))) 2 :=
    CuspForm.translate g (mapGL ℝ γ)
  have hmap : ((mapGL ℚ γ)⁻¹.map (Rat.castHom ℝ)) = (mapGL ℝ γ)⁻¹ := by
    rw [map_inv]
    congr 1
    ext i j
    simp [mapGL, Matrix.GeneralLinearGroup.map]
  have : (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • (Γ : Subgroup (GL (Fin 2) ℝ))).IsArithmetic := by
    rw [← hmap]
    exact Subgroup.IsArithmetic.conj _ _
  obtain ⟨α, hα_pos, hα⟩ := CuspFormClass.exp_decay_atImInfty' g'
  let c : ℝ := (γ 1 0 : ℝ)
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc0
  have htend_im : Tendsto (fun y : ℝ => 1 / (c ^ 2 * y)) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun y : ℝ => c ^ 2 * y) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : ContinuousAt (fun y : ℝ => c ^ 2 * y) 0 := by fun_prop
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact mul_pos hc2 hy
    refine (tendsto_inv_nhdsGT_zero.comp h1).congr (fun y => ?_)
    simp [one_div]
  let τfn : ℝ → ℍ := fun y =>
    if hy : 0 < y then mapGL ℝ γ⁻¹ • ⟨(r : ℝ) + Complex.I * y, by simp [hy]⟩ else UpperHalfPlane.I
  have htend_τ : Tendsto τfn (𝓝[>] 0) atImInfty := by
    rw [atImInfty, tendsto_comap_iff]
    refine htend_im.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : 0 < y := hy
    dsimp only [Function.comp_apply, τfn]
    rw [dif_pos hy0]
    exact (im_inv_smul_cusp γ r y hy0 hca).symm
  have hcomp : (fun y : ℝ => g' (τfn y)) =O[𝓝[>] 0] fun y : ℝ => Real.exp (-(α / c ^ 2) / y) := by
    have h1 := hα.comp_tendsto htend_τ
    refine h1.congr' (EventuallyEq.rfl) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : 0 < y := hy
    dsimp only [Function.comp_apply, τfn]
    rw [dif_pos hy0, im_inv_smul_cusp γ r y hy0 hca]
    congr 1
    ring
  have hfactor : (fun y : ℝ => (-Complex.I * c * y) ^ (-2 : ℤ)) =O[𝓝[>] 0]
      fun y : ℝ => y ^ (-2 : ℝ) := by
    refine IsBigO.of_bound (c ^ 2)⁻¹ ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : 0 < y := hy
    rw [norm_zpow, norm_mul, norm_mul, norm_neg, norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hy0,
      Real.norm_of_nonneg (by positivity)]
    have hpow : ((|c| * y) ^ (-2 : ℤ)) = (c ^ 2)⁻¹ * y ^ (-2 : ℝ) := by
      rw [zpow_neg, zpow_two, show (|c| * y) * (|c| * y) = c ^ 2 * y ^ 2 by rw [← sq_abs c]; ring,
        mul_inv, show (y ^ (2 : ℕ))⁻¹ = y ^ (-2 : ℝ) by rw [Real.rpow_neg hy0.le]; norm_cast]
    rw [hpow]
  have hprod := hcomp.mul hfactor
  have hcongr : (fun y : ℝ => if hy : 0 < y then g ⟨(r : ℝ) + Complex.I * y, by simp [hy]⟩ else 0)
      =ᶠ[𝓝[>] 0] fun y : ℝ => g' (τfn y) * (-Complex.I * c * y) ^ (-2 : ℤ) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : 0 < y := hy
    dsimp only [τfn, g', c]
    rw [dif_pos hy0, dif_pos hy0]
    exact cusp_slash_eval g γ r y hy0 hca
  have hdecay := exp_neg_div_isBigO_rpow (α / c ^ 2) (div_pos hα_pos hc2) N
  refine (hprod.congr' hcongr.symm ?_).trans hdecay
  filter_upwards [self_mem_nhdsWithin] with y _
  exact mul_comm _ _

/-- H1: Modularity of `E` — the `q`-expansion of `E.LFunction` is a holomorphic, weight-2
slash-invariant form for some finite-index subgroup `Γ ≤ SL(2, ℤ)`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ Γ : Subgroup SL(2, ℤ), Γ.FiniteIndex ∧
      ∃ f : SlashInvariantForm (Γ : Subgroup (GL (Fin 2) ℝ)) 2,
        MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f ∧
          ∀ z : UpperHalfPlane, f z = ∑' n : ℕ, (E.LFunction n : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * n * (z : ℂ))

/-- H2: Cusp vanishing — at every cusp `γ • ∞` (`γ ∈ SL(2, ℤ)`), the weight-2 slash transform
of the `q`-expansion of `E.LFunction` vanishes as `Im z → ∞`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∀ γ : SL(2, ℤ), IsZeroAtImInfty
      ((fun z : UpperHalfPlane => ∑' n : ℕ, (E.LFunction n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * n * (z : ℂ))) ∣[(2 : ℤ)] γ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2.H2 := by
  intro h1 h2 E hE r _ _ N
  obtain ⟨Γ, hΓ, f, hholo, hfeq⟩ := @h1 E hE
  have : Γ.FiniteIndex := hΓ
  have hfun : (⇑f : ℍ → ℂ) = fun z : ℍ => ∑' n : ℕ, (E.LFunction n : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * n * (z : ℂ)) := funext hfeq
  let g : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) 2 :=
    { toSlashInvariantForm := f
      holo' := hholo
      zero_at_cusps' := fun {c} hc => by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
        intro γ _
        change IsZeroAtImInfty ((⇑f : ℍ → ℂ) ∣[(2 : ℤ)] γ)
        rw [hfun]
        exact @h2 E hE γ }
  have hg := cusp_exponential_decay_of_cuspForm g r N
  refine hg.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy0 : 0 < y := hy
  simp only [dif_pos hy0]
  exact hfeq ⟨(r : ℝ) + Complex.I * y, by simp [hy0]⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R1
