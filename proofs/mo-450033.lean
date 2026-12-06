import OMAStatements.S_mo_450033

/-!
# Counterexample to MathOverflow 450033 (Infinite jets of point-stabilizing diffeomorphisms)

Working on `E = ℝ`, `M = ℝ`, and basepoint `p = 0`, we take the smooth diffeomorphism
`g(x) = x + expNegInvGlue x`.
- `g 0 = 0`, while `g 1 = 1 + expNegInvGlue 1 ≠ 1`.
- Since `expNegInvGlue` is monotone, `g` is strictly monotone (`g z - g x ≥ z - x` for
  `z > x`), continuous, and tends to `±∞`, yielding a global bijection `gEquiv : ℝ ≃ ℝ`.
- Moreover `deriv g x ≥ 1 > 0` everywhere, so around each point the inverse function theorem gives
  local smoothness of `gEquiv.symm`, making `g` a smooth `Diffeomorph` of `ℝ`.
- Because `expNegInvGlue` vanishes identically on `Set.Iic 0`, which has `UniqueDiffOn` at
  `0`, every `iteratedFDeriv ℝ n expNegInvGlue 0` vanishes, so all finite-order jets of `g`
  at `0` coincide with those of `id`.
-/

namespace OMA.P_mo_450033

open OMA.S_mo_450033 Filter
open scoped Topology Manifold ContDiff

private noncomputable def bump : ℝ → ℝ := expNegInvGlue

private lemma bump_nonneg (x : ℝ) : 0 ≤ bump x := by
  dsimp [bump]
  by_cases hx : x ≤ 0
  · rw [expNegInvGlue.zero_of_nonpos hx]
  · exact (expNegInvGlue.pos_of_pos (not_le.mp hx)).le

private lemma monotone_bump : Monotone bump := by
  intro x y hxy
  dsimp [bump]
  by_cases hy : y ≤ 0
  · have hx : x ≤ 0 := le_trans hxy hy
    rw [expNegInvGlue.zero_of_nonpos hx, expNegInvGlue.zero_of_nonpos hy]
  · rw [not_le] at hy
    by_cases hx : x ≤ 0
    · rw [expNegInvGlue.zero_of_nonpos hx]
      exact (expNegInvGlue.pos_of_pos hy).le
    · rw [not_le] at hx
      change (if x ≤ 0 then (0 : ℝ) else Real.exp (-x⁻¹)) ≤
        (if y ≤ 0 then (0 : ℝ) else Real.exp (-y⁻¹))
      rw [if_neg (not_le.mpr hx), if_neg (not_le.mpr hy)]
      rw [Real.exp_le_exp, neg_le_neg_iff]
      exact inv_anti₀ hx hxy

private noncomputable def gFun (x : ℝ) : ℝ := x + bump x

private lemma contDiff_gFun : ContDiff ℝ ∞ gFun :=
  contDiff_id.add expNegInvGlue.contDiff

private lemma strictMono_gFun : StrictMono gFun := fun _ _ hxy =>
  add_lt_add_of_lt_of_le hxy (monotone_bump hxy.le)

private lemma gFun_tendsto_atTop : Tendsto gFun atTop atTop :=
  tendsto_atTop_mono (fun x => le_add_of_nonneg_right (bump_nonneg x)) tendsto_id

private lemma gFun_tendsto_atBot : Tendsto gFun atBot atBot := by
  refine Filter.Tendsto.congr' ?_ tendsto_id
  filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
  simp [gFun, bump, expNegInvGlue.zero_of_nonpos hx]

private lemma gFun_surjective : Function.Surjective gFun := by
  intro y
  have ha_ev : ∀ᶠ a in atBot, gFun a ≤ y := gFun_tendsto_atBot (eventually_le_atBot y)
  have hb_ev : ∀ᶠ b in atTop, y ≤ gFun b := gFun_tendsto_atTop (eventually_ge_atTop y)
  obtain ⟨a, ha⟩ := ha_ev.exists
  obtain ⟨b, hb⟩ := hb_ev.exists
  let a' := min a b
  let b' := max a b
  have hab : a' ≤ b' := min_le_max
  have ha' : gFun a' ≤ y := le_trans (strictMono_gFun.monotone (min_le_left a b)) ha
  have hb' : y ≤ gFun b' := le_trans hb (strictMono_gFun.monotone (le_max_right a b))
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab contDiff_gFun.continuous.continuousOn ⟨ha', hb'⟩
  exact ⟨x, hx⟩

private noncomputable def gEquiv : ℝ ≃ ℝ :=
  Equiv.ofBijective gFun ⟨strictMono_gFun.injective, gFun_surjective⟩

private lemma gEquiv_apply (x : ℝ) : gEquiv x = gFun x := rfl

private lemma deriv_gFun_ge_one (x : ℝ) : 1 ≤ deriv gFun x := by
  have hdiff : DifferentiableAt ℝ gFun x :=
    contDiff_gFun.contDiffAt.differentiableAt (by simp)
  have hslope : Tendsto (fun z => slope gFun x z) (𝓝[≠] x) (𝓝 (deriv gFun x)) :=
    hdiff.hasDerivAt.tendsto_slope
  have hge : ∀ᶠ z in 𝓝[≠] x, (1 : ℝ) ≤ slope gFun x z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hz with hzx | hxz
    · have hnum : gFun z - gFun x ≤ z - x := by
        dsimp [gFun]
        linarith [monotone_bump hzx.le]
      have hneg : z - x < 0 := sub_neg.mpr hzx
      exact (one_le_div_of_neg hneg).mpr hnum
    · have hnum : z - x ≤ gFun z - gFun x := by
        dsimp [gFun]
        linarith [monotone_bump hxz.le]
      have hpos : 0 < z - x := sub_pos.mpr hxz
      exact (one_le_div hpos).mpr hnum
  exact ge_of_tendsto hslope hge

private lemma contDiff_gEquiv_symm : ContDiff ℝ ∞ gEquiv.symm := by
  rw [contDiff_iff_contDiffAt]
  intro y
  let x := gEquiv.symm y
  have hxy : gFun x = y := gEquiv.apply_symm_apply y
  have hd_ge : 1 ≤ deriv gFun x := deriv_gFun_ge_one x
  have hd_ne : deriv gFun x ≠ 0 := by linarith
  let f' : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun v => deriv gFun x * v
      invFun := fun v => (deriv gFun x)⁻¹ * v
      left_inv := fun v => by simp [hd_ne]
      right_inv := fun v => by simp [hd_ne]
      map_add' := fun u v => mul_add _ _ _
      map_smul' := fun r v => by simp; ring
      continuous_toFun := continuous_const_mul _
      continuous_invFun := continuous_const_mul _ }
  have hstrict : HasStrictFDerivAt gFun (f' : ℝ →L[ℝ] ℝ) x := by
    have h1 := (contDiff_gFun.contDiffAt (x := x)).hasStrictFDerivAt (by simp)
    have h2 : fderiv ℝ gFun x = (f' : ℝ →L[ℝ] ℝ) := by
      ext
      simp [f']
    rwa [h2] at h1
  have hloc : ContDiffAt ℝ ∞ (hstrict.localInverse gFun f' x) y := by
    rw [← hxy]
    exact (contDiff_gFun.contDiffAt (x := x)).to_localInverse hstrict.hasFDerivAt (by simp)
  have hev : gEquiv.symm =ᶠ[𝓝 y] hstrict.localInverse gFun f' x := by
    have hinv := hstrict.eventually_right_inverse
    rw [hxy] at hinv
    filter_upwards [hinv] with z hz
    apply gEquiv.injective
    rw [gEquiv.apply_symm_apply, gEquiv_apply, hz]
  exact hloc.congr_of_eventuallyEq hev

private noncomputable def gDiffeo : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ where
  toEquiv := gEquiv
  contMDiff_toFun := contMDiff_iff_contDiff.mpr contDiff_gFun
  contMDiff_invFun := contMDiff_iff_contDiff.mpr contDiff_gEquiv_symm

private lemma iteratedFDeriv_bump_zero (n : ℕ) :
    iteratedFDeriv ℝ n bump 0 = 0 := by
  have hle : ((n : ℕ∞) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hcb : ContDiff ℝ n bump := expNegInvGlue.contDiff.of_le hle
  have hwithin : iteratedFDerivWithin ℝ n bump (Set.Iic 0) 0 = iteratedFDeriv ℝ n bump 0 :=
    iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Iic 0) hcb.contDiffAt
      (Set.mem_Iic.mpr le_rfl)
  rw [← hwithin]
  have hcongr : iteratedFDerivWithin ℝ n bump (Set.Iic 0) 0 =
      iteratedFDerivWithin ℝ n (fun _ => (0 : ℝ)) (Set.Iic 0) 0 := by
    exact (iteratedFDerivWithin_congr (fun z hz => expNegInvGlue.zero_of_nonpos (Set.mem_Iic.mp hz))
      (Set.mem_Iic.mpr le_rfl)) n
  rw [hcongr]
  simp

private theorem counterexample :
    ¬ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] (M : Type) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      (p : M) (f : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M M ∞), f p = p →
      (∀ n : ℕ, iteratedFDeriv ℝ n (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) p f)
          (extChartAt 𝓘(ℝ, E) p p) =
        iteratedFDeriv ℝ n (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) p id)
          (extChartAt 𝓘(ℝ, E) p p)) →
      ∀ q : M, f q = q := by
  intro hall
  have hfix0 : gDiffeo (0 : ℝ) = 0 := by
    change gFun 0 = 0
    simp [gFun, bump, expNegInvGlue.zero_of_nonpos le_rfl]
  have hjets : ∀ n : ℕ,
      iteratedFDeriv ℝ n (writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (0 : ℝ) gDiffeo)
          (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ) 0) =
        iteratedFDeriv ℝ n (writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (0 : ℝ) id)
          (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ) 0) := by
    intro n
    have hW_g : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (0 : ℝ) gDiffeo = gFun := rfl
    have hW_id : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (0 : ℝ) (id : ℝ → ℝ) = id := rfl
    have hpt : extChartAt 𝓘(ℝ, ℝ) (0 : ℝ) 0 = 0 := rfl
    rw [hW_g, hW_id, hpt]
    have hadd : iteratedFDeriv ℝ n gFun 0 =
        iteratedFDeriv ℝ n id 0 + iteratedFDeriv ℝ n bump 0 := by
      have hle : ((n : ℕ∞) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
      exact congrFun (iteratedFDeriv_add (contDiff_id.of_le hle) (expNegInvGlue.contDiff.of_le hle)) 0
    rw [hadd, iteratedFDeriv_bump_zero n, add_zero]
  have hq1 := hall ℝ ℝ 0 gDiffeo hfix0 hjets 1
  have h1 : gDiffeo (1 : ℝ) = 1 + expNegInvGlue 1 := rfl
  rw [h1] at hq1
  have hpos : 0 < expNegInvGlue 1 := expNegInvGlue.pos_of_pos one_pos
  linarith

end OMA.P_mo_450033

theorem OMA.solution : type_of% @OMA.S_mo_450033.main :=
  OMA.P_mo_450033.counterexample
