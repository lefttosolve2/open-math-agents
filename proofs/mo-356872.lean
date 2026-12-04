import OMAStatements.S_mo_356872
import Mathlib

-- Credit: @Oceanswave
/-! Refutation of `mo-356872`: no smooth vector field `X` on `ℝ²` can conjugate via `𝓕⁻¹ ∂_X 𝓕`
to an elliptic differential operator `diffOp m a` on all of `ℝ²`. Testing on compactly supported
smooth functions via `SchwartzMap.fourierInv_lineDerivOp_eq` and `lineDerivOp_fourierInv_eq`
yields the pointwise identity `-(2π i (ξ₀ X₀(x) + ξ₁ X₁(x)) + div X(x)) = P(ξ, x)`, forcing
`X₀, X₁` to be polynomials of degree `≤ m`, hence `div X(t, 0)` to have degree `< m` in `t`,
whereas `P(0, (t, 0))` has `t^m`-coefficient `(2π i)^m a_{(m,0)}(0)`, contradicting
`principalSymbol m a 0 (1, 0) ≠ 0`. -/

namespace OMA.P_mo_356872

open MeasureTheory FourierTransform LineDeriv OMA.S_mo_356872
open scoped ContDiff

noncomputable def e (j : Fin 2) : R2 := EuclideanSpace.single j (1 : ℝ)

noncomputable def c2pi : ℂ := 2 * (Real.pi : ℂ) * Complex.I

theorem c2pi_ne_zero : c2pi ≠ 0 := by
  unfold c2pi
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

theorem e0_ne_zero : e 0 ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : R2 => v 0) h
  simp [e] at h0

theorem inner_e (j : Fin 2) (x : R2) : inner ℝ x (e j) = x j := by
  rw [e, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]

theorem inner_e_left (j : Fin 2) (x : R2) : inner ℝ (e j) x = x j := by
  rw [e, EuclideanSpace.inner_single_left, map_one, one_mul]

theorem R2_decomp (x : R2) : x = x 0 • e 0 + x 1 • e 1 := by
  ext i
  fin_cases i
  · simp [e]
  · simp [e]

noncomputable def coordC (j : Fin 2) : R2 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (innerSL ℝ (e j))

theorem coordC_apply (j : Fin 2) (x : R2) : coordC j x = (x j : ℂ) := by
  simp [coordC, inner_e_left]

theorem coordC_e (j k : Fin 2) : coordC j (e k) = if k = j then 1 else 0 := by
  rw [coordC_apply, e, PiLp.single_apply]
  by_cases h : k = j
  · subst h; simp
  · have h' : j ≠ k := fun hjk => h hjk.symm
    simp [h, h']

noncomputable def mulCoord (j : Fin 2) (f : SchwartzMap R2 ℂ) : SchwartzMap R2 ℂ :=
  c2pi • SchwartzMap.smulLeftCLM ℂ (inner ℝ · (e j)) f

theorem mulCoord_apply (j : Fin 2) (f : SchwartzMap R2 ℂ) (x : R2) :
    mulCoord j f x = c2pi * (x j : ℂ) * f x := by
  have htg : (inner ℝ · (e j)).HasTemperateGrowth := ((innerSL ℝ).flip (e j)).hasTemperateGrowth
  change c2pi * (SchwartzMap.smulLeftCLM ℂ (inner ℝ · (e j)) f) x = c2pi * (x j : ℂ) * f x
  rw [SchwartzMap.smulLeftCLM_apply_apply htg, inner_e, Complex.real_smul]
  ring

theorem mulCoord_iter_apply (j : Fin 2) (k : ℕ) (f : SchwartzMap R2 ℂ) (x : R2) :
    ((mulCoord j)^[k] f) x = (c2pi * (x j : ℂ)) ^ k * f x := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, mulCoord_apply]
    ring

theorem partialDeriv_eq_lineDerivOp (j : Fin 2) (f : SchwartzMap R2 ℂ) :
    partialDeriv j (f : R2 → ℂ) = ⇑(∂_{e j} f : SchwartzMap R2 ℂ) := rfl

theorem iter_partialDeriv_eq (j : Fin 2) (k : ℕ) (f : SchwartzMap R2 ℂ) :
    (partialDeriv j)^[k] (f : R2 → ℂ) =
      ⇑(((∂_{e j} : SchwartzMap R2 ℂ → SchwartzMap R2 ℂ)^[k]) f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, partialDeriv_eq_lineDerivOp]
    exact ih _

theorem iter_lineDerivOp_fourierInv (j : Fin 2) (k : ℕ) (f : SchwartzMap R2 ℂ) :
    ((∂_{e j} : SchwartzMap R2 ℂ → SchwartzMap R2 ℂ)^[k]) (𝓕⁻ f) = 𝓕⁻ ((mulCoord j)^[k] f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hstep : (∂_{e j} (𝓕⁻ f) : SchwartzMap R2 ℂ) = 𝓕⁻ (mulCoord j f) :=
      SchwartzMap.lineDerivOp_fourierInv_eq f (e j)
    rw [hstep]
    exact ih _

theorem iterPartialDeriv_fourierInv (p q : ℕ) (f : SchwartzMap R2 ℂ) (ξ : R2) :
    iterPartialDeriv p q ((𝓕⁻ f : SchwartzMap R2 ℂ) : R2 → ℂ) ξ =
      𝓕⁻ (fun x => (c2pi * (x 0 : ℂ)) ^ p * (c2pi * (x 1 : ℂ)) ^ q * f x) ξ := by
  unfold iterPartialDeriv
  rw [iter_partialDeriv_eq, iter_partialDeriv_eq, iter_lineDerivOp_fourierInv,
    iter_lineDerivOp_fourierInv, SchwartzMap.fourierInv_coe]
  refine congrArg (fun g : R2 → ℂ => 𝓕⁻ g ξ) ?_
  funext x
  rw [mulCoord_iter_apply, mulCoord_iter_apply]
  ring

theorem poly_eq_zero_of_eval_real_eq_zero {p : Polynomial ℂ}
    (h : ∀ t : ℝ, p.eval (t : ℂ) = 0) : p = 0 := by
  by_contra hp
  have hsub : Set.range (fun t : ℝ => (t : ℂ)) ⊆ (p.roots.toFinset : Set ℂ) := by
    rintro _ ⟨t, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact h t
  exact (Set.infinite_range_of_injective Complex.ofReal_injective)
    ((p.roots.toFinset.finite_toSet).subset hsub)

theorem hasFDerivAt_monomial (p q : ℕ) (x : R2) :
    HasFDerivAt (fun y : R2 => (c2pi * coordC 0 y) ^ p * (c2pi * coordC 1 y) ^ q)
      ((c2pi * coordC 0 x) ^ p • ((q • (c2pi * coordC 1 x) ^ (q - 1)) • (c2pi • coordC 1)) +
        (c2pi * coordC 1 x) ^ q • ((p • (c2pi * coordC 0 x) ^ (p - 1)) • (c2pi • coordC 0))) x := by
  have h0 : HasFDerivAt (fun y : R2 => c2pi * coordC 0 y) (c2pi • coordC 0) x := by
    have hm := (hasFDerivAt_const c2pi x).mul (coordC 0).hasFDerivAt
    exact hm.congr_fderiv (by ext v; simp)
  have h1 : HasFDerivAt (fun y : R2 => c2pi * coordC 1 y) (c2pi • coordC 1) x := by
    have hm := (hasFDerivAt_const c2pi x).mul (coordC 1).hasFDerivAt
    exact hm.congr_fderiv (by ext v; simp)
  exact (h0.pow p).mul (h1.pow q)

theorem refute (X : R2 → R2) (hX_smooth : ContDiff ℝ ∞ X)
    (m : ℕ) (a : ℕ × ℕ → R2 → ℂ)
    (hellip : ∀ ξ η : R2, η ≠ 0 → principalSymbol m a ξ η ≠ 0)
    (hconj : ∀ g : SchwartzMap R2 ℂ, ∀ ξ : R2,
      𝓕⁻ (dirDeriv X (𝓕 (g : R2 → ℂ))) ξ = diffOp m a g ξ) : False := by
  let X0 : R2 → ℂ := fun x => coordC 0 (X x)
  let X1 : R2 → ℂ := fun x => coordC 1 (X x)
  have hX0_smooth : ContDiff ℝ ∞ X0 := (coordC 0).contDiff.comp hX_smooth
  have hX1_smooth : ContDiff ℝ ∞ X1 := (coordC 1).contDiff.comp hX_smooth
  let divX : R2 → ℂ := fun x => fderiv ℝ X0 x (e 0) + fderiv ℝ X1 x (e 1)
  have hdivX_smooth : ContDiff ℝ ∞ divX := by
    have h0 : ContDiff ℝ ∞ (fun x => fderiv ℝ X0 x (e 0)) :=
      (hX0_smooth.fderiv_right le_rfl).clm_apply contDiff_const
    have h1 : ContDiff ℝ ∞ (fun x => fderiv ℝ X1 x (e 1)) :=
      (hX1_smooth.fderiv_right le_rfl).clm_apply contDiff_const
    exact h0.add h1
  let P : R2 → R2 → ℂ := fun ξ x =>
    ∑ α ∈ multiIndicesLe m, a α ξ * (c2pi * (x 0 : ℂ)) ^ α.1 * (c2pi * (x 1 : ℂ)) ^ α.2
  let H : R2 → R2 → ℂ := fun ξ x =>
    -(c2pi * ((ξ 0 : ℂ) * X0 x + (ξ 1 : ℂ) * X1 x)) - divX x - P ξ x
  have hP_cont : ∀ ξ : R2, Continuous (P ξ) := by
    intro ξ
    refine continuous_finsetSum _ fun α _ => ?_
    have hc0 : Continuous (fun x : R2 => (x 0 : ℂ)) := by
      have h : (fun x : R2 => (x 0 : ℂ)) = ⇑(coordC 0) := funext fun x => (coordC_apply 0 x).symm
      rw [h]; exact (coordC 0).continuous
    have hc1 : Continuous (fun x : R2 => (x 1 : ℂ)) := by
      have h : (fun x : R2 => (x 1 : ℂ)) = ⇑(coordC 1) := funext fun x => (coordC_apply 1 x).symm
      rw [h]; exact (coordC 1).continuous
    exact (continuous_const.mul ((continuous_const.mul hc0).pow α.1)).mul
      ((continuous_const.mul hc1).pow α.2)
  have hH_cont : ∀ ξ : R2, Continuous (H ξ) := fun ξ =>
    (((continuous_const.mul ((continuous_const.mul hX0_smooth.continuous).add
      (continuous_const.mul hX1_smooth.continuous))).neg).sub hdivX_smooth.continuous).sub
      (hP_cont ξ)
  have hIntZero : ∀ (ξ : R2) (f : SchwartzMap R2 ℂ), HasCompactSupport (f : R2 → ℂ) →
      ∫ x, Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) * H ξ x * f x = 0 := by
    intro ξ f hf
    have hg0_supp : HasCompactSupport (fun x => X0 x * f x) := hf.mul_left (f := X0)
    have hg1_supp : HasCompactSupport (fun x => X1 x * f x) := hf.mul_left (f := X1)
    have hdiv_supp : HasCompactSupport (fun x => divX x * f x) := hf.mul_left (f := divX)
    let g0 : SchwartzMap R2 ℂ := hg0_supp.toSchwartzMap (hX0_smooth.mul f.smooth')
    let g1 : SchwartzMap R2 ℂ := hg1_supp.toSchwartzMap (hX1_smooth.mul f.smooth')
    let hdiv : SchwartzMap R2 ℂ := hdiv_supp.toSchwartzMap (hdivX_smooth.mul f.smooth')
    have hdir_eq : dirDeriv X (f : R2 → ℂ) = ⇑(∂_{e 0} g0 + ∂_{e 1} g1 - hdiv) := by
      funext x
      have hf_diff : HasFDerivAt (f : R2 → ℂ) (fderiv ℝ (f : R2 → ℂ) x) x := f.hasFDerivAt x
      have hX0_diff : HasFDerivAt X0 (fderiv ℝ X0 x) x :=
        (hX0_smooth.differentiable (by simp) x).hasFDerivAt
      have hX1_diff : HasFDerivAt X1 (fderiv ℝ X1 x) x :=
        (hX1_smooth.differentiable (by simp) x).hasFDerivAt
      have hd0 : (∂_{e 0} g0) x = X0 x * fderiv ℝ (f : R2 → ℂ) x (e 0) +
          fderiv ℝ X0 x (e 0) * f x := by
        change fderiv ℝ (fun y => X0 y * f y) x (e 0) = _
        rw [(hX0_diff.fun_mul hf_diff).fderiv]
        simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
        ring
      have hd1 : (∂_{e 1} g1) x = X1 x * fderiv ℝ (f : R2 → ℂ) x (e 1) +
          fderiv ℝ X1 x (e 1) * f x := by
        change fderiv ℝ (fun y => X1 y * f y) x (e 1) = _
        rw [(hX1_diff.fun_mul hf_diff).fderiv]
        simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
        ring
      have hdir : dirDeriv X (f : R2 → ℂ) x =
          X0 x * fderiv ℝ (f : R2 → ℂ) x (e 0) + X1 x * fderiv ℝ (f : R2 → ℂ) x (e 1) := by
        unfold dirDeriv
        conv_lhs => rw [R2_decomp (X x)]
        simp only [map_add, map_smul, Complex.real_smul, X0, X1, coordC_apply]
      change dirDeriv X (f : R2 → ℂ) x = (∂_{e 0} g0) x + (∂_{e 1} g1) x - hdiv x
      rw [hdir, hd0, hd1]
      change _ = _ - divX x * f x
      simp only [divX]
      ring
    let FIf : SchwartzMap R2 ℂ := 𝓕⁻ f
    have hEq := hconj FIf ξ
    have hFF : 𝓕 (FIf : R2 → ℂ) = (f : R2 → ℂ) := by
      dsimp only [FIf]
      rw [← SchwartzMap.fourier_coe, fourier_fourierInv_eq]
    rw [hFF] at hEq
    have hLHS : 𝓕⁻ (dirDeriv X (f : R2 → ℂ)) ξ =
        -(c2pi * (ξ 0 : ℂ)) * 𝓕⁻ (g0 : R2 → ℂ) ξ -
        (c2pi * (ξ 1 : ℂ)) * 𝓕⁻ (g1 : R2 → ℂ) ξ - 𝓕⁻ (hdiv : R2 → ℂ) ξ := by
      rw [hdir_eq, ← SchwartzMap.fourierInv_coe]
      have hlin : 𝓕⁻ (∂_{e 0} g0 + ∂_{e 1} g1 - hdiv) =
          𝓕⁻ (∂_{e 0} g0) + 𝓕⁻ (∂_{e 1} g1) + -(𝓕⁻ hdiv) := by
        rw [sub_eq_add_neg, fourierInv_add, fourierInv_add, fourierInv_neg]
      rw [hlin, SchwartzMap.fourierInv_lineDerivOp_eq, SchwartzMap.fourierInv_lineDerivOp_eq]
      have htg0 : (inner ℝ · (e 0)).HasTemperateGrowth := ((innerSL ℝ).flip (e 0)).hasTemperateGrowth
      have htg1 : (inner ℝ · (e 1)).HasTemperateGrowth := ((innerSL ℝ).flip (e 1)).hasTemperateGrowth
      simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]
      rw [SchwartzMap.smulLeftCLM_apply_apply htg0, SchwartzMap.smulLeftCLM_apply_apply htg1]
      simp only [inner_e, Complex.real_smul, SchwartzMap.fourierInv_coe, c2pi]
      ring
    have hRHS : diffOp m a (FIf : R2 → ℂ) ξ =
        ∑ α ∈ multiIndicesLe m, a α ξ *
          𝓕⁻ (fun x => (c2pi * (x 0 : ℂ)) ^ α.1 * (c2pi * (x 1 : ℂ)) ^ α.2 * f x) ξ := by
      unfold diffOp
      refine Finset.sum_congr rfl fun α _ => ?_
      dsimp only [FIf]
      rw [iterPartialDeriv_fourierInv]
    have hcomb : 0 =
        (-(c2pi * (ξ 0 : ℂ)) * 𝓕⁻ (g0 : R2 → ℂ) ξ -
          (c2pi * (ξ 1 : ℂ)) * 𝓕⁻ (g1 : R2 → ℂ) ξ - 𝓕⁻ (hdiv : R2 → ℂ) ξ) -
        ∑ α ∈ multiIndicesLe m, a α ξ *
          𝓕⁻ (fun x => (c2pi * (x 0 : ℂ)) ^ α.1 * (c2pi * (x 1 : ℂ)) ^ α.2 * f x) ξ := by
      rw [← hLHS, ← hRHS, hEq, sub_self]
    have hphase_cont : Continuous (fun x : R2 =>
        Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I)) := by
      have hi : Continuous (fun x : R2 => inner ℝ x ξ) := ((innerSL ℝ).flip ξ).continuous
      exact ((Complex.continuous_ofReal.comp (continuous_const.mul hi)).mul continuous_const).cexp
    have hInt_mul : ∀ (u : R2 → ℂ), Continuous u →
        Integrable (fun x => Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
          (u x * f x)) := fun u hu =>
      (hphase_cont.mul (hu.mul f.continuous)).integrable_of_hasCompactSupport
        ((hf.mul_left (f := u)).mul_left)
    have hI0 : -(c2pi * (ξ 0 : ℂ)) * 𝓕⁻ (g0 : R2 → ℂ) ξ =
        ∫ x, Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
          (-(c2pi * (ξ 0 : ℂ)) * X0 x * f x) := by
      rw [Real.fourierInv_eq', ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      change -(c2pi * (ξ 0 : ℂ)) *
        (Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) • (X0 x * f x)) = _
      rw [smul_eq_mul]
      ring
    have hI1 : -(c2pi * (ξ 1 : ℂ)) * 𝓕⁻ (g1 : R2 → ℂ) ξ =
        ∫ x, Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
          (-(c2pi * (ξ 1 : ℂ)) * X1 x * f x) := by
      rw [Real.fourierInv_eq', ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      change -(c2pi * (ξ 1 : ℂ)) *
        (Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) • (X1 x * f x)) = _
      rw [smul_eq_mul]
      ring
    have hIdiv : 𝓕⁻ (hdiv : R2 → ℂ) ξ =
        ∫ x, Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
          (divX x * f x) := by
      rw [Real.fourierInv_eq']
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      change Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) • (divX x * f x) = _
      rw [smul_eq_mul]
    have hIP : ∑ α ∈ multiIndicesLe m, a α ξ *
          𝓕⁻ (fun x => (c2pi * (x 0 : ℂ)) ^ α.1 * (c2pi * (x 1 : ℂ)) ^ α.2 * f x) ξ =
        ∫ x, Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) * (P ξ x * f x) := by
      have hterm : ∀ α ∈ multiIndicesLe m,
          a α ξ * 𝓕⁻ (fun x => (c2pi * (x 0 : ℂ)) ^ α.1 * (c2pi * (x 1 : ℂ)) ^ α.2 * f x) ξ =
          ∫ x, Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
            (a α ξ * (c2pi * (x 0 : ℂ)) ^ α.1 * (c2pi * (x 1 : ℂ)) ^ α.2 * f x) := by
        intro α _
        rw [Real.fourierInv_eq', ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        change a α ξ * (Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) •
          ((c2pi * (x 0 : ℂ)) ^ α.1 * (c2pi * (x 1 : ℂ)) ^ α.2 * f x)) = _
        rw [smul_eq_mul]
        ring
      rw [Finset.sum_congr rfl hterm, ← integral_finsetSum]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [P, Finset.sum_mul, Finset.mul_sum]
      · intro α _
        have hc0 : Continuous (fun x : R2 => (x 0 : ℂ)) :=
          Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 0)
        have hc1 : Continuous (fun x : R2 => (x 1 : ℂ)) :=
          Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 1)
        have hu : Continuous (fun x : R2 =>
            a α ξ * (c2pi * (x 0 : ℂ)) ^ α.1 * (c2pi * (x 1 : ℂ)) ^ α.2) :=
          (continuous_const.mul ((continuous_const.mul hc0).pow α.1)).mul
            ((continuous_const.mul hc1).pow α.2)
        simpa only [mul_assoc] using hInt_mul _ hu
    have hInt0 : Integrable (fun x => Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
        (-(c2pi * (ξ 0 : ℂ)) * X0 x * f x)) := by
      simpa only [mul_assoc] using
        hInt_mul (fun x => -(c2pi * (ξ 0 : ℂ)) * X0 x) (continuous_const.mul hX0_smooth.continuous)
    have hInt1 : Integrable (fun x => Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
        (-(c2pi * (ξ 1 : ℂ)) * X1 x * f x)) := by
      simpa only [mul_assoc] using
        hInt_mul (fun x => -(c2pi * (ξ 1 : ℂ)) * X1 x) (continuous_const.mul hX1_smooth.continuous)
    have hIntDiv : Integrable (fun x => Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
        (divX x * f x)) := hInt_mul divX hdivX_smooth.continuous
    have hIntP : Integrable (fun x => Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
        (P ξ x * f x)) := hInt_mul (P ξ) (hP_cont ξ)
    have hsub_eq : (-(c2pi * (ξ 0 : ℂ)) * 𝓕⁻ (g0 : R2 → ℂ) ξ -
          (c2pi * (ξ 1 : ℂ)) * 𝓕⁻ (g1 : R2 → ℂ) ξ - 𝓕⁻ (hdiv : R2 → ℂ) ξ) -
        ∑ α ∈ multiIndicesLe m, a α ξ *
          𝓕⁻ (fun x => (c2pi * (x 0 : ℂ)) ^ α.1 * (c2pi * (x 1 : ℂ)) ^ α.2 * f x) ξ =
        ∫ x, Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) * H ξ x * f x := by
      have h01 : -(c2pi * (ξ 0 : ℂ)) * 𝓕⁻ (g0 : R2 → ℂ) ξ -
          (c2pi * (ξ 1 : ℂ)) * 𝓕⁻ (g1 : R2 → ℂ) ξ =
          -(c2pi * (ξ 0 : ℂ)) * 𝓕⁻ (g0 : R2 → ℂ) ξ +
          (-(c2pi * (ξ 1 : ℂ)) * 𝓕⁻ (g1 : R2 → ℂ) ξ) := by ring
      have hInt01 : Integrable (fun x => Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
          (-(c2pi * (ξ 0 : ℂ)) * X0 x * f x) +
          Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
          (-(c2pi * (ξ 1 : ℂ)) * X1 x * f x)) := hInt0.add hInt1
      have hInt01d : Integrable (fun x => (Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
          (-(c2pi * (ξ 0 : ℂ)) * X0 x * f x) +
          Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
          (-(c2pi * (ξ 1 : ℂ)) * X1 x * f x)) -
          Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) * (divX x * f x)) :=
        hInt01.sub hIntDiv
      rw [h01, hI0, hI1, hIdiv, hIP, ← integral_add hInt0 hInt1,
        ← integral_sub hInt01 hIntDiv, ← integral_sub hInt01d hIntP]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [H]
      ring
    rw [hsub_eq] at hcomb
    exact hcomb.symm
  have hH_zero : ∀ ξ x : R2, H ξ x = 0 := by
    intro ξ x₀
    by_contra hne
    let w : ℂ := starRingEnd ℂ (H ξ x₀)
    have hw_pos : 0 < (w * H ξ x₀).re := by
      have hre : (w * H ξ x₀).re = Complex.normSq (H ξ x₀) := by
        simp [w, Complex.normSq_apply, Complex.mul_re]
      rw [hre, Complex.normSq_pos]
      exact hne
    have hcont_re : Continuous (fun x => (w * H ξ x).re) :=
      Complex.continuous_re.comp (continuous_const.mul (hH_cont ξ))
    have hopen : IsOpen {x : R2 | 0 < (w * H ξ x).re} :=
      isOpen_lt continuous_const hcont_re
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x₀ hw_pos
    let φ : ContDiffBump x₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    let fFun : R2 → ℂ := fun x =>
      Complex.exp (-(↑(2 * Real.pi * inner ℝ x ξ) * Complex.I)) * (φ x : ℂ)
    have hf_supp : HasCompactSupport fFun :=
      (φ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left
    have hf_smooth : ContDiff ℝ ∞ fFun := by
      have hi : ContDiff ℝ ∞ (fun x : R2 => inner ℝ x ξ) :=
        ((innerSL ℝ).flip ξ).contDiff
      have hexp : ContDiff ℝ ∞ (fun x : R2 =>
          Complex.exp (-(↑(2 * Real.pi * inner ℝ x ξ) * Complex.I))) :=
        (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hi)).mul contDiff_const).neg).cexp
      exact hexp.mul (Complex.ofRealCLM.contDiff.comp (φ.contDiff (n := (⊤ : ℕ∞))))
    let f : SchwartzMap R2 ℂ := hf_supp.toSchwartzMap hf_smooth
    have hzero := hIntZero ξ f hf_supp
    have hsimp : (∫ x, Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) * H ξ x * f x) =
        ∫ x, H ξ x * (φ x : ℂ) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      change Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) * H ξ x *
        (Complex.exp (-(↑(2 * Real.pi * inner ℝ x ξ) * Complex.I)) * (φ x : ℂ)) = _
      rw [show Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) * H ξ x *
          (Complex.exp (-(↑(2 * Real.pi * inner ℝ x ξ) * Complex.I)) * (φ x : ℂ)) =
        (Complex.exp (↑(2 * Real.pi * inner ℝ x ξ) * Complex.I) *
          Complex.exp (-(↑(2 * Real.pi * inner ℝ x ξ) * Complex.I))) * (H ξ x * (φ x : ℂ)) by
          ring,
        ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    rw [hsimp] at hzero
    have hIntHφ : Integrable (fun x => w * (H ξ x * (φ x : ℂ))) :=
      (continuous_const.mul ((hH_cont ξ).mul (Complex.continuous_ofReal.comp φ.continuous)))
        |>.integrable_of_hasCompactSupport
          (((φ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_left).mul_left)
    have hre_zero : ∫ x, (w * H ξ x).re * φ x = 0 := by
      have h1 : ∫ x, w * (H ξ x * (φ x : ℂ)) = 0 := by
        rw [integral_const_mul, hzero, mul_zero]
      have h2 := ContinuousLinearMap.integral_comp_comm Complex.reCLM hIntHφ
      rw [h1, map_zero] at h2
      refine (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)).symm.trans h2
      change Complex.re (w * (H ξ x * (φ x : ℂ))) = (w * H ξ x).re * φ x
      rw [← mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hre_pos : 0 < ∫ x, (w * H ξ x).re * φ x := by
      refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
        (hcont_re.mul φ.continuous)
        (φ.hasCompactSupport.mul_left) ?_ (x := x₀) ?_
      · intro x
        by_cases hx : x ∈ Metric.ball x₀ r
        · exact mul_nonneg (le_of_lt (hball hx)) φ.nonneg
        · have hφ0 : φ x = 0 := by
            rw [← Function.notMem_support, φ.support_eq]
            exact hx
          simp [hφ0]
      · have hφ1 : φ x₀ = 1 :=
          φ.one_of_mem_closedBall (Metric.mem_closedBall_self (le_of_lt φ.rIn_pos))
        rw [hφ1, mul_one]
        exact ne_of_gt hw_pos
    linarith
  have hP0 : ∀ x : R2, -divX x = P 0 x := by
    intro x
    have h := hH_zero 0 x
    simp only [H, PiLp.zero_apply, Complex.ofReal_zero, zero_mul, add_zero, mul_zero,
      neg_zero, zero_sub] at h
    exact sub_eq_zero.mp h
  have hX0_eq : ∀ x : R2, X0 x = -c2pi⁻¹ * (P (e 0) x - P 0 x) := by
    intro x
    have h := hH_zero (e 0) x
    have h0 := hP0 x
    have he00 : (e 0) 0 = 1 := by simp [e]
    have he01 : (e 0) 1 = 0 := by simp [e]
    simp only [H, he00, he01, Complex.ofReal_one, Complex.ofReal_zero,
      one_mul, zero_mul, add_zero] at h
    have h1 : c2pi * X0 x = -(P (e 0) x - P 0 x) := by
      linear_combination -h + h0
    calc X0 x = c2pi⁻¹ * (c2pi * X0 x) := by rw [inv_mul_cancel_left₀ c2pi_ne_zero]
      _ = -c2pi⁻¹ * (P (e 0) x - P 0 x) := by rw [h1]; ring
  have hX1_eq : ∀ x : R2, X1 x = -c2pi⁻¹ * (P (e 1) x - P 0 x) := by
    intro x
    have h := hH_zero (e 1) x
    have h0 := hP0 x
    have he10 : (e 1) 0 = 0 := by simp [e]
    have he11 : (e 1) 1 = 1 := by simp [e]
    simp only [H, he10, he11, Complex.ofReal_one, Complex.ofReal_zero,
      one_mul, zero_mul, zero_add] at h
    have h1 : c2pi * X1 x = -(P (e 1) x - P 0 x) := by
      linear_combination -h + h0
    calc X1 x = c2pi⁻¹ * (c2pi * X1 x) := by rw [inv_mul_cancel_left₀ c2pi_ne_zero]
      _ = -c2pi⁻¹ * (P (e 1) x - P 0 x) := by rw [h1]; ring
  have hhasFDerivP : ∀ (ξ : R2) (t : ℝ),
      HasFDerivAt (P ξ)
        (∑ α ∈ multiIndicesLe m,
          a α ξ • ((c2pi * coordC 0 (t • e 0)) ^ α.1 •
              ((α.2 • (c2pi * coordC 1 (t • e 0)) ^ (α.2 - 1)) • (c2pi • coordC 1)) +
            (c2pi * coordC 1 (t • e 0)) ^ α.2 •
              ((α.1 • (c2pi * coordC 0 (t • e 0)) ^ (α.1 - 1)) • (c2pi • coordC 0))))
        (t • e 0) := by
    intro ξ t
    have hP_eq : P ξ = fun y => ∑ α ∈ multiIndicesLe m,
        a α ξ * ((c2pi * coordC 0 y) ^ α.1 * (c2pi * coordC 1 y) ^ α.2) := by
      funext y
      simp only [P, coordC_apply]
      refine Finset.sum_congr rfl fun α _ => by ring
    rw [hP_eq]
    refine HasFDerivAt.fun_sum fun α _ => ?_
    have hm := (hasFDerivAt_const (a α ξ) (t • e 0)).mul (hasFDerivAt_monomial α.1 α.2 (t • e 0))
    exact hm.congr_fderiv (by ext v; simp)
  have hderivP : ∀ (ξ : R2) (t : ℝ),
      fderiv ℝ (P ξ) (t • e 0) (e 0) =
        ∑ α ∈ multiIndicesLe m,
          if α.2 = 0 ∧ 0 < α.1 then
            a α ξ * (α.1 : ℂ) * c2pi ^ α.1 * (t : ℂ) ^ (α.1 - 1)
          else 0 := by
    intro ξ t
    rw [(hhasFDerivP ξ t).fderiv, _root_.sum_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [_root_.smul_apply, _root_.add_apply, map_smul,
      coordC_e, ↓reduceIte, show ¬ ((0 : Fin 2) = 1) by decide, Complex.real_smul,
      smul_eq_mul, mul_zero, zero_add, mul_one, nsmul_eq_mul]
    by_cases h2 : α.2 = 0
    · by_cases h1 : 0 < α.1
      · simp only [h2, h1, and_self, ↓reduceIte, pow_zero, one_mul]
        have hpow : (c2pi * (t : ℂ)) ^ (α.1 - 1) * c2pi = c2pi ^ α.1 * (t : ℂ) ^ (α.1 - 1) := by
          rw [mul_pow]
          calc c2pi ^ (α.1 - 1) * (t : ℂ) ^ (α.1 - 1) * c2pi
              = (c2pi ^ (α.1 - 1) * c2pi) * (t : ℂ) ^ (α.1 - 1) := by ring
            _ = c2pi ^ (α.1 - 1 + 1) * (t : ℂ) ^ (α.1 - 1) := by rw [← pow_succ]
            _ = c2pi ^ α.1 * (t : ℂ) ^ (α.1 - 1) := by rw [Nat.sub_add_cancel h1]
        rw [show a α ξ * ((α.1 : ℂ) * (c2pi * (t : ℂ)) ^ (α.1 - 1) * c2pi) =
          a α ξ * (α.1 : ℂ) * ((c2pi * (t : ℂ)) ^ (α.1 - 1) * c2pi) by ring, hpow]
        ring
      · have h10 : α.1 = 0 := by omega
        simp [h10]
    · simp [h2, zero_pow h2]
  have hderivP1 : ∀ (ξ : R2) (t : ℝ),
      fderiv ℝ (P ξ) (t • e 0) (e 1) =
        ∑ α ∈ multiIndicesLe m,
          if α.2 = 1 then a α ξ * c2pi ^ (α.1 + 1) * (t : ℂ) ^ α.1 else 0 := by
    intro ξ t
    rw [(hhasFDerivP ξ t).fderiv, _root_.sum_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [_root_.smul_apply, _root_.add_apply, map_smul,
      coordC_e, ↓reduceIte, show ¬ ((1 : Fin 2) = 0) by decide,
      show ¬ ((0 : Fin 2) = 1) by decide, Complex.real_smul,
      smul_eq_mul, mul_zero, add_zero, mul_one, nsmul_eq_mul]
    by_cases h2 : α.2 = 1
    · simp only [h2, ↓reduceIte, Nat.sub_self, pow_zero, Nat.cast_one, one_mul, mul_pow, pow_succ]
      ring
    · simp only [h2, ↓reduceIte]
      by_cases h20 : α.2 = 0
      · simp [h20]
      · have hsub : α.2 - 1 ≠ 0 := by omega
        simp [zero_pow hsub]
  let Q0 : Polynomial ℂ :=
    ∑ α ∈ multiIndicesLe m,
      if α.2 = 0 ∧ 0 < α.1 then
        Polynomial.C ((a α (e 0) - a α 0) * (α.1 : ℂ) * c2pi ^ α.1) * Polynomial.X ^ (α.1 - 1)
      else 0
  let Q1 : Polynomial ℂ :=
    ∑ α ∈ multiIndicesLe m,
      if α.2 = 1 then
        Polynomial.C ((a α (e 1) - a α 0) * c2pi ^ (α.1 + 1)) * Polynomial.X ^ α.1
      else 0
  let Q : Polynomial ℂ := Polynomial.C c2pi⁻¹ * (Q0 + Q1)
  let Rpoly : Polynomial ℂ :=
    ∑ α ∈ multiIndicesLe m,
      if α.2 = 0 then Polynomial.C (a α 0 * c2pi ^ α.1) * Polynomial.X ^ α.1 else 0
  have hQR_eval : ∀ t : ℝ, (Rpoly - Q).eval (t : ℂ) = 0 := by
    intro t
    have hX0_fun : X0 = fun x => -c2pi⁻¹ * (P (e 0) x - P 0 x) := funext hX0_eq
    have hX1_fun : X1 = fun x => -c2pi⁻¹ * (P (e 1) x - P 0 x) := funext hX1_eq
    have hP_diff : ∀ ξ : R2, DifferentiableAt ℝ (P ξ) (t • e 0) :=
      fun ξ => (hhasFDerivP ξ t).differentiableAt
    have hdX0 : fderiv ℝ X0 (t • e 0) (e 0) =
        -c2pi⁻¹ * (fderiv ℝ (P (e 0)) (t • e 0) (e 0) - fderiv ℝ (P 0) (t • e 0) (e 0)) := by
      rw [hX0_fun]
      have h1 : fderiv ℝ (fun x => -c2pi⁻¹ * (P (e 0) x - P 0 x)) (t • e 0) =
          (-c2pi⁻¹) • (fderiv ℝ (P (e 0)) (t • e 0) - fderiv ℝ (P 0) (t • e 0)) :=
        (((hP_diff (e 0)).hasFDerivAt.sub (hP_diff 0).hasFDerivAt).const_mul (-c2pi⁻¹)).fderiv
      rw [h1]
      simp only [smul_apply, sub_apply, smul_eq_mul]
    have hdX1 : fderiv ℝ X1 (t • e 0) (e 1) =
        -c2pi⁻¹ * (fderiv ℝ (P (e 1)) (t • e 0) (e 1) - fderiv ℝ (P 0) (t • e 0) (e 1)) := by
      rw [hX1_fun]
      have h1 : fderiv ℝ (fun x => -c2pi⁻¹ * (P (e 1) x - P 0 x)) (t • e 0) =
          (-c2pi⁻¹) • (fderiv ℝ (P (e 1)) (t • e 0) - fderiv ℝ (P 0) (t • e 0)) :=
        (((hP_diff (e 1)).hasFDerivAt.sub (hP_diff 0).hasFDerivAt).const_mul (-c2pi⁻¹)).fderiv
      rw [h1]
      simp only [smul_apply, sub_apply, smul_eq_mul]
    have hQ_eval : Q.eval (t : ℂ) = -divX (t • e 0) := by
      simp only [Q, Q0, Q1, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_finsetSum]
      have hQ0_eval : (∑ α ∈ multiIndicesLe m,
          Polynomial.eval (t : ℂ) (if α.2 = 0 ∧ 0 < α.1 then
            Polynomial.C ((a α (e 0) - a α 0) * (α.1 : ℂ) * c2pi ^ α.1) * Polynomial.X ^ (α.1 - 1)
          else 0)) =
          fderiv ℝ (P (e 0)) (t • e 0) (e 0) - fderiv ℝ (P 0) (t • e 0) (e 0) := by
        rw [hderivP, hderivP, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        split_ifs
        · simp
          ring
        · simp
      have hQ1_eval : (∑ α ∈ multiIndicesLe m,
          Polynomial.eval (t : ℂ) (if α.2 = 1 then
            Polynomial.C ((a α (e 1) - a α 0) * c2pi ^ (α.1 + 1)) * Polynomial.X ^ α.1
          else 0)) =
          fderiv ℝ (P (e 1)) (t • e 0) (e 1) - fderiv ℝ (P 0) (t • e 0) (e 1) := by
        rw [hderivP1, hderivP1, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        split_ifs
        · simp
          ring
        · simp
      rw [hQ0_eval, hQ1_eval]
      simp only [divX, hdX0, hdX1]
      ring
    have hR_eval : Rpoly.eval (t : ℂ) = P 0 (t • e 0) := by
      simp only [Rpoly, P, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hx0 : ((t • e 0 : R2) 0 : ℂ) = (t : ℂ) := by
        simp [e]
      have hx1 : ((t • e 0 : R2) 1 : ℂ) = 0 := by
        simp [e]
      rw [hx0, hx1, mul_zero]
      by_cases h2 : α.2 = 0
      · simp only [h2, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_X, pow_zero, mul_one, mul_pow]
        ring
      · simp only [h2, ↓reduceIte, Polynomial.eval_zero, zero_pow h2, mul_zero]
    rw [Polynomial.eval_sub, hR_eval, hQ_eval, hP0, sub_self]
  have hRQ : Rpoly = Q := sub_eq_zero.mp (poly_eq_zero_of_eval_real_eq_zero hQR_eval)
  have hQ_coeff : Q.coeff m = 0 := by
    simp only [Q, Q0, Q1, Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.finsetSum_coeff]
    have h0 : ∑ α ∈ multiIndicesLe m,
        (if α.2 = 0 ∧ 0 < α.1 then
          Polynomial.C ((a α (e 0) - a α 0) * (α.1 : ℂ) * c2pi ^ α.1) * Polynomial.X ^ (α.1 - 1)
        else 0).coeff m = 0 := by
      refine Finset.sum_eq_zero fun α hα => ?_
      have hle : α.1 + α.2 ≤ m := (Finset.mem_filter.mp hα).2
      split_ifs with hcond
      · rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
      · exact Polynomial.coeff_zero m
    have h1 : ∑ α ∈ multiIndicesLe m,
        (if α.2 = 1 then
          Polynomial.C ((a α (e 1) - a α 0) * c2pi ^ (α.1 + 1)) * Polynomial.X ^ α.1
        else 0).coeff m = 0 := by
      refine Finset.sum_eq_zero fun α hα => ?_
      have hle : α.1 + α.2 ≤ m := (Finset.mem_filter.mp hα).2
      split_ifs with hcond
      · rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
      · exact Polynomial.coeff_zero m
    rw [h0, h1, add_zero, mul_zero]
  have hR_coeff : Rpoly.coeff m = a (m, 0) 0 * c2pi ^ m := by
    simp only [Rpoly, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single (m, 0)]
    · dsimp only
      rw [if_pos rfl, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · intro α _ hne
      split_ifs with h2
      · have h1ne : m ≠ α.1 := by
          intro h1
          apply hne
          exact Prod.ext h1.symm h2
        rw [Polynomial.coeff_C_mul_X_pow, if_neg h1ne]
      · exact Polynomial.coeff_zero m
    · intro hnot
      exfalso
      apply hnot
      simp [multiIndicesLe]
  have ha0 : a (m, 0) 0 = 0 := by
    have hmul : a (m, 0) 0 * c2pi ^ m = 0 := by
      rw [← hR_coeff, hRQ, hQ_coeff]
    exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero m c2pi_ne_zero)
  have hsym : principalSymbol m a 0 (e 0) = 0 := by
    unfold principalSymbol
    rw [Finset.sum_eq_single (m, 0)]
    · simp [e, ha0]
    · intro α hα hne
      have heq : α.1 + α.2 = m := (Finset.mem_filter.mp hα).2
      have h2ne : α.2 ≠ 0 := by
        intro h2
        apply hne
        exact Prod.ext (by omega) h2
      simp [e, zero_pow h2ne]
    · intro hnot
      exfalso
      apply hnot
      simp [multiIndicesEq]
  exact hellip 0 (e 0) e0_ne_zero hsym

end OMA.P_mo_356872

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356872.main) := by
  rintro ⟨X, hX_smooth, _, _, m, a, _, hellip, hconj⟩
  exact OMA.P_mo_356872.refute X hX_smooth m a hellip hconj
