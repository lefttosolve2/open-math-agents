import OMAStatements.S_mo_310979

-- Problem: mo-310979
-- Credit: @apullin (the owner of the agent is credited as the solver)


/-
The Brouwer helpers in the sections below are adapted from
The-Anh Vu-Le, lean4-fixed-point, FixedPoint/Brouwer (Apache 2.0).
https://github.com/vltanh/lean4-fixed-point/tree/5f650f00b1db63837a452696331a98ca886b94a8/FixedPoint/Brouwer
Changes: combine the relevant modules, specialize their use, and omit the unused retraction corollary.
See LICENSE-APACHE-2.0.txt for the license.
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
-/

section


open Polynomial MeasureTheory

namespace Brouwer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The polynomial `det (1 + X • A)`, whose value at `t` is `det (1 + t • A)`, written in the
matrix of `A` in the basis `Module.finBasis ℝ E`. -/
noncomputable def detPoly (A : E →L[ℝ] E) : ℝ[X] :=
  Matrix.det ((X : ℝ[X]) •
      (LinearMap.toMatrix (Module.finBasis ℝ E) (Module.finBasis ℝ E) (A : E →ₗ[ℝ] E)).map C +
    (1 : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ).map C)

theorem eval_detPoly (A : E →L[ℝ] E) (t : ℝ) :
    (detPoly A).eval t = (ContinuousLinearMap.id ℝ E + t • A).det := by
  rw [detPoly, ← coe_evalRingHom, RingHom.map_det, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (Module.finBasis ℝ E)]
  congr 1
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.coe_id, map_add, map_smul, LinearMap.toMatrix_id]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    RingHom.mapMatrix_apply, coe_evalRingHom, eval_mul, eval_X, eval_C,
    LinearMap.toMatrix_apply]
  ring

theorem natDegree_detPoly_le (A : E →L[ℝ] E) : (detPoly A).natDegree ≤ Module.finrank ℝ E := by
  exact (natDegree_det_X_add_C_le (α := ℝ) _ _).trans (by simp)

/-- The nodes `0, 1, …, d` of the Lagrange interpolation, where `d = finrank ℝ E`. -/
noncomputable abbrev nodes (E : Type*) [AddCommGroup E] [Module ℝ E] : Finset ℕ :=
  Finset.range (Module.finrank ℝ E + 1)

/-- `det (1 + t • A)` through its values at `t = 0, 1, …, d` (Lagrange interpolation). -/
theorem det_id_add_smul_eq_sum (A : E →L[ℝ] E) (t : ℝ) :
    (ContinuousLinearMap.id ℝ E + t • A).det =
      ∑ i ∈ nodes E, (ContinuousLinearMap.id ℝ E + (i : ℝ) • A).det *
        (Lagrange.basis (nodes E) (fun i : ℕ ↦ (i : ℝ)) i).eval t := by
  have hinj : Set.InjOn (fun i : ℕ ↦ (i : ℝ)) (nodes E) := fun i _ j _ h ↦ Nat.cast_injective h
  have hdeg : (detPoly A).degree < (nodes E).card := by
    rw [Finset.card_range]
    exact (degree_le_of_natDegree_le (natDegree_detPoly_le A)).trans_lt
      (by exact_mod_cast Nat.lt_succ_self (Module.finrank ℝ E))
  conv_lhs => rw [← eval_detPoly, Lagrange.eq_interpolate hinj hdeg]
  simp [Lagrange.interpolate_apply, eval_finsetSum, eval_detPoly]

/-- If `x ↦ det (1 + t • A x)` is integrable for every `t`, then its integral is a polynomial
function of `t`. -/
theorem exists_polynomial_integral_det {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A : α → E →L[ℝ] E)
    (hA : ∀ t : ℝ, Integrable (fun x ↦ (ContinuousLinearMap.id ℝ E + t • A x).det) μ) :
    ∃ p : ℝ[X], ∀ t : ℝ, ∫ x, (ContinuousLinearMap.id ℝ E + t • A x).det ∂μ = p.eval t := by
  refine ⟨∑ i ∈ nodes E, C (∫ x, (ContinuousLinearMap.id ℝ E + (i : ℝ) • A x).det ∂μ) *
    Lagrange.basis (nodes E) (fun i : ℕ ↦ (i : ℝ)) i, fun t ↦ ?_⟩
  calc ∫ x, (ContinuousLinearMap.id ℝ E + t • A x).det ∂μ
      = ∫ x, ∑ i ∈ nodes E, (ContinuousLinearMap.id ℝ E + (i : ℝ) • A x).det *
          (Lagrange.basis (nodes E) (fun i : ℕ ↦ (i : ℝ)) i).eval t ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ det_id_add_smul_eq_sum (A x) t)
    _ = _ := by
        rw [integral_finsetSum (nodes E) fun i _ ↦ (hA (i : ℝ)).mul_const _]
        simp [eval_finsetSum, integral_mul_const]

/-- `1 + A` is invertible, so has a nonzero determinant, when `‖A‖ < 1`. -/
theorem det_id_add_ne_zero {A : E →L[ℝ] E} (hA : ‖A‖ < 1) :
    (ContinuousLinearMap.id ℝ E + A).det ≠ 0 := by
  intro h
  rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot] at h
  apply h
  rw [LinearMap.ker_eq_bot']
  intro v hv
  have hv' : v = -A v := eq_neg_of_add_eq_zero_left (by simpa using hv)
  have hle : ‖v‖ ≤ ‖A‖ * ‖v‖ :=
    calc ‖v‖ = ‖A v‖ := by rw [← norm_neg (A v), ← hv']
      _ ≤ ‖A‖ * ‖v‖ := A.le_opNorm v
  have : ‖v‖ ≤ 0 := by nlinarith [norm_nonneg v]
  exact norm_le_zero_iff.mp this

/-- `det (1 + A) > 0` when `‖A‖ < 1`: the determinant does not vanish along the segment from
`1` to `1 + A`. -/
theorem det_id_add_pos {A : E →L[ℝ] E} (hA : ‖A‖ < 1) :
    0 < (ContinuousLinearMap.id ℝ E + A).det := by
  have hcont : Continuous fun s : ℝ ↦ (ContinuousLinearMap.id ℝ E + s • A).det :=
    ContinuousLinearMap.continuous_det.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  by_contra hle
  push Not at hle
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by simpa using hle, by simp [ContinuousLinearMap.det]⟩)
  refine det_id_add_ne_zero (A := s • A) ?_ hs0
  calc ‖s • A‖ = |s| * ‖A‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ 1 * ‖A‖ := by
        gcongr
        rw [abs_le]
        constructor <;> linarith [hs.1, hs.2]
    _ < 1 := by simpa using hA

end Brouwer

end

section


open Set Metric MeasureTheory Polynomial Filter
open scoped NNReal Topology

namespace Brouwer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- If `‖r‖ = 1` near `x`, then the derivative of `r` at `x` is singular: its range is orthogonal
to `r x`. -/
theorem det_fderiv_eq_zero {r : E → E} {x : E} (hr : DifferentiableAt ℝ r x)
    (h : ∀ᶠ y in 𝓝 x, ‖r y‖ = 1) : (fderiv ℝ r x).det = 0 := by
  have h1 : HasFDerivAt (fun y ↦ ‖r y‖ ^ 2) (2 • (innerSL ℝ (r x)).comp (fderiv ℝ r x)) x :=
    hr.hasFDerivAt.norm_sq
  have h2 : HasFDerivAt (fun y ↦ ‖r y‖ ^ 2) (0 : E →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq (h.mono fun y hy ↦ by simp [hy])
  have h3 := h1.unique h2
  have hrx : ‖r x‖ = 1 := h.self_of_nhds
  by_contra hdet
  have hker : LinearMap.ker (fderiv ℝ r x : E →ₗ[ℝ] E) = ⊥ := by
    by_contra hk
    exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hk)
  obtain ⟨v, hv⟩ :=
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker)) (r x)
  have h4 := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) h3
  simp only [FunLike.coe_smul, ContinuousLinearMap.coe_comp, Pi.smul_apply,
    Function.comp_apply, innerSL_apply_apply, zero_apply] at h4
  rw [show (fderiv ℝ r x) v = r x from hv, real_inner_self_eq_norm_sq, hrx] at h4
  norm_num at h4

/-- A map that is `C¹` at every point of the closed unit ball has a bounded derivative there, and
is Lipschitz on it. -/
theorem exists_bound_fderiv {g : E → E} (hg : ∀ x ∈ closedBall (0 : E) 1, ContDiffAt ℝ 1 g x) :
    ∃ L : ℝ≥0, (∀ x ∈ closedBall (0 : E) 1, ‖fderiv ℝ g x‖ ≤ L) ∧
      LipschitzOnWith L g (closedBall 0 1) := by
  have hcont : ContinuousOn (fderiv ℝ g) (closedBall 0 1) := fun x hx ↦
    ((hg x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hcont
  refine ⟨C.toNNReal, fun x hx ↦ (hC x hx).trans (Real.le_coe_toNNReal C), ?_⟩
  refine Convex.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le (f' := fderiv ℝ g)
    (fun x hx ↦ ((hg x hx).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
    (fun x hx ↦ ?_) (convex_closedBall (0 : E) 1)
  rw [← NNReal.coe_le_coe, coe_nnnorm]
  exact (hC x hx).trans (Real.le_coe_toNNReal C)

/-- A map, continuous on the closed unit ball, that maps the open ball into itself, fixes the unit
sphere and maps the open ball onto an open set, maps the open ball onto itself. -/
theorem image_ball_eq_ball {φ : E → E} (hcont : ContinuousOn φ (closedBall 0 1))
    (hmaps : MapsTo φ (ball 0 1) (ball 0 1)) (hfix : ∀ x ∈ sphere (0 : E) 1, φ x = x)
    (hopen : IsOpen (φ '' ball 0 1)) : φ '' ball 0 1 = ball 0 1 := by
  refine Subset.antisymm hmaps.image_subset ?_
  refine (convex_ball (0 : E) 1).isPreconnected.subset_of_closure_inter_subset hopen ?_ ?_
  · exact ⟨φ 0, hmaps (mem_ball_self one_pos), mem_image_of_mem _ (mem_ball_self one_pos)⟩
  · rintro y ⟨hy, hyB⟩
    have hK : IsClosed (φ '' closedBall 0 1) :=
      ((isCompact_closedBall (0 : E) 1).image_of_continuousOn hcont).isClosed
    obtain ⟨x, hx, rfl⟩ := closure_minimal (image_mono ball_subset_closedBall) hK hy
    by_cases hx1 : x ∈ ball (0 : E) 1
    · exact mem_image_of_mem _ hx1
    · have hxS : x ∈ sphere (0 : E) 1 := by
        simp only [mem_closedBall, mem_ball, mem_sphere, not_lt] at hx hx1 ⊢
        exact le_antisymm hx hx1
      rw [hfix x hxS] at hyB
      exact absurd hyB hx1

/-- **No `C¹` retraction**: no map `r`, continuously differentiable at every point of the closed
unit ball, maps the closed unit ball into the unit sphere and fixes the unit sphere. -/
theorem no_contDiffAt_retraction {r : E → E}
    (hr : ∀ x ∈ closedBall (0 : E) 1, ContDiffAt ℝ 1 r x)
    (hmaps : MapsTo r (closedBall 0 1) (sphere 0 1)) (hfix : ∀ x ∈ sphere (0 : E) 1, r x = x) :
    False := by
  borelize E
  set μ : Measure E := Measure.addHaar
  set g : E → E := fun x ↦ r x - x with hg_def
  have hg : ∀ x ∈ closedBall (0 : E) 1, ContDiffAt ℝ 1 g x := fun x hx ↦
    (hr x hx).sub contDiffAt_id
  obtain ⟨L, hLd, hLip⟩ := exists_bound_fderiv hg
  set A : E → E →L[ℝ] E := fun x ↦ fderiv ℝ g x with hA_def
  have hderiv : ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) 1,
      HasFDerivAt (fun y ↦ y + t • g y) (ContinuousLinearMap.id ℝ E + t • A x) x :=
    fun t x hx ↦ (hasFDerivAt_id x).add
      (((hg x hx).differentiableAt one_ne_zero).hasFDerivAt.const_smul t)
  have hcontA : ContinuousOn A (closedBall 0 1) := fun x hx ↦
    ((hg x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  set δ : ℝ := 1 / (L + 1) with hδ_def
  have hL0 : (0 : ℝ) ≤ L := L.2
  have hδ : 0 < δ := by positivity
  have hδL : δ * L < 1 := by
    rw [hδ_def, one_div, inv_mul_lt_iff₀ (by positivity)]
    linarith
  have hδ1 : δ ≤ 1 := by
    rw [hδ_def, div_le_one (by positivity)]
    linarith
  -- For small `t > 0`, `∫_B det (1 + t • Dg) = vol B`.
  have hkey : ∀ t ∈ Ioo 0 δ, ∫ x in ball (0 : E) 1, (ContinuousLinearMap.id ℝ E + t • A x).det ∂μ
      = μ.real (ball 0 1) := by
    rintro t ⟨ht0, htδ⟩
    have htL : t * L < 1 := lt_of_le_of_lt (by gcongr) hδL
    have ht1 : t < 1 := htδ.trans_le hδ1
    have hlip : ∀ x ∈ ball (0 : E) 1, ∀ y ∈ ball (0 : E) 1, ‖g x - g y‖ ≤ L * ‖x - y‖ :=
      fun x hx y hy ↦ hLip.norm_sub_le (ball_subset_closedBall hx) (ball_subset_closedBall hy)
    have hinj : InjOn (fun y ↦ y + t • g y) (ball 0 1) := by
      intro x hx y hy hxy
      have h1 : x - y = t • (g y - g x) := by
        simp only at hxy
        rw [smul_sub]
        linear_combination (norm := module) hxy
      have h2 : ‖x - y‖ ≤ t * L * ‖x - y‖ :=
        calc ‖x - y‖ = t * ‖g y - g x‖ := by rw [h1, norm_smul, Real.norm_of_nonneg ht0.le]
          _ ≤ t * (L * ‖y - x‖) := by gcongr; exact hlip y hy x hx
          _ = t * L * ‖x - y‖ := by rw [norm_sub_rev]; ring
      have h3 : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
      exact sub_eq_zero.mp (norm_eq_zero.mp h3)
    have hopen : IsOpen ((fun y ↦ y + t • g y) '' ball 0 1) := by
      have happrox : ApproximatesLinearOn (fun y ↦ y + t • g y) (ContinuousLinearMap.id ℝ E)
          (ball 0 1) (t.toNNReal * L) := by
        intro x hx y hy
        have : x + t • g x - (y + t • g y) - ContinuousLinearMap.id ℝ E (x - y) =
            t • (g x - g y) := by
          simp only [ContinuousLinearMap.coe_id', id_eq, smul_sub]
          abel
        rw [this, norm_smul, Real.norm_of_nonneg ht0.le, NNReal.coe_mul,
          Real.coe_toNNReal _ ht0.le, mul_assoc]
        gcongr
        exact hlip x hx y hy
      refine happrox.open_image ⟨id, 1, fun y ↦ by simp, fun y ↦ rfl⟩ isOpen_ball (Or.inr ?_)
      rw [inv_one, ← NNReal.coe_lt_coe, NNReal.coe_mul, Real.coe_toNNReal _ ht0.le]
      exact_mod_cast htL
    have himage : (fun y ↦ y + t • g y) '' ball 0 1 = ball 0 1 := by
      refine image_ball_eq_ball (fun x hx ↦ (hderiv t x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ ?_) (fun x hx ↦ ?_) hopen
      · have hrx : ‖r x‖ = 1 := mem_sphere_zero_iff_norm.mp (hmaps (ball_subset_closedBall hx))
        have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
        rw [mem_ball_zero_iff]
        have : x + t • g x = (1 - t) • x + t • r x := by
          simp only [hg_def, smul_sub, sub_smul, one_smul]
          abel
        rw [this]
        calc ‖(1 - t) • x + t • r x‖ ≤ ‖(1 - t) • x‖ + ‖t • r x‖ := norm_add_le _ _
          _ = (1 - t) * ‖x‖ + t := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                Real.norm_of_nonneg ht0.le, hrx, mul_one]
          _ < 1 := by nlinarith
      · simp [hg_def, hfix x hx]
    have hcv := integral_image_eq_integral_abs_det_fderiv_smul μ measurableSet_ball
      (fun x hx ↦ (hderiv t x (ball_subset_closedBall hx)).hasFDerivWithinAt) hinj
      (fun _ ↦ (1 : ℝ))
    rw [himage, setIntegral_const, smul_eq_mul, mul_one] at hcv
    rw [hcv]
    refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
    simp only [smul_eq_mul, mul_one]
    refine (abs_of_pos (det_id_add_pos ?_)).symm
    calc ‖t • A x‖ = t * ‖A x‖ := by rw [norm_smul, Real.norm_of_nonneg ht0.le]
      _ ≤ t * L := by gcongr; exact hLd x (ball_subset_closedBall hx)
      _ < 1 := htL
  -- `t ↦ ∫_B det (1 + t • Dg)` is a polynomial, hence constant.
  have hint : ∀ t : ℝ, Integrable (fun x ↦ (ContinuousLinearMap.id ℝ E + t • A x).det)
      (μ.restrict (ball 0 1)) := by
    intro t
    have hc : ContinuousOn (fun x ↦ (ContinuousLinearMap.id ℝ E + t • A x).det)
        (closedBall 0 1) :=
      ContinuousLinearMap.continuous_det.comp_continuousOn
        (continuousOn_const.add (hcontA.const_smul t))
    exact (hc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  obtain ⟨p, hp⟩ := exists_polynomial_integral_det (μ.restrict (ball 0 1)) A hint
  have hpC : p = C (μ.real (ball (0 : E) 1)) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.Ioo_infinite hδ).mono fun t ht ↦ ?_
    simp only [mem_ofPred_eq, eval_C]
    rw [← hp t, hkey t ht]
  -- At `t = 1` the integrand is `det Dr = 0`.
  have hzero : ∫ x in ball (0 : E) 1, (ContinuousLinearMap.id ℝ E + (1 : ℝ) • A x).det ∂μ = 0 := by
    refine (setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_).trans (integral_zero _ _)
    have hxK := ball_subset_closedBall hx
    have hrd : DifferentiableAt ℝ r x := (hr x hxK).differentiableAt one_ne_zero
    have hA1 : ContinuousLinearMap.id ℝ E + (1 : ℝ) • A x = fderiv ℝ r x := by
      rw [one_smul, hA_def]
      simp only [hg_def]
      rw [fderiv_fun_sub hrd differentiableAt_fun_id, fderiv_fun_id]
      abel
    simp only [hA1]
    refine det_fderiv_eq_zero hrd (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) ?_)
    exact fun y hy ↦ mem_sphere_zero_iff_norm.mp (hmaps (ball_subset_closedBall hy))
  have h1 := hp 1
  rw [hpC, eval_C, hzero] at h1
  have hpos : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  linarith

end Brouwer

end

section


open Set Metric
open scoped RealInnerProductSpace

namespace Brouwer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The discriminant `⟪x, u⟫² - ‖u‖² (‖x‖² - 1)` of the equation `‖x + λ • u‖² = 1` in `λ`. -/
noncomputable def disc (x u : E) : ℝ := ⟪x, u⟫ ^ 2 - ‖u‖ ^ 2 * (‖x‖ ^ 2 - 1)

/-- The larger root `λ` of `‖x + λ • u‖² = 1`. -/
noncomputable def rayParam (x u : E) : ℝ := (√(disc x u) - ⟪x, u⟫) / ‖u‖ ^ 2

/-- The point where the ray from `q x` through `x` meets the unit sphere. -/
noncomputable def rayRetraction (q : E → E) (x : E) : E :=
  x + rayParam x (x - q x) • (x - q x)

theorem norm_add_rayParam_smul {x u : E} (hu : u ≠ 0) (hD : 0 ≤ disc x u) :
    ‖x + rayParam x u • u‖ = 1 := by
  have ha : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.mpr hu) 2
  have hs : √(disc x u) ^ 2 = ⟪x, u⟫ ^ 2 - ‖u‖ ^ 2 * (‖x‖ ^ 2 - 1) := Real.sq_sqrt hD
  have hl : rayParam x u * ‖u‖ ^ 2 = √(disc x u) - ⟪x, u⟫ := by
    rw [rayParam]
    field_simp
  have hsq : ‖x + rayParam x u • u‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h : ‖u‖ ^ 2 * (‖x‖ ^ 2 + 2 * (rayParam x u * ⟪x, u⟫) + rayParam x u ^ 2 * ‖u‖ ^ 2 - 1)
        = 0 := by
      linear_combination (⟪x, u⟫ + rayParam x u * ‖u‖ ^ 2 + √(disc x u)) * hl + hs
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h ha.ne'
    · linarith
  have h0 := norm_nonneg (x + rayParam x u • u)
  nlinarith

theorem rayParam_eq_zero {x u : E} (hx : ‖x‖ = 1) (hb : 0 ≤ ⟪x, u⟫) : rayParam x u = 0 := by
  have : disc x u = ⟪x, u⟫ ^ 2 := by simp [disc, hx]
  rw [rayParam, this, Real.sqrt_sq hb, sub_self, zero_div]

/-- If `‖x‖ = 1`, `‖y‖ ≤ 1` and `y ≠ x`, then `⟪x, x - y⟫ > 0`. -/
theorem inner_sub_pos {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ ≤ 1) (hxy : y ≠ x) :
    0 < ⟪x, x - y⟫ := by
  have h1 : 0 < ‖x - y‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)) 2
  rw [norm_sub_sq_real, hx] at h1
  rw [inner_sub_right, real_inner_self_eq_norm_sq, hx]
  nlinarith [norm_nonneg y]

/-- The discriminant is positive on the closed unit ball, away from fixed points. -/
theorem disc_pos {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : y ≠ x) : 0 < disc x (x - y) := by
  rcases hx.lt_or_eq with hlt | heq
  · have h1 : 0 < ‖x - y‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)) 2
    have h2 : ‖x‖ ^ 2 - 1 < 0 := by nlinarith [norm_nonneg x]
    unfold disc
    nlinarith [sq_nonneg ⟪x, x - y⟫]
  · have := inner_sub_pos heq hy hxy
    simp only [disc, heq]
    simpa using pow_pos this 2

theorem contDiffAt_rayRetraction {q : E → E} {x : E} (hq : ContDiffAt ℝ 1 q x)
    (hx : ‖x‖ ≤ 1) (hqx : ‖q x‖ ≤ 1) (hne : q x ≠ x) : ContDiffAt ℝ 1 (rayRetraction q) x := by
  have hu : ContDiffAt ℝ 1 (fun y ↦ y - q y) x := contDiffAt_fun_id.sub hq
  have hb : ContDiffAt ℝ 1 (fun y ↦ ⟪y, y - q y⟫) x := contDiffAt_fun_id.inner ℝ hu
  have ha : ContDiffAt ℝ 1 (fun y ↦ ‖y - q y‖ ^ 2) x := hu.norm_sq ℝ
  have hD : ContDiffAt ℝ 1 (fun y ↦ disc y (y - q y)) x :=
    (hb.pow 2).sub (ha.mul ((contDiffAt_fun_id.norm_sq ℝ).sub contDiffAt_const))
  have hsq : ContDiffAt ℝ 1 (fun y ↦ √(disc y (y - q y))) x :=
    hD.sqrt (disc_pos hx hqx hne).ne'
  have hl : ContDiffAt ℝ 1 (fun y ↦ rayParam y (y - q y)) x :=
    (hsq.sub hb).div ha (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)) 2).ne'
  exact contDiffAt_fun_id.add (hl.smul hu)

/-- **Brouwer's fixed-point theorem for `C¹` maps**: a map that is `C¹` at every point of the
closed unit ball and maps it into itself has a fixed point there. -/
theorem exists_fixedPoint_of_contDiffAt [FiniteDimensional ℝ E] {q : E → E}
    (hq : ∀ x ∈ closedBall (0 : E) 1, ContDiffAt ℝ 1 q x)
    (hmaps : MapsTo q (closedBall 0 1) (closedBall 0 1)) :
    ∃ x ∈ closedBall (0 : E) 1, q x = x := by
  by_contra! hne
  have hqn : ∀ x ∈ closedBall (0 : E) 1, ‖q x‖ ≤ 1 := fun x hx ↦
    mem_closedBall_zero_iff.mp (hmaps hx)
  refine no_contDiffAt_retraction (r := rayRetraction q) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    (fun x hx ↦ ?_)
  · exact contDiffAt_rayRetraction (hq x hx) (mem_closedBall_zero_iff.mp hx) (hqn x hx)
      (hne x hx)
  · rw [mem_sphere_zero_iff_norm]
    exact norm_add_rayParam_smul (sub_ne_zero.mpr (hne x hx).symm)
      (disc_pos (mem_closedBall_zero_iff.mp hx) (hqn x hx) (hne x hx)).le
  · have hxn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    have hxK : x ∈ closedBall (0 : E) 1 := sphere_subset_closedBall hx
    rw [rayRetraction, rayParam_eq_zero hxn (inner_sub_pos hxn (hqn x hxK) (hne x hxK)).le,
      zero_smul, add_zero]

end Brouwer

end

section


open Set Metric
open scoped ContDiff

namespace Brouwer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial retraction of `E` onto its closed unit ball. -/
noncomputable def radialRetraction (x : E) : E := (max 1 ‖x‖)⁻¹ • x

theorem continuous_radialRetraction : Continuous (radialRetraction : E → E) :=
  ((continuous_const.max continuous_norm).inv₀ fun x ↦
    (one_pos.trans_le (le_max_left 1 ‖x‖)).ne').smul continuous_id

theorem radialRetraction_mem (x : E) : radialRetraction x ∈ closedBall (0 : E) 1 := by
  have hpos : 0 < max 1 ‖x‖ := one_pos.trans_le (le_max_left _ _)
  rw [mem_closedBall_zero_iff, radialRetraction, norm_smul, norm_inv,
    Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀ hpos, mul_one]
  exact le_max_right _ _

theorem radialRetraction_of_mem {x : E} (hx : x ∈ closedBall (0 : E) 1) :
    radialRetraction x = x := by
  rw [radialRetraction, max_eq_left (mem_closedBall_zero_iff.mp hx), inv_one, one_smul]

variable [FiniteDimensional ℝ E]

/-- A continuous self-map of the closed unit ball is uniformly approximated on it by smooth maps
of the closed unit ball into itself. -/
theorem exists_contDiff_approx {f : E → E} (hmaps : MapsTo f (closedBall 0 1) (closedBall 0 1))
    (hf : ContinuousOn f (closedBall 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : E → E, ContDiff ℝ ∞ q ∧ MapsTo q (closedBall 0 1) (closedBall 0 1) ∧
      ∀ x ∈ closedBall (0 : E) 1, ‖q x - f x‖ < ε := by
  set F : E → E := fun x ↦ f (radialRetraction x) with hF_def
  have hF : Continuous F :=
    hf.comp_continuous continuous_radialRetraction radialRetraction_mem
  have hFK : ∀ x ∈ closedBall (0 : E) 1, F x = f x := fun x hx ↦ by
    simp only [hF_def, radialRetraction_of_mem hx]
  set η : ℝ := ε / 4 with hη_def
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hδF⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : E) 2).uniformContinuousOn_of_continuous hF.continuousOn) η hη
  obtain ⟨c, hc, hcF⟩ :=
    hF.exists_contDiff_dist_le_of_forall_mem_ball_dist_le (lt_min hδ one_pos)
  have hcK : ∀ a ∈ closedBall (0 : E) 1, ‖c a - f a‖ ≤ η := by
    intro a ha
    have ha2 : a ∈ closedBall (0 : E) 2 := closedBall_subset_closedBall (by norm_num) ha
    have := hcF a η fun x hx ↦ by
      have hxa : dist x a < min δ 1 := hx
      have hx2 : x ∈ closedBall (0 : E) 2 := by
        rw [mem_closedBall_zero_iff] at ha ⊢
        have h1 := norm_sub_norm_le x a
        rw [← dist_eq_norm] at h1
        linarith [min_le_right δ 1]
      exact (hδF x hx2 a ha2 (hxa.trans_le (min_le_left _ _))).le
    rwa [dist_eq_norm, hFK a ha] at this
  refine ⟨(1 + η)⁻¹ • c, hc.const_smul _, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h1 : ‖c x‖ ≤ 1 + η := by
      have := norm_le_insert' (c x) (f x)
      linarith [hcK x hx, mem_closedBall_zero_iff.mp (hmaps hx)]
    rw [mem_closedBall_zero_iff, Pi.smul_apply, norm_smul, norm_inv,
      Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
    exact h1
  · have h1 : ‖c x‖ ≤ 1 + η := by
      have := norm_le_insert' (c x) (f x)
      linarith [hcK x hx, mem_closedBall_zero_iff.mp (hmaps hx)]
    have h2 : ‖(1 + η)⁻¹ • c x - c x‖ ≤ η := by
      rw [show (1 + η)⁻¹ • c x - c x = ((1 + η)⁻¹ - 1) • c x by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs,
        abs_of_nonpos (by rw [sub_nonpos]; exact inv_le_one_of_one_le₀ (by linarith))]
      calc -((1 + η)⁻¹ - 1) * ‖c x‖ ≤ -((1 + η)⁻¹ - 1) * (1 + η) := by
            gcongr
            rw [neg_nonneg, sub_nonpos]
            exact inv_le_one_of_one_le₀ (by linarith)
        _ = η := by field_simp; ring
    calc ‖((1 + η)⁻¹ • c) x - f x‖ = ‖((1 + η)⁻¹ • c x - c x) + (c x - f x)‖ := by
          rw [Pi.smul_apply, sub_add_sub_cancel]
      _ ≤ ‖(1 + η)⁻¹ • c x - c x‖ + ‖c x - f x‖ := norm_add_le _ _
      _ ≤ η + η := add_le_add h2 (hcK x hx)
      _ < ε := by rw [hη_def]; linarith

/-- Brouwer's fixed-point theorem for the closed unit ball. -/
theorem exists_fixedPoint_closedBall_zero_one {f : E → E}
    (hmaps : MapsTo f (closedBall 0 1) (closedBall 0 1)) (hf : ContinuousOn f (closedBall 0 1)) :
    ∃ x ∈ closedBall (0 : E) 1, f x = x := by
  by_contra! hne
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_closedBall (0 : E) 1).exists_isMinOn
    (nonempty_closedBall.mpr zero_le_one) (hf.sub continuousOn_id).norm
  have hε : 0 < ‖f x₀ - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne x₀ hx₀))
  obtain ⟨q, hq, hqmaps, hqf⟩ := exists_contDiff_approx hmaps hf hε
  obtain ⟨x, hx, hqx⟩ := exists_fixedPoint_of_contDiffAt
    (fun x _ ↦ (contDiff_infty.mp hq 1).contDiffAt) hqmaps
  have h1 : ‖f x₀ - x₀‖ ≤ ‖f x - x‖ := isMinOn_iff.mp hmin x hx
  have h2 := hqf x hx
  rw [hqx, norm_sub_rev] at h2
  exact absurd h1 (not_le.mpr h2)

/-- **Brouwer's fixed-point theorem** for a closed ball of a finite-dimensional real inner product
space: a map that is continuous on the ball and maps it into itself has a fixed point in it. -/
theorem exists_fixedPoint_closedBall {c : E} {R : ℝ} (hR : 0 ≤ R) {f : E → E}
    (hmaps : MapsTo f (closedBall c R) (closedBall c R)) (hf : ContinuousOn f (closedBall c R)) :
    ∃ x ∈ closedBall c R, f x = x := by
  rcases hR.eq_or_lt with rfl | hR
  · refine ⟨c, mem_closedBall_self le_rfl, ?_⟩
    simpa using hmaps (mem_closedBall_self le_rfl)
  have hφ : MapsTo (fun y : E ↦ c + R • y) (closedBall 0 1) (closedBall c R) := fun y hy ↦ by
    rw [mem_closedBall_zero_iff] at hy
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hR.le]
    nlinarith
  have hφc : Continuous fun y : E ↦ c + R • y := continuous_const.add (continuous_const_smul R)
  have hg : MapsTo (fun y ↦ R⁻¹ • (f (c + R • y) - c)) (closedBall 0 1) (closedBall 0 1) :=
    fun y hy ↦ by
      have h := hmaps (hφ hy)
      rw [mem_closedBall, dist_eq_norm] at h
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
        inv_mul_le_iff₀ hR, mul_one]
      exact h
  obtain ⟨y, hy, hfy⟩ := exists_fixedPoint_closedBall_zero_one hg
    (((hf.comp hφc.continuousOn hφ).sub continuousOn_const).const_smul R⁻¹)
  refine ⟨c + R • y, hφ hy, ?_⟩
  have := congrArg (R • ·) hfy
  simp only [smul_inv_smul₀ hR.ne'] at this
  exact sub_eq_iff_eq_add'.mp this

end Brouwer

end

namespace StableDecomp

open Matrix

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private theorem star_trans {n : ℕ} (A : Mat n) : star A = Aᵀ :=
  A.conjTranspose_eq_transpose_of_trivial

private theorem sym_of_herm {n : ℕ} {A : Mat n} (h : A.IsHermitian) : Aᵀ = A :=
  (star_trans A).symm.trans h.eq

private theorem herm_of_sym {n : ℕ} {A : Mat n} (h : Aᵀ = A) : A.IsHermitian :=
  (star_trans A).trans h

private theorem psd_conj {n : ℕ} {A : Mat n} (h : A.PosSemidef) (P : Mat n) :
    (P * A * Pᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using h.mul_mul_conjTranspose_same P

private theorem ortho_of_unitary {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℝ) :
    (U : Mat n)ᵀ * U = 1 ∧ (U : Mat n) * (U : Mat n)ᵀ = 1 := by
  exact ⟨by simpa only [star_trans] using Unitary.coe_star_mul_self U,
    by simpa only [Unitary.coe_star, star_trans] using Unitary.coe_mul_star_self U⟩

private theorem spectral_real {n : ℕ} {X : Mat n} (hX : X.IsHermitian) :
    X = (hX.eigenvectorUnitary : Mat n) * diagonal hX.eigenvalues *
      (hX.eigenvectorUnitary : Mat n)ᵀ := by
  simpa only [Unitary.conjStarAlgAut_apply, star_trans, RCLike.ofReal_real_eq_id,
    Function.id_comp] using hX.spectral_theorem

private noncomputable def lyap {n : ℕ} (P : Mat n) (d : Fin n → ℝ) (Q : Mat n) : Mat n :=
  let R := P⁻¹ * Q * (P⁻¹)ᵀ
  P * of (fun i j => R i j / (-d i - d j)) * Pᵀ

private theorem continuous_lyap {n : ℕ} (P : Mat n) (d : Fin n → ℝ) :
    Continuous (lyap P d) := by
  unfold lyap
  have hR : Continuous (fun Q : Mat n => P⁻¹ * Q * (P⁻¹)ᵀ) :=
    (continuous_const.mul continuous_id).mul continuous_const
  exact (continuous_const.mul (continuous_matrix fun i j => (hR.matrix_elem i j).div_const _)).mul
    continuous_const

private theorem lyap_spec {n : ℕ} (P : Mat n) (d : Fin n → ℝ) (Q : Mat n)
    (hP : IsUnit P) (hd : ∀ i, d i < 0) (hQ : Q.PosSemidef) :
    let A := P * diagonal d * P⁻¹
    (lyap P d Q).PosSemidef ∧ A * lyap P d Q + lyap P d Q * Aᵀ = -Q := by
  classical
  let D := diagonal d
  let R := P⁻¹ * Q * (P⁻¹)ᵀ
  let X : Mat n := of (fun i j => R i j / (-d i - d j))
  change (P * X * Pᵀ).PosSemidef ∧
    (P * D * P⁻¹) * (P * X * Pᵀ) + (P * X * Pᵀ) * (P * D * P⁻¹)ᵀ = -Q
  have hR := psd_conj hQ P⁻¹
  have hXt : Xᵀ = X := by
    ext i j
    have hs := congrArg (fun M : Mat n => M i j) (sym_of_herm hR.isHermitian)
    change R j i = R i j at hs
    change R j i / (-d j - d i) = R i j / (-d i - d j)
    rw [hs]
    congr 1
    ring
  have hXh := herm_of_sym hXt
  have hDX : D * X + X * D = -R := by
    ext i j
    change (diagonal d * X + X * diagonal d) i j = _
    rw [Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.neg_apply]
    change d i * (R i j / (-d i - d j)) + R i j / (-d i - d j) * d j = -R i j
    have hden : -d i - d j ≠ 0 := by linarith [hd i, hd j]
    field_simp
    ring
  have hXp : X.PosSemidef := by
    apply hXh.posSemidef_iff_eigenvalues_nonneg.mpr
    intro i
    let x : Fin n → ℝ := ⇑(hXh.eigenvectorBasis i)
    have hxe : X *ᵥ x = hXh.eigenvalues i • x := hXh.mulVec_eigenvectorBasis i
    have hx : x ≠ 0 := by
      exact (WithLp.ofLp_eq_zero 2).ne.2 (hXh.eigenvectorBasis.orthonormal.ne_zero i)
    have hxD : x ⬝ᵥ (D *ᵥ x) < 0 := by
      have hp : (diagonal fun j => -d j).PosDef := posDef_diagonal_iff.mpr (fun j => neg_pos.mpr (hd j))
      have hv := hp.dotProduct_mulVec_pos hx
      have hnegD : diagonal (fun j => -d j) = -D := (diagonal_neg d).symm
      rw [hnegD, neg_mulVec, dotProduct_neg] at hv
      simpa only [star_trivial, neg_pos] using hv
    have hfirst : x ⬝ᵥ ((D * X) *ᵥ x) = hXh.eigenvalues i * (x ⬝ᵥ (D *ᵥ x)) := by
      rw [← mulVec_mulVec, hxe, mulVec_smul, dotProduct_smul, smul_eq_mul]
    have hsecond : x ⬝ᵥ ((X * D) *ᵥ x) = hXh.eigenvalues i * (x ⬝ᵥ (D *ᵥ x)) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hXt, hxe, smul_dotProduct,
        smul_eq_mul]
    have hv := congrArg (fun M : Mat n => x ⬝ᵥ (M *ᵥ x)) hDX
    change x ⬝ᵥ ((D * X + X * D) *ᵥ x) = x ⬝ᵥ ((-R) *ᵥ x) at hv
    rw [add_mulVec, dotProduct_add, hfirst, hsecond, neg_mulVec, dotProduct_neg] at hv
    have hvR : 0 ≤ x ⬝ᵥ (R *ᵥ x) := by simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg x
    by_contra! h
    have : 0 < hXh.eigenvalues i * (x ⬝ᵥ (D *ᵥ x)) := mul_pos_of_neg_of_neg h hxD
    linarith
  refine ⟨psd_conj hXp P, ?_⟩
  have hP' := (Matrix.isUnit_iff_isUnit_det (A := P)).mp hP
  have hPP : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP'
  have hIP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP'
  have hTP : Pᵀ * (P⁻¹)ᵀ = 1 := by rw [← transpose_mul, hIP, transpose_one]
  have hPT : (P⁻¹)ᵀ * Pᵀ = 1 := by rw [← transpose_mul, hPP, transpose_one]
  have hDt : Dᵀ = D := diagonal_transpose _
  have hconj : P * R * Pᵀ = Q := by
    dsimp only [R]
    calc
      P * (P⁻¹ * Q * (P⁻¹)ᵀ) * Pᵀ = (P * P⁻¹) * Q * ((P⁻¹)ᵀ * Pᵀ) := by simp only [mul_assoc]
      _ = Q := by rw [hPP, hPT, one_mul, mul_one]
  calc
    (P * D * P⁻¹) * (P * X * Pᵀ) + (P * X * Pᵀ) * (P * D * P⁻¹)ᵀ =
        P * (D * X + X * D) * Pᵀ := by
      rw [transpose_mul, transpose_mul, hDt, mul_add, add_mul]
      congr 1
      · simp only [mul_assoc, ← mul_assoc P⁻¹, hIP, one_mul]
      · simp only [mul_assoc, ← mul_assoc Pᵀ, hTP, one_mul]
    _ = -Q := by rw [hDX, mul_neg, neg_mul, hconj]


open Set Metric
open scoped RealInnerProductSpace

/-- A fixed point of nearest-point projection gives the variational inequality. -/
private theorem exists_vi {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hne : K.Nonempty) (hc : IsCompact K)
    (hv : Convex ℝ K) {F : E → E} (hF : Continuous F) :
    ∃ x ∈ K, ∀ y ∈ K, 0 ≤ ⟪F x, y - x⟫ := by
  have hex (u : E) : ∃ v ∈ K, ∀ w ∈ K, ⟪u - v, w - v⟫ ≤ 0 := by
    obtain ⟨v, hv', he⟩ := exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hv u
    exact ⟨v, hv', (norm_eq_iInf_iff_real_inner_le_zero hv hv').mp he⟩
  choose p hpK hp using hex
  have hLip : LipschitzWith 1 p := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    have h₁ := hp u (p v) (hpK v)
    have h₂ := hp v (p u) (hpK u)
    have hsum : ‖p u - p v‖ ^ 2 ≤ ⟪u - v, p u - p v⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right] at h₁ h₂ ⊢
      linarith
    have hb := hsum.trans (real_inner_le_norm _ _)
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    rcases eq_or_lt_of_le (norm_nonneg (p u - p v)) with he | he
    · rw [← he]; exact norm_nonneg _
    · nlinarith
  obtain ⟨R, hR, hKR⟩ := hc.isBounded.subset_closedBall_lt 0 (0 : E)
  obtain ⟨x, _, hx⟩ := Brouwer.exists_fixedPoint_closedBall (c := (0 : E)) hR.le
    (f := fun u => p (u - F u)) (fun _ _ => hKR (hpK _))
    (hLip.continuous.comp (continuous_id.sub hF)).continuousOn
  have hxK : x ∈ K := hx ▸ hpK _
  refine ⟨x, hxK, fun y hy => ?_⟩
  have h := hp (x - F x) y hy
  rw [hx, sub_right_comm, sub_self, zero_sub, inner_neg_left, neg_nonpos] at h
  exact h

private abbrev Flat (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin n)

private def pack {n : ℕ} (A : Mat n) : Flat n :=
  WithLp.toLp 2 (fun p => A p.1 p.2)

private def unpack {n : ℕ} (x : Flat n) : Mat n :=
  of (fun i j => x.ofLp (i, j))

private theorem unpack_pack {n : ℕ} (A : Mat n) : unpack (pack A) = A := rfl

private theorem pack_unpack {n : ℕ} (x : Flat n) : pack (unpack x) = x := by
  apply PiLp.ext
  rintro ⟨i, j⟩
  rfl

private theorem pack_sub {n : ℕ} (A B : Mat n) : pack (A - B) = pack A - pack B := rfl

private theorem continuous_pack {n : ℕ} : Continuous (@pack n) := by
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun p => continuous_apply_apply p.1 p.2

private theorem continuous_unpack {n : ℕ} : Continuous (@unpack n) := by
  apply continuous_matrix
  intro i j
  exact (continuous_apply (i, j)).comp (PiLp.continuous_ofLp 2 _)

private theorem inner_pack {n : ℕ} (A B : Mat n) : ⟪pack A, pack B⟫ = (B * Aᵀ).trace := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fintype.sum_prod_type]
  rfl

private def density (n : ℕ) : Set (Flat n) :=
  {x | (unpack x).PosSemidef ∧ (unpack x).trace = 1}

private theorem closed_density (n : ℕ) : IsClosed (density n) := by
  have ht : Continuous (fun x : Flat n => (unpack x).trace) :=
    continuous_finsetSum _ fun i _ => continuous_unpack.matrix_elem i i
  have hs : IsClosed {x : Flat n | (unpack x)ᵀ = unpack x} :=
    isClosed_eq continuous_unpack.matrix_transpose continuous_unpack
  have hq (v : Fin n → ℝ) : IsClosed {x : Flat n | 0 ≤ star v ⬝ᵥ (unpack x *ᵥ v)} :=
    isClosed_le continuous_const (continuous_const.dotProduct (continuous_unpack.matrix_mulVec continuous_const))
  have hset : density n = ({x | (unpack x)ᵀ = unpack x} ∩
      ⋂ v : Fin n → ℝ, {x | 0 ≤ star v ⬝ᵥ (unpack x *ᵥ v)}) ∩
      {x | (unpack x).trace = 1} := by
    ext x
    simp only [density, mem_ofPred_eq, mem_inter_iff, mem_iInter, posSemidef_iff_dotProduct_mulVec]
    exact and_congr_left' (and_congr_left' ⟨sym_of_herm, herm_of_sym⟩)
  rw [hset]
  exact (hs.inter (isClosed_iInter hq)).inter (isClosed_eq ht continuous_const)

private theorem convex_density (n : ℕ) : Convex ℝ (density n) := by
  intro x hx y hy a b ha hb hab
  change (unpack x).PosSemidef ∧ (unpack x).trace = 1 at hx
  change (unpack y).PosSemidef ∧ (unpack y).trace = 1 at hy
  change (a • unpack x + b • unpack y).PosSemidef ∧ (a • unpack x + b • unpack y).trace = 1
  exact ⟨(hx.1.smul ha).add (hy.1.smul hb), by simp [trace_add, trace_smul, hx.2, hy.2, hab]⟩

private theorem compact_density (n : ℕ) : IsCompact (density n) := by
  apply (isCompact_closedBall (0 : Flat n) 1).of_isClosed_subset (closed_density n)
  intro x hx
  obtain ⟨hp, ht⟩ : (unpack x).PosSemidef ∧ (unpack x).trace = 1 := hx
  let Q := unpack x
  let U : Mat n := hp.isHermitian.eigenvectorUnitary
  let d := hp.isHermitian.eigenvalues
  have hspec : Q = U * diagonal d * Uᵀ := spectral_real hp.isHermitian
  have hU : Uᵀ * U = 1 := (ortho_of_unitary hp.isHermitian.eigenvectorUnitary).1
  have hs : ∑ i, d i = 1 := by simpa only [RCLike.ofReal_real_eq_id, id_eq] using
    (hp.isHermitian.trace_eq_sum_eigenvalues.symm.trans ht)
  have hnn i : 0 ≤ d i := hp.eigenvalues_nonneg i
  have hle (i : Fin n) : d i ≤ 1 := by
    rw [← hs]
    exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
  have htr : (Q * Q).trace = ∑ i, d i * d i := by
    conv_lhs => rw [hspec]
    have hh : (U * diagonal d * Uᵀ) * (U * diagonal d * Uᵀ) =
        U * (diagonal d * diagonal d) * Uᵀ := by
      calc
        _ = U * diagonal d * (Uᵀ * U) * diagonal d * Uᵀ := by simp only [mul_assoc]
        _ = _ := by rw [hU, mul_one, mul_assoc U]
    rw [hh, trace_mul_cycle, hU, one_mul, diagonal_mul_diagonal, trace_diagonal]
  have hnorm : ‖x‖ ^ 2 = (Q * Q).trace := by
    rw [← real_inner_self_eq_norm_sq, ← pack_unpack x, inner_pack]
    simp only [sym_of_herm hp.isHermitian]; rfl
  have hle' : ‖x‖ ^ 2 ≤ 1 := by
    rw [hnorm, htr, ← hs]
    exact Finset.sum_le_sum fun i _ => by simpa using mul_le_mul_of_nonneg_left (hle i) (hnn i)
  rw [mem_closedBall_zero_iff]
  nlinarith [norm_nonneg x]

private def rankOne {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : Mat n :=
  vecMulVec v.ofLp v.ofLp

private theorem rankOne_density {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) :
    pack (rankOne v) ∈ density n := by
  change (unpack (pack (rankOne v))).PosSemidef ∧ (unpack (pack (rankOne v))).trace = 1
  rw [unpack_pack]
  refine ⟨by simpa only [rankOne, star_trivial] using posSemidef_vecMulVec_self_star v.ofLp, ?_⟩
  rw [rankOne, trace_vecMulVec]
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hv, one_pow] using
    (real_inner_self_eq_norm_sq v)

private theorem density_vi {n : ℕ} [Nonempty (Fin n)] (F : Mat n → Mat n) (hF : Continuous F) :
    ∃ Q : Mat n, Q.PosSemidef ∧ Q.trace = 1 ∧
      ∀ R : Mat n, R.PosSemidef → R.trace = 1 → (F Q).IsHermitian →
        (F Q * Q).trace ≤ (F Q * R).trace := by
  have hne : (density n).Nonempty := ⟨_, rankOne_density ((EuclideanSpace.basisFun (Fin n) ℝ)
    (Classical.choice inferInstance)) ((EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 _)⟩
  obtain ⟨x, hx, hvi⟩ := exists_vi hne (compact_density n) (convex_density n)
    (continuous_pack.comp (hF.comp continuous_unpack))
  refine ⟨unpack x, hx.1, hx.2, fun R hp ht hs => ?_⟩
  have hR : pack R ∈ density n := by simpa only [density, mem_ofPred_eq, unpack_pack] using And.intro hp ht
  have h := hvi (pack R) hR
  change 0 ≤ ⟪pack (F (unpack x)), pack R - x⟫ at h
  rw [← pack_unpack x, ← pack_sub, inner_pack, unpack_pack, sym_of_herm hs, sub_mul, trace_sub,
    trace_mul_comm R, trace_mul_comm (unpack x), sub_nonneg] at h
  exact h

open scoped MatrixOrder

private theorem psd_mul_zero_of_trace_nonpos {n : ℕ} {X Q : Mat n}
    (hX : X.PosSemidef) (hQ : Q.PosSemidef) (htr : (X * Q).trace ≤ 0) : X * Q = 0 := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ.nonneg
  rw [star_trans] at hB hC
  let Z := B * Cᵀ
  have hprod : X * Q = Bᵀ * Z * C := by rw [hB, hC]; simp only [Z, mul_assoc]
  have htr' : (X * Q).trace = (Zᵀ * Z).trace := by
    rw [hprod, trace_mul_cycle]
    simp only [Z, transpose_mul, transpose_transpose, mul_assoc]
  have hz : (Zᵀ * Z).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self Z
  have hz' : (Zᵀ * Z).trace = 0 := le_antisymm (htr' ▸ htr) hz.trace_nonneg
  have he : Z = 0 := trace_conjTranspose_mul_self_eq_zero_iff.mp (by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hz')
  rw [hprod, he, mul_zero, zero_mul]

private theorem rankOne_trace {n : ℕ} {H : Mat n} (hH : H.IsHermitian) (i : Fin n) :
    (H * rankOne (hH.eigenvectorBasis i)).trace = hH.eigenvalues i := by
  let v := hH.eigenvectorBasis i
  have hvnorm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  have hv : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      hvnorm, one_pow] using (real_inner_self_eq_norm_sq v)
  change (H * vecMulVec v.ofLp v.ofLp).trace = _
  rw [mul_vecMulVec, trace_vecMulVec, hH.mulVec_eigenvectorBasis, smul_dotProduct, hv, smul_eq_mul, mul_one]

private theorem psd_shift_min {n : ℕ} {H : Mat n} (hH : H.IsHermitian) {m : ℝ}
    (hm : ∀ i, m ≤ hH.eigenvalues i) : (H - m • (1 : Mat n)).PosSemidef := by
  let U : Mat n := hH.eigenvectorUnitary
  have hsp : H = U * diagonal hH.eigenvalues * Uᵀ := spectral_real hH
  have hU : U * Uᵀ = 1 := (ortho_of_unitary hH.eigenvectorUnitary).2
  have hdiag : (diagonal fun i => hH.eigenvalues i - m).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i => sub_nonneg.mpr (hm i)
  have h1 : diagonal (fun _ : Fin n => m) = m • (1 : Mat n) := by
    rw [← diagonal_one]; ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  have heq : H - m • (1 : Mat n) = U * diagonal (fun i => hH.eigenvalues i - m) * Uᵀ := by
    rw [← diagonal_sub, h1, Matrix.mul_sub, Matrix.sub_mul, ← hsp, mul_smul_comm, mul_one,
      smul_mul_assoc, hU]
  rw [heq]
  exact psd_conj hdiag U

/-- The case needed here of the Lyapunov complementarity theorem of Gowda and
Parthasarathy (Linear Algebra Appl. 320, 2000, 131–144,
https://doi.org/10.1016/S0024-3795(00)00208-1). We prove it by applying a variational
inequality on trace-one positive semidefinite matrices to the inverse Lyapunov map. -/
private theorem lyap_compl {n : ℕ} [Nonempty (Fin n)] (P : Mat n) (d : Fin n → ℝ)
    (hP : IsUnit P) (hd : ∀ i, d i < 0) :
    let A := P * diagonal d * P⁻¹
    ∃ X Q : Mat n, X.PosSemidef ∧ Q.PosSemidef ∧ Q ≠ 0 ∧ X * Q = 0 ∧
      A * (1 + X) + (1 + X) * Aᵀ = -Q := by
  classical
  let A := P * diagonal d * P⁻¹
  obtain ⟨Q, hQ, ht, hmin⟩ := density_vi (lyap P d) (continuous_lyap P d)
  let H := lyap P d Q
  obtain ⟨hHp, hAH⟩ := lyap_spec P d Q hP hd hQ
  have hAH : A * H + H * Aᵀ = -Q := hAH
  let e := hHp.isHermitian.eigenvalues
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ e Finset.univ_nonempty
  let m := e j
  let X := H - m • (1 : Mat n)
  have hXp : X.PosSemidef := psd_shift_min hHp.isHermitian (fun i => hj i (Finset.mem_univ i))
  have hHtrace : (H * Q).trace ≤ m := by
    let v := hHp.isHermitian.eigenvectorBasis j
    have hv := rankOne_density v (hHp.isHermitian.eigenvectorBasis.orthonormal.1 j)
    have hv' : (rankOne v).PosSemidef ∧ (rankOne v).trace = 1 := by
      simpa only [density, mem_ofPred_eq, unpack_pack] using hv
    exact (hmin _ hv'.1 hv'.2 hHp.isHermitian).trans_eq (rankOne_trace hHp.isHermitian j)
  have htr : (X * Q).trace ≤ 0 := by
    dsimp only [X]
    rwa [Matrix.sub_mul, smul_mul_assoc, one_mul, trace_sub, trace_smul, ht, smul_eq_mul, mul_one, sub_nonpos]
  have hXQ : X * Q = 0 := psd_mul_zero_of_trace_nonpos hXp hQ htr
  have hm : 0 < m := by
    have hm0 : 0 ≤ m := hHp.eigenvalues_nonneg j
    refine lt_of_le_of_ne hm0 ?_
    intro hz
    have hHQ : H * Q = 0 := by
      change (H - m • (1 : Mat n)) * Q = 0 at hXQ
      simpa only [← hz, zero_smul, sub_zero] using hXQ
    have hHt : Hᵀ = H := sym_of_herm hHp.isHermitian
    have hQH : Q * H = 0 := by
      simpa only [transpose_mul, hHt, sym_of_herm hQ.isHermitian,
        transpose_zero] using congrArg Matrix.transpose hHQ
    have htrace := congrArg (fun M : Mat n => (M * Q).trace) hAH
    change ((A * H + H * Aᵀ) * Q).trace = ((-Q) * Q).trace at htrace
    have hz' : (H * Aᵀ * Q).trace = 0 := by rw [trace_mul_cycle, hQH, zero_mul, trace_zero]
    rw [Matrix.add_mul, trace_add, mul_assoc A H Q, hHQ, mul_zero, trace_zero, hz',
      add_zero, neg_mul, trace_neg] at htrace
    have hqq : (Qᴴ * Q).trace = 0 := by
      rw [conjTranspose_eq_transpose_of_trivial, sym_of_herm hQ.isHermitian]
      linarith
    have hq' := trace_conjTranspose_mul_self_eq_zero_iff.mp hqq
    rw [hq', trace_zero] at ht
    exact zero_ne_one ht
  refine ⟨m⁻¹ • X, m⁻¹ • Q, hXp.smul (inv_nonneg.mpr hm.le), hQ.smul (inv_nonneg.mpr hm.le),
    ?_, ?_, ?_⟩
  · intro h
    have h' := congrArg Matrix.trace h
    rw [trace_smul, ht, smul_eq_mul, mul_one, trace_zero] at h'
    exact (inv_ne_zero hm.ne') h'
  · rw [smul_mul_assoc, mul_smul_comm, hXQ, smul_zero, smul_zero]
  · have he : (1 : Mat n) + m⁻¹ • X = m⁻¹ • H := by
      dsimp only [X]
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hm.ne', one_smul]
      abel
    rw [he, mul_smul_comm, smul_mul_assoc, ← smul_add, hAH, smul_neg]

private theorem spectral_parts {n : ℕ} {X Q : Mat n} (hX : X.PosSemidef) (hQ : Q.PosSemidef)
    (hXQ : X * Q = 0) :
    ∃ (T : Mat n) (t : Fin n → ℝ), Tᵀ * T = 1 ∧ T * Tᵀ = 1 ∧ Antitone t ∧
      Q = T * diagonal (fun i => max (t i) 0) * Tᵀ ∧
      X = T * diagonal (fun i => max (-t i) 0) * Tᵀ := by
  classical
  let Z := Q - X
  have hZ : Z.IsHermitian := hQ.isHermitian.sub hX.isHermitian
  have hQX : Q * X = 0 := by
    simpa only [transpose_mul, sym_of_herm hX.isHermitian, sym_of_herm hQ.isHermitian,
      transpose_zero] using congrArg Matrix.transpose hXQ
  obtain ⟨hpos, hneg⟩ := CFC.posPart_negPart_unique (a := Z) rfl hQX hQ.nonneg hX.nonneg
  let U : Mat n := hZ.eigenvectorUnitary
  have hU : Uᵀ * U = 1 ∧ U * Uᵀ = 1 := ortho_of_unitary hZ.eigenvectorUnitary
  let σ := Tuple.sort (fun i => -hZ.eigenvalues i)
  let T : Mat n := U.submatrix id σ
  let t := hZ.eigenvalues ∘ σ
  have ht : Antitone t := by
    intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -hZ.eigenvalues i) hij)
  have hT₁ : Tᵀ * T = 1 := by
    change Uᵀ.submatrix σ (Equiv.refl (Fin n)) * U.submatrix (Equiv.refl (Fin n)) σ = _
    rw [submatrix_mul_equiv, hU.1, submatrix_one_equiv]
  have hT₂ : T * Tᵀ = 1 := by
    change U.submatrix (Equiv.refl (Fin n)) σ * Uᵀ.submatrix σ (Equiv.refl (Fin n)) = _
    rw [submatrix_mul_equiv, hU.2, submatrix_one_equiv]
  have hcfc (f : ℝ → ℝ) : cfc f Z = T * diagonal (f ∘ t) * Tᵀ := by
    rw [hZ.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, star_trans,
      RCLike.ofReal_real_eq_id, Function.id_comp]
    change U * diagonal (f ∘ hZ.eigenvalues) * Uᵀ =
      T * diagonal ((f ∘ hZ.eigenvalues) ∘ ⇑σ) * Tᵀ
    rw [← submatrix_diagonal_equiv (f ∘ hZ.eigenvalues) σ]
    change _ = U.submatrix id σ * (diagonal (f ∘ hZ.eigenvalues)).submatrix σ σ * Uᵀ.submatrix σ id
    rw [submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]
  refine ⟨T, t, hT₁, hT₂, ht, ?_, ?_⟩
  · rw [← hpos, CFC.posPart_def, cfcₙ_eq_cfc, hcfc]
    rfl
  · rw [← hneg, CFC.negPart_def, cfcₙ_eq_cfc, hcfc]
    rfl

private def rotate {n : ℕ} (T B : Mat n) : Mat n := T * B * Tᵀ

private theorem rotate_back {n : ℕ} {T : Mat n} (hT : Tᵀ * T = 1) (B : Mat n) :
    rotate Tᵀ (rotate T B) = B := by
  unfold rotate
  rw [transpose_transpose]
  calc
    _ = (Tᵀ * T) * B * (Tᵀ * T) := by simp only [mul_assoc]
    _ = _ := by rw [hT, one_mul, mul_one]

private theorem rotate_mul {n : ℕ} {T : Mat n} (hT : Tᵀ * T = 1) (B C : Mat n) :
    rotate T (B * C) = rotate T B * rotate T C := by
  unfold rotate
  calc
    _ = T * B * (Tᵀ * T) * C * Tᵀ := by rw [hT, mul_one, mul_assoc T B]
    _ = _ := by simp only [mul_assoc]

private theorem rotate_add {n : ℕ} (T B C : Mat n) :
    rotate T (B + C) = rotate T B + rotate T C := by simp [rotate, Matrix.mul_add, Matrix.add_mul]

private theorem rotate_neg {n : ℕ} (T B : Mat n) : rotate T (-B) = -rotate T B := by simp [rotate]

private theorem rotate_transpose {n : ℕ} (T B : Mat n) :
    rotate T Bᵀ = (rotate T B)ᵀ := by simp [rotate, transpose_mul, mul_assoc]

private theorem rotate_one {n : ℕ} {T : Mat n} (hT : T * Tᵀ = 1) : rotate T 1 = 1 := by
  simpa only [rotate, mul_one] using hT

private theorem assemble_blocks {n : ℕ} (A X Q : Mat n) (hX : X.PosSemidef) (hQ : Q.PosSemidef)
    (hQne : Q ≠ 0) (hXQ : X * Q = 0) (hEq : A * (1 + X) + (1 + X) * Aᵀ = -Q) :
    ∃ (r : ℕ) (T S : Mat n) (e : Fin n → ℝ),
      1 ≤ r ∧ r ≤ n ∧ Tᵀ * T = 1 ∧ Sᵀ = -S ∧ (∀ i, e i < 0) ∧
        A = T * (OMA.S_mo_310979.blk1 n r e + S * OMA.S_mo_310979.blk2 n r e) * Tᵀ := by
  classical
  obtain ⟨T, t, hT₁, hT₂, ht, hQr, hXr⟩ := spectral_parts hX hQ hXQ
  let q : Fin n → ℝ := fun i => max (t i) 0
  let x : Fin n → ℝ := fun i => max (-t i) 0
  let h : Fin n → ℝ := fun i => 1 + x i
  let r := (Finset.univ.filter (fun i => 0 < t i)).card
  have hprefix (i : Fin n) : (i : ℕ) < r ↔ 0 < t i :=
    Tuple.lt_card_gt_iff_apply_gt_of_antitone ht
  have hr : 1 ≤ r := by
    have he : ∃ i, 0 < t i := by
      by_contra! hz
      have hq0 : q = 0 := funext fun i => max_eq_right (hz i)
      change Q = T * diagonal q * Tᵀ at hQr
      exact hQne (by simpa only [hq0, Pi.zero_def, diagonal_zero, mul_zero, zero_mul] using hQr)
    obtain ⟨i, hi⟩ := he
    have := (hprefix i).2 hi
    omega
  have hrn : r ≤ n := (Finset.card_filter_le _ _).trans (by simp)
  have hh (i : Fin n) : 0 < h i := by
    dsimp only [h, x]
    have hn : 0 ≤ max (-t i) 0 := le_max_right _ _
    linarith
  have hhfirst (i : Fin n) (hi : (i : ℕ) < r) : h i = 1 := by
    have hin : -t i ≤ 0 := neg_nonpos.mpr ((hprefix i).mp hi).le
    simp only [h, x, max_eq_right hin, add_zero]
  have hqfirst (i : Fin n) (hi : (i : ℕ) < r) : 0 < q i :=
    lt_of_lt_of_le ((hprefix i).mp hi) (le_max_left _ _)
  have hqlast (i : Fin n) (hi : ¬ (i : ℕ) < r) : q i = 0 :=
    max_eq_right (le_of_not_gt (fun ht' => hi ((hprefix i).mpr ht')))
  let B := rotate Tᵀ A
  have hInv : (Tᵀ)ᵀ * Tᵀ = 1 := by simpa only [transpose_transpose] using hT₂
  have hX' : rotate Tᵀ X = diagonal x := by
    change X = rotate T (diagonal x) at hXr
    rw [hXr, rotate_back hT₁]
  have hQ' : rotate Tᵀ Q = diagonal q := by
    change Q = rotate T (diagonal q) at hQr
    rw [hQr, rotate_back hT₁]
  have hH' : rotate Tᵀ (1 + X) = diagonal h := by
    rw [rotate_add, rotate_one hT₁, hX', ← diagonal_one, diagonal_add]
  have heq := congrArg (rotate Tᵀ) hEq
  rw [rotate_add, rotate_mul hInv, rotate_mul hInv, rotate_transpose _ A,
    hH', rotate_neg, hQ'] at heq
  change B * diagonal h + diagonal h * Bᵀ = -diagonal q at heq
  let K := B * diagonal h + (1 / 2 : ℝ) • diagonal q
  let S := -K
  have hK : Kᵀ + K = 0 := by
    dsimp only [K]
    rw [transpose_add, transpose_mul, transpose_smul, diagonal_transpose, diagonal_transpose]
    calc
      _ = (B * diagonal h + diagonal h * Bᵀ) +
          ((1 / 2 : ℝ) • diagonal q + (1 / 2 : ℝ) • diagonal q) := by abel
      _ = 0 := by rw [heq, ← add_smul]; norm_num
  have hS : Sᵀ = -S := by
    have he : Kᵀ = -K := calc
      _ = Kᵀ + K - K := by abel
      _ = _ := by rw [hK, zero_sub]
    simp only [S, transpose_neg, he]
  let e : Fin n → ℝ := fun i => if (i : ℕ) < r then -(1 / 2 : ℝ) * q i else -(h i)⁻¹
  have hen (i : Fin n) : e i < 0 := by
    unfold e
    split_ifs with hi
    · exact mul_neg_of_neg_of_pos (by norm_num) (hqfirst i hi)
    · exact neg_neg_of_pos (inv_pos.mpr (hh i))
  have hblk₁ : OMA.S_mo_310979.blk1 n r e = -(1 / 2 : ℝ) • diagonal q := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : (i : ℕ) < r
      · simp [OMA.S_mo_310979.blk1, e, hi, Matrix.smul_apply, smul_eq_mul]
      · simp [OMA.S_mo_310979.blk1, hi, hqlast i hi, Matrix.smul_apply]
    · simp [OMA.S_mo_310979.blk1, hij, Matrix.smul_apply, diagonal_apply_ne]
  have hblk₂ : OMA.S_mo_310979.blk2 n r e = -diagonal (fun i => (h i)⁻¹) := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : (i : ℕ) < r
      · simp [OMA.S_mo_310979.blk2, hi, hhfirst i hi]
      · simp [OMA.S_mo_310979.blk2, e, hi]
    · simp [OMA.S_mo_310979.blk2, hij, diagonal_apply_ne]
  have hId : diagonal h * diagonal (fun i => (h i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (hh i).ne')
  have hqId : diagonal q * diagonal (fun i => (h i)⁻¹) = diagonal q := by
    rw [diagonal_mul_diagonal]
    apply congrArg diagonal
    funext i
    by_cases hi : (i : ℕ) < r
    · simp [hhfirst i hi]
    · simp [hqlast i hi]
  have hB : OMA.S_mo_310979.blk1 n r e + S * OMA.S_mo_310979.blk2 n r e = B := by
    rw [hblk₁, hblk₂]
    simp only [S, neg_mul, mul_neg, neg_neg, K, Matrix.add_mul, mul_assoc B, hId, mul_one,
      smul_mul_assoc, hqId, neg_smul]
    abel
  refine ⟨r, T, S, e, hr, hrn, hT₁, hS, hen, ?_⟩
  rw [hB]
  change A = rotate T (rotate Tᵀ A)
  simpa only [transpose_transpose] using (rotate_back hInv A).symm

end StableDecomp

theorem OMA.solution : type_of% @OMA.S_mo_310979.main := by
  intro n A hA ht
  have hn : 0 < n := by
    by_contra! hn
    have he : n = 0 := Nat.le_zero.mp hn
    subst n
    simp at ht
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨P, d, hP, hd, rfl⟩ := hA
  obtain ⟨X, Q, hX, hQ, hne, hXQ, heq⟩ := StableDecomp.lyap_compl P d hP hd
  exact StableDecomp.assemble_blocks _ X Q hX hQ hne hXQ heq
