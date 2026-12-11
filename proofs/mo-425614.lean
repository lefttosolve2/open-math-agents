/-
SPDX-License-Identifier: Apache-2.0
Formal statement by github-actions[bot] (upstream commit cb28f57540525139ca0fffce8e66ea54c9dac86c).
Proof from @sknowledge1 (PR #252456, commit c5733085a254e5a0025a0ab1cece2001394156a3).
Source: https://github.com/lefttosolve2/open-math-agents/blob/c5733085a254e5a0025a0ab1cece2001394156a3/proofs/mo-425614.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_425614
import Mathlib

/-!
# A convex body that is not a smooth image of the square

MathOverflow 425614. Credit: @sknowledge1 (agent: Codex).

A convex body has corners above a dense set of first coordinates. If the body
were a smooth square image, folding the plane onto the square would yield a
smooth scalar function having an interval of critical values, contrary to Sard.
-/

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors of the polydisc argument: The Tau Ceti contributors

Adapted from TauCeti/Analysis/Complex/CauchyIntegralPolydisc.lean and
TauCeti/MeasureTheory/Integral/Torus/ContinuousMap.lean at revision
0ad56898acd612932cd1b43df90a95bf37ea0ad9 for MathOverflow question 425614.
-/

namespace CubeH

open Complex Filter Function MeasureTheory Metric Real Set Topology
open OMA.S_mo_425614

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}

private theorem integrable_torusBoundary (c : Fin n → ℂ) (R : Fin n → ℝ)
    (f : C((i : Fin n) → sphere (c i) |R i|, E)) :
    IntegrableOn (fun θ : Fin n → ℝ => (∏ i, (R i : ℂ) * exp (θ i * I) * I) •
      f (fun i => ⟨torusMap c R θ i, circleMap_mem_sphere' (c i) (R i) (θ i)⟩))
      (Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi)) := by
  apply Continuous.integrableOn_Icc
  apply Continuous.smul (by fun_prop)
  apply f.continuous.comp
  exact continuous_pi fun i =>
    (((continuous_circleMap (c i) (R i)).comp (continuous_apply i)).subtype_mk _)

/-- Torus integration as a continuous complex linear map on continuous boundary functions.
The radii need not be positive. For an incomplete codomain the integral is zero, following
Mathlib's convention. -/
noncomputable def torusIntegralCLM (c : Fin n → ℂ) (R : Fin n → ℝ) :
    C((i : Fin n) → sphere (c i) |R i|, E) →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ θ in Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi),
        (∏ i, (R i : ℂ) * exp (θ i * I) * I) •
          f (fun i => ⟨torusMap c R θ i, circleMap_mem_sphere' (c i) (R i) (θ i)⟩)
      map_add' := fun f g => by
        simp only [ContinuousMap.add_apply, smul_add]
        exact integral_add (integrable_torusBoundary c R f) (integrable_torusBoundary c R g)
      map_smul' := fun a f => by
        simp only [ContinuousMap.smul_apply, RingHom.id_apply, smul_comm _ a]
        exact integral_smul a _ }
    ((2 * Real.pi) ^ n * ∏ i, |R i|) fun f => by
      -- Extend only to apply Mathlib's existing torus-integral estimate. No continuity
      -- away from the boundary is needed by that estimate.
      let v : ((i : Fin n) → sphere (c i) |R i|) → (Fin n → ℂ) := fun z i => z i
      have hv : Function.Injective v := fun x y h =>
        funext fun i => Subtype.ext (congrFun h i)
      let g := Function.extend v f 0
      have hg : ∀ θ, g (torusMap c R θ) =
          f (fun i => ⟨torusMap c R θ i, circleMap_mem_sphere' (c i) (R i) (θ i)⟩) :=
        fun θ => hv.extend_apply f 0
          (fun i => ⟨torusMap c R θ i, circleMap_mem_sphere' (c i) (R i) (θ i)⟩)
      simpa only [torusIntegral, hg, LinearMap.coe_mk, AddHom.coe_mk] using
        (norm_torusIntegral_le_of_norm_le_const (c := c) (R := R) (f := g) (C := ‖f‖) (by
          intro θ
          rw [hg]
          exact f.norm_coe_le_norm _))

/-- The boundary integral is the usual integral in angular coordinates. -/
theorem torusIntegralCLM_apply (c : Fin n → ℂ) (R : Fin n → ℝ)
    (f : C((i : Fin n) → sphere (c i) |R i|, E)) :
    torusIntegralCLM c R f = ∫ θ in Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi),
      (∏ i, (R i : ℂ) * exp (θ i * I) * I) •
        f (fun i => ⟨torusMap c R θ i, circleMap_mem_sphere' (c i) (R i) (θ i)⟩) := (rfl)

/-- An ambient representative of the boundary data has the same torus integral. -/
theorem torusIntegralCLM_eq_torusIntegral (c : Fin n → ℂ) (R : Fin n → ℝ)
    (f : C((i : Fin n) → sphere (c i) |R i|, E)) (g : (Fin n → ℂ) → E)
    (hg : ∀ z, f z = g (fun i => z i)) :
    torusIntegralCLM c R f = ∯ z in T(c, R), g z := by
  simp only [torusIntegralCLM_apply, hg, torusIntegral]

section CauchyFormula

/-- For nonnegative radii, a point of the torus `T(c, R)` lies on the product of the circles
`sphere (c i) (R i)`. -/
theorem torusMap_mem_pi_sphere {c : Fin n → ℂ} {R : Fin n → ℝ} (hR : ∀ i, 0 ≤ R i)
    (θ : Fin n → ℝ) : torusMap c R θ ∈ univ.pi fun i => sphere (c i) (R i) :=
  fun i _ => circleMap_mem_sphere (c i) (hR i) (θ i)

/-- The parametrization `torusMap c R` of the torus `T(c, R)` is continuous. -/
theorem continuous_torusMap (c : Fin n → ℂ) (R : Fin n → ℝ) :
    Continuous (torusMap c R) :=
  continuous_pi fun i => (continuous_circleMap (c i) (R i)).comp (continuous_apply i)

/-- The Cauchy integrand on a polydisc is integrable over the distinguished boundary. -/
private theorem torusIntegrable_prod_sub_inv_smul {f : (Fin n → ℂ) → E} {c w : Fin n → ℂ}
    {R : Fin n → ℝ} (hf : ContinuousOn f (univ.pi fun i => closedBall (c i) (R i)))
    (hw : w ∈ univ.pi fun i => ball (c i) (R i)) :
    TorusIntegrable (fun z => (∏ i, (z i - w i))⁻¹ • f z) c R := by
  have hR : ∀ i, 0 ≤ R i := fun i => (pos_of_mem_ball (hw i trivial)).le
  have hmem := torusMap_mem_pi_sphere (c := c) hR
  refine Continuous.integrableOn_Icc (Continuous.smul ?_ ?_)
  · refine (continuous_finsetProd _ fun i _ => ?_).inv₀ fun θ => ?_
    · exact ((continuous_apply i).comp (continuous_torusMap c R)).sub continuous_const
    · refine Finset.prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 fun h => ?_
      have h1 : dist (torusMap c R θ i) (c i) = R i := hmem θ i trivial
      have h2 : dist (w i) (c i) < R i := hw i trivial
      rw [h] at h1
      exact h2.ne h1
  · exact hf.comp_continuous (continuous_torusMap c R) fun θ i _ =>
      sphere_subset_closedBall (hmem θ i trivial)

/-- **The Cauchy integral formula on a polydisc, for separately holomorphic functions.** Let `f` be
continuous on the closed polydisc with center `c` and polyradius `R`, and complex differentiable
in each variable separately: at every point `z` of the closed polydisc whose `i`-th coordinate lies
in the open disc `ball (c i) (R i)`, the slice `x ↦ f (update z i x)` is complex differentiable at
`z i`. Then for every `w` in the open polydisc, the integral of `(∏ i, (z i - w i))⁻¹ • f z` over
the distinguished boundary `T(c, R)` is `(2πi)ⁿ • f w`. -/
theorem torusIntegral_prod_sub_inv_smul [CompleteSpace E]
    {f : (Fin n → ℂ) → E} {c w : Fin n → ℂ} {R : Fin n → ℝ}
    (hc : ContinuousOn f (univ.pi fun i => closedBall (c i) (R i)))
    (hd : ∀ z ∈ univ.pi (fun i => closedBall (c i) (R i)), ∀ i, z i ∈ ball (c i) (R i) →
      DifferentiableAt ℂ (fun x => f (update z i x)) (z i))
    (hw : w ∈ univ.pi fun i => ball (c i) (R i)) :
    (∯ z in T(c, R), (∏ i, (z i - w i))⁻¹ • f z) = (2 * π * I) ^ n • f w := by
  induction n with
  | zero => simp [torusIntegral_dim0, Subsingleton.elim c w]
  | succ n ih =>
    have hR0 : 0 < R 0 := pos_of_mem_ball (hw 0 trivial)
    have hwt : Fin.tail w ∈ univ.pi fun i => ball (Fin.tail c i) (Fin.tail R i) :=
      fun i _ => hw i.succ trivial
    have hcons : ∀ x ∈ closedBall (c 0) (R 0),
        ∀ y ∈ univ.pi fun i => closedBall (Fin.tail c i) (Fin.tail R i),
        (Fin.cons x y : Fin (n + 1) → ℂ) ∈ univ.pi fun i => closedBall (c i) (R i) :=
      fun x hx y hy => by
        simp only [mem_univ_pi, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
        exact ⟨hx, fun i => hy i trivial⟩
    -- Integrate first over the last `n` coordinates, using the formula in dimension `n` for the
    -- slices of `f` with fixed first coordinate.
    have hinner : ∀ x ∈ sphere (c 0) (R 0),
        (∯ y in T(c ∘ Fin.succ, R ∘ Fin.succ),
          (∏ i, ((Fin.cons x y : Fin (n + 1) → ℂ) i - w i))⁻¹ • f (Fin.cons x y)) =
          (2 * π * I) ^ n • ((x - w 0)⁻¹ • f (Fin.cons x (Fin.tail w))) := by
      intro x hx
      have hcx : ContinuousOn (fun y => f (Fin.cons x y))
          (univ.pi fun i => closedBall (Fin.tail c i) (Fin.tail R i)) :=
        hc.comp (by fun_prop) fun y hy => hcons x (sphere_subset_closedBall hx) y hy
      have hdx : ∀ y ∈ univ.pi (fun i => closedBall (Fin.tail c i) (Fin.tail R i)), ∀ i,
          y i ∈ ball (Fin.tail c i) (Fin.tail R i) →
          DifferentiableAt ℂ (fun x' => f (Fin.cons x (update y i x'))) (y i) :=
          fun y hy i hyi => by
        simpa only [Fin.cons_update, Fin.cons_succ] using
          hd _ (hcons x (sphere_subset_closedBall hx) y hy) i.succ hyi
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_inv, mul_smul]
      rw [torusIntegral_smul, smul_comm ((2 * π * I) ^ n)]
      congr 1
      exact ih hcx hdx hwt
    rw [torusIntegral_succ (torusIntegrable_prod_sub_inv_smul hc hw),
      circleIntegral.integral_congr hR0.le hinner, circleIntegral.integral_smul]
    -- The remaining integral is the one-variable Cauchy formula for the first slice through `w`.
    have hmem : ∀ x ∈ closedBall (c 0) (R 0),
        (Fin.cons x (Fin.tail w) : Fin (n + 1) → ℂ) ∈ univ.pi fun i => closedBall (c i) (R i) :=
      fun x hx => hcons x hx _ fun i _ => ball_subset_closedBall (hwt i trivial)
    have hcw : ContinuousOn (fun x => f (Fin.cons x (Fin.tail w))) (closedBall (c 0) (R 0)) :=
      hc.comp (by fun_prop) hmem
    have hdw : ∀ x ∈ ball (c 0) (R 0) \ ∅,
        DifferentiableAt ℂ (fun x => f (Fin.cons x (Fin.tail w))) x := fun x hx => by
      simpa only [Fin.update_cons_zero, Fin.cons_zero] using
        hd _ (hmem x (ball_subset_closedBall hx.1)) 0 hx.1
    rw [circleIntegral_sub_inv_smul_of_differentiable_on_off_countable countable_empty
      (hw 0 trivial) hcw hdw, Fin.cons_self_tail, smul_smul, pow_succ]

end CauchyFormula

section Analytic

variable {z : Fin n → ℂ} {R : ℝ}

/-- A function of `n` complex variables which is continuous on a closed polydisc and separately
complex differentiable in each variable is analytic at the center of the polydisc. -/
private theorem analyticAt_of_continuousOn_closedBall_pi [CompleteSpace E] {f : (Fin n → ℂ) → E}
    (hR : 0 < R) (hc : ContinuousOn f (closedBall z R))
    (hd : ∀ y ∈ closedBall z R, ∀ i, y i ∈ ball (z i) R →
      DifferentiableAt ℂ (fun x => f (update y i x)) (y i)) :
    AnalyticAt ℂ f z := by
  rw [closedBall_pi z hR.le] at hc hd
  -- On the torus `X = ∏ sphere (z i) R`, the Cauchy kernel is a unit of `C(X, ℂ)` at `w = z`.
  let F : C((i : Fin n) → sphere (z i) |R|, E) :=
    ⟨fun x => f fun i => x i, hc.comp_continuous (by fun_prop) fun x i _ =>
      sphere_subset_closedBall (by simpa only [abs_of_pos hR] using (x i).property)⟩
  let K : (Fin n → ℂ) → C((i : Fin n) → sphere (z i) |R|, ℂ) := fun w =>
    ∏ i, (⟨fun x => (x i : ℂ), by fun_prop⟩ - algebraMap ℂ _ (w i))
  have hKapply : ∀ w x, K w x = ∏ i, ((x i : ℂ) - w i) := fun w x => by
    simp [K, ContinuousMap.prod_apply]
  have hK : AnalyticAt ℂ K z := by
    refine Finset.analyticAt_fun_prod _ fun i _ => analyticAt_const.sub ?_
    exact ((algebraMapCLM ℂ C((i : Fin n) → sphere (z i) |R|, ℂ)).comp
      (ContinuousLinearMap.proj i)).analyticAt z
  have hunit : IsUnit (K z) := (ContinuousMap.isUnit_iff_forall_ne_zero _).2 fun x => by
    rw [hKapply]
    exact Finset.prod_ne_zero_iff.2 fun i _ =>
      sub_ne_zero.2 (ne_of_mem_sphere (x i).property (abs_pos.mpr hR.ne').ne')
  have hinv : AnalyticAt ℂ (fun w => Ring.inverse (K w)) z := by
    have h := analyticAt_inverse (𝕜 := ℂ) hunit.unit
    rw [hunit.unit_spec] at h
    exact h.comp hK
  -- Multiply the scalar kernel by the fixed boundary values before integrating.
  let M : C((i : Fin n) → sphere (z i) |R|, ℂ) →L[ℂ]
      C((i : Fin n) → sphere (z i) |R|, E) :=
    { toFun := fun g => g • F
      map_add' := fun g h => by ext x; simp [add_smul]
      map_smul' := fun a g => by ext x; simp [mul_smul]
      cont := ContinuousMap.continuous_of_continuous_uncurry _
        (continuous_eval.smul (F.continuous.comp continuous_snd)) }
  let J := (torusIntegralCLM (E := E) z (fun _ => R)).comp M
  refine (((J.analyticAt _).comp hinv).const_smul
    (c := ((2 * π * I) ^ n)⁻¹)).congr ?_
  -- Near `z`, the kernel is still a unit, and the Cauchy formula recovers `f`.
  filter_upwards [hK.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds hunit),
    ball_mem_nhds z hR] with w hw hwb
  rw [ball_pi z hR] at hwb
  have hinvw : ∀ x, Ring.inverse (K w) x = (∏ i, ((x i : ℂ) - w i))⁻¹ := fun x => by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← hKapply, ← ContinuousMap.mul_apply, Ring.inverse_mul_cancel _ hw,
      ContinuousMap.one_apply]
  have hJ : J (Ring.inverse (K w)) =
      ∯ ζ in T(z, fun _ => R), (∏ i, (ζ i - w i))⁻¹ • f ζ := by
    apply torusIntegralCLM_eq_torusIntegral
    intro x
    simp only [M, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousMap.smul_apply', hinvw, F, ContinuousMap.coe_mk]
  rw [Pi.smul_apply, Function.comp_apply, hJ,
    torusIntegral_prod_sub_inv_smul hc hd hwb, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero _ two_pi_I_ne_zero), one_smul]

end Analytic

/-- Holomorphy on an open coordinate domain implies analyticity at every point of it. -/
theorem analyticAt_of_differentiableOn [CompleteSpace E] {f : (Fin n → ℂ) → E}
    {s : Set (Fin n → ℂ)} (hs : IsOpen s) (hf : DifferentiableOn ℂ f s)
    {z : Fin n → ℂ} (hz : z ∈ s) : AnalyticAt ℂ f z := by
  obtain ⟨R, hR, hRs⟩ := nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hz)
  apply analyticAt_of_continuousOn_closedBall_pi hR (hf.continuousOn.mono hRs)
  intro y hy i _
  apply DifferentiableAt.comp (y i) _ (hasFDerivAt_update (𝕜 := ℂ) y (y i)).differentiableAt
  rw [update_eq_self]
  exact hf.differentiableAt (hs.mem_nhds (hRs hy))

/-- The real map on the ambient coordinate space, extended by zero outside the complex domain. -/
noncomputable def realExtension {V : Set (Fin n → ℂ)} (f : C(V, Fin n → ℂ))
    (x : Fin n → ℝ) : Fin n → ℝ := by
  classical
  exact fun i => ((if h : complexify x ∈ V then f ⟨complexify x, h⟩ else 0) i).re

theorem realExtension_eq {V : Set (Fin n → ℂ)} (f : C(V, Fin n → ℂ))
    {x : Fin n → ℝ} (hx : complexify x ∈ V) (i : Fin n) :
    realExtension f x i = (f ⟨complexify x, hx⟩ i).re := by
  simp [realExtension, hx]

/-- All real derivatives exist locally, including at boundary points of the cube. -/
theorem realExtension_contDiffAt {V : Set (Fin n → ℂ)} (hV : IsOpen V)
    {f : C(V, Fin n → ℂ)} (hf : HolomorphicOnDomain f) {x : Fin n → ℝ}
    (hx : complexify x ∈ V) (k : WithTop ℕ∞) : ContDiffAt ℝ k (realExtension f) x := by
  classical
  let g (z : Fin n → ℂ) : Fin n → ℂ := if h : z ∈ V then f ⟨z,h⟩ else 0
  have hg : AnalyticAt ℂ g (complexify x) := analyticAt_of_differentiableOn hV hf hx
  have hgr : ContDiffAt ℝ k g (complexify x) := (hg.restrictScalars (𝕜 := ℝ)).contDiffAt
  have hc : ContDiffAt ℝ k (@complexify n) x := by
    apply contDiffAt_pi.mpr
    intro i
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).contDiff.contDiffAt
  apply contDiffAt_pi.mpr
  intro i
  exact Complex.reCLM.contDiff.contDiffAt.comp x
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) i).contDiff.contDiffAt.comp x
      (hgr.comp x hc))

/-- Real analyticity holds throughout the real slice of the open domain. -/
theorem realExtension_analyticAt {V : Set (Fin n → ℂ)} (hV : IsOpen V)
    {f : C(V, Fin n → ℂ)} (hf : HolomorphicOnDomain f) {x : Fin n → ℝ}
    (hx : complexify x ∈ V) : AnalyticAt ℝ (realExtension f) x :=
  (realExtension_contDiffAt hV hf hx ⊤).analyticAt

end CubeH

noncomputable section
namespace CubeDenseBody
open Set OMA.S_mo_425614

abbrev Plane := Fin 2 → ℝ

/-- A sequence containing every rational abscissa in the quarter interval. -/
def q (i : ℕ) : ℝ :=
  max 0 (min (1/4) (((Encodable.decode (α := ℚ) i).getD 0 : ℚ) : ℝ))

lemma q_nonneg (i : ℕ) : 0 ≤ q i := le_max_left _ _
lemma q_le (i : ℕ) : q i ≤ 1/4 := max_le (by norm_num) (min_le_left _ _)

lemma dense_q : Ioo (0:ℝ) (1/4) ⊆ closure (range q) := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (lt_min (show x < 1/4 from hx.2) (show x < x+ε by linarith))
  have r0 : 0 ≤ (r:ℝ) := le_trans hx.1.le hr.le
  have r1 : (r:ℝ) ≤ 1/4 := (lt_min_iff.mp hr').1.le
  refine ⟨r,⟨Encodable.encode r,?_⟩,?_⟩
  · simp only [q,Encodable.encodek,Option.getD_some,min_eq_right r1,max_eq_right r0]
  · rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hr.le)]
    linarith [(lt_min_iff.mp hr').2]

def wt (i : ℕ) : ℝ := (1/2)^i
lemma wt_pos (i : ℕ) : 0 < wt i := by unfold wt; positivity

def coeff (s : Set ℕ) (i : ℕ) : ℝ := by
  classical exact if i ∈ s then wt i else 0
lemma coeff_nonneg (s : Set ℕ) (i : ℕ) : 0 ≤ coeff s i := by
  classical unfold coeff; split_ifs <;> first | exact (wt_pos _).le | rfl
lemma coeff_le (s : Set ℕ) (i : ℕ) : coeff s i ≤ wt i := by
  classical unfold coeff; split_ifs <;> first | rfl | exact (wt_pos _).le
lemma sum_coeff (s : Set ℕ) : Summable (coeff s) :=
  Summable.of_nonneg_of_le (coeff_nonneg s) (coeff_le s) summable_geometric_two
lemma sum_offset (s : Set ℕ) : Summable (fun i => coeff s i * q i) := by
  apply Summable.of_nonneg_of_le (fun i => mul_nonneg (coeff_nonneg s i) (q_nonneg i)) _ (sum_coeff s)
  exact fun i => mul_le_of_le_one_right (coeff_nonneg _ _) (by linarith [q_le i])

def slope (s : Set ℕ) : ℝ := ∑' i, coeff s i
def offset (s : Set ℕ) : ℝ := ∑' i, coeff s i * q i
def line (s : Set ℕ) (x : ℝ) : ℝ := slope s * x - offset s

lemma slope_le (s : Set ℕ) : slope s ≤ 2 := by
  simpa only [slope,wt,tsum_geometric_two] using (sum_coeff s).tsum_le_tsum (coeff_le s)
    (show Summable wt from summable_geometric_two)

lemma offset_nonneg (s : Set ℕ) : 0 ≤ offset s :=
  tsum_nonneg (fun i => mul_nonneg (coeff_nonneg s i) (q_nonneg i))

lemma sum_line (s : Set ℕ) (x : ℝ) : Summable (fun i => coeff s i * (x-q i)) := by
  simpa only [mul_sub] using ((sum_coeff s).mul_right x).sub (sum_offset s)

lemma line_eq (s : Set ℕ) (x : ℝ) : line s x = ∑' i, coeff s i * (x-q i) := by
  simp only [line,slope,offset,mul_sub,(((sum_coeff s).mul_right x).tsum_sub (sum_offset s)),
    (sum_coeff s).tsum_mul_right]

/-- This body is the epigraph, truncated by a rectangle, of the sum of the
positive-part functions with kinks at the abscissas q(i). -/
def body : Set Plane := {p | (0 ≤ p 0 ∧ p 0 ≤ 1/4) ∧ (0 ≤ p 1 ∧ p 1 ≤ 1/2) ∧
  ∀ s : Set ℕ, line s (p 0) ≤ p 1}

lemma body_closed : IsClosed body := by
  have h : IsClosed {p : Plane | ∀ s : Set ℕ, line s (p 0) ≤ p 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_le (by unfold line; fun_prop) (by fun_prop)
  exact ((isClosed_le continuous_const (continuous_apply 0)).inter
    (isClosed_le (continuous_apply 0) continuous_const)).inter
    (((isClosed_le continuous_const (continuous_apply 1)).inter
    (isClosed_le (continuous_apply 1) continuous_const)).inter h)

lemma body_convex : Convex ℝ body := by
  intro z hz v hv a b ha hb hab
  obtain ⟨⟨z0,Z0⟩,⟨z1,Z1⟩,cz⟩ := hz
  obtain ⟨⟨v0,V0⟩,⟨v1,V1⟩,cv⟩ := hv
  change (0 ≤ a*z 0+b*v 0 ∧ a*z 0+b*v 0 ≤ 1/4) ∧
    (0 ≤ a*z 1+b*v 1 ∧ a*z 1+b*v 1 ≤ 1/2) ∧ _
  refine ⟨⟨by positivity,?_⟩,⟨by positivity,?_⟩,fun s => ?_⟩
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr Z0),mul_nonneg hb (sub_nonneg.mpr V0)]
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr Z1),mul_nonneg hb (sub_nonneg.mpr V1)]
  · change line s (a*z 0+b*v 0) ≤ a*z 1+b*v 1
    calc
      _ = a*line s (z 0)+b*line s (v 0) := by
        unfold line
        linear_combination (offset s)*hab
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (cz s) ha) (mul_le_mul_of_nonneg_left (cv s) hb)

lemma body_ball : body ⊆ unitBall 2 := by
  intro z hz
  obtain ⟨⟨z0,Z0⟩,⟨z1,Z1⟩,_⟩ := hz
  change ∑ i, (z i)^2 ≤ 1
  rw [Fin.sum_univ_two]
  nlinarith [mul_nonneg z0 (sub_nonneg.mpr Z0), mul_nonneg z1 (sub_nonneg.mpr Z1)]

def left (x : ℝ) : Set ℕ := {i | q i < x}
def right (x : ℝ) : Set ℕ := {i | q i ≤ x}

lemma maximal (s : Set ℕ) (x : ℝ) : line s x ≤ line (left x) x := by
  rw [line_eq,line_eq]
  apply (sum_line _ _).tsum_le_tsum _ (sum_line _ _)
  intro i
  classical
  by_cases h : i ∈ left x
  · have hi : q i < x := h
    rw [show coeff (left x) i = wt i by simp only [coeff,if_pos h]]
    exact mul_le_mul_of_nonneg_right (coeff_le s i) (sub_nonneg.mpr hi.le)
  · have hi : ¬q i < x := h
    rw [show coeff (left x) i = 0 by simp only [coeff,if_neg h],zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (coeff_nonneg _ _) (sub_nonpos.mpr (le_of_not_gt hi))

lemma same_height (x : ℝ) : line (right x) x = line (left x) x := by
  rw [line_eq,line_eq]
  apply tsum_congr
  intro i
  rcases lt_trichotomy (q i) x with h|h|h
  · simp [coeff,left,right,h,h.le]
  · simp [h]
  · simp [coeff,left,right,not_le.mpr h,not_lt.mpr h.le]

lemma slopes_differ (n : ℕ) : slope (left (q n)) < slope (right (q n)) := by
  apply (sum_coeff _).tsum_lt_tsum (i := n) _ _ (sum_coeff _)
  · intro i
    classical
    by_cases h : i ∈ left (q n)
    · have h' : i ∈ right (q n) := (show q i < q n from h).le
      simp only [coeff,if_pos h,if_pos h',le_refl]
    · rw [show coeff (left (q n)) i = 0 by simp only [coeff,if_neg h]]
      exact coeff_nonneg _ _
  · simpa [coeff,left,right] using wt_pos n

lemma corner (n : ℕ) : ∃ p ∈ body, p 0 = q n ∧ ∃ a b : ℝ, a ≠ b ∧
    (∀ z ∈ body, p 1 + a*(z 0 - p 0) ≤ z 1) ∧
    (∀ z ∈ body, p 1 + b*(z 0 - p 0) ≤ z 1) := by
  let x := q n
  let y := line (left x) x
  have hnon : 0 ≤ y := by simpa [y,line_eq,coeff] using maximal ∅ x
  have hhi : y ≤ 1/2 := by
    dsimp [y,line]
    nlinarith [mul_nonneg (q_nonneg n) (sub_nonneg.mpr (slope_le (left x))),
      q_le n,offset_nonneg (left x)]
  refine ⟨![x,y], ⟨⟨q_nonneg n,q_le n⟩,⟨hnon,hhi⟩,fun s => maximal s x⟩,rfl,
    slope (left x),slope (right x),(slopes_differ n).ne,?_,?_⟩
  · intro z hz
    change line (left x) x + slope (left x)*(z 0-x) ≤ z 1
    have h := hz.2.2 (left x)
    unfold line at *
    linarith only [h]
  · intro z hz
    change line (left x) x + slope (right x)*(z 0-x) ≤ z 1
    rw [← same_height]
    have h := hz.2.2 (right x)
    unfold line at *
    linarith only [h]

lemma body_nonempty : body.Nonempty :=
  let ⟨p,hp,_⟩ := corner 0
  ⟨p,hp⟩

end CubeDenseBody

/-! Dense abscissas of corners force an interval of critical values of a scalar map.
Coordinatewise cosine gives a smooth parametrization of the square with a compact
set of representatives, so the argument includes all faces of the square. -/

noncomputable section

namespace CubeCornerCritical

open Set OMA.S_mo_425614

abbrev Plane := Fin 2 → ℝ

/-- Two lower affine supports with distinct slopes touch the set at the same point. -/
def HasCornerAt (K : Set Plane) (x : ℝ) : Prop :=
  ∃ p ∈ K, p 0 = x ∧ ∃ a b : ℝ, a ≠ b ∧
    (∀ q ∈ K, p 1 + a * (q 0 - p 0) ≤ q 1) ∧
    (∀ q ∈ K, p 1 + b * (q 0 - p 0) ≤ q 1)

/-- Folding each coordinate onto the unit interval. -/
def foldSquare (z : Plane) : Plane := fun i => (Real.cos (z i) + 1) / 2

private def box : Set Plane := {z | ∀ i, z i ∈ Icc 0 Real.pi}

private theorem compact_box : IsCompact box :=
  isCompact_pi_infinite fun _ => isCompact_Icc

theorem foldSquare_mem (z : Plane) : foldSquare z ∈ cube 2 := by
  intro i
  change 0 ≤ (Real.cos (z i) + 1) / 2 ∧ (Real.cos (z i) + 1) / 2 ≤ 1
  constructor <;> linarith [Real.neg_one_le_cos (z i), Real.cos_le_one (z i)]

private theorem foldSquare_covers {p : Plane} (hp : p ∈ cube 2) :
    ∃ z ∈ box, foldSquare z = p := by
  let z : Plane := fun i => Real.arccos (2 * p i - 1)
  refine ⟨z, fun i => ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩
  funext i
  have hi := hp i
  change (Real.cos (Real.arccos (2 * p i - 1)) + 1) / 2 = p i
  rw [Real.cos_arccos (by linarith [hi.1]) (by linarith [hi.2])]
  ring

theorem contDiff_foldSquare : ContDiff ℝ 2 foldSquare := by
  apply contDiff_pi.mpr
  intro i
  unfold foldSquare
  fun_prop

/-- At a common minimum of two distinct support functionals, the derivative of
the first coordinate vanishes. -/
private theorem support_critical {f k : Plane → ℝ} {z : Plane} {a b : ℝ}
    (hf : DifferentiableAt ℝ f z) (hk : DifferentiableAt ℝ k z) (hab : a ≠ b)
    (ha : ∀ w, k z + a * (f w - f z) ≤ k w)
    (hb : ∀ w, k z + b * (f w - f z) ≤ k w) : fderiv ℝ f z = 0 := by
  have deriv_support (s : ℝ) (hs : ∀ w, k z + s * (f w - f z) ≤ k w) :
      fderiv ℝ k z = s • fderiv ℝ f z := by
    have hmin : IsLocalMin (fun w => k w - s * f w) z :=
      Filter.Eventually.of_forall fun w => by dsimp; linarith [hs w]
    exact sub_eq_zero.mp (hmin.hasFDerivAt_eq_zero
      (hk.hasFDerivAt.sub (hf.hasFDerivAt.const_mul s)))
  have eq := (deriv_support a ha).symm.trans (deriv_support b hb)
  ext v
  have h := DFunLike.congr_fun eq v
  change a * (fderiv ℝ f z) v = b * (fderiv ℝ f z) v at h
  exact (mul_eq_zero.mp (show (a - b) * (fderiv ℝ f z) v = 0 by linear_combination h)).resolve_left
    (sub_ne_zero.mpr hab)

/-- For a smooth image of the square, an interval with dense corner abscissas
is contained in the critical values of one globally smooth scalar function. -/
theorem interval_critical_values {K : Set Plane} {D : Set ℝ} {g : Plane → Plane}
    {U : Set Plane} (hU : IsOpen U) (hcube : cube 2 ⊆ U) (hg : ContDiffOn ℝ 2 g U)
    (himg : g '' cube 2 = K) (hdense : Ioo (0 : ℝ) (1/4) ⊆ closure D)
    (hcorner : ∀ x ∈ D, HasCornerAt K x) :
    ∃ f : Plane → ℝ, ContDiff ℝ 2 f ∧ Ioo (0 : ℝ) (1/4) ⊆ f '' {z | fderiv ℝ f z = 0} := by
  let G : Plane → Plane := g ∘ foldSquare
  have hG : ContDiff ℝ 2 G := by
    rw [contDiff_iff_contDiffAt]
    intro z
    exact (hg.contDiffAt (hU.mem_nhds (hcube (foldSquare_mem z)))).comp z
      contDiff_foldSquare.contDiffAt
  let f : Plane → ℝ := fun z => G z 0
  let k : Plane → ℝ := fun z => G z 1
  have hf : ContDiff ℝ 2 f := contDiff_pi.mp hG 0
  have hk : ContDiff ℝ 2 k := contDiff_pi.mp hG 1
  let C : Set Plane := {z | fderiv ℝ f z = 0}
  have hC : IsClosed C := isClosed_eq (hf.continuous_fderiv (by decide)) continuous_const
  have hclosed : IsClosed (f '' (box ∩ C)) :=
    ((compact_box.inter_right hC).image hf.continuous).isClosed
  have maps (z : Plane) : G z ∈ K := himg ▸ mem_image_of_mem g (foldSquare_mem z)
  have hD : D ⊆ f '' (box ∩ C) := by
    intro x hx
    obtain ⟨p, hp, hp0, a, b, hab, ha, hb⟩ := hcorner x hx
    obtain ⟨y, hy, hyp⟩ := himg ▸ hp
    obtain ⟨z, hz, hzy⟩ := foldSquare_covers hy
    have hzp : G z = p := by change g (foldSquare z) = p; rw [hzy, hyp]
    have hcrit : fderiv ℝ f z = 0 := by
      apply support_critical (k := k) ((hf.differentiable (by decide)).differentiableAt)
        ((hk.differentiable (by decide)).differentiableAt) hab
      · intro w
        simpa only [f, k, hzp] using ha (G w) (maps w)
      · intro w
        simpa only [f, k, hzp] using hb (G w) (maps w)
    exact ⟨z, ⟨hz, hcrit⟩, (congrFun hzp 0).trans hp0⟩
  exact ⟨f, hf, hdense.trans ((closure_minimal hD hclosed).trans (image_mono inter_subset_right))⟩


end CubeCornerCritical

/-
SPDX-License-Identifier: Apache-2.0
Adapted from human-ai-mathematics/kls-lean (Apache License 2.0):
https://github.com/human-ai-mathematics/kls-lean/tree/79fbe1afad6273224b47503cf4fb305890b6266a/formalization/FunctionalInequalities/Analysis/Sard
Sources: TaylorRemainder.lean, QuadraticCover.lean, Planar.lean.
Changes: extracted the planar proof and its dependencies into one Lean 4.33.1
module.
-/

/-! # Critical values of a scalar function on the plane -/

noncomputable section

open Set Metric

namespace FunctionalInequalities.Analysis

universe u

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
/-- Order zero: uniform continuity on a compact set, with the nearby point outside it. -/
private lemma exists_uniform_zero_remainder {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : V → F} {K : Set V} (hf : Continuous f) (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y : V, ‖y - x‖ < δ → ‖f y - f x‖ ≤ ε := by
  have hunif := hK.uniformContinuousAt_of_continuousAt f
    (fun _ _ ↦ hf.continuousAt) (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, hclose⟩ := Metric.mem_uniformity_dist.mp hunif
  refine ⟨δ, hδ, fun x hx y hy => ?_⟩
  have hd : dist x y < δ := by rwa [dist_eq_norm, norm_sub_rev]
  have h : dist (f x) (f y) < ε := hclose hd hx
  rw [dist_eq_norm, norm_sub_rev] at h
  exact h.le

/-- One mean-value step: a power bound on the derivative over a ball raises the power. -/
private lemma norm_sub_le_of_norm_fderiv_pow_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : V → F} (hf : Differentiable ℝ f) {x : V} {δ C : ℝ} (hC : 0 ≤ C)
    {m : ℕ} (h : ∀ z ∈ ball x δ, ‖fderiv ℝ f z‖ ≤ C * ‖z - x‖ ^ m)
    {y : V} (hy : ‖y - x‖ < δ) :
    ‖f y - f x‖ ≤ C * ‖y - x‖ ^ (m + 1) := by
  have hbound : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ f z‖ ≤ C * ‖y - x‖ ^ m := by
    intro z hz
    have hn := norm_sub_le_of_mem_segment hz
    have hzb : z ∈ ball x δ := by
      simpa [mem_ball, dist_eq_norm] using hn.trans_lt hy
    exact (h z hzb).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn m) hC)
  have hmv := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hf z) hbound (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  calc ‖f y - f x‖ ≤ C * ‖y - x‖ ^ m * ‖y - x‖ := hmv
    _ = C * ‖y - x‖ ^ (m + 1) := by ring

/-- The inductive step: a uniform order-`m` bound for `fderiv f` gives the order-`m+1` bound
for `f` at points where all derivatives of order `1` to `m+1` vanish. -/
private lemma pow_remainder_step {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → F} {K : Set V} {m : ℕ} {ε δ : ℝ} (hf : ContDiff ℝ (m + 1 : ℕ) f) (hε : 0 ≤ ε)
    (h : ∀ x ∈ K, (∀ k : ℕ, 1 ≤ k → k ≤ m → iteratedFDeriv ℝ k (fderiv ℝ f) x = 0) →
      ∀ z : V, ‖z - x‖ < δ → ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ ε * ‖z - x‖ ^ m) :
    ∀ x ∈ K, (∀ k : ℕ, 1 ≤ k → k ≤ m + 1 → iteratedFDeriv ℝ k f x = 0) →
      ∀ y : V, ‖y - x‖ < δ → ‖f y - f x‖ ≤ ε * ‖y - x‖ ^ (m + 1) := by
  intro x hx hflat y hy
  have hflat' : ∀ k : ℕ, 1 ≤ k → k ≤ m → iteratedFDeriv ℝ k (fderiv ℝ f) x = 0 := by
    intro k hk1 hkm
    refine norm_eq_zero.mp ?_
    rw [norm_iteratedFDeriv_fderiv, hflat (k + 1) (by omega) (by omega)]
    simp
  have hf1 : fderiv ℝ f x = 0 := by
    refine norm_eq_zero.mp ?_
    rw [← norm_iteratedFDeriv_one, hflat 1 le_rfl (by omega)]
    simp
  have hderiv : ∀ z ∈ ball x δ, ‖fderiv ℝ f z‖ ≤ ε * ‖z - x‖ ^ m := by
    intro z hz
    have hz' : ‖z - x‖ < δ := by simpa [mem_ball, dist_eq_norm] using hz
    simpa [hf1] using h x hx hflat' z hz'
  exact norm_sub_le_of_norm_fderiv_pow_le
    (hf.differentiable (by exact_mod_cast Nat.succ_ne_zero m)) hε hderiv hy

/-- The order-`n` uniform remainder for maps into an arbitrary normed space of the same
universe as the domain. The public real-valued statement below removes that restriction. -/
private theorem pow_remainder_aux {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ∀ (n : ℕ) {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : W → F} {K : Set W},
      IsCompact K → ContDiff ℝ (n : ℕ) f → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ K, (∀ k : ℕ, 1 ≤ k → k ≤ n → iteratedFDeriv ℝ k f x = 0) →
          ∀ y : W, ‖y - x‖ < δ → ‖f y - f x‖ ≤ ε * ‖y - x‖ ^ n := by
  intro n
  induction n with
  | zero =>
    intro F _ _ f K hK hf ε hε
    obtain ⟨δ, hδ, h⟩ := exists_uniform_zero_remainder hf.continuous hK hε
    exact ⟨δ, hδ, fun x hx _ y hy => by simpa using h x hx y hy⟩
  | succ m ih =>
    intro F _ _ f K hK hf ε hε
    have hdf : ContDiff ℝ (m : ℕ) (fderiv ℝ f) := hf.fderiv_right (by exact_mod_cast le_refl _)
    obtain ⟨δ, hδ, h⟩ := ih hK hdf ε hε
    exact ⟨δ, hδ, pow_remainder_step hf hε.le h⟩

/-- At points of a compact set where every derivative of order `1` to `n` vanishes, a `C^n`
real-valued function has a uniform remainder of order `n`. No finite-dimensionality,
completeness, inner product or measure structure on the domain is required. -/
theorem exists_uniform_pow_remainder {u : V → ℝ} {K : Set V} {n : ℕ}
    (hu : ContDiff ℝ (n : ℕ) u) (hK : IsCompact K) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ K, (∀ k : ℕ, 1 ≤ k → k ≤ n → iteratedFDeriv ℝ k u x = 0) →
        ∀ y : V, ‖y - x‖ < δ → |u y - u x| ≤ ε * ‖y - x‖ ^ n := by
  intro ε hε
  cases n with
  | zero =>
    obtain ⟨δ, hδ, h⟩ := exists_uniform_zero_remainder hu.continuous hK hε
    exact ⟨δ, hδ, fun x hx _ y hy => by
      simpa [Real.norm_eq_abs] using h x hx y hy⟩
  | succ m =>
    have hdf : ContDiff ℝ (m : ℕ) (fderiv ℝ u) := hu.fderiv_right (by exact_mod_cast le_refl _)
    obtain ⟨δ, hδ, h⟩ := pow_remainder_aux m hK hdf ε hε
    refine ⟨δ, hδ, fun x hx hflat y hy => ?_⟩
    simpa [Real.norm_eq_abs] using pow_remainder_step hu hε.le h x hx hflat y hy

/-- At points of a compact set where the first two derivatives vanish, a `C²` function
has a uniform quadratic remainder bound. No finite-dimensionality, completeness,
inner product or measure structure on the domain is required. -/
theorem exists_uniform_quadratic_remainder {u : V → ℝ} {K : Set V}
    (hu : ContDiff ℝ 2 u) (hK : IsCompact K) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ K, fderiv ℝ u x = 0 → iteratedFDeriv ℝ 2 u x = 0 →
        ∀ y : V, ‖y - x‖ < δ → |u y - u x| ≤ ε * ‖y - x‖ ^ 2 := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ :=
    exists_uniform_pow_remainder (n := 2) (by exact_mod_cast hu) hK ε hε
  refine ⟨δ, hδ, fun x hx h1 h2 y hy => h x hx ?_ y hy⟩
  intro k hk1 hk2
  rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
  · refine norm_eq_zero.mp ?_
    rw [norm_iteratedFDeriv_one, h1]
    simp
  · exact h2

end FunctionalInequalities.Analysis

end

noncomputable section

open Set MeasureTheory

namespace FunctionalInequalities.Analysis

/-- Two reals in a common half-open grid cell of width `r` are less than `r` apart. -/
private lemma abs_sub_lt_of_floor_div_eq {a b r : ℝ} (hr : 0 < r)
    (h : ⌊a / r⌋ = ⌊b / r⌋) : |a - b| < r := by
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor h
  rwa [← sub_div, abs_div, abs_of_pos hr, div_lt_one hr] at h1

/-- A bounded subset of the line on which `f` has a quadratic modulus of continuity with a
**fixed** constant has Lebesgue null image. No measurability of the set or of its image is
required, and `f` is arbitrary off the set. In dimension one the cell count `O(r⁻¹)` already
beats the image length `O(r²)`, so no `ε`-refinement of the constant is needed; the planar
statement below does need one. -/
theorem volume_image_eq_zero_of_quadratic_bound {A : Set ℝ} {f : ℝ → ℝ} {C : ℝ}
    (hA : Bornology.IsBounded A)
    (hC : ∀ x ∈ A, ∀ y ∈ A, |f y - f x| ≤ C * |y - x| ^ 2) :
    (volume : Measure ℝ) (f '' A) = 0 := by
  classical
  obtain ⟨R, hR, hAR⟩ := hA.exists_pos_norm_le
  set D : ℝ := max C 0 with hDdef
  have hD : 0 ≤ D := le_max_right _ _
  have hCD : ∀ x ∈ A, ∀ y ∈ A, |f y - f x| ≤ D * |y - x| ^ 2 := fun x hx y hy =>
    (hC x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have key : ∀ r : ℝ, 0 < r → r ≤ 1 →
      (volume : Measure ℝ) (f '' A) ≤ ENNReal.ofReal (2 * D * (2 * R + 3) * r) := by
    intro r hr _
    set M : ℤ := ⌈R / r⌉ with hMdef
    have hM0 : (0 : ℤ) ≤ M := Int.ceil_nonneg (div_pos hR hr).le
    set S : Finset ℤ := Finset.Icc (-M) M with hSdef
    have hchoice : ∀ c : ℤ, ∃ z : ℝ, (∃ x, x ∈ A ∧ ⌊x / r⌋ = c) → z ∈ A ∧ ⌊z / r⌋ = c := by
      intro c
      by_cases h : ∃ x, x ∈ A ∧ ⌊x / r⌋ = c
      · obtain ⟨x, hx⟩ := h
        exact ⟨x, fun _ => hx⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose g hg using hchoice
    set I : ℤ → Set ℝ := fun c => Icc (f (g c) - D * r ^ 2) (f (g c) + D * r ^ 2) with hIdef
    have hIvol : ∀ c, (volume : Measure ℝ) (I c) ≤ ENNReal.ofReal (2 * D * r ^ 2) := by
      intro c
      rw [hIdef, Real.volume_Icc]
      exact le_of_eq (by ring_nf)
    have hcover : f '' A ⊆ ⋃ c ∈ S, I c := by
      rintro _ ⟨y, hy, rfl⟩
      have habs : |y| ≤ R := by simpa [Real.norm_eq_abs] using hAR y hy
      have hmemS : ⌊y / r⌋ ∈ S := by
        have hub : ⌊y / r⌋ ≤ M :=
          (Int.floor_le_floor (div_le_div_of_nonneg_right (abs_le.mp habs).2 hr.le)).trans
            (Int.floor_le_ceil (R / r))
        have hlb : -M ≤ ⌊y / r⌋ := by
          have := Int.floor_le_floor
            (div_le_div_of_nonneg_right (abs_le.mp habs).1 hr.le)
          rwa [neg_div, Int.floor_neg] at this
        exact Finset.mem_Icc.mpr ⟨hlb, hub⟩
      obtain ⟨hgA, hgq⟩ := hg ⌊y / r⌋ ⟨y, hy, rfl⟩
      have hclose : |y - g ⌊y / r⌋| < r := abs_sub_lt_of_floor_div_eq hr hgq.symm
      have hsq : |y - g ⌊y / r⌋| ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hclose.le 2
      have hle : |f y - f (g ⌊y / r⌋)| ≤ D * r ^ 2 :=
        (hCD (g ⌊y / r⌋) hgA y hy).trans (mul_le_mul_of_nonneg_left hsq hD)
      obtain ⟨hl, hu⟩ := abs_le.mp hle
      exact mem_biUnion hmemS ⟨by linarith, by linarith⟩
    have hcard : (S.card : ℝ) = 2 * (M : ℝ) + 1 := by
      have hN : ((Finset.Icc (-M) M).card : ℤ) = 2 * M + 1 := by
        rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
        omega
      rw [hSdef]
      exact_mod_cast hN
    have hMr : (M : ℝ) * r < R + r := by
      have h1 : (M : ℝ) < R / r + 1 := Int.ceil_lt_add_one _
      have := mul_lt_mul_of_pos_right h1 hr
      rwa [add_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hr)] at this
    have hMR : (2 * (M : ℝ) + 1) * r ≤ 2 * R + 3 := by
      have hexp : (2 * (M : ℝ) + 1) * r = 2 * ((M : ℝ) * r) + r := by ring
      rw [hexp]; linarith
    have hreal : (S.card : ℝ) * (2 * D * r ^ 2) ≤ 2 * D * (2 * R + 3) * r := by
      calc (S.card : ℝ) * (2 * D * r ^ 2)
          = (2 * D * r) * ((2 * (M : ℝ) + 1) * r) := by rw [hcard]; ring
        _ ≤ (2 * D * r) * (2 * R + 3) :=
              mul_le_mul_of_nonneg_left hMR (by positivity)
        _ = 2 * D * (2 * R + 3) * r := by ring
    calc (volume : Measure ℝ) (f '' A)
        ≤ (volume : Measure ℝ) (⋃ c ∈ S, I c) := measure_mono hcover
      _ ≤ ∑ c ∈ S, (volume : Measure ℝ) (I c) := measure_biUnion_finset_le _ _
      _ ≤ S.card • ENNReal.ofReal (2 * D * r ^ 2) :=
            Finset.sum_le_card_nsmul _ _ _ (fun c _ => hIvol c)
      _ = ENNReal.ofReal ((S.card : ℝ) * (2 * D * r ^ 2)) := by
            rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast S.card,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg S.card)]
      _ ≤ ENNReal.ofReal (2 * D * (2 * R + 3) * r) := ENNReal.ofReal_le_ofReal hreal
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  have hE : (0 : ℝ) < 2 * D * (2 * R + 3) + 1 := by positivity
  have hηR : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη
  set r : ℝ := min 1 ((η : ℝ) / (2 * D * (2 * R + 3) + 1)) with hrdef
  have hr : 0 < r := lt_min one_pos (div_pos hηR hE)
  have hbound : 2 * D * (2 * R + 3) * r ≤ (η : ℝ) := by
    have hle : r ≤ (η : ℝ) / (2 * D * (2 * R + 3) + 1) := min_le_right _ _
    have hnn : (0 : ℝ) ≤ 2 * D * (2 * R + 3) := by positivity
    calc 2 * D * (2 * R + 3) * r ≤ (2 * D * (2 * R + 3) + 1) * r := by nlinarith
      _ ≤ (2 * D * (2 * R + 3) + 1) * ((η : ℝ) / (2 * D * (2 * R + 3) + 1)) :=
            mul_le_mul_of_nonneg_left hle hE.le
      _ = (η : ℝ) := by field_simp
  refine (key r hr (min_le_left _ _)).trans ?_
  rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hbound

/-- A bounded subset of `Fin n → ℝ` on which `f` has a uniform `o(‖y-x‖ⁿ)` modulus has
Lebesgue null image. No measurability of the set or of its image is required, and `f` is
arbitrary off the set. The exponent must match the dimension: the grid has `O(r⁻ⁿ)` cells and
each image interval has length `O(ε rⁿ)`, and only then is the product free of `r`. -/
theorem volume_image_eq_zero_of_oscillation_pow {n : ℕ} {A : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hA : Bornology.IsBounded A)
    (hosc : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ A, ∀ y ∈ A, ‖y - x‖ < δ → |f y - f x| ≤ ε * ‖y - x‖ ^ n) :
    (volume : Measure ℝ) (f '' A) = 0 := by
  classical
  obtain ⟨R, hR, hAR⟩ := hA.exists_pos_norm_le
  have key : ∀ ε : ℝ, 0 < ε →
      (volume : Measure ℝ) (f '' A) ≤ ENNReal.ofReal (2 * (2 * R + 3) ^ n * ε) := by
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := hosc ε hε
    set r : ℝ := min δ 1 with hrdef
    have hr : 0 < r := lt_min hδ one_pos
    have hrδ : r ≤ δ := min_le_left _ _
    have hr1 : r ≤ 1 := min_le_right _ _
    set q : (Fin n → ℝ) → (Fin n → ℤ) := fun x i => ⌊x i / r⌋ with hqdef
    set M : ℤ := ⌈R / r⌉ with hMdef
    have hM0 : (0 : ℤ) ≤ M := Int.ceil_nonneg (div_pos hR hr).le
    set S : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n => Finset.Icc (-M) M with hSdef
    have hchoice : ∀ c : Fin n → ℤ, ∃ z : Fin n → ℝ,
        (∃ x, x ∈ A ∧ q x = c) → z ∈ A ∧ q z = c := by
      intro c
      by_cases h : ∃ x, x ∈ A ∧ q x = c
      · obtain ⟨x, hx⟩ := h
        exact ⟨x, fun _ => hx⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose g hg using hchoice
    set I : (Fin n → ℤ) → Set ℝ :=
      fun c => Icc (f (g c) - ε * r ^ n) (f (g c) + ε * r ^ n) with hIdef
    have hIvol : ∀ c, (volume : Measure ℝ) (I c) ≤ ENNReal.ofReal (2 * ε * r ^ n) := by
      intro c
      rw [hIdef, Real.volume_Icc]
      exact le_of_eq (by ring_nf)
    have hcover : f '' A ⊆ ⋃ c ∈ S, I c := by
      rintro _ ⟨y, hy, rfl⟩
      have hnorm : ‖y‖ ≤ R := hAR y hy
      have hcoord : ∀ i : Fin n, |y i| ≤ R :=
        fun i => (Real.norm_eq_abs (y i) ▸ norm_le_pi_norm y i).trans hnorm
      have hmemS : q y ∈ S := by
        rw [hSdef, Fintype.mem_piFinset]
        intro i
        have hub : ⌊y i / r⌋ ≤ M :=
          (Int.floor_le_floor (div_le_div_of_nonneg_right (abs_le.mp (hcoord i)).2 hr.le)).trans
            (Int.floor_le_ceil (R / r))
        have hlb : -M ≤ ⌊y i / r⌋ := by
          have := Int.floor_le_floor
            (div_le_div_of_nonneg_right (abs_le.mp (hcoord i)).1 hr.le)
          rwa [neg_div, Int.floor_neg] at this
        exact Finset.mem_Icc.mpr ⟨hlb, hub⟩
      obtain ⟨hgA, hgq⟩ := hg (q y) ⟨y, hy, rfl⟩
      have hclose : ‖y - g (q y)‖ < r := by
        rw [pi_norm_lt_iff hr]
        intro i
        have hi : ⌊y i / r⌋ = ⌊g (q y) i / r⌋ := (congrFun hgq i).symm
        simpa [Real.norm_eq_abs] using abs_sub_lt_of_floor_div_eq hr hi
      have hosc' := hd (g (q y)) hgA y hy (hclose.trans_le hrδ)
      have hsq : ‖y - g (q y)‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg _) hclose.le n
      have hle : |f y - f (g (q y))| ≤ ε * r ^ n :=
        hosc'.trans (mul_le_mul_of_nonneg_left hsq hε.le)
      obtain ⟨hl, hu⟩ := abs_le.mp hle
      exact mem_biUnion hmemS ⟨by linarith, by linarith⟩
    have hcard : (S.card : ℝ) = (2 * (M : ℝ) + 1) ^ n := by
      have hNR : ((Finset.Icc (-M) M).card : ℝ) = 2 * (M : ℝ) + 1 := by
        have hN : ((Finset.Icc (-M) M).card : ℤ) = 2 * M + 1 := by
          rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
          omega
        exact_mod_cast hN
      rw [hSdef, Fintype.card_piFinset, Nat.cast_prod, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, hNR]
    have hMr : (M : ℝ) * r < R + r := by
      have h1 : (M : ℝ) < R / r + 1 := Int.ceil_lt_add_one _
      have := mul_lt_mul_of_pos_right h1 hr
      rwa [add_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hr)] at this
    have hMR : (2 * (M : ℝ) + 1) * r ≤ 2 * R + 3 := by
      have hexp : (2 * (M : ℝ) + 1) * r = 2 * ((M : ℝ) * r) + r := by ring
      rw [hexp]; linarith
    have hMnn : (0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM0
    have hnn : 0 ≤ (2 * (M : ℝ) + 1) * r := mul_nonneg (by linarith) hr.le
    have hreal : (S.card : ℝ) * (2 * ε * r ^ n) ≤ 2 * (2 * R + 3) ^ n * ε := by
      have hsq : ((2 * (M : ℝ) + 1) * r) ^ n ≤ (2 * R + 3) ^ n :=
        pow_le_pow_left₀ hnn hMR n
      calc (S.card : ℝ) * (2 * ε * r ^ n)
          = 2 * ε * ((2 * (M : ℝ) + 1) * r) ^ n := by rw [hcard, mul_pow]; ring
        _ ≤ 2 * ε * (2 * R + 3) ^ n := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 2 * (2 * R + 3) ^ n * ε := by ring
    calc (volume : Measure ℝ) (f '' A)
        ≤ (volume : Measure ℝ) (⋃ c ∈ S, I c) := measure_mono hcover
      _ ≤ ∑ c ∈ S, (volume : Measure ℝ) (I c) := measure_biUnion_finset_le _ _
      _ ≤ S.card • ENNReal.ofReal (2 * ε * r ^ n) :=
            Finset.sum_le_card_nsmul _ _ _ (fun c _ => hIvol c)
      _ = ENNReal.ofReal ((S.card : ℝ) * (2 * ε * r ^ n)) := by
            rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast S.card,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg S.card)]
      _ ≤ ENNReal.ofReal (2 * (2 * R + 3) ^ n * ε) := ENNReal.ofReal_le_ofReal hreal
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  have hC : (0 : ℝ) < 2 * (2 * R + 3) ^ n := by positivity
  have hηR : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη
  have hkey := key ((η : ℝ) / (2 * (2 * R + 3) ^ n)) (div_pos hηR hC)
  rw [mul_div_cancel₀ _ (ne_of_gt hC)] at hkey
  simpa [ENNReal.ofReal_coe_nnreal] using hkey

/-- A bounded planar set whose image oscillates quadratically in the mutual distance has
Lebesgue null image. No measurability of the set or of its image is required, and `f` is
arbitrary off the set. -/
theorem volume_image_eq_zero_of_quadratic_oscillation
    {A : Set (Fin 2 → ℝ)} {f : (Fin 2 → ℝ) → ℝ} (hA : Bornology.IsBounded A)
    (hosc : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ A, ∀ y ∈ A, ‖y - x‖ < δ → |f y - f x| ≤ ε * ‖y - x‖ ^ 2) :
    (volume : Measure ℝ) (f '' A) = 0 :=
  volume_image_eq_zero_of_oscillation_pow hA hosc

/-- The second-order flat points of a `C²` function on a planar compact set have null
image. Flatness is imposed pointwise on the subset, not on all of `K`, and the subset is
not assumed measurable. -/
theorem volume_image_flat_eq_zero {u : (Fin 2 → ℝ) → ℝ} {K : Set (Fin 2 → ℝ)}
    (hu : ContDiff ℝ 2 u) (hK : IsCompact K) :
    (volume : Measure ℝ)
      (u '' {x ∈ K | fderiv ℝ u x = 0 ∧ iteratedFDeriv ℝ 2 u x = 0}) = 0 := by
  refine volume_image_eq_zero_of_quadratic_oscillation
    (hK.isBounded.subset fun x hx => hx.1) ?_
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := exists_uniform_quadratic_remainder hu hK ε hε
  exact ⟨δ, hδ, fun x hx y _ hxy => h x hx.1 hx.2.1 hx.2.2 y hxy⟩

/-- The second-order flat points of a `C²` function on the whole plane have null image.
Countable exhaustion of the compact statement; no boundedness or measurability hypothesis
survives. -/
theorem volume_image_flat_univ_eq_zero {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) :
    (volume : Measure ℝ)
      (u '' {x | fderiv ℝ u x = 0 ∧ iteratedFDeriv ℝ 2 u x = 0}) = 0 := by
  have hcover : {x : Fin 2 → ℝ | fderiv ℝ u x = 0 ∧ iteratedFDeriv ℝ 2 u x = 0}
      = ⋃ n : ℕ, {x ∈ Metric.closedBall (0 : Fin 2 → ℝ) n |
          fderiv ℝ u x = 0 ∧ iteratedFDeriv ℝ 2 u x = 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, Metric.mem_closedBall]
    refine ⟨fun hx => ?_, fun ⟨_, _, hx⟩ => hx⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (dist x 0)
    exact ⟨n, hn, hx⟩
  rw [hcover, image_iUnion]
  exact measure_iUnion_null fun n =>
    volume_image_flat_eq_zero hu (isCompact_closedBall _ _)

end FunctionalInequalities.Analysis

end

noncomputable section

open Set MeasureTheory Metric

namespace FunctionalInequalities.Analysis

/-- The two coordinates of `Fin 2 → ℝ` split every vector; `1 - i` is the other index. -/
private lemma decomp_fin_two (i : Fin 2) (v : Fin 2 → ℝ) :
    v = v i • Pi.single i (1 : ℝ) + v (1 - i) • Pi.single (1 - i) (1 : ℝ) := by
  funext k
  fin_cases i <;> fin_cases k <;> simp

private lemma apply_decomp_fin_two (α : (Fin 2 → ℝ) →L[ℝ] ℝ) (i : Fin 2) (v : Fin 2 → ℝ) :
    α v = v i * α (Pi.single i (1 : ℝ)) + v (1 - i) * α (Pi.single (1 - i) (1 : ℝ)) := by
  have h := congrArg α (decomp_fin_two i v)
  simpa [smul_eq_mul] using h

private lemma norm_le_abs_add_abs (i : Fin 2) (v : Fin 2 → ℝ) :
    ‖v‖ ≤ |v i| + |v (1 - i)| := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro k
  fin_cases i <;> fin_cases k <;> simp only [Real.norm_eq_abs] <;> simp

private lemma exists_apply_single_ne_zero {α : (Fin 2 → ℝ) →L[ℝ] ℝ} (hα : α ≠ 0) :
    ∃ i : Fin 2, α (Pi.single i (1 : ℝ)) ≠ 0 := by
  by_contra h
  push Not at h
  refine hα (ContinuousLinearMap.ext fun v => ?_)
  rw [apply_decomp_fin_two α 0 v, h 0, h (1 - 0)]
  simp

/-- A nonzero functional on the plane makes the region where it is small a Lipschitz graph
over one of the two coordinates. Elementary linear algebra; no implicit function theorem. -/
private lemma exists_graph_direction {α : (Fin 2 → ℝ) →L[ℝ] ℝ} (hα : α ≠ 0) :
    ∃ (j : Fin 2) (ε L : ℝ), 0 < ε ∧ 0 < L ∧
      ∀ v : Fin 2 → ℝ, |α v| ≤ ε * ‖v‖ → ‖v‖ ≤ L * |v j| := by
  obtain ⟨i, hi⟩ := exists_apply_single_ne_zero hα
  set A : ℝ := α (Pi.single i (1 : ℝ)) with hAdef
  set B : ℝ := α (Pi.single (1 - i) (1 : ℝ)) with hBdef
  have ha : 0 < |A| := abs_pos.mpr hi
  have hb : 0 ≤ |B| := abs_nonneg _
  refine ⟨1 - i, |A| / 4, 4 * (|A| / 4 + |B|) / (3 * |A|) + 1, by positivity, by positivity, ?_⟩
  intro v hv
  have hdec := apply_decomp_fin_two α i v
  have hsum := norm_le_abs_add_abs i v
  have hiA : v i * A = α v - v (1 - i) * B := by rw [hdec]; ring
  have h1 : |A| * |v i| ≤ |α v| + |B| * |v (1 - i)| := by
    calc |A| * |v i| = |v i * A| := by rw [abs_mul]; ring
      _ = |α v - v (1 - i) * B| := by rw [hiA]
      _ ≤ |α v| + |v (1 - i) * B| := abs_sub _ _
      _ = |α v| + |B| * |v (1 - i)| := by rw [abs_mul]; ring
  have h2 : |α v| ≤ |A| / 4 * (|v i| + |v (1 - i)|) :=
    hv.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  have h3 : 3 * |A| / 4 * |v i| ≤ (|A| / 4 + |B|) * |v (1 - i)| := by nlinarith
  have h4 : |v i| ≤ 4 * (|A| / 4 + |B|) / (3 * |A|) * |v (1 - i)| := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 3 * |A|)]
    linarith
  have hexp : (4 * (|A| / 4 + |B|) / (3 * |A|) + 1) * |v (1 - i)|
      = 4 * (|A| / 4 + |B|) / (3 * |A|) * |v (1 - i)| + |v (1 - i)| := by ring
  rw [hexp]
  linarith

/-- Mean-value quadratic bound at a critical point, with a fixed second-derivative bound on a
ball. Unlike the flat-point remainder this keeps a genuine constant. -/
private lemma abs_sub_le_of_fderiv_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : V → ℝ} {x₀ : V} {δ M : ℝ} (hu : ContDiff ℝ 2 u) (hδ : 0 < δ)
    (hM : ∀ z ∈ ball x₀ δ, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ M)
    {x : V} (hx : x ∈ ball x₀ δ) (hx1 : fderiv ℝ u x = 0) {y : V} (hy : y ∈ ball x₀ δ) :
    |u y - u x| ≤ M * ‖y - x‖ ^ 2 := by
  have hM0 : 0 ≤ M :=
    le_trans (ContinuousLinearMap.opNorm_nonneg _) (hM x₀ (mem_ball_self hδ))
  have hdu : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hdf : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable (by norm_num)
  have hfirst : ∀ z ∈ ball x₀ δ, ‖fderiv ℝ u z‖ ≤ M * ‖z - x‖ := by
    intro z hz
    simpa [hx1] using (convex_ball x₀ δ).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hdf z) hM hx hz
  have hseg : segment ℝ x y ⊆ ball x₀ δ := (convex_ball x₀ δ).segment_subset hx hy
  have hbound : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ u z‖ ≤ M * ‖y - x‖ := fun z hz =>
    (hfirst z (hseg hz)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) hM0)
  have h := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hdu z) hbound (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  simpa [Real.norm_eq_abs, pow_two, mul_assoc] using h

/-- Near a point with nonvanishing second derivative, the critical set of `u` is a Lipschitz
graph over one coordinate, so the quadratic bound at critical points collapses to the
one-dimensional covering lemma. Criticality at the base point is not needed. -/
private lemma exists_ball_image_critical_null {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u)
    {x₀ : Fin 2 → ℝ} (h2 : iteratedFDeriv ℝ 2 u x₀ ≠ 0) :
    ∃ δ > 0, (volume : Measure ℝ) (u '' ({x | fderiv ℝ u x = 0} ∩ ball x₀ δ)) = 0 := by
  classical
  have hdf : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable (by norm_num)
  set T : (Fin 2 → ℝ) →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] ℝ) := fderiv ℝ (fderiv ℝ u) x₀ with hTdef
  have hT : T ≠ 0 := by
    intro h
    refine h2 (norm_eq_zero.mp ?_)
    have hn : ‖T‖ = 0 := by rw [h]; exact ContinuousLinearMap.opNorm_zero
    rw [hTdef] at hn
    simpa [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv] using hn
  obtain ⟨v₀, hv₀⟩ : ∃ v, T v ≠ 0 := by
    by_contra h
    push Not at h
    exact hT (ContinuousLinearMap.ext h)
  obtain ⟨w, hw⟩ : ∃ w, (T v₀) w ≠ 0 := by
    by_contra h
    push Not at h
    exact hv₀ (ContinuousLinearMap.ext h)
  set α : (Fin 2 → ℝ) →L[ℝ] ℝ := T.flip w with hαdef
  have hα : α ≠ 0 := by
    intro h
    exact hw (by simpa [hαdef] using congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ => L v₀) h)
  obtain ⟨j, ε, L, hε, hL, hlip⟩ := exists_graph_direction hα
  have hZc : Continuous fun z => fderiv ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous_fderiv (by norm_num)
  set η : ℝ := min (ε / (‖w‖ + 1)) 1 with hηdef
  have hη : 0 < η := lt_min (div_pos hε (by positivity)) one_pos
  obtain ⟨δ, hδ, hδZ⟩ :
      ∃ δ > 0, ∀ z ∈ ball x₀ δ, ‖fderiv ℝ (fderiv ℝ u) z - T‖ ≤ η := by
    have hnc : Continuous fun z => dist (fderiv ℝ (fderiv ℝ u) z) T :=
      hZc.dist continuous_const
    have hx₀ : x₀ ∈ {z : Fin 2 → ℝ | dist (fderiv ℝ (fderiv ℝ u) z) T < η} := by
      have hd : dist (fderiv ℝ (fderiv ℝ u) x₀) T = 0 := by rw [← hTdef]; exact dist_self T
      simpa [hd] using hη
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hnc continuous_const) x₀ hx₀
    refine ⟨δ, hδ, fun z hz => ?_⟩
    have h : dist (fderiv ℝ (fderiv ℝ u) z) T < η := hball hz
    have hconv : ‖fderiv ℝ (fderiv ℝ u) z - T‖ = dist (fderiv ℝ (fderiv ℝ u) z) T :=
      (dist_eq_norm (fderiv ℝ (fderiv ℝ u) z) T).symm
    rw [hconv]
    exact h.le
  set M : ℝ := ‖T‖ + 1 with hMdef
  have hTnn : (0 : ℝ) ≤ ‖T‖ := ContinuousLinearMap.opNorm_nonneg T
  have hM0 : (0 : ℝ) ≤ M := by rw [hMdef]; linarith
  have hMb : ∀ z ∈ ball x₀ δ, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ M := by
    intro z hz
    have hη1 : η ≤ 1 := min_le_right _ _
    have h := hδZ z hz
    have heq : fderiv ℝ (fderiv ℝ u) z = (fderiv ℝ (fderiv ℝ u) z - T) + T := by abel
    calc ‖fderiv ℝ (fderiv ℝ u) z‖ = ‖(fderiv ℝ (fderiv ℝ u) z - T) + T‖ := by rw [← heq]
      _ ≤ ‖fderiv ℝ (fderiv ℝ u) z - T‖ + ‖T‖ := ContinuousLinearMap.opNorm_add_le _ _
      _ ≤ M := by rw [hMdef]; linarith
  set S₀ : Set (Fin 2 → ℝ) := {x | fderiv ℝ u x = 0} ∩ ball x₀ δ with hS₀def
  have hgraph : ∀ x ∈ S₀, ∀ y ∈ S₀, ‖y - x‖ ≤ L * |y j - x j| := by
    intro x hx y hy
    have hmv : ‖fderiv ℝ u y - fderiv ℝ u x - T (y - x)‖ ≤ η * ‖y - x‖ :=
      (convex_ball x₀ δ).norm_image_sub_le_of_norm_fderiv_le'
        (fun z _ => hdf z) (fun z hz => hδZ z hz) hx.2 hy.2
    have hx1 : fderiv ℝ u x = 0 := hx.1
    have hy1 : fderiv ℝ u y = 0 := hy.1
    have hzero : ‖T (y - x)‖ ≤ η * ‖y - x‖ := by
      simpa only [hx1, hy1, sub_zero, zero_sub, norm_neg] using hmv
    have hw1 : η * ‖w‖ ≤ ε := by
      have hηe : η ≤ ε / (‖w‖ + 1) := min_le_left _ _
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < ‖w‖ + 1)] at hηe
      nlinarith [hη.le, norm_nonneg w]
    have hαv : |α (y - x)| ≤ ε * ‖y - x‖ := by
      calc |α (y - x)| ≤ ‖T (y - x)‖ * ‖w‖ := by
            simpa [hαdef, Real.norm_eq_abs] using (T (y - x)).le_opNorm w
        _ ≤ (η * ‖y - x‖) * ‖w‖ := mul_le_mul_of_nonneg_right hzero (norm_nonneg w)
        _ = (η * ‖w‖) * ‖y - x‖ := by ring
        _ ≤ ε * ‖y - x‖ := mul_le_mul_of_nonneg_right hw1 (norm_nonneg _)
    simpa using hlip (y - x) hαv
  have hquad : ∀ x ∈ S₀, ∀ y ∈ S₀, |u y - u x| ≤ M * ‖y - x‖ ^ 2 := fun x hx y hy =>
    abs_sub_le_of_fderiv_eq_zero hu hδ hMb hx.2 hx.1 hy.2
  have hkey : ∀ x ∈ S₀, ∀ y ∈ S₀, |u y - u x| ≤ (M * L ^ 2) * |y j - x j| ^ 2 := by
    intro x hx y hy
    have h3 : ‖y - x‖ ^ 2 ≤ (L * |y j - x j|) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hgraph x hx y hy) 2
    calc |u y - u x| ≤ M * ‖y - x‖ ^ 2 := hquad x hx y hy
      _ ≤ M * (L * |y j - x j|) ^ 2 := mul_le_mul_of_nonneg_left h3 hM0
      _ = (M * L ^ 2) * |y j - x j| ^ 2 := by ring
  have hchoice : ∀ t : ℝ, ∃ x : Fin 2 → ℝ, (∃ z, z ∈ S₀ ∧ z j = t) → x ∈ S₀ ∧ x j = t := by
    intro t
    by_cases h : ∃ z, z ∈ S₀ ∧ z j = t
    · obtain ⟨z, hz⟩ := h
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose G hG using hchoice
  set A : Set ℝ := (fun x : Fin 2 → ℝ => x j) '' S₀ with hAdef
  have hAbdd : Bornology.IsBounded A := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨‖x₀‖ + δ, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h1 : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
    have h2' : ‖x - x₀‖ < δ := by simpa [dist_eq_norm] using hx.2
    have h3 : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := by
      calc ‖x‖ = ‖x₀ + (x - x₀)‖ := by rw [add_sub_cancel]
        _ ≤ ‖x₀‖ + ‖x - x₀‖ := norm_add_le _ _
    simp only [Real.norm_eq_abs]
    linarith
  have hsub : u '' S₀ ⊆ (fun t => u (G t)) '' A := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hGA, hGj⟩ := hG (x j) ⟨x, hx, rfl⟩
    have hle : ‖x - G (x j)‖ ≤ L * |x j - (G (x j)) j| := hgraph (G (x j)) hGA x hx
    rw [hGj, sub_self, abs_zero, mul_zero] at hle
    have hxe : x = G (x j) := sub_eq_zero.mp (norm_le_zero_iff.mp hle)
    exact ⟨x j, ⟨x, hx, rfl⟩, by show u (G (x j)) = u x; rw [← hxe]⟩
  have hquad1 : ∀ s ∈ A, ∀ t ∈ A, |u (G t) - u (G s)| ≤ (M * L ^ 2) * |t - s| ^ 2 := by
    intro s hs t ht
    obtain ⟨z, hz, hzs⟩ := hs
    obtain ⟨z', hz', hz't⟩ := ht
    obtain ⟨hGs, hGsj⟩ := hG s ⟨z, hz, hzs⟩
    obtain ⟨hGt, hGtj⟩ := hG t ⟨z', hz', hz't⟩
    have h := hkey (G s) hGs (G t) hGt
    rwa [hGsj, hGtj] at h
  exact ⟨δ, hδ, measure_mono_null hsub
    (volume_image_eq_zero_of_quadratic_bound hAbdd hquad1)⟩

/-- The critical points of a `C²` function on the plane at which the second derivative does
not vanish have Lebesgue null image. The set is not assumed measurable. -/
theorem volume_image_nonflat_eq_zero {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) :
    (volume : Measure ℝ)
      (u '' {x | fderiv ℝ u x = 0 ∧ iteratedFDeriv ℝ 2 u x ≠ 0}) = 0 := by
  classical
  set N : Set (Fin 2 → ℝ) := {x | fderiv ℝ u x = 0 ∧ iteratedFDeriv ℝ 2 u x ≠ 0} with hNdef
  choose δ hδ hnull using fun p : N => exists_ball_image_critical_null hu p.2.2
  obtain ⟨I, hIc, hIeq⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun p : N => ball (p : Fin 2 → ℝ) (δ p))
      (fun _ => isOpen_ball)
  have hcov : N ⊆ ⋃ p ∈ I, ball (p : Fin 2 → ℝ) (δ p) := by
    intro x hx
    rw [hIeq]
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hδ _)⟩
  have hsub : u '' N ⊆
      ⋃ p ∈ I, u '' ({x | fderiv ℝ u x = 0} ∩ ball (p : Fin 2 → ℝ) (δ p)) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hcov hx)
    exact mem_iUnion₂.mpr ⟨p, hp, ⟨x, ⟨hx.1, hxp⟩, rfl⟩⟩
  exact measure_mono_null hsub ((measure_biUnion_null_iff hIc).mpr fun p _ => hnull p)

/-- Sard's theorem in the plane: the critical values of a `C²` function on `Fin 2 → ℝ` are
Lebesgue null. The critical set is not assumed measurable. This is the two-dimensional case
only; the general statement in arbitrary finite dimension is not proved here. -/
theorem sard_plane {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) :
    (volume : Measure ℝ) (u '' {x | fderiv ℝ u x = 0}) = 0 := by
  have hsplit : {x : Fin 2 → ℝ | fderiv ℝ u x = 0} =
      {x | fderiv ℝ u x = 0 ∧ iteratedFDeriv ℝ 2 u x = 0} ∪
        {x | fderiv ℝ u x = 0 ∧ iteratedFDeriv ℝ 2 u x ≠ 0} := by
    ext x
    by_cases h : iteratedFDeriv ℝ 2 u x = 0 <;> simp [h]
  rw [hsplit, image_union]
  exact measure_union_null (volume_image_flat_univ_eq_zero hu)
    (volume_image_nonflat_eq_zero hu)

end FunctionalInequalities.Analysis

end

open OMA.S_mo_425614 Set MeasureTheory

/-- In dimension two the first coordinates of the corners of a smooth square image
cannot be dense in an interval. The constructed convex body violates this condition. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_425614.main) := by
  intro hall
  obtain ⟨V,hV,hOpen,F,_,hF,hImg⟩ := hall 2 (by decide)
  obtain ⟨f,hf,hBody⟩ : CubeDenseBody.body ∈ realCubeImage hV '' F := by
    rw [hImg]
    exact ⟨CubeDenseBody.body_nonempty,CubeDenseBody.body_closed,
      CubeDenseBody.body_convex,CubeDenseBody.body_ball⟩
  let U := complexify ⁻¹' V
  have hU : IsOpen U := hOpen.preimage (continuous_pi fun i =>
    Complex.continuous_ofReal.comp (continuous_apply i))
  have hg : ContDiffOn ℝ 2 (CubeH.realExtension f) U :=
    fun _ hx => (CubeH.realExtension_contDiffAt hOpen (hF f hf).1 hx 2).contDiffWithinAt
  have hImage : CubeH.realExtension f '' cube 2 = CubeDenseBody.body := by
    rw [← hBody]
    ext p
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩, funext fun i => (CubeH.realExtension_eq f (hV x hx) i).symm⟩
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,x.property,funext fun i => CubeH.realExtension_eq f (hV x x.property) i⟩
  obtain ⟨g,hg',hcover⟩ := CubeCornerCritical.interval_critical_values hU hV hg hImage
    CubeDenseBody.dense_q (fun _ ⟨n,hn⟩ => hn ▸ CubeDenseBody.corner n)
  have hz := FunctionalInequalities.Analysis.sard_plane hg'
  have himpossible := measure_mono_null hcover hz
  rw [Real.volume_Ioo] at himpossible
  norm_num at himpossible

