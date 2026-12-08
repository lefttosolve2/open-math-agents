import OMAStatements.S_mo_497900
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.LocallyConvex.BalancedCoreHull
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open scoped Classical Pointwise
open Filter MeasureTheory Set Topology
open OMA.S_mo_497900

namespace MO497900Proof

/-! ### Section 1: Smooth curves and directional derivatives in locally convex spaces -/

section Curves

lemma hasCurveDerivAt_unique {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [T2Space E] {c : ℝ → E} {v₁ v₂ : E} {t : ℝ}
    (h₁ : HasCurveDerivAt c v₁ t) (h₂ : HasCurveDerivAt c v₂ t) : v₁ = v₂ :=
  tendsto_nhds_unique h₁ h₂

lemma hasCurveDerivAt_continuousAt {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {c : ℝ → E} {v : E} {t : ℝ}
    (hc : HasCurveDerivAt c v t) : ContinuousAt c t := by
  have h0 : Tendsto (fun s : ℝ => s • (s⁻¹ • (c (t + s) - c t)))
      (𝓝[≠] (0 : ℝ)) (𝓝 ((0 : ℝ) • v)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).smul hc
  rw [zero_smul] at h0
  have h1 : Tendsto (fun s : ℝ => c (t + s) - c t) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    h0.congr' (eventually_of_mem self_mem_nhdsWithin fun s hs =>
      smul_inv_smul₀ hs (c (t + s) - c t))
  have h2 : Tendsto (fun s : ℝ => c (t + s)) (𝓝[≠] (0 : ℝ)) (𝓝 (c t)) := by
    simpa using h1.add (tendsto_const_nhds (x := c t))
  have h3 : Tendsto (fun s : ℝ => c (t + s)) (𝓝 0) (𝓝 (c t)) :=
    tendsto_iff_forall_eventually_mem.mpr fun U hU =>
      (mem_nhdsWithin_iff_eventually.mp (h2 hU)).mono fun s hs => by
        by_cases h : s = 0
        · simpa [h] using mem_of_mem_nhds hU
        · exact hs h
  have h4 : Tendsto (fun r : ℝ => r - t) (𝓝 t) (𝓝 0) := by
    simpa using (continuous_sub_right t).tendsto t
  exact (h3.comp h4).congr fun r => by simp

lemma isCSmoothCurve_continuous {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {c : ℝ → E} (hc : IsCSmoothCurve c) :
    Continuous c := by
  rcases hc 1 with ⟨d, hd⟩
  cases hd with
  | succ h0 h1 =>
    cases h0 with
    | zero => exact continuous_iff_continuousAt.mpr fun t => hasCurveDerivAt_continuousAt (h1 t)

lemma hasIterCurveDeriv_unique {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [T2Space E] : ∀ {n : ℕ} {c d₁ d₂ : ℝ → E},
    HasIterCurveDeriv n c d₁ → HasIterCurveDeriv n c d₂ → d₁ = d₂
  | 0, _, _, _, .zero _, .zero _ => rfl
  | _ + 1, _, _, _, .succ h₁ hd₁, .succ h₂ hd₂ => by
    obtain rfl := hasIterCurveDeriv_unique h₁ h₂
    exact funext fun t => hasCurveDerivAt_unique (hd₁ t) (hd₂ t)

lemma hasCurveDerivAt_real_iff {c : ℝ → ℝ} {v t : ℝ} :
    HasCurveDerivAt c v t ↔ HasDerivAt c v t :=
  hasDerivAt_iff_tendsto_slope_zero.symm

private lemma smooth_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv f) :=
  contDiff_infty.mpr fun n => by
    have h := contDiff_infty.mp hf (n + 1)
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : ℕ) + 1 by norm_cast] at h
    exact (contDiff_succ_iff_deriv.mp h).2.2

private lemma smooth_iteratedDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∀ m : ℕ, ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv m f)
  | 0 => by simpa using hf
  | m + 1 => by
    rw [iteratedDeriv_succ]
    have ih := smooth_iteratedDeriv hf m
    exact contDiff_infty.mpr fun n => by
      have h := contDiff_infty.mp ih (n + 1)
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : ℕ) + 1 by norm_cast] at h
      exact (contDiff_succ_iff_deriv.mp h).2.2

private lemma smoothAt_iteratedDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {s : ℝ} (hf : ContDiffAt ℝ (⊤ : ℕ∞) f s) :
    ∀ m : ℕ, ContDiffAt ℝ (⊤ : ℕ∞) (iteratedDeriv m f) s
  | 0 => by simpa using hf
  | m + 1 => by
    rw [iteratedDeriv_succ]
    have ih := smoothAt_iteratedDeriv hf m
    exact contDiffAt_infty.mpr fun n => by
      have h := contDiffAt_infty.mp ih (n + 1)
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : ℕ) + 1 by norm_cast] at h
      rcases contDiffAt_succ_iff_hasFDerivAt.mp h with ⟨f', ⟨u, hu, hfd⟩, hf'⟩
      have heq : deriv (iteratedDeriv m f) =ᶠ[𝓝 s] fun r => f' r 1 :=
        mem_of_superset hu fun r hr => (hfd r hr).hasDerivAt.deriv
      exact (hf'.clm_apply contDiffAt_const).congr_of_eventuallyEq heq

private lemma smooth_leibniz_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → ℝ} {h : ℝ → F} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    ∀ (k : ℕ) (s : ℝ), iteratedDeriv k (fun r => g r • h r) s =
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) • (iteratedDeriv i g s • iteratedDeriv (k - i) h s)
  | 0, s => by simp
  | k + 1, s => by
    rw [iteratedDeriv_succ]
    rw [funext (smooth_leibniz_smul hg hh k)]
    have hds : ∀ i ∈ Finset.range (k + 1),
        HasDerivAt (fun r => (k.choose i : ℝ) •
            (iteratedDeriv i g r • iteratedDeriv (k - i) h r))
          ((k.choose i : ℝ) •
            (iteratedDeriv (i + 1) g s • iteratedDeriv (k - i) h s +
             iteratedDeriv i g s • iteratedDeriv (k - i + 1) h s)) s := fun i _ => by
      have dg : HasDerivAt (iteratedDeriv i g) (iteratedDeriv (i + 1) g s) s := by
        rw [iteratedDeriv_succ]
        exact ((smooth_iteratedDeriv hg i).differentiable (by simp)).differentiableAt.hasDerivAt
      have dh : HasDerivAt (iteratedDeriv (k - i) h) (iteratedDeriv (k - i + 1) h s) s := by
        rw [iteratedDeriv_succ]
        exact ((smooth_iteratedDeriv hh (k - i)).differentiable
          (by simp)).differentiableAt.hasDerivAt
      rw [add_comm]
      exact (dg.smul dh).const_smul (k.choose i : ℝ)
    rw [(HasDerivAt.fun_sum hds).deriv]
    simp_rw [smul_add, Finset.sum_add_distrib]
    have hs1 : ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) • (iteratedDeriv (i + 1) g s • iteratedDeriv (k - i) h s) =
        ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) • (iteratedDeriv (i + 1) g s • iteratedDeriv (k + 1 - (i + 1)) h s) :=
      Finset.sum_congr rfl fun _ _ => by simp
    have hs2 : ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) • (iteratedDeriv i g s • iteratedDeriv (k - i + 1) h s) =
        ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) • (iteratedDeriv i g s • iteratedDeriv (k + 1 - i) h s) :=
      Finset.sum_congr rfl fun i hi => by
        have : k - i + 1 = k + 1 - i := by have := Finset.mem_range.mp hi; omega
        rw [this]
    rw [hs1, hs2, Finset.sum_range_succ _ k, Finset.sum_range_succ' _ k]
    conv_rhs => rw [Finset.sum_range_succ' _ (k + 1), Finset.sum_range_succ _ k]
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.sub_self,
      Nat.sub_zero]
    have hmid : (∑ i ∈ Finset.range k,
          (k.choose i : ℝ) • (iteratedDeriv (i + 1) g s • iteratedDeriv (k + 1 - (i + 1)) h s)) +
        (∑ i ∈ Finset.range k,
          (k.choose (i + 1) : ℝ) •
            (iteratedDeriv (i + 1) g s • iteratedDeriv (k + 1 - (i + 1)) h s)) =
        ∑ i ∈ Finset.range k,
          ((k + 1).choose (i + 1) : ℝ) •
            (iteratedDeriv (i + 1) g s • iteratedDeriv (k + 1 - (i + 1)) h s) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.choose_succ_succ k i, Nat.cast_add, add_smul]
    rw [← hmid]; abel

lemma isCSmoothCurve_real_iff {c : ℝ → ℝ} :
    IsCSmoothCurve c ↔ ContDiff ℝ (⊤ : ℕ∞) c := by
  constructor
  · intro hc
    have hstep : ∀ m : ℕ, ∀ g : ℝ → ℝ,
        (∀ k : ℕ, ∃ d : ℝ → ℝ, HasIterCurveDeriv k g d) → ContDiff ℝ m g := by
      intro m
      induction m with
      | zero =>
        intro g hg
        exact contDiff_zero.mpr (isCSmoothCurve_continuous hg)
      | succ m ih =>
        intro g hg
        rcases hg 1 with ⟨g', hg'⟩
        have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
          cases hg' with
          | succ h0 h1 =>
            cases h0 with
            | zero => exact fun t => hasCurveDerivAt_real_iff.mp (h1 t)
        have hg'_smooth : ∀ k : ℕ, ∃ d : ℝ → ℝ, HasIterCurveDeriv k g' d := by
          intro k
          have hshift : ∀ j : ℕ, ∀ e : ℝ → ℝ,
              HasIterCurveDeriv (j + 1) g e → HasIterCurveDeriv j g' e := by
            intro j
            induction j with
            | zero =>
              intro e he
              obtain rfl := hasIterCurveDeriv_unique hg' he
              exact .zero g'
            | succ j ihj =>
              intro e he
              cases he with
              | succ hprev hde => exact .succ (ihj _ hprev) hde
          rcases hg (k + 1) with ⟨d, hd⟩
          exact ⟨d, hshift k d hd⟩
        rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : ℕ) + 1 by norm_cast]
        refine contDiff_succ_iff_deriv.mpr ⟨fun t => (hderiv t).differentiableAt, by simp, ?_⟩
        have heq : deriv g = g' := funext fun t => (hderiv t).deriv
        rw [heq]
        exact ih g' hg'_smooth
    exact contDiff_infty.mpr fun m => hstep m c hc
  · intro hc n
    refine ⟨iteratedDeriv n c, ?_⟩
    induction n with
    | zero => simpa using HasIterCurveDeriv.zero c
    | succ n ih =>
      refine .succ ih fun t => hasCurveDerivAt_real_iff.mpr ?_
      rw [iteratedDeriv_succ]
      exact ((smooth_iteratedDeriv hc n).differentiable
        (by simp)).differentiableAt.hasDerivAt

lemma hasIterCurveDeriv_shift {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [T2Space E] {c c' : ℝ → E} (hc' : ∀ t, HasCurveDerivAt c (c' t) t) :
    ∀ {k : ℕ} {d : ℝ → E}, HasIterCurveDeriv (k + 1) c d → HasIterCurveDeriv k c' d
  | 0, _, h => by
    obtain rfl := hasIterCurveDeriv_unique (.succ (.zero c) hc') h
    exact .zero c'
  | _ + 1, _, .succ hprev hd => .succ (hasIterCurveDeriv_shift hc' hprev) hd

lemma isCSmoothCurve_const {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℝ E] (x : E) : IsCSmoothCurve (fun _ : ℝ => x) := by
  intro n
  cases n with
  | zero => exact ⟨_, .zero _⟩
  | succ n =>
    refine ⟨fun _ => 0, ?_⟩
    induction n with
    | zero =>
      refine .succ (.zero _) fun t => ?_
      simpa [HasCurveDerivAt] using (tendsto_const_nhds (x := (0 : E)))
    | succ n ih =>
      refine .succ ih fun t => ?_
      simpa [HasCurveDerivAt] using (tendsto_const_nhds (x := (0 : E)))

lemma hasCurveDerivAt_add {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {c₁ c₂ : ℝ → E} {v₁ v₂ : E} {t : ℝ}
    (h₁ : HasCurveDerivAt c₁ v₁ t) (h₂ : HasCurveDerivAt c₂ v₂ t) :
    HasCurveDerivAt (fun r => c₁ r + c₂ r) (v₁ + v₂) t := by
  have := h₁.add h₂
  refine this.congr fun s => ?_
  rw [← smul_add, add_sub_add_comm]

lemma isCSmoothCurve_add {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {c₁ c₂ : ℝ → E}
    (h₁ : IsCSmoothCurve c₁) (h₂ : IsCSmoothCurve c₂) :
    IsCSmoothCurve (fun r => c₁ r + c₂ r) := by
  intro n
  rcases h₁ n with ⟨d₁, hd₁⟩
  rcases h₂ n with ⟨d₂, hd₂⟩
  have haux : ∀ {k : ℕ} {e₁ e₂ : ℝ → E},
      HasIterCurveDeriv k c₁ e₁ → HasIterCurveDeriv k c₂ e₂ →
      HasIterCurveDeriv k (fun r => c₁ r + c₂ r) (fun r => e₁ r + e₂ r) := by
    intro k
    induction k with
    | zero => intro _ _ a b; cases a; cases b; exact .zero _
    | succ k ih =>
      intro _ _ a b
      cases a with
      | succ a1 a2 =>
        cases b with
        | succ b1 b2 =>
          exact .succ (ih a1 b1) fun t => hasCurveDerivAt_add (a2 t) (b2 t)
  exact ⟨fun r => d₁ r + d₂ r, haux hd₁ hd₂⟩

lemma hasCurveDerivAt_smul {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {g : ℝ → ℝ} {c : ℝ → E} {a : ℝ} {v : E} {t : ℝ}
    (hg : HasDerivAt g a t) (hc : HasCurveDerivAt c v t) :
    HasCurveDerivAt (fun r => g r • c r) (a • c t + g t • v) t := by
  have hcont : Tendsto (fun s : ℝ => c (t + s)) (𝓝[≠] 0) (𝓝 (c t)) :=
    ((hasCurveDerivAt_continuousAt hc).tendsto.comp
      (by simpa using (continuous_const_add t).tendsto (0 : ℝ))).mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun s : ℝ => (s⁻¹ * (g (t + s) - g t)) • c (t + s))
      (𝓝[≠] 0) (𝓝 (a • c t)) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hg).smul hcont
  have h2 : Tendsto (fun s : ℝ => g t • (s⁻¹ • (c (t + s) - c t)))
      (𝓝[≠] 0) (𝓝 (g t • v)) :=
    tendsto_const_nhds.smul hc
  refine (h1.add h2).congr fun s => ?_
  module

lemma isCSmoothCurve_smul {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    {g : ℝ → ℝ} {c : ℝ → E} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hc : IsCSmoothCurve c) :
    IsCSmoothCurve (fun r => g r • c r) := by
  have hstep : ∀ n : ℕ, ∀ (f : ℝ → ℝ) (e : ℝ → E),
      ContDiff ℝ (⊤ : ℕ∞) f → IsCSmoothCurve e →
      ∃ d : ℝ → E, HasIterCurveDeriv n (fun r => f r • e r) d := by
    intro n
    induction n with
    | zero => intro f e _ _; exact ⟨_, .zero _⟩
    | succ n ih =>
      intro f e hf he
      rcases he 1 with ⟨e', he'⟩
      have hde : ∀ t, HasCurveDerivAt e (e' t) t := by
        cases he' with
        | succ h0 h1 => cases h0; exact h1
      have he'_sm : IsCSmoothCurve e' := fun k => by
        rcases he (k + 1) with ⟨d, hd⟩
        exact ⟨d, hasIterCurveDeriv_shift hde hd⟩
      have hdf : ∀ t, HasDerivAt f (deriv f t) t := fun t =>
        (hf.differentiable (by simp)).differentiableAt.hasDerivAt
      have hf' : ContDiff ℝ (⊤ : ℕ∞) (deriv f) := (smooth_deriv hf)
      rcases ih (deriv f) e hf' he with ⟨d₁, hd₁⟩
      rcases ih f e' hf he'_sm with ⟨d₂, hd₂⟩
      have hsum : ∀ k : ℕ, ∀ (p q dp dq : ℝ → E),
          HasIterCurveDeriv k p dp → HasIterCurveDeriv k q dq →
          HasIterCurveDeriv k (fun r => p r + q r) (fun r => dp r + dq r) := by
        intro k
        induction k with
        | zero => intro _ _ _ _ h1 h2; cases h1; cases h2; exact .zero _
        | succ k ihk =>
          intro _ _ _ _ h1 h2
          cases h1 with
          | succ a1 b1 =>
            cases h2 with
            | succ a2 b2 =>
              exact .succ (ihk _ _ _ _ a1 a2) fun t => hasCurveDerivAt_add (b1 t) (b2 t)
      have hcomb := hsum n _ _ _ _ hd₁ hd₂
      have hfirst : ∀ t, HasCurveDerivAt (fun r => f r • e r)
          (deriv f t • e t + f t • e' t) t :=
        fun t => hasCurveDerivAt_smul (hdf t) (hde t)
      have hlift : ∀ k : ℕ, ∀ (u u' du : ℝ → E),
          (∀ t, HasCurveDerivAt u (u' t) t) →
          HasIterCurveDeriv k u' du → HasIterCurveDeriv (k + 1) u du := by
        intro k
        induction k with
        | zero => intro _ _ _ hu h; cases h; exact .succ (.zero _) hu
        | succ k ihk =>
          intro _ _ _ hu h
          cases h with
          | succ hp hq => exact .succ (ihk _ _ _ hu hp) hq
      exact ⟨_, hlift n _ _ _ hfirst hcomb⟩
  exact fun n => hstep n g c hg hc

lemma isCSmoothCurve_affine {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] (x v : E) :
    IsCSmoothCurve (fun t : ℝ => x + t • v) :=
  isCSmoothCurve_add (isCSmoothCurve_const x)
    (isCSmoothCurve_smul contDiff_id (isCSmoothCurve_const v))

lemma hasCurveDerivAt_comp_real {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {c : ℝ → E} {g : ℝ → ℝ} {v : E} {a t : ℝ}
    (hc : HasCurveDerivAt c v (g t)) (hg : HasDerivAt g a t) :
    HasCurveDerivAt (c ∘ g) (a • v) t := by
  let Q : ℝ → E := fun u => if u = 0 then v else u⁻¹ • (c (g t + u) - c (g t))
  have hQ : Tendsto Q (𝓝 0) (𝓝 v) :=
    tendsto_iff_forall_eventually_mem.mpr fun U hU =>
      (mem_nhdsWithin_iff_eventually.mp (hc hU)).mono fun u hu => by
        by_cases h : u = 0
        · simpa [Q, h] using mem_of_mem_nhds hU
        · simpa [Q, h] using hu h
  have hgu : Tendsto (fun s : ℝ => g (t + s) - g t) (𝓝[≠] 0) (𝓝 0) := by
    have ht0 : Tendsto (fun s : ℝ => t + s) (𝓝 0) (𝓝 t) := by
      simpa using (continuous_const_add t).tendsto (0 : ℝ)
    have := (hg.continuousAt.tendsto.comp ht0).sub (tendsto_const_nhds (x := g t))
    simpa using this.mono_left nhdsWithin_le_nhds
  have hcomp : Tendsto (fun s : ℝ => (s⁻¹ * (g (t + s) - g t)) • Q (g (t + s) - g t))
      (𝓝[≠] 0) (𝓝 (a • v)) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hg).smul (hQ.comp hgu)
  refine hcomp.congr' (eventually_of_mem self_mem_nhdsWithin fun s (_ : s ≠ 0) => ?_)
  simp only [Q, Function.comp_apply]
  by_cases h : g (t + s) - g t = 0
  · have hgeq : g (t + s) = g t := sub_eq_zero.mp h
    simp [hgeq]
  · rw [if_neg h, smul_smul, mul_assoc, mul_inv_cancel₀ h, mul_one, add_sub_cancel]

lemma hasIterCurveDeriv_lift {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {u u' : ℝ → E} (hu : ∀ t, HasCurveDerivAt u (u' t) t) :
    ∀ {k : ℕ} {du : ℝ → E}, HasIterCurveDeriv k u' du → HasIterCurveDeriv (k + 1) u du
  | 0, _, .zero _ => .succ (.zero _) hu
  | _ + 1, _, .succ hp hq => .succ (hasIterCurveDeriv_lift hu hp) hq

lemma isCSmoothCurve_comp_real {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    {c : ℝ → E} {g : ℝ → ℝ} (hc : IsCSmoothCurve c) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    IsCSmoothCurve (c ∘ g) := by
  have hstep : ∀ n : ℕ, ∀ e : ℝ → E, IsCSmoothCurve e →
      ∃ d : ℝ → E, HasIterCurveDeriv n (e ∘ g) d := by
    intro n
    induction n with
    | zero => intro e _; exact ⟨_, .zero _⟩
    | succ n ih =>
      intro e he
      rcases he 1 with ⟨e', he'⟩
      have hde : ∀ t, HasCurveDerivAt e (e' t) t := by
        cases he' with
        | succ h0 h1 => cases h0; exact h1
      have he'_sm : IsCSmoothCurve e' := fun k => by
        rcases he (k + 1) with ⟨d, hd⟩
        exact ⟨d, hasIterCurveDeriv_shift hde hd⟩
      have hdg : ∀ t, HasDerivAt g (deriv g t) t := fun t =>
        (hg.differentiable (by simp)).differentiableAt.hasDerivAt
      have hfirst : ∀ t, HasCurveDerivAt (e ∘ g) (deriv g t • (e' ∘ g) t) t :=
        fun t => hasCurveDerivAt_comp_real (hde (g t)) (hdg t)
      have hg' : ContDiff ℝ (⊤ : ℕ∞) (deriv g) := (smooth_deriv hg)
      rcases (by
        have hsmul_n : ∀ (m : ℕ), (∀ d : ℝ → E, IsCSmoothCurve d →
            ∃ q, HasIterCurveDeriv m (d ∘ g) q) →
            ∀ (f : ℝ → ℝ) (d : ℝ → E), ContDiff ℝ (⊤ : ℕ∞) f → IsCSmoothCurve d →
            ∃ q, HasIterCurveDeriv m (fun r => f r • (d ∘ g) r) q := by
          intro m
          induction m with
          | zero => intro _ _ _ _ _; exact ⟨_, .zero _⟩
          | succ m ihm =>
            intro hih f d hf hd
            rcases hd 1 with ⟨d', hd'⟩
            have hdd : ∀ t, HasCurveDerivAt d (d' t) t := by
              cases hd' with
              | succ h0 h1 => cases h0; exact h1
            have hd'_sm : IsCSmoothCurve d' := fun k => by
              rcases hd (k + 1) with ⟨q, hq⟩
              exact ⟨q, hasIterCurveDeriv_shift hdd hq⟩
            have hprev : ∀ u : ℝ → E, IsCSmoothCurve u →
                ∃ q, HasIterCurveDeriv m (u ∘ g) q := by
              intro u hu
              rcases hih u hu with ⟨q, hq⟩
              cases hq with
              | succ hp _ => exact ⟨_, hp⟩
            rcases ihm hprev (deriv f) d ((smooth_deriv hf)) hd with ⟨q₁, hq₁⟩
            rcases ihm hprev (fun r => f r * deriv g r) d'
              (hf.mul ((smooth_deriv hg))) hd'_sm with ⟨q₂, hq₂⟩
            have hsum : ∀ k : ℕ, ∀ (p₁ p₂ r₁ r₂ : ℝ → E),
                HasIterCurveDeriv k p₁ r₁ → HasIterCurveDeriv k p₂ r₂ →
                HasIterCurveDeriv k (fun r => p₁ r + p₂ r) (fun r => r₁ r + r₂ r) := by
              intro k
              induction k with
              | zero => intro _ _ _ _ a b; cases a; cases b; exact .zero _
              | succ k ihk =>
                intro _ _ _ _ a b
                cases a with
                | succ a1 a2 =>
                  cases b with
                  | succ b1 b2 =>
                    exact .succ (ihk _ _ _ _ a1 b1) fun t => hasCurveDerivAt_add (a2 t) (b2 t)
            refine ⟨_, hasIterCurveDeriv_lift (fun t => ?_) (hsum m _ _ _ _ hq₁ hq₂)⟩
            have hdf : HasDerivAt f (deriv f t) t :=
              (hf.differentiable (by simp)).differentiableAt.hasDerivAt
            have := hasCurveDerivAt_smul hdf (hasCurveDerivAt_comp_real (hdd (g t)) (hdg t))
            simpa [mul_smul] using this
        exact hsmul_n n ih (deriv g) e' hg' he'_sm :
        ∃ q, HasIterCurveDeriv n (fun r => deriv g r • (e' ∘ g) r) q) with ⟨q, hq⟩
      exact ⟨q, hasIterCurveDeriv_lift hfirst hq⟩
  exact fun n => hstep n c hc

lemma clm_hasCurveDerivAt {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (ℓ : E →L[ℝ] F) {c : ℝ → E} {v : E} {t : ℝ} (hc : HasCurveDerivAt c v t) :
    HasCurveDerivAt (ℓ ∘ c) (ℓ v) t := by
  refine (ℓ.continuous.tendsto v |>.comp hc).congr fun s => ?_
  simp [Function.comp_apply, map_smul, map_sub]

lemma clm_hasIterCurveDeriv {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (ℓ : E →L[ℝ] F) : ∀ {n : ℕ} {c d : ℝ → E},
    HasIterCurveDeriv n c d → HasIterCurveDeriv n (ℓ ∘ c) (ℓ ∘ d)
  | 0, _, _, .zero _ => .zero _
  | _ + 1, _, _, .succ hp hq =>
    .succ (clm_hasIterCurveDeriv ℓ hp) fun t => clm_hasCurveDerivAt ℓ (hq t)

lemma clm_isCSmoothCurve {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (ℓ : E →L[ℝ] F) {c : ℝ → E} (hc : IsCSmoothCurve c) : IsCSmoothCurve (ℓ ∘ c) :=
  fun n => let ⟨d, hd⟩ := hc n; ⟨ℓ ∘ d, clm_hasIterCurveDeriv ℓ hd⟩

lemma clm_comp_contDiff {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (ℓ : StrongDual ℝ E) {c : ℝ → E} (hc : IsCSmoothCurve c) : ContDiff ℝ (⊤ : ℕ∞) (ℓ ∘ c) :=
  isCSmoothCurve_real_iff.mp (clm_isCSmoothCurve ℓ hc)

lemma hasCurveDerivAt_prod_iff {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {c : ℝ → E × F} {v : E × F} {t : ℝ} :
    HasCurveDerivAt c v t ↔
      HasCurveDerivAt (Prod.fst ∘ c) v.1 t ∧ HasCurveDerivAt (Prod.snd ∘ c) v.2 t := by
  simp only [HasCurveDerivAt, Function.comp_apply]
  rw [nhds_prod_eq]
  exact tendsto_prod_iff'

lemma isCSmoothCurve_prod_iff {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {c : ℝ → E × F} :
    IsCSmoothCurve c ↔ IsCSmoothCurve (Prod.fst ∘ c) ∧ IsCSmoothCurve (Prod.snd ∘ c) := by
  refine ⟨fun h => ⟨clm_isCSmoothCurve (ContinuousLinearMap.fst ℝ E F) h,
    clm_isCSmoothCurve (ContinuousLinearMap.snd ℝ E F) h⟩, fun ⟨h₁, h₂⟩ n => ?_⟩
  rcases h₁ n with ⟨d₁, hd₁⟩
  rcases h₂ n with ⟨d₂, hd₂⟩
  have haux : ∀ {k : ℕ} {e₁ : ℝ → E} {e₂ : ℝ → F},
      HasIterCurveDeriv k (Prod.fst ∘ c) e₁ → HasIterCurveDeriv k (Prod.snd ∘ c) e₂ →
      HasIterCurveDeriv k c (fun t => (e₁ t, e₂ t)) := by
    intro k
    induction k with
    | zero =>
      intro _ _ a b; cases a; cases b
      exact .zero c
    | succ k ih =>
      intro _ _ a b
      cases a with
      | succ a1 b1 =>
        cases b with
        | succ a2 b2 =>
          exact .succ (ih a1 a2) fun t => hasCurveDerivAt_prod_iff.mpr ⟨b1 t, b2 t⟩
  exact ⟨fun t => (d₁ t, d₂ t), haux hd₁ hd₂⟩

lemma isCSmoothCurve_R2_iff {c : ℝ → ℝ × ℝ} :
    IsCSmoothCurve c ↔ ContDiff ℝ (⊤ : ℕ∞) c := by
  rw [isCSmoothCurve_prod_iff, isCSmoothCurve_real_iff, isCSmoothCurve_real_iff]
  exact ⟨fun ⟨h₁, h₂⟩ => h₁.prodMk h₂, fun h => ⟨contDiff_fst.comp h, contDiff_snd.comp h⟩⟩

lemma hasCurveDerivAt_congr {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {c₁ c₂ : ℝ → E} {v : E} {t : ℝ} (h : c₁ =ᶠ[𝓝 t] c₂) (hc : HasCurveDerivAt c₁ v t) :
    HasCurveDerivAt c₂ v t := by
  have ht : c₁ t = c₂ t := h.self_of_nhds
  have ht0 : Tendsto (fun s : ℝ => t + s) (𝓝 0) (𝓝 t) := by
    simpa using (continuous_const_add t).tendsto (0 : ℝ)
  have hadd : ∀ᶠ s : ℝ in 𝓝[≠] 0, c₁ (t + s) = c₂ (t + s) :=
    (ht0.eventually h).filter_mono nhdsWithin_le_nhds
  exact hc.congr' (hadd.mono fun s hs => by simp [hs, ht])

lemma isCSmoothCurve_of_locally_smooth {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [T2Space E] {c : ℝ → E}
    (h : ∀ t : ℝ, ∃ e : ℝ → E, IsCSmoothCurve e ∧ c =ᶠ[𝓝 t] e) :
    IsCSmoothCurve c := by
  choose e he_sm he_eq using h
  have hd_ex : ∀ (n : ℕ) (t : ℝ), ∃ d : ℝ → E, HasIterCurveDeriv n (e t) d :=
    fun n t => he_sm t n
  choose d hd using hd_ex
  have hloc : ∀ (n : ℕ) (t₀ : ℝ), ∀ᶠ s in 𝓝 t₀, d n s s = d n t₀ s := by
    intro n t₀
    rcases Metric.eventually_nhds_iff.mp (he_eq t₀) with ⟨ε, hε, hball⟩
    refine Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun s hs => ?_⟩
    have hagree : e s =ᶠ[𝓝 s] e t₀ := by
      have h1 : e s =ᶠ[𝓝 s] c := (he_eq s).symm
      have h2 : c =ᶠ[𝓝 s] e t₀ :=
        Filter.eventually_of_mem (IsOpen.mem_nhds Metric.isOpen_ball hs) fun r hr => hball hr
      exact h1.trans h2
    have hiter : ∀ k : ℕ, d k s =ᶠ[𝓝 s] d k t₀ := by
      intro k
      induction k with
      | zero =>
        have ha : d 0 s = e s := hasIterCurveDeriv_unique (hd 0 s) (.zero _)
        have hb : d 0 t₀ = e t₀ := hasIterCurveDeriv_unique (hd 0 t₀) (.zero _)
        rw [ha, hb]; exact hagree
      | succ k ih =>
        rcases eventually_nhds_iff.mp ih with ⟨U, hUeq, hU, hsU⟩
        refine eventually_of_mem (hU.mem_nhds hsU) fun r hr => ?_
        have hlocr : d k s =ᶠ[𝓝 r] d k t₀ :=
          eventually_of_mem (hU.mem_nhds hr) fun q hq => hUeq q hq
        have step1 : ∀ r, HasCurveDerivAt (d k s) (d (k + 1) s r) r := by
          cases hd (k + 1) s with
          | succ hps hqs =>
            have hp := hasIterCurveDeriv_unique hps (hd k s)
            rwa [hp] at hqs
        have step2 : ∀ r, HasCurveDerivAt (d k t₀) (d (k + 1) t₀ r) r := by
          cases hd (k + 1) t₀ with
          | succ hpt hqt =>
            have hp := hasIterCurveDeriv_unique hpt (hd k t₀)
            rwa [hp] at hqt
        exact hasCurveDerivAt_unique (hasCurveDerivAt_congr hlocr (step1 r)) (step2 r)
    exact (hiter n).self_of_nhds
  intro n
  refine ⟨fun t => d n t t, ?_⟩
  induction n with
  | zero =>
    have heq : (fun t => d 0 t t) = c := funext fun t => by
      rw [hasIterCurveDeriv_unique (hd 0 t) (.zero _)]
      exact (he_eq t).self_of_nhds.symm
    rw [heq]; exact .zero c
  | succ n ih =>
    refine .succ ih fun t => ?_
    have step : HasCurveDerivAt (d n t) (d (n + 1) t t) t := by
      cases hd (n + 1) t with
      | succ hpt hqt =>
        have hp := hasIterCurveDeriv_unique hpt (hd n t)
        rw [← hp]; exact hqt t
    exact hasCurveDerivAt_congr (EventuallyEq.symm (hloc n t)) step

lemma exists_smooth_cutoff {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ ∧ (∀ t : ℝ, |ρ t| < δ) ∧
      (∀ t : ℝ, |t| < δ / 3 → ρ t = t) := by
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := δ / 3
      rOut := δ
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  refine ⟨fun t => t * b t, contDiff_id.mul b.contDiff, fun t => ?_, fun t ht => ?_⟩
  · by_cases h : |t| < δ
    · rw [abs_mul, abs_of_nonneg b.nonneg]
      calc |t| * b t ≤ |t| * 1 :=
            mul_le_mul_of_nonneg_left b.le_one (abs_nonneg t)
        _ = |t| := mul_one _
        _ < δ := h
    · have h0 : b t = 0 := b.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero]; exact le_of_not_gt h)
      simp [h0, hδ]
  · have h1 : b t = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact le_of_lt ht)
    simp [h1]

lemma exists_cutoff_curve {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    {U : Set E} (hU : IsCInftyOpen U) {c : ℝ → E} (hc : IsCSmoothCurve c)
    {t₀ : ℝ} (ht₀ : c t₀ ∈ U) :
    ∃ (ε : ℝ) (γ : ℝ → E), 0 < ε ∧ IsCSmoothCurve γ ∧ range γ ⊆ U ∧
      ∀ s : ℝ, |s| < ε → γ s = c (t₀ + s) := by
  have hshift : IsCSmoothCurve (fun s => c (t₀ + s)) :=
    isCSmoothCurve_comp_real hc (contDiff_const.add contDiff_id)
  have hopen : IsOpen ((fun s => c (t₀ + s)) ⁻¹' U) := hU _ hshift
  have hmem : (0 : ℝ) ∈ (fun s => c (t₀ + s)) ⁻¹' U := by simpa using ht₀
  rcases Metric.isOpen_iff.mp hopen 0 hmem with ⟨δ, hδ, hball⟩
  rcases exists_smooth_cutoff hδ with ⟨ρ, hρ, hρ_lt, hρ_id⟩
  refine ⟨δ / 3, fun s => c (t₀ + ρ s), by linarith,
    isCSmoothCurve_comp_real (c := fun s => c (t₀ + s)) hshift hρ, ?_,
    fun s hs => by simp [hρ_id s hs]⟩
  rintro _ ⟨s, rfl⟩
  exact hball (by simpa [Real.dist_eq] using hρ_lt s)

lemma hasCurveDerivAt_cDeriv {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [T2Space F]
    {U : Set E} (hU : IsCInftyOpen U) {f : E → F} (hf : IsCSmoothMap U f)
    {x : E} (hx : x ∈ U) (v : E) :
    HasCurveDerivAt (fun t : ℝ => f (x + t • v)) (cDeriv f x v) 0 := by
  rcases exists_cutoff_curve hU (isCSmoothCurve_affine x v) (t₀ := 0) (by simpa using hx) with
    ⟨ε, γ, hε, hγ, hγU, hγ_eq⟩
  rcases hf γ hγ hγU 1 with ⟨d, hd⟩
  have hderiv : HasCurveDerivAt (f ∘ γ) (d 0) 0 := by
    cases hd with
    | succ h0 h1 => cases h0; exact h1 0
  have hloc : f ∘ γ =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ => f (x + t • v) :=
    Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun s hs => by
      have hs' : |s| < ε := by simpa [Real.dist_eq] using hs
      simp [Function.comp_apply, hγ_eq s hs']⟩
  have hfv : HasCurveDerivAt (fun t : ℝ => f (x + t • v)) (d 0) 0 :=
    hasCurveDerivAt_congr hloc hderiv
  have hfv' : Tendsto (fun t : ℝ => t⁻¹ • (f (x + t • v) - f x)) (𝓝[≠] 0) (𝓝 (d 0)) := by
    simpa [HasCurveDerivAt] using hfv
  have heq : cDeriv f x v = d 0 := hfv'.limUnder_eq
  rw [heq]
  exact hfv

lemma HasCurveDerivAt.cDeriv_eq {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [T2Space F]
    {f : E → F} {x v : E} {w : F}
    (h : HasCurveDerivAt (fun t : ℝ => f (x + t • v)) w 0) :
    cDeriv f x v = w := by
  have h' : Tendsto (fun t : ℝ => t⁻¹ • (f (x + t • v) - f x)) (𝓝[≠] 0) (𝓝 w) := by
    simpa [HasCurveDerivAt] using h
  exact h'.limUnder_eq

lemma cDeriv_congr {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {U : Set E} (hU : IsCInftyOpen U) {f₁ f₂ : E → F}
    (hfg : Set.EqOn f₁ f₂ U) {x : E} (hx : x ∈ U) (v : E) :
    cDeriv f₁ x v = cDeriv f₂ x v := by
  have hopen : IsOpen ((fun t : ℝ => x + t • v) ⁻¹' U) := hU _ (isCSmoothCurve_affine x v)
  have hmem : (0 : ℝ) ∈ (fun t : ℝ => x + t • v) ⁻¹' U := by simpa using hx
  have hev : (fun t : ℝ => t⁻¹ • (f₁ (x + t • v) - f₁ x)) =ᶠ[𝓝[≠] (0 : ℝ)]
      (fun t : ℝ => t⁻¹ • (f₂ (x + t • v) - f₂ x)) :=
    (eventually_of_mem (hopen.mem_nhds hmem) fun t ht => by
      simp [hfg ht, hfg hx]).filter_mono nhdsWithin_le_nhds
  simp only [cDeriv, Filter.limUnder]
  exact congrArg lim (Filter.map_congr hev)

lemma clm_cDeriv {E F G : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [T2Space F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [T2Space G]
    (ℓ : F →L[ℝ] G) {U : Set E} (hU : IsCInftyOpen U) {f : E → F}
    (hf : IsCSmoothMap U f) {x : E} (hx : x ∈ U) (v : E) :
    ℓ (cDeriv f x v) = cDeriv (ℓ ∘ f) x v := by
  have h1 : HasCurveDerivAt (fun t : ℝ => f (x + t • v)) (cDeriv f x v) 0 :=
    hasCurveDerivAt_cDeriv hU hf hx v
  have h2 : HasCurveDerivAt (fun t : ℝ => (ℓ ∘ f) (x + t • v)) (ℓ (cDeriv f x v)) 0 :=
    clm_hasCurveDerivAt ℓ h1
  exact (HasCurveDerivAt.cDeriv_eq (f := ℓ ∘ f) h2).symm

lemma cDeriv_id {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] (x v : E) :
    cDeriv (id : E → E) x v = v := by
  apply HasCurveDerivAt.cDeriv_eq
  unfold HasCurveDerivAt
  refine (tendsto_const_nhds (x := v)).congr'
    (eventually_of_mem self_mem_nhdsWithin fun s (hs : s ≠ 0) => ?_)
  simp [inv_smul_smul₀ hs]

lemma cDeriv_smul_right {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [T2Space F]
    {U : Set E} (hU : IsCInftyOpen U) {f : E → F} (hf : IsCSmoothMap U f)
    {x : E} (hx : x ∈ U) (r : ℝ) (v : E) :
    cDeriv f x (r • v) = r • cDeriv f x v := by
  apply HasCurveDerivAt.cDeriv_eq
  by_cases hr : r = 0
  · subst hr
    simp only [HasCurveDerivAt, zero_smul, add_zero, sub_self, smul_zero]
    exact tendsto_const_nhds
  · have h0 := hasCurveDerivAt_cDeriv hU hf hx v
    have hg : HasDerivAt (fun s : ℝ => s * r) r 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const r
    have hcomp := hasCurveDerivAt_comp_real (c := fun t => f (x + t • v))
      (by simpa using h0) hg
    exact hcomp.congr fun s => by simp [Function.comp_apply, mul_smul]

end Curves

/-! ### Section 2: Mackey completeness implies scalarwise smoothness (Kriegl--Michor 2.3, 2.14) -/

section Convenient

private structure SemWrap {E : Type*} [AddCommGroup E] [Module ℝ E]
    (_ : Seminorm ℝ E) where
  val : E

private noncomputable instance semWrapGroup {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) : SeminormedAddCommGroup (SemWrap p) where
  add a b := ⟨a.val + b.val⟩
  add_assoc a b c := congrArg SemWrap.mk (add_assoc a.val b.val c.val)
  zero := ⟨0⟩
  zero_add a := congrArg SemWrap.mk (zero_add a.val)
  add_zero a := congrArg SemWrap.mk (add_zero a.val)
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  sub_eq_add_neg a b := congrArg SemWrap.mk (sub_eq_add_neg a.val b.val)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := congrArg SemWrap.mk (zero_nsmul a.val)
  nsmul_succ n a := congrArg SemWrap.mk (succ_nsmul a.val n)
  zsmul n a := ⟨n • a.val⟩
  zsmul_zero' a := congrArg SemWrap.mk (zero_zsmul a.val)
  zsmul_succ' n a := congrArg SemWrap.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg SemWrap.mk (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := congrArg SemWrap.mk (neg_add_cancel a.val)
  add_comm a b := congrArg SemWrap.mk (add_comm a.val b.val)
  norm a := p a.val
  dist a b := p (a.val - b.val)
  dist_self a := by simp
  dist_comm a b := by rw [← map_neg_eq_map, neg_sub]
  dist_triangle a b c := by
    calc p (a.val - c.val) = p ((a.val - b.val) + (b.val - c.val)) := by congr 1; abel
      _ ≤ p (a.val - b.val) + p (b.val - c.val) := map_add_le_add p _ _
  edist_dist a b := by simp [ENNReal.ofReal_eq_coe_nnreal (apply_nonneg p _)]
  dist_eq a b := by
    change p (a.val - b.val) = p (-a.val + b.val)
    rw [← map_neg_eq_map]; congr 1; abel

private lemma semWrap_norm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) (x : E) : ‖(⟨x⟩ : SemWrap p)‖ = p x := rfl

private instance semWrapSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) : NormedSpace ℝ (SemWrap p) where
  smul r a := ⟨r • a.val⟩
  one_smul a := congrArg SemWrap.mk (one_smul ℝ a.val)
  mul_smul r t a := congrArg SemWrap.mk (mul_smul r t a.val)
  smul_zero r := by change (⟨r • (0 : E)⟩ : SemWrap p) = ⟨0⟩; rw [smul_zero]
  smul_add r a b := congrArg SemWrap.mk (smul_add r a.val b.val)
  add_smul r t a := congrArg SemWrap.mk (add_smul r t a.val)
  zero_smul a := by change (⟨(0 : ℝ) • a.val⟩ : SemWrap p) = ⟨0⟩; rw [zero_smul]
  norm_smul_le r a := by
    change p (r • a.val) ≤ ‖r‖ * p a.val
    rw [map_smul_eq_mul]

lemma isVonNBounded_of_weakly_bounded {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {B : Set E} (hB : ∀ ℓ : StrongDual ℝ E, ∃ C : ℝ, ∀ b ∈ B, |ℓ b| ≤ C) :
    Bornology.IsVonNBounded ℝ B := by
  rw [Bornology.isVonNBounded_iff]
  intro V hV
  rcases ((LocallyConvexSpace.convex_basis_zero ℝ E).mem_iff' (balancedCore ℝ V)).mp
    (balancedCore_mem_nhds_zero hV) with ⟨W, ⟨hW_nhds, hW_conv⟩, hW_sub⟩
  have hU_nhds : balancedCore ℝ W ∈ 𝓝 (0 : E) := balancedCore_mem_nhds_zero hW_nhds
  have hU_bal : Balanced ℝ (balancedCore ℝ W) := balancedCore_balanced W
  have hU_conv : Convex ℝ (balancedCore ℝ W) := by
    rw [balancedCore_eq_iInter (mem_of_mem_nhds hW_nhds)]
    exact convex_iInter fun r => convex_iInter fun _ => hW_conv.smul r
  have hU_sub : balancedCore ℝ W ⊆ V :=
    (balancedCore_subset W).trans (hW_sub.trans (balancedCore_subset V))
  let U := interior (balancedCore ℝ W)
  have hUo : IsOpen U := isOpen_interior
  have hU0 : (0 : E) ∈ U := mem_interior_iff_mem_nhds.mpr hU_nhds
  have hUbal : Balanced ℝ U := hU_bal.interior hU0
  have hUconv : Convex ℝ U := hU_conv.interior
  have hUabs : Absorbent ℝ U := absorbent_nhds_zero (hUo.mem_nhds hU0)
  let p : Seminorm ℝ E := gaugeSeminorm hUbal hUconv hUabs
  have hp_ball : p.ball 0 1 ⊆ V := by
    intro x hx
    apply hU_sub
    apply interior_subset
    have hlt : gauge U x < 1 := by simpa [p, Seminorm.mem_ball_zero] using hx
    have hne : ({r : ℝ | 0 < r ∧ x ∈ r • U}).Nonempty := by
      have hc : Tendsto (fun t : ℝ => t • x) (𝓝 (0 : ℝ)) (𝓝 (0 : E)) := by
        have h0 : Tendsto (fun t : ℝ => t • x) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) • x)) :=
          (continuous_id'.smul continuous_const : Continuous fun t : ℝ => t • x).tendsto 0
        rwa [zero_smul] at h0
      rcases Metric.mem_nhds_iff.mp (hc (hUo.mem_nhds hU0)) with ⟨δ, hδ, hsub⟩
      have hδ2 : 0 < δ / 2 := half_pos hδ
      refine ⟨(δ / 2)⁻¹, inv_pos.mpr hδ2, (δ / 2) • x, hsub ?_, inv_smul_smul₀ hδ2.ne' x⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ2]
      exact half_lt_self hδ
    rcases (csInf_lt_iff ⟨0, fun r hr => hr.1.le⟩ hne).mp hlt with ⟨r, ⟨hrpos, u, hu, rfl⟩, hr1⟩
    exact hUbal.smul_mem (by rw [Real.norm_of_nonneg hrpos.le]; exact hr1.le) hu
  have hp_cont : Continuous p :=
    Seminorm.continuous' (r := 1) (Filter.mem_of_superset (hUo.mem_nhds hU0) fun x hx => by
      rw [p.mem_closedBall_zero]
      change gauge U x ≤ 1
      exact gauge_le_of_mem zero_le_one (by rwa [one_smul]))
  let wrapL : E →ₗ[ℝ] SemWrap p :=
    { toFun := fun x => ⟨x⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let ev : B → StrongDual ℝ (SemWrap p) →L[ℝ] ℝ := fun b =>
    ContinuousLinearMap.apply ℝ ℝ (⟨b.1⟩ : SemWrap p)
  have hpB : ∀ φ : StrongDual ℝ (SemWrap p), ∃ C : ℝ, ∀ b : B, ‖ev b φ‖ ≤ C := by
    intro φ
    let φE : StrongDual ℝ E :=
      { toLinearMap := φ.toLinearMap.comp wrapL
        cont := by
          rw [continuous_iff_continuousAt]
          intro x
          have hsub : ∀ y : E, |φ ⟨y⟩ - φ ⟨x⟩| ≤ ‖φ‖ * p (y - x) := fun y => by
            have h1 := φ.le_opNorm (⟨y - x⟩ : SemWrap p)
            have h2 : φ ⟨y - x⟩ = φ ⟨y⟩ - φ ⟨x⟩ := map_sub (φ.toLinearMap.comp wrapL) y x
            rw [h2, Real.norm_eq_abs, semWrap_norm] at h1
            exact h1
          refine Metric.tendsto_nhds.mpr fun ε hε => ?_
          have hpc : Tendsto (fun y => p (y - x)) (𝓝 x) (𝓝 0) := by
            have h0 : Tendsto (fun y => p (y - x)) (𝓝 x) (𝓝 (p (x - x))) :=
              (hp_cont.comp (continuous_sub_right x)).tendsto x
            rwa [sub_self, map_zero] at h0
          have hδ : 0 < ε / (‖φ‖ + 1) := div_pos hε (by positivity)
          filter_upwards [hpc (Metric.ball_mem_nhds 0 hδ)] with y hy
          have hy' : p (y - x) < ε / (‖φ‖ + 1) := by
            simpa [Real.dist_eq, abs_of_nonneg (apply_nonneg p _)] using hy
          rw [Real.dist_eq]
          calc |φ ⟨y⟩ - φ ⟨x⟩| ≤ ‖φ‖ * p (y - x) := hsub y
            _ ≤ (‖φ‖ + 1) * p (y - x) :=
              mul_le_mul_of_nonneg_right (by linarith) (apply_nonneg p _)
            _ < (‖φ‖ + 1) * (ε / (‖φ‖ + 1)) :=
              mul_lt_mul_of_pos_left hy' (by positivity)
            _ = ε := mul_div_cancel₀ ε (by positivity) }
    rcases hB φE with ⟨C, hC⟩
    exact ⟨C, fun b => by rw [Real.norm_eq_abs]; exact hC b.1 b.2⟩
  rcases banach_steinhaus hpB with ⟨M, hM⟩
  have hM0 : 0 < max M 0 + 1 := by positivity
  refine Absorbs.mono_left ?_ hp_ball
  rw [absorbs_iff_norm]
  refine ⟨max M 0 + 1, fun a ha b hb => ?_⟩
  have hapos : 0 < ‖a‖ := lt_of_lt_of_le hM0 ha
  have hane : a ≠ 0 := norm_pos_iff.mp hapos
  refine ⟨a⁻¹ • b, ?_, smul_inv_smul₀ hane b⟩
  rw [p.mem_ball_zero, map_smul_eq_mul, norm_inv]
  have hpb : p b ≤ max M 0 := by
    by_cases hp0 : p b = 0
    · rw [hp0]; exact le_max_right M 0
    · rcases exists_dual_vector ℝ (⟨b⟩ : SemWrap p) (by rwa [ne_eq, semWrap_norm]) with
        ⟨φ, hφ_norm, hφ_eq⟩
      have h1 : ‖ev ⟨b, hb⟩ φ‖ ≤ ‖ev ⟨b, hb⟩‖ * ‖φ‖ := (ev ⟨b, hb⟩).le_opNorm φ
      have h2 : ‖ev ⟨b, hb⟩‖ ≤ M := hM ⟨b, hb⟩
      have h3 : p b = φ ⟨b⟩ := by simpa [semWrap_norm] using hφ_eq.symm
      have h4 : φ ⟨b⟩ ≤ ‖ev ⟨b, hb⟩ φ‖ := le_abs_self _
      rw [hφ_norm, mul_one] at h1
      exact (by linarith : p b ≤ M).trans (le_max_left M 0)
  have hpb' : p b < ‖a‖ := lt_of_le_of_lt hpb (lt_of_lt_of_le (by linarith) ha)
  exact (inv_mul_lt_iff₀ hapos).mpr (by simpa using hpb')

lemma eq_of_forall_dual_eq {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    {x y : E} (h : ∀ ℓ : StrongDual ℝ E, ℓ x = ℓ y) : x = y := by
  by_contra hne
  rcases geometric_hahn_banach_point_point hne with ⟨ℓ, hℓ⟩
  exact (ne_of_lt hℓ) (h ℓ)

lemma hasCurveDerivAt_of_scalarwise {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    (hE : IsConvenientSpace E) {c : ℝ → E}
    (hc : ∀ ℓ : StrongDual ℝ E, ContDiff ℝ (⊤ : ℕ∞) (ℓ ∘ c)) (t₀ : ℝ) :
    ∃ v : E, HasCurveDerivAt c v t₀ ∧ ∀ ℓ : StrongDual ℝ E, ℓ v = deriv (ℓ ∘ c) t₀ := by
  let q : ℝ → E := fun s => s⁻¹ • (c (t₀ + s) - c t₀)
  let S : Set ℝ := Icc (-1 : ℝ) 1 \ {0}
  let B : Set E :=
    {z | ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧ z = (s₁ - s₂)⁻¹ • (q s₁ - q s₂)}
  have hB_weak : ∀ ℓ : StrongDual ℝ E, ∃ C : ℝ, ∀ b ∈ B, |ℓ b| ≤ C := by
    intro ℓ
    let g : ℝ → ℝ := ℓ ∘ c
    have hg : ContDiff ℝ (⊤ : ℕ∞) g := hc ℓ
    let g₂ : ℝ → ℝ := deriv (deriv g)
    have hg₂_cont : Continuous g₂ :=
      ((smooth_deriv (smooth_deriv hg))).continuous
    rcases isCompact_Icc.exists_bound_of_continuousOn
      (hg₂_cont.continuousOn (s := Icc (t₀ - 1) (t₀ + 1))) with ⟨C, hC⟩
    refine ⟨max C 0, ?_⟩
    rintro _ ⟨s₁, hs₁, s₂, hs₂, hne, rfl⟩
    let Q : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..1, deriv g (t₀ + u * s)
    have hQ_eq : ∀ s ∈ S, ℓ (q s) = Q s := by
      intro s hs
      have hs0 : s ≠ 0 := hs.2
      simp only [q, map_smul, map_sub, smul_eq_mul, Q]
      have hsub : ∀ u : ℝ, HasDerivAt (fun r => g (t₀ + r * s)) (deriv g (t₀ + u * s) * s) u := by
        intro u
        have h1 : HasDerivAt g (deriv g (t₀ + u * s)) (t₀ + u * s) :=
          (hg.differentiable (by simp)).differentiableAt.hasDerivAt
        have h2 : HasDerivAt (fun r : ℝ => t₀ + r * s) s u := by
          simpa using ((hasDerivAt_id u).mul_const s).const_add t₀
        exact h1.comp u h2
      have hint : IntervalIntegrable (fun u => deriv g (t₀ + u * s) * s) volume 0 1 :=
        ((((smooth_deriv hg)).continuous.comp
          (continuous_const.add (continuous_id.mul continuous_const))).mul
          continuous_const).intervalIntegrable 0 1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hsub u) hint
      rw [intervalIntegral.integral_mul_const] at hftc
      have : g (t₀ + s) - g t₀ = (∫ u in (0 : ℝ)..1, deriv g (t₀ + u * s)) * s := by
        simpa using hftc.symm
      change s⁻¹ * (g (t₀ + s) - g t₀) = _
      rw [this, mul_comm _ s, inv_mul_cancel_left₀ hs0]
    have hQ_deriv : ∀ s ∈ Icc (-1 : ℝ) 1,
        HasDerivAt Q (∫ u in (0 : ℝ)..1, g₂ (t₀ + u * s) * u) s := by
      intro s _
      rcases isCompact_Icc.exists_bound_of_continuousOn
        (hg₂_cont.continuousOn (s := Icc (t₀ - 2) (t₀ + 2))) with ⟨K, hK⟩
      have hball : Metric.ball s (1 / 2) ∈ 𝓝 s := Metric.ball_mem_nhds s (by norm_num)
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := volume) (a := (0 : ℝ)) (b := (1 : ℝ))
        (F := fun (r u : ℝ) => deriv g (t₀ + u * r))
        (F' := fun (r u : ℝ) => g₂ (t₀ + u * r) * u)
        (bound := fun _ => max K 0) hball ?_ ?_ ?_ ?_ ?_ ?_).2
      · exact eventually_of_mem hball fun r _ =>
          (((smooth_deriv hg)).continuous.comp
            (continuous_const.add (continuous_id.mul continuous_const))).aestronglyMeasurable
      · exact (((smooth_deriv hg)).continuous.comp
          (continuous_const.add (continuous_id.mul continuous_const))).intervalIntegrable 0 1
      · exact (hg₂_cont.comp
          (continuous_const.add (continuous_id.mul continuous_const)) |>.mul
          continuous_id).aestronglyMeasurable
      · refine ae_of_all _ fun u hu => fun r hr => ?_
        rw [Set.uIoc_of_le zero_le_one] at hu
        have hr' : |r| ≤ 3 / 2 := by
          have : |r - s| < 1 / 2 := by simpa [Real.dist_eq] using hr
          have hs' : |s| ≤ 1 := abs_le.mpr ‹s ∈ Icc (-1 : ℝ) 1›
          linarith [abs_sub_abs_le_abs_sub r s]
        have hu' : |u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
        have hmem : t₀ + u * r ∈ Icc (t₀ - 2) (t₀ + 2) := by
          have : |u * r| ≤ 3 / 2 := by
            rw [abs_mul]
            calc |u| * |r| ≤ 1 * (3 / 2) := by gcongr
              _ = 3 / 2 := one_mul _
          rcases abs_le.mp this with ⟨a, b⟩
          exact ⟨by linarith, by linarith⟩
        rw [Real.norm_eq_abs, abs_mul]
        calc |g₂ (t₀ + u * r)| * |u| ≤ |g₂ (t₀ + u * r)| * 1 :=
              mul_le_mul_of_nonneg_left hu' (abs_nonneg _)
          _ = |g₂ (t₀ + u * r)| := mul_one _
          _ ≤ K := by simpa [Real.norm_eq_abs] using hK _ hmem
          _ ≤ max K 0 := le_max_left K 0
      · exact intervalIntegrable_const
      · refine ae_of_all _ fun u _ => fun r _ => ?_
        have h1 : HasDerivAt (deriv g) (g₂ (t₀ + u * r)) (t₀ + u * r) :=
          (((smooth_deriv hg)).differentiable (by simp)).differentiableAt.hasDerivAt
        have h2 : HasDerivAt (fun z : ℝ => t₀ + u * z) u r := by
          simpa using ((hasDerivAt_id r).const_mul u).const_add t₀
        exact h1.comp r h2
    have hQ_bound : ∀ s ∈ Icc (-1 : ℝ) 1,
        |∫ u in (0 : ℝ)..1, g₂ (t₀ + u * s) * u| ≤ max C 0 := by
      intro s hs
      have hle : ∀ u ∈ Ioc (0 : ℝ) 1, ‖g₂ (t₀ + u * s) * u‖ ≤ max C 0 := by
        intro u hu
        have hmem : t₀ + u * s ∈ Icc (t₀ - 1) (t₀ + 1) := by
          have : |u * s| ≤ 1 := by
            rw [abs_mul, abs_of_pos hu.1]
            calc u * |s| ≤ 1 * 1 :=
                  mul_le_mul hu.2 (abs_le.mpr hs) (abs_nonneg s) zero_le_one
              _ = 1 := one_mul 1
          rcases abs_le.mp this with ⟨a, b⟩
          exact ⟨by linarith, by linarith⟩
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hu.1]
        calc |g₂ (t₀ + u * s)| * u ≤ |g₂ (t₀ + u * s)| * 1 :=
              mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _)
          _ = |g₂ (t₀ + u * s)| := mul_one _
          _ ≤ C := by simpa [Real.norm_eq_abs] using hC _ hmem
          _ ≤ max C 0 := le_max_left C 0
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
        (C := max C 0) fun u hu => hle u (by rwa [Set.uIoc_of_le zero_le_one] at hu)
      simpa [Real.norm_eq_abs] using this
    have hlip : |Q s₁ - Q s₂| ≤ max C 0 * |s₁ - s₂| := by
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := Q) (f' := fun s => ∫ u in (0 : ℝ)..1, g₂ (t₀ + u * s) * u)
        (s := Icc (-1 : ℝ) 1) (C := max C 0)
        (fun s hs => (hQ_deriv s hs).hasDerivWithinAt)
        (fun s hs => by simpa [Real.norm_eq_abs] using hQ_bound s hs)
        (convex_Icc (-1) 1) hs₂.1 hs₁.1
      simpa [Real.norm_eq_abs] using this
    have hne' : |s₁ - s₂| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hne)
    rw [map_smul, map_sub, hQ_eq s₁ hs₁, hQ_eq s₂ hs₂, smul_eq_mul, abs_mul, abs_inv]
    exact (inv_mul_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))).mpr
      (by rwa [mul_comm])
  have hB : Bornology.IsVonNBounded ℝ B := isVonNBounded_of_weakly_bounded hB_weak
  let B' : Set E := {z | ∃ r : ℝ, |r| ≤ 1 ∧ ∃ b ∈ B, z = r • b}
  have hB' : Bornology.IsVonNBounded ℝ B' := by
    rw [Bornology.isVonNBounded_iff]
    intro V hV
    have hbal : balancedCore ℝ V ∈ 𝓝 (0 : E) := balancedCore_mem_nhds_zero hV
    rw [absorbs_iff_norm]
    rcases absorbs_iff_norm.mp (hB hbal) with ⟨R, hR⟩
    refine ⟨max R 1, fun a ha z hz => ?_⟩
    rcases hz with ⟨r, hr, b, hb, rfl⟩
    have haR : R ≤ ‖a‖ := (le_max_left R 1).trans ha
    have hane : a ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans ha))
    rcases hR a haR hb with ⟨u, hu, rfl⟩
    refine ⟨r • u, balancedCore_subset V ((balancedCore_balanced V).smul_mem
      (by simpa [Real.norm_eq_abs] using hr) hu), ?_⟩
    rw [smul_comm]
  have hdiff : ∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ ε : ℝ, 0 < ε → |s₁ - s₂| ≤ ε →
      q s₁ - q s₂ ∈ (fun b => ε • b) '' B' := by
    intro s₁ hs₁ s₂ hs₂ ε hε hle
    by_cases h : s₁ = s₂
    · subst h
      have hmem : (1 / 2 : ℝ) ∈ S := ⟨by norm_num, by norm_num⟩
      have hmem2 : (1 / 3 : ℝ) ∈ S := ⟨by norm_num, by norm_num⟩
      have hb0 : ((1 / 2 : ℝ) - 1 / 3)⁻¹ • (q (1 / 2) - q (1 / 3)) ∈ B :=
        ⟨1 / 2, hmem, 1 / 3, hmem2, by norm_num, rfl⟩
      refine ⟨0, ⟨0, by norm_num, _, hb0, by simp⟩, by simp⟩
    · refine ⟨ε⁻¹ • (q s₁ - q s₂), ⟨ε⁻¹ * (s₁ - s₂), ?_,
        (s₁ - s₂)⁻¹ • (q s₁ - q s₂), ⟨s₁, hs₁, s₂, hs₂, h, rfl⟩, ?_⟩,
        smul_inv_smul₀ (ne_of_gt hε) _⟩
      · rw [abs_mul, abs_inv, abs_of_pos hε]
        exact (inv_mul_le_iff₀ hε).mpr (by simpa using hle)
      · rw [smul_smul, mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr h), mul_one]
  let seq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have hseq_pos : ∀ n : ℕ, 0 < seq n := fun n => by simp only [seq]; positivity
  have hseq_S : ∀ n : ℕ, seq n ∈ S := fun n =>
    ⟨⟨by linarith [hseq_pos n],
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩,
     (hseq_pos n).ne'⟩
  have hmc : IsMackeyCauchy (fun n => q (seq n)) := by
    refine ⟨B', hB', fun ε hε => ?_⟩
    rcases exists_nat_gt (2 / ε) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => hdiff (seq m) (hseq_S m) (seq n) (hseq_S n) ε hε ?_⟩
    have hsm : seq m < ε / 2 := by
      have hm' : 2 / ε < (m : ℝ) + 2 := lt_of_lt_of_le hN (by exact_mod_cast le_add_right hm)
      rw [div_lt_iff₀ hε] at hm'
      change 1 / ((m : ℝ) + 2) < ε / 2
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hsn : seq n < ε / 2 := by
      have hn' : 2 / ε < (n : ℝ) + 2 := lt_of_lt_of_le hN (by exact_mod_cast le_add_right hn)
      rw [div_lt_iff₀ hε] at hn'
      change 1 / ((n : ℝ) + 2) < ε / 2
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hsm0 : 0 < seq m := by positivity
    have hsn0 : 0 < seq n := by positivity
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  rcases hE _ hmc with ⟨v, hv⟩
  have hseq_lim : Tendsto seq atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => (hseq_S n).2⟩
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp (tendsto_add_atTop_nat 1)
    exact this.congr fun n => by simp [seq, Function.comp_apply]; ring
  have hℓv : ∀ ℓ : StrongDual ℝ E, ℓ v = deriv (ℓ ∘ c) t₀ := by
    intro ℓ
    have h1 : Tendsto (fun n => ℓ (q (seq n))) atTop (𝓝 (ℓ v)) :=
      (ℓ.continuous.tendsto v).comp hv
    have hd : HasDerivAt (ℓ ∘ c) (deriv (ℓ ∘ c) t₀) t₀ :=
      ((hc ℓ).differentiable (by simp)).differentiableAt.hasDerivAt
    have h2 : Tendsto (fun n => ℓ (q (seq n))) atTop (𝓝 (deriv (ℓ ∘ c) t₀)) := by
      have := (hasDerivAt_iff_tendsto_slope_zero.mp hd).comp hseq_lim
      exact this.congr fun n => by simp [q, Function.comp_apply, map_smul, map_sub]
    exact tendsto_nhds_unique h1 h2
  refine ⟨v, ?_, hℓv⟩
  change Tendsto q (𝓝[≠] 0) (𝓝 v)
  rw [tendsto_nhds]
  intro W hW hvW
  have hW0 : (fun z => z + v) ⁻¹' W ∈ 𝓝 (0 : E) := by
    apply (continuous_add_const v).continuousAt.preimage_mem_nhds
    simpa using hW.mem_nhds hvW
  rcases exists_mem_nhds_isClosed_subset hW0 with ⟨K, hK_nhds, hK_closed, hK_sub⟩
  rcases absorbs_iff_norm.mp (hB' hK_nhds) with ⟨R, hR⟩
  let δ : ℝ := min (1 / 2) (1 / (2 * (max R 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hR_le : R ≤ ‖(2 * δ)⁻¹‖ := by
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith)]
    have hle : 2 * δ ≤ (max R 1)⁻¹ := by
      have : δ ≤ 1 / (2 * max R 1) := min_le_right _ _
      rw [one_div, mul_inv] at this
      linarith
    calc R ≤ max R 1 := le_max_left R 1
      _ = ((max R 1)⁻¹)⁻¹ := (inv_inv _).symm
      _ ≤ (2 * δ)⁻¹ := inv_anti₀ (by linarith) hle
  have hK_mem : ∀ z ∈ B', (2 * δ) • z ∈ K := by
    intro z hz
    rcases hR (2 * δ)⁻¹ hR_le hz with ⟨u, hu, heq⟩
    have h2d : (2 * δ : ℝ) ≠ 0 := by positivity
    have hu' : u = (2 * δ) • z := by rw [← heq, smul_inv_smul₀ h2d]
    rwa [← hu']
  refine mem_nhdsWithin.mpr ⟨Metric.ball 0 δ, Metric.isOpen_ball, Metric.mem_ball_self hδ, ?_⟩
  intro s ⟨hs_ball, (hs_ne : s ≠ 0)⟩
  have hs_abs : |s| < δ := by simpa [Real.dist_eq] using hs_ball
  have hs_S : s ∈ S :=
    ⟨abs_le.mp (by linarith [min_le_left (1 / 2 : ℝ) (1 / (2 * max R 1))]), hs_ne⟩
  have hev_K : ∀ᶠ n : ℕ in atTop, q s - q (seq n) ∈ K := by
    rcases exists_nat_gt (1 / δ) with ⟨N, hN⟩
    refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have hsn : seq n < δ := by
      have hn' : 1 / δ < (n : ℝ) + 2 := lt_of_lt_of_le hN (by exact_mod_cast le_add_right hn)
      rw [div_lt_iff₀ hδ] at hn'
      exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
    have hdist : |s - seq n| ≤ 2 * δ := by
      have hsn0 : 0 < seq n := by positivity
      rw [abs_le]; exact ⟨by linarith [abs_lt.mp hs_abs], by linarith [abs_lt.mp hs_abs]⟩
    rcases hdiff s hs_S (seq n) (hseq_S n) (2 * δ) (by linarith) hdist with ⟨z, hz, heq⟩
    rw [← heq]
    exact hK_mem z hz
  have hlim_sub : Tendsto (fun n => q s - q (seq n)) atTop (𝓝 (q s - v)) :=
    tendsto_const_nhds.sub hv
  have hmemK : q s - v ∈ K := hK_closed.mem_of_tendsto hlim_sub hev_K
  have := hK_sub hmemK
  simpa using this

lemma isCSmoothCurve_of_scalarwise {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    (hE : IsConvenientSpace E) {c : ℝ → E}
    (hc : ∀ ℓ : StrongDual ℝ E, ContDiff ℝ (⊤ : ℕ∞) (ℓ ∘ c)) :
    IsCSmoothCurve c := by
  have hstep : ∀ (n : ℕ) (e : ℝ → E),
      (∀ ℓ : StrongDual ℝ E, ContDiff ℝ (⊤ : ℕ∞) (ℓ ∘ e)) →
      ∃ d : ℝ → E, HasIterCurveDeriv n e d := by
    intro n
    induction n with
    | zero => intro e _; exact ⟨e, .zero e⟩
    | succ n ih =>
      intro e he
      choose e' he'_d he'_ℓ using fun t => hasCurveDerivAt_of_scalarwise hE he t
      have he'_sc : ∀ ℓ : StrongDual ℝ E, ContDiff ℝ (⊤ : ℕ∞) (ℓ ∘ e') := by
        intro ℓ
        have heq : ℓ ∘ e' = deriv (ℓ ∘ e) := funext fun t => he'_ℓ t ℓ
        rw [heq]
        exact (smooth_deriv (he ℓ))
      rcases ih e' he'_sc with ⟨d, hd⟩
      exact ⟨d, hasIterCurveDeriv_lift he'_d hd⟩
  exact fun n => hstep n c hc

lemma diffQuot_real_smooth {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    let g₁ : ℝ → ℝ := fun t => if t = 0 then deriv g 0 else t⁻¹ * (g t - g 0)
    ContDiff ℝ (⊤ : ℕ∞) g₁ ∧ deriv g₁ 0 = (1 / 2 : ℝ) * deriv (deriv g) 0 := by
  intro g₁
  let Q : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..1, deriv g (u * t)
  have hQ_eq : g₁ = Q := by
    ext t
    simp only [g₁, Q]
    by_cases ht : t = 0
    · simp [ht]
    · rw [if_neg ht]
      have hsub : ∀ u : ℝ, HasDerivAt (fun r => g (r * t)) (deriv g (u * t) * t) u := fun u =>
        ((hg.differentiable (by simp)).differentiableAt.hasDerivAt).comp u
          (by simpa using (hasDerivAt_id u).mul_const t)
      have hint : IntervalIntegrable (fun u => deriv g (u * t) * t) volume 0 1 :=
        ((((smooth_deriv hg)).continuous.comp
          (continuous_id.mul continuous_const)).mul continuous_const).intervalIntegrable 0 1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hsub u) hint
      rw [intervalIntegral.integral_mul_const] at hftc
      have : g t - g 0 = (∫ u in (0 : ℝ)..1, deriv g (u * t)) * t := by simpa using hftc.symm
      rw [this, mul_comm _ t, inv_mul_cancel_left₀ ht]
  rw [hQ_eq]
  have hparam : ∀ (k : ℕ) (h : ℝ → ℝ) (p : ℕ), ContDiff ℝ (⊤ : ℕ∞) h →
      ContDiff ℝ k (fun t : ℝ => ∫ u in (0 : ℝ)..1, h (u * t) * u ^ p) := by
    intro k
    induction k with
    | zero =>
      intro h p hh
      refine contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t₀ => ?_)
      rcases isCompact_Icc.exists_bound_of_continuousOn
        (hh.continuous.continuousOn (s := Icc (-(|t₀| + 1)) (|t₀| + 1))) with ⟨M, hM⟩
      exact intervalIntegral.continuousAt_of_dominated_interval
        (bound := fun _ => max M 0)
        (eventually_of_mem (Metric.ball_mem_nhds t₀ zero_lt_one) fun t _ =>
          ((hh.continuous.comp (continuous_id.mul continuous_const)).mul
            (continuous_pow p)).aestronglyMeasurable)
        (eventually_of_mem (Metric.ball_mem_nhds t₀ zero_lt_one) fun t ht =>
          ae_of_all _ fun u hu => by
          rw [Set.uIoc_of_le zero_le_one] at hu
          have ht' : |t| ≤ |t₀| + 1 := by
            have : |t - t₀| < 1 := by simpa [Real.dist_eq] using ht
            linarith [abs_sub_abs_le_abs_sub t t₀]
          have hmem : u * t ∈ Icc (-(|t₀| + 1)) (|t₀| + 1) := by
            refine abs_le.mp ?_
            rw [abs_mul, abs_of_pos hu.1]
            calc u * |t| ≤ 1 * (|t₀| + 1) :=
                  mul_le_mul hu.2 ht' (abs_nonneg t) zero_le_one
              _ = |t₀| + 1 := one_mul _
          have hup : |u ^ p| ≤ 1 := by
            rw [abs_of_nonneg (pow_nonneg (le_of_lt hu.1) p)]
            exact pow_le_one₀ (le_of_lt hu.1) hu.2
          rw [Real.norm_eq_abs, abs_mul]
          calc |h (u * t)| * |u ^ p| ≤ |h (u * t)| * 1 :=
                mul_le_mul_of_nonneg_left hup (abs_nonneg _)
            _ = |h (u * t)| := mul_one _
            _ ≤ M := by simpa [Real.norm_eq_abs] using hM _ hmem
            _ ≤ max M 0 := le_max_left M 0)
        intervalIntegrable_const
        (ae_of_all _ fun u _ =>
          ((hh.continuous.comp (continuous_const.mul continuous_id)).mul
            continuous_const).continuousAt)
    | succ k ih =>
      intro h p hh
      have hd : ∀ t₀ : ℝ, HasDerivAt (fun t : ℝ => ∫ u in (0 : ℝ)..1, h (u * t) * u ^ p)
          (∫ u in (0 : ℝ)..1, deriv h (u * t₀) * u ^ (p + 1)) t₀ := by
        intro t₀
        have hh' : ContDiff ℝ (⊤ : ℕ∞) (deriv h) := (smooth_deriv hh)
        rcases isCompact_Icc.exists_bound_of_continuousOn
          (hh'.continuous.continuousOn (s := Icc (-(|t₀| + 1)) (|t₀| + 1))) with ⟨M, hM⟩
        have hball : Metric.ball t₀ 1 ∈ 𝓝 t₀ := Metric.ball_mem_nhds t₀ zero_lt_one
        refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (μ := volume) (a := (0 : ℝ)) (b := (1 : ℝ))
          (F := fun (t u : ℝ) => h (u * t) * u ^ p)
          (F' := fun (t u : ℝ) => deriv h (u * t) * u ^ (p + 1))
          (bound := fun _ => max M 0) hball
          (eventually_of_mem hball fun t _ =>
            ((hh.continuous.comp (continuous_id'.mul continuous_const)).mul
              (continuous_pow p)).aestronglyMeasurable)
          (((hh.continuous.comp (continuous_id'.mul continuous_const)).mul
            (continuous_pow p)).intervalIntegrable 0 1)
          (((hh'.continuous.comp (continuous_id'.mul continuous_const)).mul
            (continuous_pow (p + 1))).aestronglyMeasurable)
          (ae_of_all _ fun u hu t ht => ?_)
          intervalIntegrable_const
          (ae_of_all _ fun u _ t _ => ?_)).2
        · rw [Set.uIoc_of_le zero_le_one] at hu
          have ht' : |t| ≤ |t₀| + 1 := by
            have : |t - t₀| < 1 := by simpa [Real.dist_eq] using ht
            linarith [abs_sub_abs_le_abs_sub t t₀]
          have hmem : u * t ∈ Icc (-(|t₀| + 1)) (|t₀| + 1) := by
            refine abs_le.mp ?_
            rw [abs_mul, abs_of_pos hu.1]
            calc u * |t| ≤ 1 * (|t₀| + 1) :=
                  mul_le_mul hu.2 ht' (abs_nonneg t) zero_le_one
              _ = |t₀| + 1 := one_mul _
          have hup : |u ^ (p + 1)| ≤ 1 := by
            rw [abs_of_nonneg (pow_nonneg (le_of_lt hu.1) _)]
            exact pow_le_one₀ (le_of_lt hu.1) hu.2
          rw [Real.norm_eq_abs, abs_mul]
          calc |deriv h (u * t)| * |u ^ (p + 1)| ≤ |deriv h (u * t)| * 1 :=
                mul_le_mul_of_nonneg_left hup (abs_nonneg _)
            _ = |deriv h (u * t)| := mul_one _
            _ ≤ M := by simpa [Real.norm_eq_abs] using hM _ hmem
            _ ≤ max M 0 := le_max_left M 0
        · have h1 : HasDerivAt h (deriv h (u * t)) (u * t) :=
            (hh.differentiable (by simp)).differentiableAt.hasDerivAt
          have h2 : HasDerivAt (fun r : ℝ => u * r) u t := by
            simpa using (hasDerivAt_id t).const_mul u
          have := (h1.comp t h2).mul_const (u ^ p)
          simpa [pow_succ, mul_assoc, mul_comm u (u ^ p)] using this
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : ℕ) + 1 by norm_cast]
      refine contDiff_succ_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, by simp, ?_⟩
      have heq : deriv (fun t : ℝ => ∫ u in (0 : ℝ)..1, h (u * t) * u ^ p) =
          fun t => ∫ u in (0 : ℝ)..1, deriv h (u * t) * u ^ (p + 1) :=
        funext fun t => (hd t).deriv
      rw [heq]
      exact ih (deriv h) (p + 1) ((smooth_deriv hh))
  have hQ_smooth : ContDiff ℝ (⊤ : ℕ∞) Q := contDiff_infty.mpr fun k => by
    simpa [Q] using hparam k (deriv g) 0 ((smooth_deriv hg))
  refine ⟨hQ_smooth, ?_⟩
  have hd0 : HasDerivAt Q (∫ u in (0 : ℝ)..1, deriv (deriv g) 0 * u) 0 := by
    have hh' : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv g)) := (smooth_deriv (smooth_deriv hg))
    rcases isCompact_Icc.exists_bound_of_continuousOn
      (hh'.continuous.continuousOn (s := Icc (-1 : ℝ) 1)) with ⟨M, hM⟩
    have hball : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 zero_lt_one
    have := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := (0 : ℝ)) (b := (1 : ℝ))
      (F := fun t u => deriv g (u * t))
      (F' := fun t u => deriv (deriv g) (u * t) * u)
      (bound := fun _ => max M 0) hball
      (eventually_of_mem hball fun t _ =>
        (((smooth_deriv hg)).continuous.comp
          (continuous_id'.mul continuous_const)).aestronglyMeasurable)
      ((((smooth_deriv hg)).continuous.comp
        (continuous_id'.mul continuous_const)).intervalIntegrable 0 1)
      (((hh'.continuous.comp (continuous_id'.mul continuous_const)).mul
        continuous_id').aestronglyMeasurable)
      (ae_of_all _ fun u hu t ht => by
        rw [Set.uIoc_of_le zero_le_one] at hu
        have ht' : |t| ≤ 1 := le_of_lt (by simpa [Real.dist_eq] using ht)
        have hmem : u * t ∈ Icc (-1 : ℝ) 1 := abs_le.mp (by
          rw [abs_mul, abs_of_pos hu.1]
          calc u * |t| ≤ 1 * 1 := mul_le_mul hu.2 ht' (abs_nonneg t) zero_le_one
            _ = 1 := one_mul 1)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hu.1]
        calc |deriv (deriv g) (u * t)| * u ≤ |deriv (deriv g) (u * t)| * 1 :=
              mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _)
          _ = |deriv (deriv g) (u * t)| := mul_one _
          _ ≤ M := by simpa [Real.norm_eq_abs] using hM _ hmem
          _ ≤ max M 0 := le_max_left M 0)
      intervalIntegrable_const
      (ae_of_all _ fun u _ t _ =>
        (((smooth_deriv hg)).differentiable (by simp)).differentiableAt.hasDerivAt.comp t
          (by simpa using (hasDerivAt_id' t).const_mul u))).2
    simpa [Q] using this
  rw [hd0.deriv, intervalIntegral.integral_const_mul]
  have hintu : (∫ u in (0 : ℝ)..1, u) = 1 / 2 := by
    have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun r : ℝ => r ^ 2 / 2) u u := fun u _ => by
      simpa using ((hasDerivAt_pow 2 u).div_const 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (continuous_id.intervalIntegrable 0 1)]
    norm_num
  rw [hintu, mul_comm]

lemma diffQuot_isCSmoothCurve {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    (hE : IsConvenientSpace E) {γ : ℝ → E} (hγ : IsCSmoothCurve γ)
    {v : E} (hv : HasCurveDerivAt γ v 0) :
    ∃ γ₁ : ℝ → E, IsCSmoothCurve γ₁ ∧ γ₁ 0 = v ∧
      ∀ t : ℝ, γ t = γ 0 + t • γ₁ t := by
  let γ₁ : ℝ → E := fun t => if t = 0 then v else t⁻¹ • (γ t - γ 0)
  refine ⟨γ₁, isCSmoothCurve_of_scalarwise hE fun ℓ => ?_, if_pos rfl, fun t => ?_⟩
  · have hℓv : deriv (ℓ ∘ γ) 0 = ℓ v :=
      (hasCurveDerivAt_real_iff.mp (clm_hasCurveDerivAt ℓ hv)).deriv
    have heq : ℓ ∘ γ₁ = fun t =>
        if t = 0 then deriv (ℓ ∘ γ) 0 else t⁻¹ * ((ℓ ∘ γ) t - (ℓ ∘ γ) 0) := by
      ext t
      simp only [γ₁, Function.comp_apply]
      split_ifs with ht
      · exact hℓv.symm
      · simp [map_smul, map_sub]
    rw [heq]
    exact (diffQuot_real_smooth (clm_comp_contDiff ℓ hγ)).1
  · simp only [γ₁]
    by_cases ht : t = 0
    · simp [ht]
    · rw [if_neg ht, smul_inv_smul₀ ht, add_sub_cancel]

end Convenient

/-! ### Section 3: Boman's theorem on `ℝ²` (Kriegl--Michor 1997, Theorem 3.4 & Corollary 3.14) -/

section Boman

private noncomputable def bumpSeqT (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)
private noncomputable def bumpSeqR (n : ℕ) : ℝ := 1 / (8 * ((n : ℝ) + 2) ^ 2)

private lemma bumpSeq_disjoint {m n : ℕ} (hmn : m ≠ n) {s : ℝ}
    (hm : |s - bumpSeqT m| < 2 * bumpSeqR m) (hn : |s - bumpSeqT n| < 2 * bumpSeqR n) :
    False := by
  wlog hlt : m < n generalizing m n
  · exact this hmn.symm hn hm (Nat.lt_of_le_of_ne (le_of_not_gt hlt) hmn.symm)
  have hmn1 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
  have hm1 : (m : ℝ) + 3 ≤ (n : ℝ) + 2 := by linarith
  have hmp : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hnp : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hgap : bumpSeqT m - bumpSeqT n ≥ 1 / (((m : ℝ) + 2) * ((m : ℝ) + 3)) := by
    have htn : bumpSeqT n ≤ 1 / ((m : ℝ) + 3) :=
      one_div_le_one_div_of_le (by positivity) hm1
    have hsub : 1 / ((m : ℝ) + 2) - 1 / ((m : ℝ) + 3) =
        1 / (((m : ℝ) + 2) * ((m : ℝ) + 3)) := by
      field_simp; ring
    rw [← hsub]
    unfold bumpSeqT at htn ⊢
    linarith
  have h2m : 2 * bumpSeqR m = 1 / (4 * ((m : ℝ) + 2) ^ 2) := by
    simp only [bumpSeqR]; field_simp; ring
  have h2n : 2 * bumpSeqR n ≤ 1 / (4 * ((m : ℝ) + 2) ^ 2) := by
    have : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by linarith
    simp only [bumpSeqR]
    calc 2 * (1 / (8 * ((n : ℝ) + 2) ^ 2)) = 1 / (4 * ((n : ℝ) + 2) ^ 2) := by field_simp; ring
      _ ≤ 1 / (4 * ((m : ℝ) + 2) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hsum : 2 * bumpSeqR m + 2 * bumpSeqR n ≤ 1 / (2 * ((m : ℝ) + 2) ^ 2) := by
    have : 1 / (4 * ((m : ℝ) + 2) ^ 2) + 1 / (4 * ((m : ℝ) + 2) ^ 2) =
        1 / (2 * ((m : ℝ) + 2) ^ 2) := by field_simp; ring
    linarith
  have hstrict : 1 / (2 * ((m : ℝ) + 2) ^ 2) < 1 / (((m : ℝ) + 2) * ((m : ℝ) + 3)) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith
  have htri : bumpSeqT m - bumpSeqT n < 2 * bumpSeqR m + 2 * bumpSeqR n := by
    linarith [(abs_lt.mp hm).1, (abs_lt.mp hn).2]
  linarith

private lemma pow_div_two_pow_tendsto (d : ℕ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 2) ^ d * ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) ^ d) * ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, one_div, inv_pow] using
      tendsto_pow_const_div_const_pow_of_one_lt d (one_lt_two : (1 : ℝ) < 2)
  have h2 := (h1.comp (tendsto_add_atTop_nat 2)).const_mul (4 : ℝ)
  rw [mul_zero] at h2
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat, pow_add]
  ring

lemma special_curve_R2 (x₀ v : ℝ × ℝ) (x : ℕ → ℝ × ℝ)
    (hx : ∀ n : ℕ, ‖x n - x₀‖ ≤ (1 / 2 : ℝ) ^ n) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (N₀ : ℕ) (c : ℝ → ℝ × ℝ),
      ContDiff ℝ (⊤ : ℕ∞) c ∧ c 0 = x₀ ∧ (∀ s : ℝ, ‖c s - x₀‖ < δ) ∧
      ∀ n ≥ N₀, ∃ r > 0, ∀ s : ℝ, |s - bumpSeqT n| < r →
        c s = x n + ((1 / 2 : ℝ) ^ n * (s - bumpSeqT n)) • v := by
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  have hsmall : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * (1 + ‖v‖)) atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    simpa using hp.mul_const (1 + ‖v‖)
  rcases (eventually_atTop.mp (hsmall (Metric.ball_mem_nhds 0 hδ))) with ⟨N₀, hN₀⟩
  let term : ℕ → ℝ → ℝ × ℝ := fun n s =>
    b ((s - bumpSeqT n) / bumpSeqR n) •
      ((x n - x₀) + ((1 / 2 : ℝ) ^ n * (s - bumpSeqT n)) • v)
  let P : ℝ → ℕ → Prop := fun s n => N₀ ≤ n ∧ |s - bumpSeqT n| < bumpSeqR n
  let c : ℝ → ℝ × ℝ := fun s =>
    @dite _ (∃ n : ℕ, P s n) (Classical.propDecidable _)
      (fun h => x₀ + term (Classical.choose h) s) (fun _ => x₀)
  have hterm_zero : ∀ n s, bumpSeqR n ≤ |s - bumpSeqT n| → term n s = 0 := by
    intro n s hs
    have hRp : 0 < bumpSeqR n := by simp only [bumpSeqR]; positivity
    have hb0 : b ((s - bumpSeqT n) / bumpSeqR n) = 0 := by
      apply b.zero_of_le_dist
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hRp]
      exact (one_le_div hRp).mpr hs
    simp [term, hb0]
  have hterm_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (term n) := fun n =>
    (b.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).smul
      (contDiff_const.add
        ((contDiff_const.mul (contDiff_id.sub contDiff_const)).smul contDiff_const))
  have hc_near_n : ∀ n ≥ N₀, ∀ s, |s - bumpSeqT n| < 2 * bumpSeqR n → c s = x₀ + term n s := by
    intro n hn s hs
    simp only [c]
    split_ifs with hex
    · have hn' := Classical.choose_spec hex
      have heq : Classical.choose hex = n := by
        by_contra hne
        have h1 : |s - bumpSeqT (Classical.choose hex)| < 2 * bumpSeqR (Classical.choose hex) :=
          lt_trans hn'.2 (by
            have : 0 < bumpSeqR (Classical.choose hex) := by simp only [bumpSeqR]; positivity
            linarith)
        exact bumpSeq_disjoint hne h1 hs
      rw [heq]
    · have hge : bumpSeqR n ≤ |s - bumpSeqT n| := by
        by_contra hlt
        exact hex ⟨n, hn, lt_of_not_ge hlt⟩
      rw [hterm_zero n s hge, add_zero]
  have hc_smooth_ne : ∀ s₀ : ℝ, s₀ ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) c s₀ := by
    intro s₀ hs₀
    by_cases h : ∃ n ≥ N₀, |s₀ - bumpSeqT n| < (3 / 2) * bumpSeqR n
    · rcases h with ⟨n, hn, hs₀n⟩
      have hRp : 0 < bumpSeqR n := by simp only [bumpSeqR]; positivity
      have hev : c =ᶠ[𝓝 s₀] fun s => x₀ + term n s :=
        Metric.eventually_nhds_iff.mpr ⟨(1 / 2) * bumpSeqR n, by positivity, fun s hs => by
          apply hc_near_n n hn s
          have : |s - s₀| < (1 / 2) * bumpSeqR n := by simpa [Real.dist_eq] using hs
          linarith [abs_sub_le s s₀ (bumpSeqT n)]⟩
      exact ((contDiff_const.add (hterm_smooth n)).contDiffAt).congr_of_eventuallyEq hev
    · rcases exists_nat_gt (2 / |s₀|) with ⟨M, hM⟩
      have hpos_s₀ : 0 < |s₀| := abs_pos.mpr hs₀
      let rads : Finset ℝ := insert (|s₀| / 4)
        ((Finset.range (M + 1)).image fun n => (1 / 2) * bumpSeqR n)
      have hrads_pos : ∀ r ∈ rads, 0 < r := by
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr
        · positivity
        · rcases Finset.mem_image.mp hr with ⟨n, _, rfl⟩
          simp only [bumpSeqR]; positivity
      let ε : ℝ := rads.min' ⟨|s₀| / 4, Finset.mem_insert_self _ _⟩
      have hε : 0 < ε := hrads_pos ε (Finset.min'_mem _ _)
      have hev : c =ᶠ[𝓝 s₀] fun _ => x₀ :=
        Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun s hs => by
          have hss₀ : |s - s₀| < ε := by simpa [Real.dist_eq] using hs
          have hnot : ¬ ∃ n : ℕ, P s n := by
            rintro ⟨n, hn, hsn⟩
            by_cases hnM : n ≤ M
            · have hε_le : ε ≤ (1 / 2) * bumpSeqR n :=
                Finset.min'_le _ _ (Finset.mem_insert_of_mem
                  (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hnM), rfl⟩))
              have : |s₀ - bumpSeqT n| < (3 / 2) * bumpSeqR n := by
                have := abs_sub_le s₀ s (bumpSeqT n)
                rw [abs_sub_comm s₀ s] at this
                linarith
              exact h ⟨n, hn, this⟩
            · have hn' : M < n := lt_of_not_ge hnM
              have htn : bumpSeqT n < |s₀| / 2 := by
                have h1 : 2 / |s₀| < (n : ℝ) + 2 :=
                  lt_of_lt_of_le hM (by exact_mod_cast (by omega : M ≤ n + 2))
                rw [div_lt_iff₀ hpos_s₀] at h1
                change 1 / ((n : ℝ) + 2) < |s₀| / 2
                rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
                linarith
              have hrn : bumpSeqR n < |s₀| / 4 := by
                have : bumpSeqR n ≤ bumpSeqT n / 2 := by
                  simp only [bumpSeqR, bumpSeqT]
                  rw [div_div]
                  apply one_div_le_one_div_of_le (by positivity)
                  have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
                  nlinarith
                linarith
              have hε4 : ε ≤ |s₀| / 4 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
              have hs_big : (3 / 4) * |s₀| < |s| := by
                linarith [abs_sub_abs_le_abs_sub s₀ s, abs_sub_comm s s₀]
              have hs_small : |s| < (3 / 4) * |s₀| := by
                have htn0 : 0 < bumpSeqT n := by simp only [bumpSeqT]; positivity
                have := abs_add_le (s - bumpSeqT n) (bumpSeqT n)
                rw [sub_add_cancel, abs_of_pos htn0] at this
                linarith
              linarith
          simp [c, dif_neg hnot]⟩
      exact contDiffAt_const.congr_of_eventuallyEq hev
  -- Bound on k-th derivative of term n
  have hterm_deriv_bound : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ s : ℝ,
      |s - bumpSeqT n| < bumpSeqR n →
      ‖iteratedDeriv k (term n) s‖ ≤
        C * ((n : ℝ) + 2) ^ (2 * k) * (1 / 2 : ℝ) ^ n := by
    intro k
    have hb_bd : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, ‖iteratedDeriv j b u‖ ≤ M := by
      intro j
      rcases isCompact_Icc.exists_bound_of_continuousOn
        ((smooth_iteratedDeriv b.contDiff j).continuous.continuousOn
          (s := Icc (-2 : ℝ) 2)) with ⟨M, hM⟩
      refine ⟨max M 0, le_max_right M 0, fun u => ?_⟩
      by_cases hu : u ∈ Icc (-2 : ℝ) 2
      · exact (hM u hu).trans (le_max_left M 0)
      · have hzero : (b : ℝ → ℝ) =ᶠ[𝓝 u] 0 := by
          have hu' : 1 < |u| := by
            by_contra hle
            exact hu (abs_le.mp (by linarith [not_lt.mp hle]))
          refine Metric.eventually_nhds_iff.mpr ⟨|u| - 1, by linarith, fun w hw => ?_⟩
          apply b.zero_of_le_dist
          have : |w - u| < |u| - 1 := by simpa [Real.dist_eq] using hw
          rw [Real.dist_eq, sub_zero]
          linarith [abs_sub_abs_le_abs_sub u w, abs_sub_comm w u]
        have : iteratedDeriv j b u = 0 := by
          rw [hzero.iteratedDeriv_eq]; simp
        rw [this, norm_zero]; exact le_max_right M 0
    choose Mb hMb0 hMb using hb_bd
    let Mmax : ℝ := ∑ j ∈ Finset.range (k + 1), Mb j
    have hMmax0 : 0 ≤ Mmax := Finset.sum_nonneg fun j _ => hMb0 j
    let C : ℝ := (k + 1 : ℝ) * 2 ^ k * (Mmax + 1) * 8 ^ k * (1 + 2 * ‖v‖)
    refine ⟨C, by positivity, fun n s hs => ?_⟩
    let g : ℝ → ℝ := fun r => b ((r - bumpSeqT n) / bumpSeqR n)
    let h : ℝ → ℝ × ℝ := fun r => (x n - x₀) + ((1 / 2 : ℝ) ^ n * (r - bumpSeqT n)) • v
    have hRp : 0 < bumpSeqR n := by simp only [bumpSeqR]; positivity
    have hRinv : (bumpSeqR n)⁻¹ = 8 * ((n : ℝ) + 2) ^ 2 := by
      simp only [bumpSeqR, one_div, inv_inv]
    have hg_iter : ∀ j ≤ k, ∀ r, ‖iteratedDeriv j g r‖ ≤
        Mmax * 8 ^ k * ((n : ℝ) + 2) ^ (2 * k) := by
      intro j hjk r
      have hcomp : ∀ m : ℕ, ∀ r : ℝ,
          iteratedDeriv m g r = (bumpSeqR n)⁻¹ ^ m *
            iteratedDeriv m b ((r - bumpSeqT n) / bumpSeqR n) := by
        intro m
        induction m with
        | zero => intro r; simp [g]
        | succ m ihm =>
          intro r
          rw [iteratedDeriv_succ, funext ihm]
          have hd1 : HasDerivAt (iteratedDeriv m b)
              (iteratedDeriv (m + 1) b ((r - bumpSeqT n) / bumpSeqR n))
              ((r - bumpSeqT n) / bumpSeqR n) := by
            rw [iteratedDeriv_succ]
            exact ((smooth_iteratedDeriv b.contDiff m).differentiable
              (by simp)).differentiableAt.hasDerivAt
          have hd2 : HasDerivAt (fun z => (z - bumpSeqT n) / bumpSeqR n) (bumpSeqR n)⁻¹ r := by
            simpa [div_eq_mul_inv] using ((hasDerivAt_id r).sub_const (bumpSeqT n)).mul_const
              (bumpSeqR n)⁻¹
          have hdc : HasDerivAt (fun z => (bumpSeqR n)⁻¹ ^ m *
              iteratedDeriv m b ((z - bumpSeqT n) / bumpSeqR n))
              ((bumpSeqR n)⁻¹ ^ m * (iteratedDeriv (m + 1) b ((r - bumpSeqT n) / bumpSeqR n) *
                (bumpSeqR n)⁻¹)) r :=
            (hd1.comp r hd2).const_mul ((bumpSeqR n)⁻¹ ^ m)
          rw [hdc.deriv]; ring
      rw [hcomp j r, norm_mul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hRp.le) j), hRinv]
      have hMb_le : Mb j ≤ Mmax :=
        Finset.single_le_sum (fun i _ => hMb0 i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hjk))
      have hpow_le : (8 * ((n : ℝ) + 2) ^ 2) ^ j ≤ 8 ^ k * ((n : ℝ) + 2) ^ (2 * k) := by
        calc (8 * ((n : ℝ) + 2) ^ 2) ^ j ≤ (8 * ((n : ℝ) + 2) ^ 2) ^ k :=
              pow_le_pow_right₀ (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith) hjk
          _ = 8 ^ k * ((n : ℝ) + 2) ^ (2 * k) := by rw [mul_pow, ← pow_mul]
      calc (8 * ((n : ℝ) + 2) ^ 2) ^ j * ‖iteratedDeriv j b _‖
          ≤ (8 ^ k * ((n : ℝ) + 2) ^ (2 * k)) * Mmax :=
            mul_le_mul hpow_le ((hMb j _).trans hMb_le) (norm_nonneg _) (by positivity)
        _ = Mmax * 8 ^ k * ((n : ℝ) + 2) ^ (2 * k) := by ring
    have hh0 : ‖h s‖ ≤ (1 / 2 : ℝ) ^ n * (1 + 2 * ‖v‖) := by
      have hR1 : bumpSeqR n ≤ 1 := by
        simp only [bumpSeqR]
        exact div_le_one_of_le₀
          (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith) (by positivity)
      calc ‖h s‖ ≤ ‖x n - x₀‖ + ‖((1 / 2 : ℝ) ^ n * (s - bumpSeqT n)) • v‖ := norm_add_le _ _
        _ = ‖x n - x₀‖ + (1 / 2 : ℝ) ^ n * |s - bumpSeqT n| * ‖v‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ (1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) ^ n * 1 * ‖v‖ := by
          gcongr; exact hx n; exact hs.le.trans hR1
        _ ≤ (1 / 2 : ℝ) ^ n * (1 + 2 * ‖v‖) := by
          have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n * ‖v‖ := by positivity
          linarith
    have hh1 : ∀ r, deriv h r = (1 / 2 : ℝ) ^ n • v := fun r => by
      have hd : HasDerivAt h ((1 / 2 : ℝ) ^ n • v) r := by
        have hlin : HasDerivAt (fun z => (1 / 2 : ℝ) ^ n * (z - bumpSeqT n))
            ((1 / 2 : ℝ) ^ n) r := by
          simpa using ((hasDerivAt_id r).sub_const (bumpSeqT n)).const_mul ((1 / 2 : ℝ) ^ n)
        simpa [h] using (hlin.smul_const v).const_add (x n - x₀)
      exact hd.deriv
    have hh_ge2 : ∀ m ≥ 2, iteratedDeriv m h s = 0 := by
      intro m hm
      rcases Nat.exists_eq_add_of_le hm with ⟨q, rfl⟩
      have hq : ∀ j : ℕ, iteratedDeriv (2 + j) h = fun _ => 0 := by
        intro j
        induction j with
        | zero =>
          funext r; rw [show (2 + 0 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
            funext hh1]; simp
        | succ j ihj =>
          funext r; rw [show 2 + (j + 1) = (2 + j) + 1 by omega, iteratedDeriv_succ, ihj]; simp
      exact congrFun (hq q) s
    have hh_all : ∀ i, ‖iteratedDeriv i h s‖ ≤ (1 / 2 : ℝ) ^ n * (1 + 2 * ‖v‖) := by
      intro i
      rcases i with _ | _ | i
      · simpa using hh0
      · rw [iteratedDeriv_one, hh1, norm_smul, Real.norm_of_nonneg (by positivity)]
        have h1 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
        have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n * ‖v‖ := by positivity
        linarith
      · rw [hh_ge2 (i + 2) (by omega), norm_zero]; positivity
    have hleib : iteratedDeriv k (fun r => g r • h r) s =
        ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) • (iteratedDeriv i g s • iteratedDeriv (k - i) h s) := by
      have hg_c : ContDiff ℝ (⊤ : ℕ∞) g :=
        b.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
      have hh_c : ContDiff ℝ (⊤ : ℕ∞) h :=
        contDiff_const.add
          ((contDiff_const.mul (contDiff_id.sub contDiff_const)).smul contDiff_const)
      exact smooth_leibniz_smul hg_c hh_c k s
    change ‖iteratedDeriv k (fun r => g r • h r) s‖ ≤ _
    rw [hleib]
    calc ‖∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) • (iteratedDeriv i g s • iteratedDeriv (k - i) h s)‖
        ≤ ∑ i ∈ Finset.range (k + 1),
          ‖(k.choose i : ℝ) • (iteratedDeriv i g s • iteratedDeriv (k - i) h s)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range (k + 1),
          (2 : ℝ) ^ k * ((Mmax + 1) * 8 ^ k * ((n : ℝ) + 2) ^ (2 * k)) *
            ((1 / 2 : ℝ) ^ n * (1 + 2 * ‖v‖)) := by
          apply Finset.sum_le_sum
          intro i hi
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hch : (k.choose i : ℝ) ≤ 2 ^ k := by
            exact_mod_cast Nat.choose_le_two_pow k i
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
          have hgi : ‖iteratedDeriv i g s‖ ≤ (Mmax + 1) * 8 ^ k * ((n : ℝ) + 2) ^ (2 * k) :=
            (hg_iter i hik s).trans (by
              have : (0 : ℝ) ≤ 8 ^ k * ((n : ℝ) + 2) ^ (2 * k) := by positivity
              nlinarith)
          calc (k.choose i : ℝ) * (‖iteratedDeriv i g s‖ * ‖iteratedDeriv (k - i) h s‖)
              ≤ (2 : ℝ) ^ k * (((Mmax + 1) * 8 ^ k * ((n : ℝ) + 2) ^ (2 * k)) *
                ((1 / 2 : ℝ) ^ n * (1 + 2 * ‖v‖))) := by
                apply mul_le_mul hch (mul_le_mul hgi (hh_all (k - i))
                  (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
            _ = _ := by ring
      _ = C * ((n : ℝ) + 2) ^ (2 * k) * (1 / 2 : ℝ) ^ n := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, C]
          have hpk : (2 * k : ℕ) = k * 2 := mul_comm 2 k
          rw [hpk]; push_cast; ring
  have hc0 : c 0 = x₀ := by
    have hnot : ¬ ∃ n : ℕ, P 0 n := by
      rintro ⟨n, _, hn⟩
      have hRp0 : 0 < bumpSeqR n := by simp only [bumpSeqR]; positivity
      have hn' : |bumpSeqT n| < 2 * bumpSeqR n := by
        rw [zero_sub, abs_neg] at hn; linarith
      rw [abs_of_pos (by simp only [bumpSeqT]; positivity)] at hn'
      have hbt : 2 * bumpSeqR n < bumpSeqT n := by
        simp only [bumpSeqR, bumpSeqT]
        rw [show 2 * (1 / (8 * ((n : ℝ) + 2) ^ 2)) = 1 / (4 * ((n : ℝ) + 2) ^ 2) by
          field_simp; ring]
        apply one_div_lt_one_div_of_lt (by positivity)
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      linarith [hn', hbt]
    simp [c, dif_neg hnot]
  have hc_iter : ∀ k : ℕ,
      (∀ s ≠ 0, iteratedDeriv k c s =
        @dite _ (∃ n : ℕ, P s n) (Classical.propDecidable _)
          (fun h => (if k = 0 then x₀ else 0) + iteratedDeriv k (term (Classical.choose h)) s)
          (fun _ => if k = 0 then x₀ else 0)) ∧
      (k ≥ 1 → iteratedDeriv k c 0 = 0) ∧
      HasDerivAt (iteratedDeriv k c) 0 0 := by
    intro k
    have hformula_ne : ∀ j : ℕ, ∀ s ≠ 0, iteratedDeriv j c s =
        @dite _ (∃ n : ℕ, P s n) (Classical.propDecidable _)
          (fun h => (if j = 0 then x₀ else 0) + iteratedDeriv j (term (Classical.choose h)) s)
          (fun _ => if j = 0 then x₀ else 0) := by
      intro j s hs
      by_cases hex : ∃ n : ℕ, P s n
      · rw [dif_pos hex]
        let n := Classical.choose hex
        have hn : P s n := Classical.choose_spec hex
        have hev : c =ᶠ[𝓝 s] fun r => x₀ + term n r :=
          Metric.eventually_nhds_iff.mpr ⟨bumpSeqR n, by simp only [bumpSeqR]; positivity,
            fun r hr => hc_near_n n hn.1 r (by
              have hrs : |r - s| < bumpSeqR n := by simpa [Real.dist_eq] using hr
              have hsn : |s - bumpSeqT n| < bumpSeqR n := hn.2
              linarith [abs_sub_le r s (bumpSeqT n)])⟩
        rw [hev.iteratedDeriv_eq]
        cases j with
        | zero => simp [n]
        | succ j =>
          have hadd : ∀ m : ℕ, iteratedDeriv (m + 1) (fun r => x₀ + term n r) =
              iteratedDeriv (m + 1) (term n) := by
            intro m
            induction m with
            | zero =>
              funext r; rw [iteratedDeriv_one, iteratedDeriv_one]
              exact (((hterm_smooth n).differentiable
                (by simp)).differentiableAt.hasDerivAt.const_add x₀).deriv
            | succ m ihm => funext r; rw [iteratedDeriv_succ, ihm, ← iteratedDeriv_succ]
          simp [hadd j, n]
      · rw [dif_neg hex]
        by_cases hex2 : ∃ n ≥ N₀, |s - bumpSeqT n| < (3 / 2) * bumpSeqR n
        · rcases hex2 with ⟨n, hn, hsn⟩
          have hev : c =ᶠ[𝓝 s] fun r => x₀ + term n r :=
            Metric.eventually_nhds_iff.mpr ⟨(1 / 2) * bumpSeqR n,
              by simp only [bumpSeqR]; positivity,
              fun r hr => hc_near_n n hn r (by
                have : |r - s| < (1 / 2) * bumpSeqR n := by simpa [Real.dist_eq] using hr
                linarith [abs_sub_le r s (bumpSeqT n)])⟩
          rw [hev.iteratedDeriv_eq]
          have hge : bumpSeqR n ≤ |s - bumpSeqT n| :=
            le_of_not_gt fun hlt => hex ⟨n, hn, hlt⟩
          have htn0 : iteratedDeriv j (term n) s = 0 := by
            by_cases hgt : bumpSeqR n < |s - bumpSeqT n|
            · have hev0 : term n =ᶠ[𝓝 s] 0 :=
                Metric.eventually_nhds_iff.mpr ⟨|s - bumpSeqT n| - bumpSeqR n, by linarith,
                  fun r hr => hterm_zero n r (by
                    have : |r - s| < |s - bumpSeqT n| - bumpSeqR n := by
                      simpa [Real.dist_eq] using hr
                    linarith [abs_sub_le s r (bumpSeqT n), abs_sub_comm r s])⟩
              rw [hev0.iteratedDeriv_eq]; cases j <;> simp
            · have hcont : Continuous (iteratedDeriv j (term n)) :=
                (smooth_iteratedDeriv (hterm_smooth n) j).continuous
              have hlim : Tendsto (fun m : ℕ =>
                  s + (if s ≥ bumpSeqT n then 1 else -1) * (1 / ((m : ℝ) + 1)))
                  atTop (𝓝 s) := by
                simpa using (tendsto_const_nhds (x := s)).add
                  ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
                    (if s ≥ bumpSeqT n then (1 : ℝ) else -1))
              have hval : ∀ m : ℕ, iteratedDeriv j (term n)
                  (s + (if s ≥ bumpSeqT n then 1 else -1) * (1 / ((m : ℝ) + 1))) = 0 := by
                intro m
                let r : ℝ := s + (if s ≥ bumpSeqT n then 1 else -1) * (1 / ((m : ℝ) + 1))
                have hr_gt : bumpSeqR n < |r - bumpSeqT n| := by
                  have hmp : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
                  by_cases hge' : s ≥ bumpSeqT n
                  · have hr_eq : r = s + 1 / ((m : ℝ) + 1) := by simp [r, if_pos hge']
                    rw [abs_of_nonneg (by linarith)] at hge
                    rw [hr_eq, abs_of_nonneg (by linarith)]; linarith
                  · have hr_eq : r = s - 1 / ((m : ℝ) + 1) := by
                      simp [r, if_neg hge', sub_eq_add_neg]
                    rw [abs_of_neg (by linarith)] at hge
                    rw [hr_eq, abs_of_neg (by linarith)]; linarith
                have hev0 : term n =ᶠ[𝓝 r] 0 :=
                  Metric.eventually_nhds_iff.mpr ⟨|r - bumpSeqT n| - bumpSeqR n, by linarith,
                    fun w hw => hterm_zero n w (by
                      have : |w - r| < |r - bumpSeqT n| - bumpSeqR n := by
                        simpa [Real.dist_eq] using hw
                      linarith [abs_sub_le r w (bumpSeqT n), abs_sub_comm w r])⟩
                rw [hev0.iteratedDeriv_eq]; cases j <;> simp
              have hlim0 : Tendsto (fun m : ℕ => iteratedDeriv j (term n)
                  (s + (if s ≥ bumpSeqT n then 1 else -1) * (1 / ((m : ℝ) + 1))))
                  atTop (𝓝 0) :=
                (tendsto_const_nhds (x := (0 : ℝ × ℝ))).congr fun m => (hval m).symm
              exact tendsto_nhds_unique ((hcont.tendsto s).comp hlim) hlim0
          cases j with
          | zero =>
            have ht0 : term n s = 0 := by simpa using htn0
            simp [ht0]
          | succ j =>
            have hadd : ∀ m : ℕ, iteratedDeriv (m + 1) (fun r => x₀ + term n r) =
                iteratedDeriv (m + 1) (term n) := by
              intro m
              induction m with
              | zero =>
                funext r; rw [iteratedDeriv_one, iteratedDeriv_one]
                exact (((hterm_smooth n).differentiable
                  (by simp)).differentiableAt.hasDerivAt.const_add x₀).deriv
              | succ m ihm => funext r; rw [iteratedDeriv_succ, ihm, ← iteratedDeriv_succ]
            rw [hadd j, htn0]; simp
        · -- locally constant x₀
          have hev : c =ᶠ[𝓝 s] fun _ => x₀ := by
            rcases exists_nat_gt (2 / |s|) with ⟨M, hM⟩
            have hpos_s : 0 < |s| := abs_pos.mpr hs
            let rads : Finset ℝ := insert (|s| / 4)
              ((Finset.range (M + 1)).image fun n => (1 / 2) * bumpSeqR n)
            let ε : ℝ := rads.min' ⟨|s| / 4, Finset.mem_insert_self _ _⟩
            have hε : 0 < ε := by
              have hmem := Finset.min'_mem rads ⟨|s| / 4, Finset.mem_insert_self _ _⟩
              rcases Finset.mem_insert.mp hmem with h1 | h1
              · change 0 < rads.min' _; rw [h1]; positivity
              · rcases Finset.mem_image.mp h1 with ⟨n, _, h2⟩
                change 0 < rads.min' _; rw [← h2]; simp only [bumpSeqR]; positivity
            refine Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun r hr => ?_⟩
            have hrs : |r - s| < ε := by simpa [Real.dist_eq] using hr
            have hnot : ¬ ∃ n : ℕ, P r n := by
              rintro ⟨n, hn, hrn⟩
              by_cases hnM : n ≤ M
              · have hε_le : ε ≤ (1 / 2) * bumpSeqR n :=
                  Finset.min'_le _ _ (Finset.mem_insert_of_mem
                    (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hnM), rfl⟩))
                exact hex2 ⟨n, hn, by
                  have := abs_sub_le s r (bumpSeqT n)
                  rw [abs_sub_comm s r] at this; linarith⟩
              · have hn' : M < n := lt_of_not_ge hnM
                have htn : bumpSeqT n < |s| / 2 := by
                  have h1 : 2 / |s| < (n : ℝ) + 2 :=
                    lt_of_lt_of_le hM (by exact_mod_cast (by omega : M ≤ n + 2))
                  rw [div_lt_iff₀ hpos_s] at h1
                  change 1 / ((n : ℝ) + 2) < |s| / 2
                  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
                have hrn' : bumpSeqR n < |s| / 4 := by
                  have : bumpSeqR n ≤ bumpSeqT n / 2 := by
                    simp only [bumpSeqR, bumpSeqT]; rw [div_div]
                    apply one_div_le_one_div_of_le (by positivity)
                    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith
                  linarith
                have hε4 : ε ≤ |s| / 4 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
                have h1 : (3 / 4) * |s| < |r| := by
                  linarith [abs_sub_abs_le_abs_sub s r, abs_sub_comm r s]
                have h2 : |r| < (3 / 4) * |s| := by
                  have htn0 : 0 < bumpSeqT n := by simp only [bumpSeqT]; positivity
                  have := abs_add_le (r - bumpSeqT n) (bumpSeqT n)
                  rw [sub_add_cancel, abs_of_pos htn0] at this; linarith
                linarith
            simp [c, dif_neg hnot]
          rw [hev.iteratedDeriv_eq]
          cases j with
          | zero => simp
          | succ j => simp [iteratedDeriv_const]
    have hslope : ∀ j : ℕ, (if j = 0 then iteratedDeriv j c 0 = x₀
        else iteratedDeriv j c 0 = 0) →
        HasDerivAt (iteratedDeriv j c) 0 0 := by
      intro j hj0
      rw [hasDerivAt_iff_tendsto_slope_zero]
      rw [Metric.tendsto_nhds]
      intro ε hε
      rcases hterm_deriv_bound j with ⟨C, hC0, hC⟩
      have hlim : Tendsto (fun n : ℕ =>
          2 * C * (((n : ℝ) + 2) ^ (2 * j + 1) * (1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
        simpa using (pow_div_two_pow_tendsto (2 * j + 1)).const_mul (2 * C)
      rcases eventually_atTop.mp (hlim (Metric.ball_mem_nhds 0 hε)) with ⟨N₁, hN₁⟩
      let η : ℝ := 1 / (2 * ((N₁ : ℝ) + 2))
      have hη : 0 < η := by positivity
      refine mem_nhdsWithin.mpr ⟨Metric.ball 0 η, Metric.isOpen_ball, Metric.mem_ball_self hη, ?_⟩
      intro s ⟨hs_ball, (hs_ne : s ≠ 0)⟩
      have hs_lt : |s| < η := by simpa [Real.dist_eq] using hs_ball
      change dist (s⁻¹ • (iteratedDeriv j c (0 + s) - iteratedDeriv j c 0)) 0 < ε
      rw [zero_add, dist_zero_right]
      have hbase : iteratedDeriv j c 0 = if j = 0 then x₀ else 0 := by
        cases j with
        | zero => simpa using hj0
        | succ j => simpa using hj0
      rw [hformula_ne j s hs_ne, hbase]
      by_cases hex : ∃ n : ℕ, P s n
      · rw [dif_pos hex]
        let n := Classical.choose hex
        have hn : P s n := Classical.choose_spec hex
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_inv]
        have hs_low : (1 / 2) * bumpSeqT n ≤ s := by
          have : bumpSeqR n ≤ (1 / 2) * bumpSeqT n := by
            simp only [bumpSeqR, bumpSeqT]
            rw [one_div_mul_one_div]
            apply one_div_le_one_div_of_le (by positivity)
            have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith
          linarith [(abs_lt.mp hn.2).1]
        have hs_pos : 0 < s := lt_of_lt_of_le (by simp only [bumpSeqT]; positivity) hs_low
        have hn_ge : N₁ ≤ n := by
          by_contra hlt
          have hle : (n : ℝ) + 2 ≤ (N₁ : ℝ) + 2 := by
            have : n ≤ N₁ := Nat.le_of_lt (Nat.lt_of_not_ge hlt)
            exact_mod_cast Nat.add_le_add_right this 2
          have : η ≤ (1 / 2) * bumpSeqT n := by
            simp only [η, bumpSeqT, one_div_mul_one_div]
            exact one_div_le_one_div_of_le (by positivity) (by linarith)
          have hs_lt' : s < η := by rwa [abs_of_pos hs_pos] at hs_lt
          linarith
        have hinv_s : |s|⁻¹ ≤ 2 * ((n : ℝ) + 2) := by
          rw [abs_of_pos hs_pos]
          have : ((2 * ((n : ℝ) + 2))⁻¹) ≤ s := by
            have hrew : (1 / 2 : ℝ) * bumpSeqT n = (2 * ((n : ℝ) + 2))⁻¹ := by
              simp only [bumpSeqT]; field_simp
            rwa [← hrew]
          simpa using inv_anti₀ (by positivity) this
        calc |s|⁻¹ * ‖iteratedDeriv j (term n) s‖
            ≤ (2 * ((n : ℝ) + 2)) * (C * ((n : ℝ) + 2) ^ (2 * j) * (1 / 2 : ℝ) ^ n) :=
              mul_le_mul hinv_s (hC n s hn.2) (norm_nonneg _) (by positivity)
          _ = 2 * C * (((n : ℝ) + 2) ^ (2 * j + 1) * (1 / 2 : ℝ) ^ n) := by
              rw [pow_succ ((n : ℝ) + 2) (2 * j)]; ring
          _ < ε := by
              have := hN₁ n hn_ge
              have hnn : 0 ≤ 2 * C * (((n : ℝ) + 2) ^ (2 * j + 1) * (1 / 2 : ℝ) ^ n) := by
                positivity
              rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hnn] at this
              exact this
      · rw [dif_neg hex]; simp [hε]
    refine ⟨hformula_ne k, ?_, ?_⟩
    · induction k with
      | zero => intro h; omega
      | succ k ih =>
        intro _
        rw [iteratedDeriv_succ]
        cases k with
        | zero => exact (hslope 0 (by simpa using hc0)).deriv
        | succ k => exact (hslope (k + 1) (by simpa using ih (by omega))).deriv
    · induction k with
      | zero => exact hslope 0 (by simpa using hc0)
      | succ k ih =>
        apply hslope (k + 1)
        simp only [Nat.add_one_ne_zero, ↓reduceIte, iteratedDeriv_succ]
        exact ih.deriv
  have hc_smooth : ContDiff ℝ (⊤ : ℕ∞) c := by
    rw [← isCSmoothCurve_R2_iff]
    intro k
    refine ⟨iteratedDeriv k c, ?_⟩
    induction k with
    | zero => simpa using HasIterCurveDeriv.zero c
    | succ k ih =>
      refine .succ ih fun s => ?_
      rw [iteratedDeriv_succ]
      have hd : HasDerivAt (iteratedDeriv k c) (deriv (iteratedDeriv k c) s) s := by
        by_cases hs : s = 0
        · subst hs
          have h0 := (hc_iter k).2.2
          rwa [h0.deriv]
        · exact ((smoothAt_iteratedDeriv (hc_smooth_ne s hs) k).differentiableAt
            (by simp)).hasDerivAt
      rw [hasCurveDerivAt_prod_iff, hasCurveDerivAt_real_iff, hasCurveDerivAt_real_iff]
      exact ⟨hd.fst, hd.snd⟩
  refine ⟨N₀, c, hc_smooth, hc0, fun s => ?_, fun n hn => ?_⟩
  · simp only [c]
    split_ifs with hex
    · let n := Classical.choose hex
      have hn : P s n := Classical.choose_spec hex
      rw [add_sub_cancel_left]
      simp only [term, norm_smul, Real.norm_of_nonneg b.nonneg]
      have hR1 : bumpSeqR n ≤ 1 := by
        simp only [bumpSeqR]
        exact div_le_one_of_le₀
          (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith) (by positivity)
      calc b _ * ‖(x n - x₀) + ((1 / 2 : ℝ) ^ n * (s - bumpSeqT n)) • v‖
          ≤ 1 * (‖x n - x₀‖ + (1 / 2 : ℝ) ^ n * |s - bumpSeqT n| * ‖v‖) := by
            apply mul_le_mul b.le_one _ (norm_nonneg _) zero_le_one
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ (1 / 2 : ℝ) ^ n * (1 + ‖v‖) := by
            rw [one_mul]
            have h1 := hx n
            have h2 : |s - bumpSeqT n| ≤ 1 := hn.2.le.trans hR1
            have h3 : (1 / 2 : ℝ) ^ n * |s - bumpSeqT n| * ‖v‖ ≤ (1 / 2 : ℝ) ^ n * 1 * ‖v‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h2 (by positivity)) (norm_nonneg v)
            linarith
        _ < δ := by
            have := hN₀ n hn.1
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
            exact this
    · simpa using hδ
  · have hRp : 0 < bumpSeqR n := by simp only [bumpSeqR]; positivity
    refine ⟨(1 / 2) * bumpSeqR n, by positivity, fun s hs => ?_⟩
    rw [hc_near_n n hn s (by linarith)]
    have hb1 : b ((s - bumpSeqT n) / bumpSeqR n) = 1 := by
      apply b.one_of_mem_closedBall
      change dist ((s - bumpSeqT n) / bumpSeqR n) 0 ≤ 1 / 2
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hRp, div_le_iff₀ hRp]
      linarith
    simp only [term, hb1, one_smul]
    abel

lemma isOpen_of_isCInftyOpen_R2 {W : Set (ℝ × ℝ)} (hW : IsCInftyOpen W) : IsOpen W := by
  rw [Metric.isOpen_iff]
  intro x₀ hx₀
  by_contra hnoball
  have hex : ∀ n : ℕ, ∃ y : ℝ × ℝ, y ∉ W ∧ ‖y - x₀‖ ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    by_contra hall
    apply hnoball
    refine ⟨(1 / 2 : ℝ) ^ n, by positivity, fun y hy => ?_⟩
    by_contra hyW
    exact hall ⟨y, hyW, le_of_lt (by simpa [dist_eq_norm] using hy)⟩
  choose x hxW hxn using hex
  rcases special_curve_R2 x₀ 0 x hxn 1 zero_lt_one with ⟨N₀, c, hc, hc0, _, hcn⟩
  have hopen : IsOpen (c ⁻¹' W) := hW c (isCSmoothCurve_R2_iff.mpr hc)
  rcases Metric.isOpen_iff.mp hopen 0 (by simpa [hc0] using hx₀) with ⟨r, hr, hball⟩
  rcases exists_nat_gt (1 / r) with ⟨N₁, hN₁⟩
  let n := max N₀ N₁
  have htn : bumpSeqT n < r := by
    have : 1 / r < (n : ℝ) + 2 :=
      lt_of_lt_of_le hN₁ (by exact_mod_cast (le_max_right N₀ N₁).trans (Nat.le_add_right n 2))
    rw [div_lt_iff₀ hr] at this
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hmem : c (bumpSeqT n) ∈ W := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by simp only [bumpSeqT]; positivity)]
    exact htn)
  rcases hcn n (le_max_left N₀ N₁) with ⟨ρ, hρ, hceq⟩
  have hcx : c (bumpSeqT n) = x n := by simpa using hceq (bumpSeqT n) (by simpa using hρ)
  exact hxW n (hcx ▸ hmem)

private noncomputable def iterDirDeriv (v : ℝ × ℝ) (p : ℕ) (G : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  iteratedDeriv p (fun t : ℝ => G (x + t • v)) 0

private lemma line_contDiff_of_curveSmooth {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {G : ℝ × ℝ → ℝ} (hG : IsCSmoothMap W G) {x : ℝ × ℝ} (hx : x ∈ W) (v : ℝ × ℝ) :
    ∃ ε > 0, ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ => G (x + t • v)) (Metric.ball 0 ε) := by
  rcases exists_cutoff_curve (fun c hc => hW.preimage (isCSmoothCurve_continuous hc))
    (isCSmoothCurve_affine x v) (t₀ := 0) (by simpa using hx) with ⟨ε, γ, hε, hγ, hγW, hγeq⟩
  have hGc : ContDiff ℝ (⊤ : ℕ∞) (G ∘ γ) := isCSmoothCurve_real_iff.mp (hG γ hγ hγW)
  refine ⟨ε, hε, hGc.contDiffOn.congr fun s hs => ?_⟩
  have hs' : |s| < ε := by simpa [Real.dist_eq] using hs
  simp [Function.comp_apply, hγeq s hs']

private lemma iterDirDeriv_shift (v : ℝ × ℝ) (p : ℕ) (G : ℝ × ℝ → ℝ) (x : ℝ × ℝ) (s : ℝ) :
    iterDirDeriv v p G (x + s • v) = iteratedDeriv p (fun t : ℝ => G (x + t • v)) s := by
  simp only [iterDirDeriv]
  let g₀ : ℝ → ℝ := fun r => G (x + r • v)
  have heq : (fun t : ℝ => G (x + s • v + t • v)) = (fun t : ℝ => g₀ (t + s)) := by
    funext t; simp [g₀, add_smul, add_comm (t • v), ← add_assoc]
  rw [heq, iteratedDeriv_comp_add_const p g₀ s]; dsimp only; rw [zero_add]

private lemma iterDirDeriv_locallyBounded {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {G : ℝ × ℝ → ℝ} (hG : IsCSmoothMap W G) (v : ℝ × ℝ) (p : ℕ)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ W) :
    ∃ δ > 0, ∃ M : ℝ, Metric.ball x₀ δ ⊆ W ∧
      ∀ y ∈ Metric.ball x₀ δ, |iterDirDeriv v p G y| ≤ M := by
  rcases Metric.isOpen_iff.mp hW x₀ hx₀ with ⟨δ₀, hδ₀, hδ₀W⟩
  by_contra hnot
  have hex : ∀ n : ℕ, ∃ y : ℝ × ℝ, ‖y - x₀‖ ≤ (1 / 2 : ℝ) ^ n ∧
      (2 : ℝ) ^ ((p + 1) * n) < |iterDirDeriv v p G y| := by
    intro n
    let r := min (δ₀ / 2) ((1 / 2 : ℝ) ^ n)
    have hr : 0 < r := lt_min (by linarith) (by positivity)
    have hsub : Metric.ball x₀ r ⊆ W :=
      (Metric.ball_subset_ball (by linarith [min_le_left (δ₀ / 2) ((1 / 2 : ℝ) ^ n)])).trans hδ₀W
    by_contra hall
    apply hnot
    refine ⟨r, hr, (2 : ℝ) ^ ((p + 1) * n), hsub, fun y hy => ?_⟩
    by_contra hgt
    refine hall ⟨y, ?_, lt_of_not_ge hgt⟩
    have : ‖y - x₀‖ < r := by simpa [dist_eq_norm] using hy
    exact this.le.trans (min_le_right _ _)
  choose x hxn hbig using hex
  rcases special_curve_R2 x₀ v x hxn δ₀ hδ₀ with ⟨N₀, c, hc, _, hc_ball, hcn⟩
  have hcW : range c ⊆ W := by
    rintro _ ⟨s, rfl⟩
    exact hδ₀W (by simpa [dist_eq_norm] using hc_ball s)
  have hGc : ContDiff ℝ (⊤ : ℕ∞) (G ∘ c) :=
    isCSmoothCurve_real_iff.mp (hG c (isCSmoothCurve_R2_iff.mpr hc) hcW)
  have hcont : Continuous (iteratedDeriv p (G ∘ c)) :=
    (smooth_iteratedDeriv hGc p).continuous
  have hval : ∀ n ≥ N₀, iteratedDeriv p (G ∘ c) (bumpSeqT n) =
      ((1 / 2 : ℝ) ^ n) ^ p * iterDirDeriv v p G (x n) := by
    intro n hn
    rcases hcn n hn with ⟨r, hr, hceq⟩
    have hev : (G ∘ c) =ᶠ[𝓝 (bumpSeqT n)]
        fun s => G (x n + ((1 / 2 : ℝ) ^ n * (s - bumpSeqT n)) • v) :=
      Metric.eventually_nhds_iff.mpr ⟨r, hr, fun s hs => by
        simp [Function.comp_apply, hceq s (by simpa [Real.dist_eq] using hs)]⟩
    rw [hev.iteratedDeriv_eq]
    let f : ℝ → ℝ := fun t => G (x n + t • v)
    rcases line_contDiff_of_curveSmooth hW hG (hcW ⟨bumpSeqT n, rfl⟩) v with ⟨ηf, hηf, hcdf⟩
    have hcomp : ∀ k : ℕ, ∀ u : ℝ, |(1 / 2 : ℝ) ^ n * u| < ηf →
        iteratedDeriv k (fun z => f ((1 / 2 : ℝ) ^ n * z)) u =
          ((1 / 2 : ℝ) ^ n) ^ k * iteratedDeriv k f ((1 / 2 : ℝ) ^ n * u) := by
      intro k
      induction k with
      | zero => intro u _; simp
      | succ k ihk =>
        intro u hu
        rw [iteratedDeriv_succ]
        have hxb : c (bumpSeqT n) = x n := by simpa using hceq (bumpSeqT n) (by simpa using hr)
        rw [hxb] at hcdf
        have hpos_a : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
        have hevk : iteratedDeriv k (fun z => f ((1 / 2 : ℝ) ^ n * z)) =ᶠ[𝓝 u]
            fun z => ((1 / 2 : ℝ) ^ n) ^ k * iteratedDeriv k f ((1 / 2 : ℝ) ^ n * z) :=
          Metric.eventually_nhds_iff.mpr ⟨(ηf - |(1 / 2 : ℝ) ^ n * u|) / (1 / 2 : ℝ) ^ n,
            div_pos (by linarith) hpos_a, fun z hz => ihk z (by
              have hz' : |z - u| < (ηf - |(1 / 2 : ℝ) ^ n * u|) / (1 / 2 : ℝ) ^ n := by
                simpa [Real.dist_eq] using hz
              rw [lt_div_iff₀ hpos_a] at hz'
              have hdiff : |(1 / 2 : ℝ) ^ n * z - (1 / 2 : ℝ) ^ n * u| =
                  (1 / 2 : ℝ) ^ n * |z - u| := by
                rw [← mul_sub, abs_mul, abs_of_pos hpos_a]
              linarith [abs_sub_abs_le_abs_sub ((1 / 2 : ℝ) ^ n * z) ((1 / 2 : ℝ) ^ n * u)])⟩
        rw [hevk.deriv_eq]
        have hfu : ContDiffAt ℝ (⊤ : ℕ∞) f ((1 / 2 : ℝ) ^ n * u) :=
          hcdf.contDiffAt (Metric.isOpen_ball.mem_nhds (by simpa [Real.dist_eq] using hu))
        have hd1 : HasDerivAt (iteratedDeriv k f)
            (iteratedDeriv (k + 1) f ((1 / 2 : ℝ) ^ n * u)) ((1 / 2 : ℝ) ^ n * u) := by
          rw [iteratedDeriv_succ]
          exact ((smoothAt_iteratedDeriv hfu k).differentiableAt (by simp)).hasDerivAt
        have hd2 : HasDerivAt (fun z => (1 / 2 : ℝ) ^ n * z) ((1 / 2 : ℝ) ^ n) u := by
          simpa using (hasDerivAt_id u).const_mul ((1 / 2 : ℝ) ^ n)
        have hdc : HasDerivAt (fun z => ((1 / 2 : ℝ) ^ n) ^ k *
            iteratedDeriv k f ((1 / 2 : ℝ) ^ n * z))
            (((1 / 2 : ℝ) ^ n) ^ k *
              (iteratedDeriv (k + 1) f ((1 / 2 : ℝ) ^ n * u) * (1 / 2 : ℝ) ^ n)) u :=
          (hd1.comp u hd2).const_mul (((1 / 2 : ℝ) ^ n) ^ k)
        rw [hdc.deriv, pow_succ]; ring
    let gsc : ℝ → ℝ := fun z => f ((1 / 2 : ℝ) ^ n * z)
    have hsh : (fun s => G (x n + ((1 / 2 : ℝ) ^ n * (s - bumpSeqT n)) • v)) =
        (fun s => gsc (s + (-bumpSeqT n))) := by
      funext s; simp [gsc, f, sub_eq_add_neg]
    rw [hsh, iteratedDeriv_comp_add_const p gsc (-bumpSeqT n)]
    dsimp only
    rw [add_neg_cancel, hcomp p 0 (by simpa using hηf), mul_zero]
    rfl
  have hbig' : ∀ n ≥ N₀, (2 : ℝ) ^ n < |iteratedDeriv p (G ∘ c) (bumpSeqT n)| := by
    intro n hn
    rw [hval n hn, abs_mul, abs_of_pos (by positivity)]
    have h1 := hbig n
    have h2 : ((1 / 2 : ℝ) ^ n) ^ p * (2 : ℝ) ^ ((p + 1) * n) = (2 : ℝ) ^ n := by
      rw [← pow_mul, mul_comm n p, add_mul, one_mul, pow_add, ← mul_assoc, ← mul_pow]
      norm_num
    calc (2 : ℝ) ^ n = ((1 / 2 : ℝ) ^ n) ^ p * (2 : ℝ) ^ ((p + 1) * n) := h2.symm
      _ < ((1 / 2 : ℝ) ^ n) ^ p * |iterDirDeriv v p G (x n)| :=
        mul_lt_mul_of_pos_left h1 (by positivity)
  have htlim : Tendsto bumpSeqT atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp (tendsto_add_atTop_nat 1)).congr
      fun n => by simp [bumpSeqT, Function.comp_apply]; ring
  have hclim : Tendsto (fun n => |iteratedDeriv p (G ∘ c) (bumpSeqT n)|) atTop
      (𝓝 |iteratedDeriv p (G ∘ c) 0|) :=
    (continuous_abs.comp hcont).continuousAt.tendsto.comp htlim
  rcases eventually_atTop.mp (hclim (Metric.ball_mem_nhds _ zero_lt_one)) with ⟨N₁, hN₁⟩
  rcases exists_nat_gt (|iteratedDeriv p (G ∘ c) 0| + 2) with ⟨N₂, hN₂⟩
  let m := max N₀ (max N₁ N₂)
  have hm1 : |iteratedDeriv p (G ∘ c) (bumpSeqT m)| < |iteratedDeriv p (G ∘ c) 0| + 1 := by
    have := hN₁ m ((le_max_left N₁ N₂).trans (le_max_right N₀ _))
    rw [Metric.mem_ball, Real.dist_eq] at this
    linarith [(abs_lt.mp this).2]
  have hm2 : (2 : ℝ) ^ m < |iteratedDeriv p (G ∘ c) (bumpSeqT m)| :=
    hbig' m (le_max_left N₀ _)
  have hm3 : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
  have hm4 : |iteratedDeriv p (G ∘ c) 0| + 2 < (m : ℝ) :=
    lt_of_lt_of_le hN₂ (by exact_mod_cast (le_max_right N₁ N₂).trans (le_max_right N₀ _))
  linarith

private lemma iterDirDeriv_continuousOn {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {G : ℝ × ℝ → ℝ} (hG : IsCSmoothMap W G) (p : ℕ) :
    ∀ v : ℝ × ℝ, ContinuousOn (iterDirDeriv v p G) W := by
  induction p with
  | zero =>
    intro v x₀ hx₀
    have heq : iterDirDeriv v 0 G = G := by ext x; simp [iterDirDeriv]
    rw [heq]
    rcases iterDirDeriv_locallyBounded hW hG (1, 0) 1 hx₀ with ⟨δ₁, hδ₁, M₁, hW₁, hM₁⟩
    rcases iterDirDeriv_locallyBounded hW hG (0, 1) 1 hx₀ with ⟨δ₂, hδ₂, M₂, _, hM₂⟩
    let δ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    let K := max (max M₁ M₂) 0
    refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun ε hε => ?_)
    refine ⟨min (δ / 2) (ε / (2 * (K + 1))), lt_min (by linarith) (by positivity), fun y hy => ?_⟩
    have hyd : dist y x₀ < δ / 2 := lt_of_lt_of_le hy (min_le_left _ _)
    have hye : dist y x₀ < ε / (2 * (K + 1)) := lt_of_lt_of_le hy (min_le_right _ _)
    have hseg1 : ∀ τ ∈ Icc (0 : ℝ) 1, (x₀.1 + τ * (y.1 - x₀.1), y.2) ∈ Metric.ball x₀ δ := by
      intro τ hτ
      have h1 : |y.1 - x₀.1| < δ / 2 := lt_of_le_of_lt (le_max_left |y.1 - x₀.1| |y.2 - x₀.2|) hyd
      have h2 : |y.2 - x₀.2| < δ / 2 := lt_of_le_of_lt (le_max_right |y.1 - x₀.1| |y.2 - x₀.2|) hyd
      rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt ?_ (by rw [Real.dist_eq]; linarith)
      simp only [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg hτ.1]
      calc τ * |y.1 - x₀.1| ≤ 1 * (δ / 2) :=
            mul_le_mul hτ.2 h1.le (abs_nonneg _) zero_le_one
        _ < δ := by linarith
    have hseg2 : ∀ σ ∈ Icc (0 : ℝ) 1, (x₀.1, x₀.2 + σ * (y.2 - x₀.2)) ∈ Metric.ball x₀ δ := by
      intro σ hσ
      have h2 : |y.2 - x₀.2| < δ / 2 := lt_of_le_of_lt (le_max_right |y.1 - x₀.1| |y.2 - x₀.2|) hyd
      rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt (by simp [hδ]) ?_
      simp only [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg hσ.1]
      calc σ * |y.2 - x₀.2| ≤ 1 * (δ / 2) :=
            mul_le_mul hσ.2 h2.le (abs_nonneg _) zero_le_one
        _ < δ := by linarith
    have hstep1 : |G y - G (x₀.1, y.2)| ≤ K * |y.1 - x₀.1| := by
      let f₁ : ℝ → ℝ := fun r => G (x₀.1 + r, y.2)
      have hdf₁ : ∀ r ∈ uIcc 0 (y.1 - x₀.1),
          HasDerivAt f₁ (iterDirDeriv (1, 0) 1 G (x₀.1 + r, y.2)) r ∧
          |iterDirDeriv (1, 0) 1 G (x₀.1 + r, y.2)| ≤ K := by
        intro r hr
        have hmem : (x₀.1 + r, y.2) ∈ Metric.ball x₀ δ := by
          rcases eq_or_ne y.1 x₀.1 with hEq | hNe
          · have hr0 : r = 0 := by simpa [hEq] using hr
            simpa [hr0] using hseg1 0 ⟨le_rfl, zero_le_one⟩
          · have hτ : r / (y.1 - x₀.1) ∈ Icc (0 : ℝ) 1 := by
              rcases lt_or_gt_of_ne hNe with hlt | hgt
              · rw [uIcc_of_ge (by linarith)] at hr
                exact ⟨div_nonneg_of_nonpos hr.2 (by linarith),
                  (div_le_one_of_neg (by linarith)).mpr hr.1⟩
              · rw [uIcc_of_le (by linarith)] at hr
                exact ⟨div_nonneg hr.1 (by linarith),
                  div_le_one_of_le₀ hr.2 (by linarith)⟩
            simpa [div_mul_cancel₀ _ (sub_ne_zero.mpr hNe)] using hseg1 _ hτ
        refine ⟨?_, (hM₁ _ (Metric.ball_subset_ball (min_le_left δ₁ δ₂) hmem)).trans
          ((le_max_left M₁ M₂).trans (le_max_left _ 0))⟩
        rcases line_contDiff_of_curveSmooth hW hG
          (hW₁ (Metric.ball_subset_ball (min_le_left δ₁ δ₂) hmem)) (1, 0) with ⟨η, hη, hcd⟩
        have hd0 : HasDerivAt (fun t : ℝ => G ((x₀.1 + r, y.2) + t • (1, 0)))
            (iterDirDeriv (1, 0) 1 G (x₀.1 + r, y.2)) 0 := by
          simp only [iterDirDeriv, iteratedDeriv_one]
          exact ((hcd.contDiffAt (Metric.ball_mem_nhds 0 hη)).differentiableAt
            (by simp)).hasDerivAt
        have := HasDerivAt.comp (h := fun q : ℝ => q - r) r
          (by simpa only [sub_self] using hd0) ((hasDerivAt_id' r).sub_const r)
        rw [mul_one] at this
        refine this.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
        dsimp only [f₁, Function.comp_apply]
        congr 1; ext <;> simp
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := f₁) (f' := fun r => iterDirDeriv (1, 0) 1 G (x₀.1 + r, y.2))
        (s := uIcc 0 (y.1 - x₀.1)) (C := K)
        (fun r hr => (hdf₁ r hr).1.hasDerivWithinAt)
        (fun r hr => by simpa [Real.norm_eq_abs] using (hdf₁ r hr).2)
        (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
      simpa [f₁, Real.norm_eq_abs] using this
    have hstep2 : |G (x₀.1, y.2) - G x₀| ≤ K * |y.2 - x₀.2| := by
      let f₂ : ℝ → ℝ := fun r => G (x₀.1, x₀.2 + r)
      have hdf₂ : ∀ r ∈ uIcc 0 (y.2 - x₀.2),
          HasDerivAt f₂ (iterDirDeriv (0, 1) 1 G (x₀.1, x₀.2 + r)) r ∧
          |iterDirDeriv (0, 1) 1 G (x₀.1, x₀.2 + r)| ≤ K := by
        intro r hr
        have hmem : (x₀.1, x₀.2 + r) ∈ Metric.ball x₀ δ := by
          rcases eq_or_ne y.2 x₀.2 with hEq | hNe
          · have hr0 : r = 0 := by simpa [hEq] using hr
            simpa [hr0] using hseg2 0 ⟨le_rfl, zero_le_one⟩
          · have hσ : r / (y.2 - x₀.2) ∈ Icc (0 : ℝ) 1 := by
              rcases lt_or_gt_of_ne hNe with hlt | hgt
              · rw [uIcc_of_ge (by linarith)] at hr
                exact ⟨div_nonneg_of_nonpos hr.2 (by linarith),
                  (div_le_one_of_neg (by linarith)).mpr hr.1⟩
              · rw [uIcc_of_le (by linarith)] at hr
                exact ⟨div_nonneg hr.1 (by linarith),
                  div_le_one_of_le₀ hr.2 (by linarith)⟩
            simpa [div_mul_cancel₀ _ (sub_ne_zero.mpr hNe)] using hseg2 _ hσ
        refine ⟨?_, (hM₂ _ (Metric.ball_subset_ball (min_le_right δ₁ δ₂) hmem)).trans
          ((le_max_right M₁ M₂).trans (le_max_left _ 0))⟩
        rcases line_contDiff_of_curveSmooth hW hG
          (hW₁ (Metric.ball_subset_ball (min_le_left δ₁ δ₂) hmem)) (0, 1) with ⟨η, hη, hcd⟩
        have hd0 : HasDerivAt (fun t : ℝ => G ((x₀.1, x₀.2 + r) + t • (0, 1)))
            (iterDirDeriv (0, 1) 1 G (x₀.1, x₀.2 + r)) 0 := by
          simp only [iterDirDeriv, iteratedDeriv_one]
          exact ((hcd.contDiffAt (Metric.ball_mem_nhds 0 hη)).differentiableAt
            (by simp)).hasDerivAt
        have := HasDerivAt.comp (h := fun q : ℝ => q - r) r
          (by simpa only [sub_self] using hd0) ((hasDerivAt_id' r).sub_const r)
        rw [mul_one] at this
        refine this.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
        dsimp only [f₂, Function.comp_apply]
        congr 1; ext <;> simp
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := f₂) (f' := fun r => iterDirDeriv (0, 1) 1 G (x₀.1, x₀.2 + r))
        (s := uIcc 0 (y.2 - x₀.2)) (C := K)
        (fun r hr => (hdf₂ r hr).1.hasDerivWithinAt)
        (fun r hr => by simpa [Real.norm_eq_abs] using (hdf₂ r hr).2)
        (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
      simpa [f₂, Real.norm_eq_abs] using this
    have hK0 : 0 ≤ K := le_max_right _ 0
    have hd1 : |y.1 - x₀.1| ≤ dist y x₀ := le_max_left _ _
    have hd2 : |y.2 - x₀.2| ≤ dist y x₀ := le_max_right _ _
    rw [Real.dist_eq]
    calc |G y - G x₀| ≤ |G y - G (x₀.1, y.2)| + |G (x₀.1, y.2) - G x₀| :=
          abs_sub_le _ _ _
      _ ≤ K * |y.1 - x₀.1| + K * |y.2 - x₀.2| := add_le_add hstep1 hstep2
      _ ≤ 2 * (K + 1) * dist y x₀ := by nlinarith [dist_nonneg (x := y) (y := x₀)]
      _ < 2 * (K + 1) * (ε / (2 * (K + 1))) :=
          mul_lt_mul_of_pos_left hye (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  | succ p ih =>
    intro v x₀ hx₀
    refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun ε hε => ?_)
    rcases iterDirDeriv_locallyBounded hW hG v (p + 2) hx₀ with ⟨δ, hδ, M, hδW, hM⟩
    let K : ℝ := max M 0 + 1
    have hK : 0 < K := by positivity
    let τ : ℝ := min (δ / (2 * (‖v‖ + 1))) (ε / (4 * K))
    have hτ : 0 < τ := lt_min (by positivity) (by positivity)
    have hx₀τ : x₀ + τ • v ∈ Metric.ball x₀ δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hτ.le]
      calc τ * ‖v‖ ≤ (δ / (2 * (‖v‖ + 1))) * (‖v‖ + 1) :=
            mul_le_mul (min_le_left _ _) (by linarith) (norm_nonneg v) (by positivity)
        _ = δ / 2 := by field_simp
        _ < δ := by linarith
    have hih1 : ContinuousAt (iterDirDeriv v p G) x₀ :=
      (ih v).continuousAt (hW.mem_nhds hx₀)
    have hih2 : ContinuousAt (iterDirDeriv v p G) (x₀ + τ • v) :=
      (ih v).continuousAt (hW.mem_nhds (hδW hx₀τ))
    have hih2' : ContinuousAt (fun y => iterDirDeriv v p G (y + τ • v)) x₀ :=
      ContinuousAt.comp (g := iterDirDeriv v p G) (f := fun y => y + τ • v) hih2
        (continuous_id.add continuous_const).continuousAt
    rcases Metric.continuousAt_iff.mp hih1 (ε * τ / 8) (by positivity) with ⟨r₁, hr₁, h1⟩
    rcases Metric.continuousAt_iff.mp hih2' (ε * τ / 8) (by positivity) with ⟨r₂, hr₂, h2⟩
    let r := min (δ / 2) (min r₁ r₂)
    have hr : 0 < r := lt_min (by linarith) (lt_min hr₁ hr₂)
    refine ⟨r, hr, fun y hy => ?_⟩
    have hlip : ∀ z ∈ Metric.ball x₀ (δ / 2), ∀ s ∈ Icc (0 : ℝ) τ,
        |iterDirDeriv v (p + 1) G (z + s • v) - iterDirDeriv v (p + 1) G z| ≤ ε / 4 := by
      intro z hz s hs
      have hseg : ∀ u ∈ Icc (0 : ℝ) s, z + u • v ∈ Metric.ball x₀ δ := by
        intro u hu
        rw [Metric.mem_ball, dist_eq_norm]
        have hz' : ‖z - x₀‖ < δ / 2 := by simpa [dist_eq_norm] using hz
        have hu' : u * ‖v‖ ≤ δ / 2 := by
          calc u * ‖v‖ ≤ τ * ‖v‖ := mul_le_mul_of_nonneg_right (hu.2.trans hs.2) (norm_nonneg v)
            _ ≤ (δ / (2 * (‖v‖ + 1))) * (‖v‖ + 1) :=
              mul_le_mul (min_le_left _ _) (by linarith) (norm_nonneg v) (by positivity)
            _ = δ / 2 := by field_simp
        calc ‖z + u • v - x₀‖ = ‖(z - x₀) + u • v‖ := by congr 1; abel
          _ ≤ ‖z - x₀‖ + ‖u • v‖ := norm_add_le _ _
          _ = ‖z - x₀‖ + u * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hu.1]
          _ < δ := by linarith
      have hdf : ∀ u ∈ Icc (0 : ℝ) s,
          HasDerivAt (fun q => iterDirDeriv v (p + 1) G (z + q • v))
            (iterDirDeriv v (p + 2) G (z + u • v)) u := by
        intro u hu
        simp_rw [iterDirDeriv_shift]
        rcases line_contDiff_of_curveSmooth hW hG (hδW (hseg u hu)) v with ⟨η, hη, hcd⟩
        have hcd' : ContDiffAt ℝ (⊤ : ℕ∞) (fun q => G (z + q • v)) u := by
          have h0u : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => G (z + u • v + t • v)) (u - u) := by
            rw [sub_self]; exact hcd.contDiffAt (Metric.ball_mem_nhds 0 hη)
          have := ContDiffAt.comp (f := fun q : ℝ => q - u) u h0u
            (contDiffAt_id.sub contDiffAt_const)
          exact this.congr_of_eventuallyEq (Eventually.of_forall fun q => by
            dsimp only [Function.comp_apply]; congr 1; ext <;> simp <;> ring)
        have h1 : HasDerivAt (iteratedDeriv (p + 1) fun q => G (z + q • v))
            (deriv (iteratedDeriv (p + 1) fun q => G (z + q • v)) u) u :=
          ((smoothAt_iteratedDeriv hcd' (p + 1)).differentiableAt (by simp)).hasDerivAt
        rwa [← iteratedDeriv_succ] at h1
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun q => iterDirDeriv v (p + 1) G (z + q • v))
        (f' := fun q => iterDirDeriv v (p + 2) G (z + q • v))
        (s := Icc 0 s) (C := K)
        (fun u hu => (hdf u hu).hasDerivWithinAt)
        (fun u hu => by
          rw [Real.norm_eq_abs]
          have := hM _ (hseg u hu)
          linarith [le_max_left M 0])
        (convex_Icc 0 s) ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩
      simp only [zero_smul, add_zero, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at hmv
      calc |iterDirDeriv v (p + 1) G (z + s • v) - iterDirDeriv v (p + 1) G z|
          ≤ K * s := hmv
        _ ≤ K * τ := mul_le_mul_of_nonneg_left hs.2 hK.le
        _ ≤ K * (ε / (4 * K)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
        _ = ε / 4 := by field_simp
    have hftc : ∀ z ∈ Metric.ball x₀ (δ / 2),
        iterDirDeriv v p G (z + τ • v) - iterDirDeriv v p G z =
          ∫ s in (0 : ℝ)..τ, iterDirDeriv v (p + 1) G (z + s • v) := by
      intro z hz
      have hseg : ∀ s ∈ Icc (0 : ℝ) τ, z + s • v ∈ W := fun s hs => by
        apply hδW
        rw [Metric.mem_ball, dist_eq_norm]
        have hz' : ‖z - x₀‖ < δ / 2 := by simpa [dist_eq_norm] using hz
        have hs' : s * ‖v‖ ≤ δ / 2 := by
          calc s * ‖v‖ ≤ τ * ‖v‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg v)
            _ ≤ (δ / (2 * (‖v‖ + 1))) * (‖v‖ + 1) :=
              mul_le_mul (min_le_left _ _) (by linarith) (norm_nonneg v) (by positivity)
            _ = δ / 2 := by field_simp
        calc ‖z + s • v - x₀‖ = ‖(z - x₀) + s • v‖ := by congr 1; abel
          _ ≤ ‖z - x₀‖ + s * ‖v‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, Real.norm_of_nonneg hs.1]
          _ < δ := by linarith
      have hd : ∀ s ∈ uIcc (0 : ℝ) τ,
          HasDerivAt (fun q => iterDirDeriv v p G (z + q • v))
            (iterDirDeriv v (p + 1) G (z + s • v)) s := by
        intro s hs
        rw [uIcc_of_le hτ.le] at hs
        simp_rw [iterDirDeriv_shift]
        rcases line_contDiff_of_curveSmooth hW hG (hseg s hs) v with ⟨η, hη, hcd⟩
        have hcd' : ContDiffAt ℝ (⊤ : ℕ∞) (fun q => G (z + q • v)) s := by
          have h0s : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => G (z + s • v + t • v)) (s - s) := by
            rw [sub_self]; exact hcd.contDiffAt (Metric.ball_mem_nhds 0 hη)
          have := ContDiffAt.comp (f := fun q : ℝ => q - s) s h0s
            (contDiffAt_id.sub contDiffAt_const)
          exact this.congr_of_eventuallyEq (Eventually.of_forall fun q => by
            dsimp only [Function.comp_apply]; congr 1; ext <;> simp <;> ring)
        change HasDerivAt (iteratedDeriv p fun q => G (z + q • v))
          (iteratedDeriv (p + 1) (fun q => G (z + q • v)) s) s
        rw [iteratedDeriv_succ]
        exact ((smoothAt_iteratedDeriv hcd' p).differentiableAt (by simp)).hasDerivAt
      have hcont : ContinuousOn (fun s => iterDirDeriv v (p + 1) G (z + s • v)) (uIcc 0 τ) := by
        rw [uIcc_of_le hτ.le]
        intro s hs
        exact ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun η hη => by
          rcases line_contDiff_of_curveSmooth hW hG (hseg s hs) v with ⟨ρ, hρ, hcd⟩
          have hcd' : ContDiffAt ℝ (⊤ : ℕ∞) (fun q => G (z + q • v)) s := by
            have h0s : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => G (z + s • v + t • v)) (s - s) := by
              rw [sub_self]; exact hcd.contDiffAt (Metric.ball_mem_nhds 0 hρ)
            have := ContDiffAt.comp (f := fun q : ℝ => q - s) s h0s
              (contDiffAt_id.sub contDiffAt_const)
            exact this.congr_of_eventuallyEq (Eventually.of_forall fun q => by
              dsimp only [Function.comp_apply]; congr 1; ext <;> simp <;> ring)
          have hc' : ContinuousAt (iteratedDeriv (p + 1) (fun q => G (z + q • v))) s :=
            (smoothAt_iteratedDeriv hcd' (p + 1)).continuousAt
          simp_rw [iterDirDeriv_shift]
          exact Metric.continuousAt_iff.mp hc' η hη)
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.le |>.mpr
          ((uIcc_of_le hτ.le ▸ hcont).integrableOn_Icc))
      simpa using this.symm
    by_contra hge
    have hbig : ε ≤ |iterDirDeriv v (p + 1) G y - iterDirDeriv v (p + 1) G x₀| := by
      simpa [Real.dist_eq] using le_of_not_gt hge
    have hy_ball : y ∈ Metric.ball x₀ (δ / 2) :=
      Metric.ball_subset_ball (min_le_left _ _) hy
    have hx_ball : x₀ ∈ Metric.ball x₀ (δ / 2) := Metric.mem_ball_self (by linarith)
    have hlhs : |(iterDirDeriv v p G (y + τ • v) - iterDirDeriv v p G y) -
        (iterDirDeriv v p G (x₀ + τ • v) - iterDirDeriv v p G x₀)| < ε * τ / 4 := by
      have a1 : |iterDirDeriv v p G y - iterDirDeriv v p G x₀| < ε * τ / 8 := by
        have hy1 : y ∈ Metric.ball x₀ r₁ :=
          Metric.ball_subset_ball ((min_le_right (δ / 2) (min r₁ r₂)).trans (min_le_left r₁ r₂)) hy
        simpa [Real.dist_eq] using h1 hy1
      have a2 : |iterDirDeriv v p G (y + τ • v) - iterDirDeriv v p G (x₀ + τ • v)| <
          ε * τ / 8 := by
        have hy2 : y ∈ Metric.ball x₀ r₂ :=
          Metric.ball_subset_ball
            ((min_le_right (δ / 2) (min r₁ r₂)).trans (min_le_right r₁ r₂)) hy
        simpa [Real.dist_eq] using h2 hy2
      have : (iterDirDeriv v p G (y + τ • v) - iterDirDeriv v p G y) -
          (iterDirDeriv v p G (x₀ + τ • v) - iterDirDeriv v p G x₀) =
          (iterDirDeriv v p G (y + τ • v) - iterDirDeriv v p G (x₀ + τ • v)) -
          (iterDirDeriv v p G y - iterDirDeriv v p G x₀) := by ring
      rw [this]
      linarith [abs_sub (iterDirDeriv v p G (y + τ • v) - iterDirDeriv v p G (x₀ + τ • v))
        (iterDirDeriv v p G y - iterDirDeriv v p G x₀)]
    have hrhs : ε * τ / 2 ≤
        |(iterDirDeriv v p G (y + τ • v) - iterDirDeriv v p G y) -
          (iterDirDeriv v p G (x₀ + τ • v) - iterDirDeriv v p G x₀)| := by
      rw [hftc y hy_ball, hftc x₀ hx_ball]
      have hint_z : ∀ z ∈ Metric.ball x₀ (δ / 2),
          IntervalIntegrable (fun s => iterDirDeriv v (p + 1) G (z + s • v)) volume 0 τ := by
        intro z hz
        refine intervalIntegrable_iff_integrableOn_Icc_of_le hτ.le |>.mpr
          (ContinuousOn.integrableOn_Icc fun s hs => ContinuousAt.continuousWithinAt ?_)
        have hzW : z + s • v ∈ W := by
          apply hδW
          rw [Metric.mem_ball, dist_eq_norm]
          have hz' : ‖z - x₀‖ < δ / 2 := by simpa [dist_eq_norm] using hz
          have hs' : s * ‖v‖ ≤ δ / 2 := by
            calc s * ‖v‖ ≤ τ * ‖v‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg v)
              _ ≤ (δ / (2 * (‖v‖ + 1))) * (‖v‖ + 1) :=
                mul_le_mul (min_le_left _ _) (by linarith) (norm_nonneg v) (by positivity)
              _ = δ / 2 := by field_simp
          calc ‖z + s • v - x₀‖ = ‖(z - x₀) + s • v‖ := by congr 1; abel
            _ ≤ ‖z - x₀‖ + s * ‖v‖ := (norm_add_le _ _).trans
              (by rw [norm_smul, Real.norm_of_nonneg hs.1])
            _ < δ := by linarith
        rcases line_contDiff_of_curveSmooth hW hG hzW v with ⟨ρ, hρ, hcd⟩
        have hcd' : ContDiffAt ℝ (⊤ : ℕ∞) (fun q => G (z + q • v)) s := by
          have h0s : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => G (z + s • v + t • v)) (s - s) := by
            rw [sub_self]; exact hcd.contDiffAt (Metric.ball_mem_nhds 0 hρ)
          have := ContDiffAt.comp (f := fun q : ℝ => q - s) s h0s
            (contDiffAt_id.sub contDiffAt_const)
          exact this.congr_of_eventuallyEq (Eventually.of_forall fun q => by
            dsimp only [Function.comp_apply]; congr 1; ext <;> simp <;> ring)
        simp_rw [iterDirDeriv_shift]
        exact (smoothAt_iteratedDeriv hcd' (p + 1)).continuousAt
      rw [← intervalIntegral.integral_sub (hint_z y hy_ball) (hint_z x₀ hx_ball)]
      let Δ : ℝ := iterDirDeriv v (p + 1) G y - iterDirDeriv v (p + 1) G x₀
      let rem : ℝ → ℝ := fun s =>
        (iterDirDeriv v (p + 1) G (y + s • v) - iterDirDeriv v (p + 1) G y) -
        (iterDirDeriv v (p + 1) G (x₀ + s • v) - iterDirDeriv v (p + 1) G x₀)
      have hdecomp : (fun s => iterDirDeriv v (p + 1) G (y + s • v) -
          iterDirDeriv v (p + 1) G (x₀ + s • v)) = fun s => Δ + rem s := by
        ext s; simp only [Δ, rem]; ring
      have hrem_int : IntervalIntegrable rem volume 0 τ :=
        ((hint_z y hy_ball).sub intervalIntegrable_const).sub
          ((hint_z x₀ hx_ball).sub intervalIntegrable_const)
      rw [hdecomp, intervalIntegral.integral_add intervalIntegrable_const hrem_int,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have hrem_bd : |∫ s in (0 : ℝ)..τ, rem s| ≤ (ε / 2) * τ := by
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := τ)
          (f := rem) (C := ε / 2) fun s hs => by
            rw [uIoc_of_le hτ.le] at hs
            have hs' : s ∈ Icc (0 : ℝ) τ := ⟨hs.1.le, hs.2⟩
            rw [Real.norm_eq_abs]
            linarith [abs_sub (iterDirDeriv v (p + 1) G (y + s • v) - iterDirDeriv v (p + 1) G y)
              (iterDirDeriv v (p + 1) G (x₀ + s • v) - iterDirDeriv v (p + 1) G x₀),
              hlip y hy_ball s hs', hlip x₀ hx_ball s hs']
        simpa [Real.norm_eq_abs, abs_of_pos hτ, mul_comm] using this
      have hΔ_bd : ε * τ ≤ |τ * Δ| := by
        rw [abs_mul, abs_of_pos hτ, mul_comm τ |Δ|]
        exact mul_le_mul_of_nonneg_right hbig hτ.le
      have htri : |τ * Δ| ≤ |τ * Δ + ∫ s in (0 : ℝ)..τ, rem s| + |∫ s in (0 : ℝ)..τ, rem s| := by
        have := abs_add_le (τ * Δ + ∫ s in (0 : ℝ)..τ, rem s) (-(∫ s in (0 : ℝ)..τ, rem s))
        rwa [add_neg_cancel_right, abs_neg] at this
      have hpos_ετ : 0 < ε * τ := mul_pos hε hτ
      linarith
    have hpos_ετ : 0 < ε * τ := mul_pos hε hτ
    linarith

private noncomputable def mixedPart : ℕ → ℕ → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)
  | 0, 0, g => g
  | 0, b + 1, g => fun x => deriv (fun s => mixedPart 0 b g (x.1, s)) x.2
  | a + 1, b, g => fun x => deriv (fun s => mixedPart a b g (s, x.2)) x.1

private lemma hasDerivAt_fst_slice {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : ℝ × ℝ) :
    HasDerivAt (fun s => f (s, x.2)) (fderiv ℝ f x (1, 0)) x.1 := by
  have h1 : HasFDerivAt f (fderiv ℝ f x) (x.1, x.2) :=
    (hf.differentiable (by simp)).differentiableAt.hasFDerivAt
  exact h1.comp_hasDerivAt x.1 (HasDerivAt.prodMk (hasDerivAt_id x.1) (hasDerivAt_const x.1 x.2))

private lemma hasDerivAt_snd_slice {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : ℝ × ℝ) :
    HasDerivAt (fun s => f (x.1, s)) (fderiv ℝ f x (0, 1)) x.2 := by
  have h1 : HasFDerivAt f (fderiv ℝ f x) (x.1, x.2) :=
    (hf.differentiable (by simp)).differentiableAt.hasFDerivAt
  exact h1.comp_hasDerivAt x.2 (HasDerivAt.prodMk (hasDerivAt_const x.2 x.1) (hasDerivAt_id x.2))

private lemma smooth_fderiv_apply {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (w : ℝ × ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ f x w) :=
  (contDiff_infty.mpr fun n => by
    have h := contDiff_infty.mp hf (n + 1)
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : ℕ) + 1 by norm_cast] at h
    exact (contDiff_succ_iff_fderiv.mp h).2.2).clm_apply contDiff_const

private lemma mixedPart_contDiff {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∀ a b : ℕ, ContDiff ℝ (⊤ : ℕ∞) (mixedPart a b g)
  | 0, 0 => by simpa [mixedPart] using hg
  | 0, b + 1 => by
    have ih := mixedPart_contDiff hg 0 b
    have heq : mixedPart 0 (b + 1) g = fun x => fderiv ℝ (mixedPart 0 b g) x (0, 1) :=
      funext fun x => by simp only [mixedPart]; exact (hasDerivAt_snd_slice ih x).deriv
    rw [heq]; exact smooth_fderiv_apply ih (0, 1)
  | a + 1, b => by
    have ih := mixedPart_contDiff hg a b
    have heq : mixedPart (a + 1) b g = fun x => fderiv ℝ (mixedPart a b g) x (1, 0) :=
      funext fun x => by simp only [mixedPart]; exact (hasDerivAt_fst_slice ih x).deriv
    rw [heq]; exact smooth_fderiv_apply ih (1, 0)

private lemma mixedPart_deriv_snd {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∀ a b : ℕ, ∀ x : ℝ × ℝ,
      deriv (fun s => mixedPart a b g (x.1, s)) x.2 = mixedPart a (b + 1) g x
  | 0, _, _ => by simp [mixedPart]
  | a + 1, b, x => by
    have hf := mixedPart_contDiff hg a b
    have hfd_sm : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (mixedPart a b g)) :=
      contDiff_infty.mpr fun n => by
        have h := contDiff_infty.mp hf (n + 1)
        rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : ℕ) + 1 by norm_cast] at h
        exact (contDiff_succ_iff_fderiv.mp h).2.2
    have hsym : fderiv ℝ (fderiv ℝ (mixedPart a b g)) x (0, 1) (1, 0) =
        fderiv ℝ (fderiv ℝ (mixedPart a b g)) x (1, 0) (0, 1) :=
      second_derivative_symmetric_of_eventually
        (Eventually.of_forall fun y =>
          (hf.differentiable (by simp)).differentiableAt.hasFDerivAt)
        (hfd_sm.differentiable (by simp)).differentiableAt.hasFDerivAt (0, 1) (1, 0)
    have hclm : ∀ w u : ℝ × ℝ,
        fderiv ℝ (fun y => fderiv ℝ (mixedPart a b g) y w) x u =
          fderiv ℝ (fderiv ℝ (mixedPart a b g)) x u w := fun w u => by
      have hd := (hfd_sm.differentiable (by simp)).differentiableAt (x := x) |>.hasFDerivAt
      have := congrArg (fun L => L u) (hd.clm_apply (hasFDerivAt_const w x)).fderiv
      simpa using this
    have heq1 : mixedPart (a + 1) b g = fun y => fderiv ℝ (mixedPart a b g) y (1, 0) :=
      funext fun y => by simp only [mixedPart]; exact (hasDerivAt_fst_slice hf y).deriv
    have heq2 : mixedPart a (b + 1) g = fun y => fderiv ℝ (mixedPart a b g) y (0, 1) :=
      funext fun y => (mixedPart_deriv_snd hg a b y).symm.trans (hasDerivAt_snd_slice hf y).deriv
    have hlhs : deriv (fun s => mixedPart (a + 1) b g (x.1, s)) x.2 =
        fderiv ℝ (fun y => fderiv ℝ (mixedPart a b g) y (1, 0)) x (0, 1) := by
      rw [heq1]; exact (hasDerivAt_snd_slice (smooth_fderiv_apply hf (1, 0)) x).deriv
    have hrhs : mixedPart (a + 1) (b + 1) g x =
        fderiv ℝ (fun y => fderiv ℝ (mixedPart a b g) y (0, 1)) x (1, 0) := by
      simp only [mixedPart]; rw [heq2]
      exact (hasDerivAt_fst_slice (smooth_fderiv_apply hf (0, 1)) x).deriv
    rw [hlhs, hrhs, hclm, hclm, hsym]

private lemma dirDeriv_smooth_eq {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (v x : ℝ × ℝ) :
    deriv (fun t : ℝ => g (x + t • v)) 0 =
      v.1 * mixedPart 1 0 g x + v.2 * mixedPart 0 1 g x := by
  have hd : HasFDerivAt g (fderiv ℝ g x) x :=
    (hg.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h1 : mixedPart 1 0 g x = fderiv ℝ g x (1, 0) := by
    simpa [mixedPart] using (hasDerivAt_fst_slice hg x).deriv
  have h2 : mixedPart 0 1 g x = fderiv ℝ g x (0, 1) := by
    simpa [mixedPart] using (hasDerivAt_snd_slice hg x).deriv
  have hlin : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hv : deriv (fun t : ℝ => g (x + t • v)) 0 = fderiv ℝ g x v := by
    have hdx : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • v) := by simpa using hd
    exact (hdx.comp_hasDerivAt (0 : ℝ) hlin).deriv
  have hvp : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hv, h1, h2]
  conv_lhs => rw [hvp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma iterDirDeriv_binomial {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (v : ℝ × ℝ) :
    ∀ (p : ℕ) (x : ℝ × ℝ), iterDirDeriv v p g x =
      ∑ i ∈ Finset.range (p + 1),
        (p.choose i : ℝ) * v.1 ^ i * v.2 ^ (p - i) * mixedPart i (p - i) g x
  | 0, x => by simp [iterDirDeriv, mixedPart]
  | p + 1, x => by
    have heq : iterDirDeriv v (p + 1) g x =
        deriv (fun t : ℝ => iterDirDeriv v p g (x + t • v)) 0 := by
      simp_rw [iterDirDeriv_shift]
      simp [iterDirDeriv, iteratedDeriv_succ]
    rw [heq]
    simp_rw [iterDirDeriv_binomial hg v p]
    have hdiff : ∀ i ∈ Finset.range (p + 1),
        HasDerivAt (fun t : ℝ => (p.choose i : ℝ) * v.1 ^ i * v.2 ^ (p - i) *
            mixedPart i (p - i) g (x + t • v))
          ((p.choose i : ℝ) * v.1 ^ i * v.2 ^ (p - i) *
            (v.1 * mixedPart (i + 1) (p - i) g x +
             v.2 * mixedPart i (p - i + 1) g x)) 0 := by
      intro i _
      have hm := mixedPart_contDiff hg i (p - i)
      have hd : HasDerivAt (fun t : ℝ => mixedPart i (p - i) g (x + t • v))
          (deriv (fun t : ℝ => mixedPart i (p - i) g (x + t • v)) 0) 0 :=
        ((hm.comp (contDiff_const.add (contDiff_id.smul contDiff_const))).differentiable
          (by simp)).differentiableAt.hasDerivAt
      have hmp1 : mixedPart 1 0 (mixedPart i (p - i) g) x = mixedPart (i + 1) (p - i) g x := by
        simp [mixedPart]
      have hmp2 : mixedPart 0 1 (mixedPart i (p - i) g) x = mixedPart i (p - i + 1) g x := by
        simpa [mixedPart] using mixedPart_deriv_snd hg i (p - i) x
      rw [dirDeriv_smooth_eq hm v x, hmp1, hmp2] at hd
      exact hd.const_mul _
    rw [(HasDerivAt.fun_sum hdiff).deriv]
    have hsplit : ∑ i ∈ Finset.range (p + 1),
        (p.choose i : ℝ) * v.1 ^ i * v.2 ^ (p - i) *
          (v.1 * mixedPart (i + 1) (p - i) g x + v.2 * mixedPart i (p - i + 1) g x) =
        (∑ i ∈ Finset.range (p + 1),
          (p.choose i : ℝ) * v.1 ^ (i + 1) * v.2 ^ (p + 1 - (i + 1)) *
            mixedPart (i + 1) (p + 1 - (i + 1)) g x) +
        (∑ i ∈ Finset.range (p + 1),
          (p.choose i : ℝ) * v.1 ^ i * v.2 ^ (p + 1 - i) *
            mixedPart i (p + 1 - i) g x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hip : i ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : p + 1 - i = p - i + 1 := by omega
      simp only [Nat.add_sub_add_right, hsub, pow_succ]
      ring
    rw [hsplit, Finset.sum_range_succ _ p, Finset.sum_range_succ' _ p]
    have h1 := Finset.sum_range_succ'
      (fun i => ((p + 1).choose i : ℝ) * v.1 ^ i * v.2 ^ (p + 1 - i) *
        mixedPart i (p + 1 - i) g x) (p + 1)
    rw [h1, Finset.sum_range_succ _ p]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, Nat.sub_zero,
      Nat.sub_self, one_mul, mul_one]
    have hmid : (∑ k ∈ Finset.range p,
        (p.choose k : ℝ) * v.1 ^ (k + 1) * v.2 ^ (p + 1 - (k + 1)) *
          mixedPart (k + 1) (p + 1 - (k + 1)) g x) +
      (∑ k ∈ Finset.range p,
        (p.choose (k + 1) : ℝ) * v.1 ^ (k + 1) * v.2 ^ (p + 1 - (k + 1)) *
          mixedPart (k + 1) (p + 1 - (k + 1)) g x) =
      ∑ k ∈ Finset.range p,
        ((p + 1).choose (k + 1) : ℝ) * v.1 ^ (k + 1) * v.2 ^ (p + 1 - (k + 1)) *
          mixedPart (k + 1) (p + 1 - (k + 1)) g x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ p k, Nat.cast_add]; ring
    linarith

private lemma contDiffOn_of_all_mixedPart {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (H : ℕ → ℕ → ℝ × ℝ → ℝ)
    (hcont : ∀ a b, ContinuousOn (H a b) U)
    (hd1 : ∀ a b, ∀ x ∈ U, HasDerivAt (fun s => H a b (s, x.2)) (H (a + 1) b x) x.1)
    (hd2 : ∀ a b, ∀ x ∈ U, HasDerivAt (fun s => H a b (x.1, s)) (H a (b + 1) x) x.2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (H 0 0) U := by
  have hfderiv : ∀ a b, ∀ x ∈ U, HasFDerivAt (H a b)
      ((H (a + 1) b x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (H a (b + 1) x) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
    intro a b x hx
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    rcases Metric.isOpen_iff.mp hU x hx with ⟨δ₀, hδ₀, hδ₀U⟩
    rcases Metric.continuousAt_iff.mp ((hcont (a + 1) b).continuousAt (hU.mem_nhds hx))
      (ε / 2) (by linarith) with ⟨δ₁, hδ₁, hc1⟩
    rcases Metric.continuousAt_iff.mp ((hcont a (b + 1)).continuousAt (hU.mem_nhds hx))
      (ε / 2) (by linarith) with ⟨δ₂, hδ₂, hc2⟩
    let δ := min δ₀ (min δ₁ δ₂)
    have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₁ hδ₂)
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun h hh => ?_⟩
    have hh_lt : ‖h‖ < δ := by simpa [dist_eq_norm] using hh
    have h1_bd : |H a b (x.1 + h.1, x.2 + h.2) - H a b (x.1, x.2 + h.2) -
        h.1 * H (a + 1) b x| ≤ (ε / 2) * |h.1| := by
      let f₁ : ℝ → ℝ := fun r => H a b (x.1 + r, x.2 + h.2) - r * H (a + 1) b x
      have hmem : ∀ r ∈ uIcc 0 h.1, (x.1 + r, x.2 + h.2) ∈ Metric.ball x δ := by
        intro r hr
        have hr' : |r| ≤ |h.1| := by
          rcases le_total 0 h.1 with h0 | h0
          · rw [uIcc_of_le h0] at hr; rw [abs_of_nonneg hr.1, abs_of_nonneg h0]; exact hr.2
          · rw [uIcc_of_ge h0] at hr; rw [abs_of_nonpos hr.2, abs_of_nonpos h0]; linarith [hr.1]
        rw [Metric.mem_ball, Prod.dist_eq]
        refine max_lt ?_ (lt_of_le_of_lt (le_max_right |h.1| |h.2|) hh_lt |> fun q => by
          simpa [Real.dist_eq] using q)
        simp only [Real.dist_eq, add_sub_cancel_left]
        exact lt_of_le_of_lt (hr'.trans (le_max_left |h.1| |h.2|)) hh_lt
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := f₁) (f' := fun r => H (a + 1) b (x.1 + r, x.2 + h.2) - H (a + 1) b x)
        (s := uIcc 0 h.1) (C := ε / 2)
        (fun r hr => by
          have hd : HasDerivAt (fun q => H a b (x.1 + q, x.2 + h.2))
              (H (a + 1) b (x.1 + r, x.2 + h.2)) r := by
            have hpt := hd1 a b (x.1 + r, x.2 + h.2)
              (hδ₀U (Metric.ball_subset_ball (min_le_left δ₀ _) (hmem r hr)))
            have hadd : HasDerivAt (fun q : ℝ => x.1 + q) 1 r :=
              (hasDerivAt_id' r).const_add x.1
            have hc := HasDerivAt.comp (h := fun q : ℝ => x.1 + q) r hpt hadd
            rw [mul_one] at hc; exact hc
          have hlin : HasDerivAt (fun q : ℝ => q * H (a + 1) b x) (H (a + 1) b x) r := by
            simpa using (hasDerivAt_id' r).mul_const (H (a + 1) b x)
          exact (hd.sub hlin).hasDerivWithinAt)
        (fun r hr => by
          rw [Real.norm_eq_abs]
          have hsub : δ ≤ δ₁ := (min_le_right δ₀ _).trans (min_le_left δ₁ δ₂)
          have hlt := hc1 (Metric.ball_subset_ball hsub (hmem r hr))
          rw [Real.dist_eq] at hlt
          exact le_of_lt hlt)
        (convex_uIcc 0 h.1) left_mem_uIcc right_mem_uIcc
      simp only [f₁, Real.norm_eq_abs, add_zero, zero_mul, sub_zero] at this
      have hrew : H a b (x.1 + h.1, x.2 + h.2) - H a b (x.1, x.2 + h.2) - h.1 * H (a + 1) b x =
          H a b (x.1 + h.1, x.2 + h.2) - h.1 * H (a + 1) b x - H a b (x.1, x.2 + h.2) := by ring
      rwa [hrew]
    have h2_bd : |H a b (x.1, x.2 + h.2) - H a b x - h.2 * H a (b + 1) x| ≤
        (ε / 2) * |h.2| := by
      let f₂ : ℝ → ℝ := fun r => H a b (x.1, x.2 + r) - r * H a (b + 1) x
      have hmem : ∀ r ∈ uIcc 0 h.2, (x.1, x.2 + r) ∈ Metric.ball x δ := by
        intro r hr
        have hr' : |r| ≤ |h.2| := by
          rcases le_total 0 h.2 with h0 | h0
          · rw [uIcc_of_le h0] at hr; rw [abs_of_nonneg hr.1, abs_of_nonneg h0]; exact hr.2
          · rw [uIcc_of_ge h0] at hr; rw [abs_of_nonpos hr.2, abs_of_nonpos h0]; linarith [hr.1]
        rw [Metric.mem_ball, Prod.dist_eq]
        refine max_lt (by simp [hδ]) ?_
        simp only [Real.dist_eq, add_sub_cancel_left]
        exact lt_of_le_of_lt (hr'.trans (le_max_right |h.1| |h.2|)) hh_lt
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := f₂) (f' := fun r => H a (b + 1) (x.1, x.2 + r) - H a (b + 1) x)
        (s := uIcc 0 h.2) (C := ε / 2)
        (fun r hr => by
          have hd : HasDerivAt (fun q => H a b (x.1, x.2 + q))
              (H a (b + 1) (x.1, x.2 + r)) r := by
            have hpt := hd2 a b (x.1, x.2 + r)
              (hδ₀U (Metric.ball_subset_ball (min_le_left δ₀ _) (hmem r hr)))
            have hadd : HasDerivAt (fun q : ℝ => x.2 + q) 1 r :=
              (hasDerivAt_id' r).const_add x.2
            have hc := HasDerivAt.comp (h := fun q : ℝ => x.2 + q) r hpt hadd
            rw [mul_one] at hc; exact hc
          have hlin : HasDerivAt (fun q : ℝ => q * H a (b + 1) x) (H a (b + 1) x) r := by
            simpa using (hasDerivAt_id' r).mul_const (H a (b + 1) x)
          exact (hd.sub hlin).hasDerivWithinAt)
        (fun r hr => by
          rw [Real.norm_eq_abs]
          have hsub : δ ≤ δ₂ := (min_le_right δ₀ _).trans (min_le_right δ₁ δ₂)
          have hlt := hc2 (Metric.ball_subset_ball hsub (hmem r hr))
          rw [Real.dist_eq] at hlt
          exact le_of_lt hlt)
        (convex_uIcc 0 h.2) left_mem_uIcc right_mem_uIcc
      simp only [f₂, Real.norm_eq_abs, add_zero, zero_mul, sub_zero] at this
      have hrew : H a b (x.1, x.2 + h.2) - H a b x - h.2 * H a (b + 1) x =
          H a b (x.1, x.2 + h.2) - h.2 * H a (b + 1) x - H a b x := by ring
      rwa [hrew]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      Real.norm_eq_abs]
    have hsplit : H a b (x + h) - H a b x - (H (a + 1) b x * h.1 + H a (b + 1) x * h.2) =
        (H a b (x.1 + h.1, x.2 + h.2) - H a b (x.1, x.2 + h.2) - h.1 * H (a + 1) b x) +
        (H a b (x.1, x.2 + h.2) - H a b x - h.2 * H a (b + 1) x) := by
      change H a b (x.1 + h.1, x.2 + h.2) - _ - _ = _; ring
    rw [hsplit]
    calc |(H a b (x.1 + h.1, x.2 + h.2) - H a b (x.1, x.2 + h.2) - h.1 * H (a + 1) b x) +
          (H a b (x.1, x.2 + h.2) - H a b x - h.2 * H a (b + 1) x)|
        ≤ (ε / 2) * |h.1| + (ε / 2) * |h.2| := (abs_add_le _ _).trans (add_le_add h1_bd h2_bd)
      _ ≤ (ε / 2) * ‖h‖ + (ε / 2) * ‖h‖ :=
          add_le_add
            (mul_le_mul_of_nonneg_left (le_max_left |h.1| |h.2| : |h.1| ≤ ‖h‖) (by linarith))
            (mul_le_mul_of_nonneg_left (le_max_right |h.1| |h.2| : |h.2| ≤ ‖h‖) (by linarith))
      _ = ε * ‖h‖ := by ring
  have hcd : ∀ m : ℕ, ∀ a b : ℕ, ContDiffOn ℝ m (H a b) U := by
    intro m
    induction m with
    | zero => intro a b; exact contDiffOn_zero.mpr (hcont a b)
    | succ m ih =>
      intro a b
      rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : ℕ) + 1 by norm_cast,
        contDiffOn_succ_iff_fderiv_of_isOpen hU]
      refine ⟨fun x hx => (hfderiv a b x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      have heq : Set.EqOn (fderiv ℝ (H a b))
          (fun x => (H (a + 1) b x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (H a (b + 1) x) • ContinuousLinearMap.snd ℝ ℝ ℝ) U :=
        fun x hx => (hfderiv a b x hx).fderiv
      exact (((ih (a + 1) b).smul contDiffOn_const).add
        ((ih a (b + 1)).smul contDiffOn_const)).congr heq
  exact contDiffOn_infty.mpr fun m => hcd m 0 0

private lemma mollifier_R2_conv_part1 {G₀ : ℝ × ℝ → ℝ} (hG₀_cont : Continuous G₀)
    {x₀ : ℝ × ℝ} {R₀ : ℝ}
    (hG₀_zero : ∀ z, z ∉ Metric.closedBall x₀ R₀ → G₀ z = 0)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hG₀_bd : ∀ z, |G₀ z| ≤ M₀)
    (hG₀_supp : HasCompactSupport G₀)
    {ε : ℝ} (hε : 0 < ε)
    {k₁ k₂ : ℝ → ℝ} (hk₁ : ContDiff ℝ (⊤ : ℕ∞) k₁) (hk₂ : ContDiff ℝ (⊤ : ℕ∞) k₂)
    (x : ℝ × ℝ) :
    HasDerivAt (fun s : ℝ =>
        ∫ z : ℝ × ℝ, G₀ z * (k₁ ((s - z.1) / ε) * k₂ ((x.2 - z.2) / ε)))
      (ε⁻¹ * ∫ z : ℝ × ℝ, G₀ z * (deriv k₁ ((x.1 - z.1) / ε) * k₂ ((x.2 - z.2) / ε))) x.1 := by
  have hk₁' : ContDiff ℝ (⊤ : ℕ∞) (deriv k₁) := smooth_deriv hk₁
  let rad : ℝ := (|x.1| + |x.2| + 1 + ‖x₀‖ + |R₀|) / ε
  rcases isCompact_Icc.exists_bound_of_continuousOn
    (hk₂.continuous.continuousOn (s := Icc (-rad) rad)) with ⟨A₂, hA₂⟩
  rcases isCompact_Icc.exists_bound_of_continuousOn
    (hk₁'.continuous.continuousOn (s := Icc (-rad) rad)) with ⟨B₁, hB₁⟩
  have hcont : ∀ (j₁ : ℝ → ℝ), Continuous j₁ → ∀ s : ℝ,
      Continuous (fun z : ℝ × ℝ => G₀ z * (j₁ ((s - z.1) / ε) * k₂ ((x.2 - z.2) / ε))) :=
    fun j₁ hj₁ s => hG₀_cont.mul
      ((hj₁.comp ((continuous_const.sub continuous_fst).div_const ε)).mul
        (hk₂.continuous.comp ((continuous_const.sub continuous_snd).div_const ε)))
  have hball : Metric.ball x.1 1 ∈ 𝓝 x.1 := Metric.ball_mem_nhds x.1 zero_lt_one
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s z => G₀ z * (k₁ ((s - z.1) / ε) * k₂ ((x.2 - z.2) / ε)))
    (F' := fun s z => ε⁻¹ * (G₀ z * (deriv k₁ ((s - z.1) / ε) * k₂ ((x.2 - z.2) / ε))))
    (bound := (Metric.closedBall x₀ R₀).indicator
      fun _ => ε⁻¹ * (M₀ * (max B₁ 0 * max A₂ 0)))
    hball
    (eventually_of_mem hball fun s _ => (hcont k₁ hk₁.continuous s).aestronglyMeasurable)
    ((hcont k₁ hk₁.continuous x.1).integrable_of_hasCompactSupport hG₀_supp.mul_right)
    ((hcont (deriv k₁) hk₁'.continuous x.1).const_mul ε⁻¹).aestronglyMeasurable
    (ae_of_all _ fun z s hs => by
      by_cases hz : z ∈ Metric.closedBall x₀ R₀
      · have hs' : |s - x.1| < 1 := by simpa [Real.dist_eq] using hs
        have hz' : ‖z‖ ≤ ‖x₀‖ + |R₀| := by
          have : ‖z - x₀‖ ≤ R₀ := by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hz
          linarith [norm_sub_norm_le z x₀, le_abs_self R₀]
        have hz1 : |z.1| ≤ ‖z‖ := le_max_left _ _
        have hz2 : |z.2| ≤ ‖z‖ := le_max_right _ _
        have h1m : (s - z.1) / ε ∈ Icc (-rad) rad := abs_le.mp (by
          rw [abs_div, abs_of_pos hε]
          exact div_le_div_of_nonneg_right
            (by linarith [abs_sub s z.1, abs_sub_abs_le_abs_sub s x.1, abs_nonneg x.2]) hε.le)
        have h2m : (x.2 - z.2) / ε ∈ Icc (-rad) rad := abs_le.mp (by
          rw [abs_div, abs_of_pos hε]
          exact div_le_div_of_nonneg_right
            (by linarith [abs_sub x.2 z.2, abs_nonneg x.1]) hε.le)
        have b1 : |deriv k₁ ((s - z.1) / ε)| ≤ max B₁ 0 :=
          (show |deriv k₁ _| ≤ B₁ by simpa [Real.norm_eq_abs] using hB₁ _ h1m).trans
            (le_max_left _ 0)
        have a2 : |k₂ ((x.2 - z.2) / ε)| ≤ max A₂ 0 :=
          (show |k₂ _| ≤ A₂ by simpa [Real.norm_eq_abs] using hA₂ _ h2m).trans (le_max_left _ 0)
        rw [Set.indicator_of_mem hz, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_pos (inv_pos.mpr hε)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hG₀_bd z) (mul_le_mul b1 a2 (abs_nonneg _) (le_max_right B₁ 0))
            (by positivity) hM₀) (inv_nonneg.mpr hε.le)
      · simp [Set.indicator_of_notMem hz, hG₀_zero z hz])
    ((integrableOn_const (μ := volume) (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall)
    (ae_of_all _ fun z s _ => by
      have d1 : HasDerivAt k₁ (deriv k₁ ((s - z.1) / ε)) ((s - z.1) / ε) :=
        (hk₁.differentiable (by simp)).differentiableAt.hasDerivAt
      have d2 : HasDerivAt (fun s : ℝ => (s - z.1) / ε) ε⁻¹ s := by
        simpa only [one_div] using ((hasDerivAt_id' s).sub_const z.1).div_const ε
      have dc := ((d1.comp s d2).mul_const (k₂ ((x.2 - z.2) / ε))).const_mul (G₀ z)
      exact (by ring : G₀ z * (deriv k₁ ((s - z.1) / ε) * ε⁻¹ * k₂ ((x.2 - z.2) / ε)) =
        ε⁻¹ * (G₀ z * (deriv k₁ ((s - z.1) / ε) * k₂ ((x.2 - z.2) / ε)))) ▸ dc)).2
  rwa [integral_const_mul] at hd

private lemma mollifier_R2_conv_cont {G₀ : ℝ × ℝ → ℝ} (hG₀_cont : Continuous G₀)
    {x₀ : ℝ × ℝ} {R₀ : ℝ}
    (hG₀_zero : ∀ z, z ∉ Metric.closedBall x₀ R₀ → G₀ z = 0)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hG₀_bd : ∀ z, |G₀ z| ≤ M₀)
    {ε : ℝ} (hε : 0 < ε)
    {k₁ k₂ : ℝ → ℝ} (hk₁ : Continuous k₁) (hk₂ : Continuous k₂) :
    Continuous (fun x : ℝ × ℝ =>
      ∫ z : ℝ × ℝ, G₀ z * (k₁ ((x.1 - z.1) / ε) * k₂ ((x.2 - z.2) / ε))) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let rad : ℝ := (|x.1| + |x.2| + 1 + ‖x₀‖ + |R₀|) / ε
  rcases isCompact_Icc.exists_bound_of_continuousOn
    (hk₁.continuousOn (s := Icc (-rad) rad)) with ⟨B₁, hB₁⟩
  rcases isCompact_Icc.exists_bound_of_continuousOn
    (hk₂.continuousOn (s := Icc (-rad) rad)) with ⟨B₂, hB₂⟩
  exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (bound := (Metric.closedBall x₀ R₀).indicator fun _ => M₀ * (max B₁ 0 * max B₂ 0))
    (eventually_of_mem (Metric.ball_mem_nhds x zero_lt_one) fun w _ =>
      (hG₀_cont.mul ((hk₁.comp ((continuous_const.sub continuous_fst).div_const ε)).mul
        (hk₂.comp ((continuous_const.sub continuous_snd).div_const ε)))).aestronglyMeasurable)
    (eventually_of_mem (Metric.ball_mem_nhds x zero_lt_one) fun w hw => ae_of_all _ fun z => by
      by_cases hz : z ∈ Metric.closedBall x₀ R₀
      · have hw' : ‖w - x‖ < 1 := by simpa [dist_eq_norm] using hw
        have hz' : ‖z‖ ≤ ‖x₀‖ + |R₀| := by
          have : ‖z - x₀‖ ≤ R₀ := by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hz
          linarith [norm_sub_norm_le z x₀, le_abs_self R₀]
        have hw1 : |w.1| ≤ |x.1| + 1 := by
          have : |w.1 - x.1| ≤ ‖w - x‖ := le_max_left |w.1 - x.1| |w.2 - x.2|
          linarith [abs_sub_abs_le_abs_sub w.1 x.1]
        have hw2 : |w.2| ≤ |x.2| + 1 := by
          have : |w.2 - x.2| ≤ ‖w - x‖ := le_max_right |w.1 - x.1| |w.2 - x.2|
          linarith [abs_sub_abs_le_abs_sub w.2 x.2]
        have hz1 : |z.1| ≤ ‖z‖ := le_max_left _ _
        have hz2 : |z.2| ≤ ‖z‖ := le_max_right _ _
        have h1m : (w.1 - z.1) / ε ∈ Icc (-rad) rad := abs_le.mp (by
          rw [abs_div, abs_of_pos hε]
          exact div_le_div_of_nonneg_right (by linarith [abs_sub w.1 z.1, abs_nonneg x.2]) hε.le)
        have h2m : (w.2 - z.2) / ε ∈ Icc (-rad) rad := abs_le.mp (by
          rw [abs_div, abs_of_pos hε]
          exact div_le_div_of_nonneg_right (by linarith [abs_sub w.2 z.2, abs_nonneg x.1]) hε.le)
        have c1 : |k₁ ((w.1 - z.1) / ε)| ≤ max B₁ 0 :=
          (show |k₁ _| ≤ B₁ by simpa [Real.norm_eq_abs] using hB₁ _ h1m).trans (le_max_left _ 0)
        have c2 : |k₂ ((w.2 - z.2) / ε)| ≤ max B₂ 0 :=
          (show |k₂ _| ≤ B₂ by simpa [Real.norm_eq_abs] using hB₂ _ h2m).trans (le_max_left _ 0)
        rw [Set.indicator_of_mem hz, Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul (hG₀_bd z) (mul_le_mul c1 c2 (abs_nonneg _) (le_max_right B₁ 0))
          (by positivity) hM₀
      · simp [Set.indicator_of_notMem hz, hG₀_zero z hz])
    ((integrableOn_const (μ := volume) (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall)
    (ae_of_all _ fun z =>
      (continuousAt_const.mul
        (((hk₁.comp ((continuous_fst.sub continuous_const).div_const ε)).mul
          (hk₂.comp ((continuous_snd.sub continuous_const).div_const ε))).continuousAt)).tendsto)

private lemma mollifier_R2_conv {G₀ : ℝ × ℝ → ℝ} (hG₀_cont : Continuous G₀)
    {x₀ : ℝ × ℝ} {R₀ : ℝ}
    (hG₀_zero : ∀ z, z ∉ Metric.closedBall x₀ R₀ → G₀ z = 0)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hG₀_bd : ∀ z, |G₀ z| ≤ M₀)
    (hG₀_supp : HasCompactSupport G₀)
    {ε : ℝ} (hε : 0 < ε)
    {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁ : ContDiff ℝ (⊤ : ℕ∞) ψ₁) (hψ₂ : ContDiff ℝ (⊤ : ℕ∞) ψ₂) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ =>
      ∫ z : ℝ × ℝ, G₀ z * (ψ₁ ((x.1 - z.1) / ε) * ψ₂ ((x.2 - z.2) / ε))) := by
  let H : ℕ → ℕ → ℝ × ℝ → ℝ := fun a b x =>
    (ε⁻¹) ^ (a + b) * ∫ z : ℝ × ℝ,
      G₀ z * (iteratedDeriv a ψ₁ ((x.1 - z.1) / ε) * iteratedDeriv b ψ₂ ((x.2 - z.2) / ε))
  have hsm := contDiffOn_of_all_mixedPart (U := univ) isOpen_univ (H := H)
    (fun a b => (continuous_const.mul
      (mollifier_R2_conv_cont hG₀_cont hG₀_zero hM₀ hG₀_bd hε
        (smooth_iteratedDeriv hψ₁ a).continuous
        (smooth_iteratedDeriv hψ₂ b).continuous)).continuousOn)
    (fun a b x _ => by
      have hd := (mollifier_R2_conv_part1 hG₀_cont hG₀_zero hM₀ hG₀_bd hG₀_supp hε
        (smooth_iteratedDeriv hψ₁ a) (smooth_iteratedDeriv hψ₂ b) x).const_mul ((ε⁻¹) ^ (a + b))
      simp only [H, iteratedDeriv_succ, show a + 1 + b = (a + b) + 1 by omega, pow_succ]
      exact (by ring : (ε⁻¹) ^ (a + b) * (ε⁻¹ * ∫ z : ℝ × ℝ, G₀ z *
        (deriv (iteratedDeriv a ψ₁) ((x.1 - z.1) / ε) * iteratedDeriv b ψ₂ ((x.2 - z.2) / ε))) =
        (ε⁻¹) ^ (a + b) * ε⁻¹ * ∫ z : ℝ × ℝ, G₀ z *
        (deriv (iteratedDeriv a ψ₁) ((x.1 - z.1) / ε) *
          iteratedDeriv b ψ₂ ((x.2 - z.2) / ε))) ▸ hd)
    (fun a b x _ => by
      let Gswap : ℝ × ℝ → ℝ := fun z => G₀ (z.2, z.1)
      have hGs_cont : Continuous Gswap := hG₀_cont.comp (continuous_snd.prodMk continuous_fst)
      have hGs_zero : ∀ z, z ∉ Metric.closedBall (x₀.2, x₀.1) R₀ → Gswap z = 0 := fun z hz =>
        hG₀_zero (z.2, z.1) fun h => hz (by
          simpa only [Metric.mem_closedBall, Prod.dist_eq, max_comm] using h)
      have hGs_supp : HasCompactSupport Gswap :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (x₀.2, x₀.1) R₀)
          fun z hz => by by_contra h; exact hz (hGs_zero z h)
      have hswap_eq : ∀ (j₂ : ℝ → ℝ) (s : ℝ),
          (∫ z : ℝ × ℝ, Gswap z * (j₂ ((s - z.1) / ε) * iteratedDeriv a ψ₁ ((x.1 - z.2) / ε))) =
          ∫ z : ℝ × ℝ, G₀ z * (iteratedDeriv a ψ₁ ((x.1 - z.1) / ε) * j₂ ((s - z.2) / ε)) := by
        intro j₂ s
        have he : (∫ z : ℝ × ℝ, G₀ (z.2, z.1) *
              (iteratedDeriv a ψ₁ ((x.1 - z.2) / ε) * j₂ ((s - z.1) / ε))
              ∂(volume.prod volume)) =
            ∫ z : ℝ × ℝ, G₀ z * (iteratedDeriv a ψ₁ ((x.1 - z.1) / ε) * j₂ ((s - z.2) / ε))
              ∂(volume.prod volume) :=
          MeasureTheory.integral_prod_swap
            (fun z : ℝ × ℝ => G₀ z * (iteratedDeriv a ψ₁ ((x.1 - z.1) / ε) * j₂ ((s - z.2) / ε)))
        exact (show _ = _ from by congr 1; funext z; dsimp only [Gswap]; ring).trans he
      have hd := (mollifier_R2_conv_part1 hGs_cont hGs_zero hM₀ (fun z => hG₀_bd (z.2, z.1))
        hGs_supp hε (smooth_iteratedDeriv hψ₂ b) (smooth_iteratedDeriv hψ₁ a)
        (x.2, x.1)).const_mul ((ε⁻¹) ^ (a + b))
      simp_rw [hswap_eq] at hd
      simp only [H, iteratedDeriv_succ, show a + (b + 1) = (a + b) + 1 by omega, pow_succ]
      exact (by ring : (ε⁻¹) ^ (a + b) * (ε⁻¹ * ∫ z : ℝ × ℝ, G₀ z *
        (iteratedDeriv a ψ₁ ((x.1 - z.1) / ε) * deriv (iteratedDeriv b ψ₂) ((x.2 - z.2) / ε))) =
        (ε⁻¹) ^ (a + b) * ε⁻¹ * ∫ z : ℝ × ℝ, G₀ z *
        (iteratedDeriv a ψ₁ ((x.1 - z.1) / ε) *
          deriv (iteratedDeriv b ψ₂) ((x.2 - z.2) / ε))) ▸ hd)
  have hH00 : H 0 0 = fun x =>
      ∫ z : ℝ × ℝ, G₀ z * (ψ₁ ((x.1 - z.1) / ε) * ψ₂ ((x.2 - z.2) / ε)) := by
    funext x; simp [H]
  rw [hH00] at hsm
  exact contDiffOn_univ.mp hsm

private lemma mollifier_R2_smooth {G₀ : ℝ × ℝ → ℝ} (hG₀_cont : Continuous G₀)
    {x₀ : ℝ × ℝ} {R₀ : ℝ}
    (hG₀_zero : ∀ z, z ∉ Metric.closedBall x₀ R₀ → G₀ z = 0)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hG₀_bd : ∀ z, |G₀ z| ≤ M₀)
    {ψ₁ : ℝ → ℝ} (hψ₁ : ContDiff ℝ (⊤ : ℕ∞) ψ₁)
    (hψ₁_int : Integrable ψ₁ volume)
    {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ => ∫ y : ℝ × ℝ, G₀ (x - ε • y) * (ψ₁ y.1 * ψ₁ y.2)) := by
  have hG₀_supp : HasCompactSupport G₀ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ R₀) fun z hz => by
      by_contra hnot; exact hz (hG₀_zero z hnot)
  have h1d : ∀ (a : ℝ) (f : ℝ → ℝ),
      (∫ s : ℝ, f (a - ε * s) * ψ₁ s) = ε⁻¹ * ∫ u : ℝ, f u * ψ₁ ((a - u) / ε) := by
    intro a f
    have hsub := MeasureTheory.Measure.integral_comp_mul_left
      (fun u => f (a - u) * ψ₁ (u / ε)) ε
    have hneg := MeasureTheory.integral_sub_left_eq_self
      (fun u => f u * ψ₁ ((a - u) / ε)) volume a
    rw [abs_inv, abs_of_pos hε, smul_eq_mul] at hsub
    calc (∫ s : ℝ, f (a - ε * s) * ψ₁ s)
        = ∫ s : ℝ, f (a - ε * s) * ψ₁ (ε * s / ε) := by
          congr 1; funext s; rw [mul_div_cancel_left₀ s hε.ne']
      _ = ε⁻¹ * ∫ u : ℝ, f (a - u) * ψ₁ (u / ε) := hsub
      _ = ε⁻¹ * ∫ u : ℝ, f u * ψ₁ ((a - u) / ε) := by
          congr 1; rw [← hneg]; congr 1; funext u; congr 3; ring
  have hchg : (fun x : ℝ × ℝ => ∫ y : ℝ × ℝ, G₀ (x - ε • y) * (ψ₁ y.1 * ψ₁ y.2)) =
      fun x => (ε⁻¹ * ε⁻¹) *
        ∫ z : ℝ × ℝ, G₀ z * (ψ₁ ((x.1 - z.1) / ε) * ψ₁ ((x.2 - z.2) / ε)) := by
    funext x
    have hiL : Integrable (fun y : ℝ × ℝ => G₀ (x - ε • y) * (ψ₁ y.1 * ψ₁ y.2))
        (volume.prod volume) := by
      have hp : Integrable (fun y : ℝ × ℝ => ψ₁ y.1 * ψ₁ y.2) (volume.prod volume) :=
        hψ₁_int.mul_prod hψ₁_int
      have hgc : Continuous (fun y : ℝ × ℝ => G₀ (x - ε • y)) :=
        hG₀_cont.comp (continuous_const.sub (continuous_id'.const_smul ε))
      exact hp.bdd_mul hgc.aestronglyMeasurable
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hG₀_bd _)
    have hiR : Integrable
        (fun z : ℝ × ℝ => G₀ z * (ψ₁ ((x.1 - z.1) / ε) * ψ₁ ((x.2 - z.2) / ε)))
        (volume.prod volume) :=
      (hG₀_cont.mul ((hψ₁.continuous.comp ((continuous_const.sub continuous_fst).div_const ε)).mul
        (hψ₁.continuous.comp
          ((continuous_const.sub continuous_snd).div_const ε)))).integrable_of_hasCompactSupport
        hG₀_supp.mul_right
    change (∫ y : ℝ × ℝ, G₀ (x - ε • y) * (ψ₁ y.1 * ψ₁ y.2) ∂(volume.prod volume)) =
      ε⁻¹ * ε⁻¹ * ∫ z : ℝ × ℝ,
        G₀ z * (ψ₁ ((x.1 - z.1) / ε) * ψ₁ ((x.2 - z.2) / ε)) ∂(volume.prod volume)
    rw [MeasureTheory.integral_prod _ hiL, MeasureTheory.integral_prod _ hiR]
    have hinner : ∀ y1 : ℝ,
        (∫ y2 : ℝ, G₀ (x.1 - ε * y1, x.2 - ε * y2) * (ψ₁ y1 * ψ₁ y2)) =
          ε⁻¹ * ((∫ z2 : ℝ, G₀ (x.1 - ε * y1, z2) * ψ₁ ((x.2 - z2) / ε)) * ψ₁ y1) := by
      intro y1
      have hp : (fun y2 => G₀ (x.1 - ε * y1, x.2 - ε * y2) * (ψ₁ y1 * ψ₁ y2)) =
          fun y2 => ψ₁ y1 * (G₀ (x.1 - ε * y1, x.2 - ε * y2) * ψ₁ y2) := by funext y2; ring
      rw [hp, integral_const_mul, h1d x.2 (fun u => G₀ (x.1 - ε * y1, u))]; ring
    have hlhs : (∫ y1 : ℝ, ∫ y2 : ℝ, G₀ (x - ε • (y1, y2)) * (ψ₁ (y1, y2).1 * ψ₁ (y1, y2).2)) =
        ∫ y1 : ℝ, ∫ y2 : ℝ, G₀ (x.1 - ε * y1, x.2 - ε * y2) * (ψ₁ y1 * ψ₁ y2) := rfl
    rw [hlhs]; simp_rw [hinner]
    rw [integral_const_mul, h1d x.1 (fun u => ∫ z2 : ℝ, G₀ (u, z2) * ψ₁ ((x.2 - z2) / ε))]
    rw [← mul_assoc]
    congr 1; congr 1; funext z1
    rw [← integral_mul_const]
    congr 1; funext z2; ring
  rw [hchg]
  exact contDiff_const.mul (mollifier_R2_conv hG₀_cont hG₀_zero hM₀ hG₀_bd hG₀_supp hε hψ₁ hψ₁)

private lemma mollifier_R2_trunc_meas {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f W)
    {ψ : ℝ × ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_zero : ∀ z : ℝ × ℝ, (1 / 2 : ℝ) < ‖z‖ → ψ z = 0)
    (hψ_supp : ∀ y : ℝ × ℝ, 1 ≤ ‖y‖ → ψ y = 0)
    {z₀ : ℝ × ℝ} {ε : ℝ} (hmem : ∀ y : ℝ × ℝ, ‖y‖ < 1 → z₀ - ε • y ∈ W) :
    AEStronglyMeasurable (fun y : ℝ × ℝ => f (z₀ - ε • y) * ψ y) volume := by
  have hcont : Continuous (fun y : ℝ × ℝ => if ‖y‖ < 1 then f (z₀ - ε • y) * ψ y else 0) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    by_cases hy : ‖y‖ < 1
    · have hev : (fun z : ℝ × ℝ => if ‖z‖ < 1 then f (z₀ - ε • z) * ψ z else 0) =ᶠ[𝓝 y]
          fun z => f (z₀ - ε • z) * ψ z :=
        eventually_of_mem (Metric.isOpen_ball.mem_nhds
          (show y ∈ Metric.ball (0 : ℝ × ℝ) 1 by simpa using hy))
          fun z hz => if_pos (by simpa using hz)
      have hlin_c : Continuous (fun z : ℝ × ℝ => z₀ - ε • z) :=
        continuous_const.sub (continuous_id'.const_smul ε)
      have hc1 : ContinuousAt (fun z : ℝ × ℝ => f (z₀ - ε • z)) y :=
        ContinuousAt.comp (hf.continuousAt (hW.mem_nhds (hmem y hy))) hlin_c.continuousAt
      exact (hc1.mul hψ_cont.continuousAt).congr hev.symm
    · have hev0 : (fun z : ℝ × ℝ => if ‖z‖ < 1 then f (z₀ - ε • z) * ψ z else 0) =ᶠ[𝓝 y]
          fun _ => 0 :=
        Metric.eventually_nhds_iff.mpr ⟨1 / 8, by norm_num, fun z hz => by
          have hz' : ‖z - y‖ < 1 / 8 := by simpa [dist_eq_norm] using hz
          have hzn : (1 / 2 : ℝ) < ‖z‖ := by
            linarith [not_lt.mp hy, norm_sub_norm_le y z, norm_sub_rev z y]
          dsimp only; rw [hψ_zero z hzn, mul_zero]; split_ifs <;> rfl⟩
      exact continuousAt_const.congr hev0.symm
  refine hcont.aestronglyMeasurable.congr (ae_of_all _ fun y => ?_)
  dsimp only
  by_cases hy : ‖y‖ < 1
  · rw [if_pos hy]
  · rw [if_neg hy, hψ_supp y (le_of_not_gt hy), mul_zero]

private lemma hasDerivAt_of_eq_integral {f g : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hg : ContinuousOn g (Metric.ball 0 r))
    (heq : ∀ h : ℝ, |h| < r → f h - f 0 = ∫ τ in (0 : ℝ)..h, g τ) :
    HasDerivAt f (g 0) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  rcases Metric.continuousAt_iff.mp (hg.continuousAt (Metric.ball_mem_nhds 0 hr)) ε hε with
    ⟨δ, hδ, hδg⟩
  refine Metric.eventually_nhds_iff.mpr ⟨min r δ, lt_min hr hδ, fun h hh => ?_⟩
  have hh_lt : |h| < min r δ := by simpa [Real.dist_eq] using hh
  have hhr : |h| < r := lt_of_lt_of_le hh_lt (min_le_left r δ)
  have hhδ : |h| < δ := lt_of_lt_of_le hh_lt (min_le_right r δ)
  have hint : IntervalIntegrable g volume 0 h :=
    (hg.mono fun τ hτ => by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      rcases le_total 0 h with h0 | h0
      · rw [uIcc_of_le h0] at hτ; rw [abs_of_nonneg hτ.1]; rw [abs_of_nonneg h0] at hhr
        linarith [hτ.2]
      · rw [uIcc_of_ge h0] at hτ; rw [abs_of_nonpos hτ.2]; rw [abs_of_nonpos h0] at hhr
        linarith [hτ.1]).intervalIntegrable
  have hsub : f (0 + h) - f 0 - h • g 0 = ∫ τ in (0 : ℝ)..h, (g τ - g 0) := by
    rw [zero_add, heq h hhr, smul_eq_mul,
      intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  simp only [hsub, Real.norm_eq_abs]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h)
    (f := fun τ => g τ - g 0) (C := ε) fun τ hτ => by
      have hτδ : τ ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        rcases le_total 0 h with h0 | h0
        · rw [uIoc_of_le h0] at hτ; rw [abs_of_pos hτ.1]; rw [abs_of_nonneg h0] at hhδ
          linarith [hτ.2]
        · rw [uIoc_of_ge h0] at hτ; rw [abs_of_nonpos hτ.2]; rw [abs_of_nonpos h0] at hhδ
          linarith [hτ.1]
      rw [Real.norm_eq_abs]
      exact (show |g τ - g 0| < ε by simpa [Real.dist_eq] using hδg hτδ).le
  simpa only [Real.norm_eq_abs, sub_zero] using hbd

theorem boman_R2 {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {G : ℝ × ℝ → ℝ} (hG : IsCSmoothMap W G) : ContDiffOn ℝ (⊤ : ℕ∞) G W := by
  -- Use fixed linear combinations from Vandermonde inversion for all mixed partials
  let Vmat : ∀ p : ℕ, Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
    fun p => Matrix.vandermonde fun j : Fin (p + 1) => (j.1 : ℝ)
  have hV_unit : ∀ p : ℕ, IsUnit (Vmat p).det := fun p => by
    rw [isUnit_iff_ne_zero, ne_eq, Matrix.det_vandermonde_eq_zero_iff]
    intro hex
    rcases hex with ⟨i, j, hij, hne⟩
    exact hne (Fin.ext (Nat.cast_injective hij))
  let H : ℕ → ℕ → ℝ × ℝ → ℝ := fun a b x =>
    if ha : a ≤ a + b then
      ((a + b).choose a : ℝ)⁻¹ *
        ∑ j : Fin (a + b + 1),
          (Vmat (a + b))⁻¹ ⟨a, Nat.lt_succ_of_le ha⟩ j *
            iterDirDeriv ((j.1 : ℝ), 1) (a + b) G x
    else 0
  have hH_eq : ∀ a b x, H a b x =
      ((a + b).choose a : ℝ)⁻¹ *
        ∑ j : Fin (a + b + 1),
          (Vmat (a + b))⁻¹ ⟨a, by omega⟩ j *
            iterDirDeriv ((j.1 : ℝ), 1) (a + b) G x := fun a b x => dif_pos (Nat.le_add_right a b)
  have hH0 : H 0 0 = G := by
    ext x
    rw [hH_eq 0 0 x]
    have hV0 : Vmat 0 = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [Vmat, Matrix.vandermonde]
    simp [hV0, Matrix.one_apply, iterDirDeriv, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl]
  have hH_smooth : ∀ (g : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) g → ∀ a b x,
      mixedPart a b g x = ((a + b).choose a : ℝ)⁻¹ *
        ∑ j : Fin (a + b + 1),
          (Vmat (a + b))⁻¹ ⟨a, by omega⟩ j *
            iterDirDeriv ((j.1 : ℝ), 1) (a + b) g x := by
    intro g hg a b x
    set p := a + b
    let w : Fin (p + 1) → ℝ := fun i => (p.choose i.1 : ℝ) * mixedPart i.1 (p - i.1) g x
    let u : Fin (p + 1) → ℝ := fun j => iterDirDeriv ((j.1 : ℝ), 1) p g x
    have hVw : (Vmat p).mulVec w = u := by
      ext j
      simp only [u, w, Vmat, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
      rw [iterDirDeriv_binomial hg ((j.1 : ℝ), 1) p x, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [one_pow, mul_one]; ring
    have hw : w = (Vmat p)⁻¹.mulVec u := by
      rw [← hVw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hV_unit p), Matrix.one_mulVec]
    have hwa := congrFun hw ⟨a, by omega⟩
    simp only [w, u, Matrix.mulVec, dotProduct] at hwa
    have hch : (p.choose a : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hsub : p - a = b := by omega
    rw [hsub] at hwa
    exact (eq_inv_mul_iff_mul_eq₀ hch).mpr hwa
  have hH_cont : ∀ a b, ContinuousOn (H a b) W := by
    intro a b
    rw [show H a b = _ from funext (hH_eq a b)]
    exact continuousOn_const.mul (continuousOn_finsetSum _ fun j _ =>
      continuousOn_const.mul (iterDirDeriv_continuousOn hW hG (a + b) ((j.1 : ℝ), 1)))
  -- Localize to any ball B(x₀, r) with closedBall x₀ (3r) ⊆ W and mollify
  rw [← hH0]
  have hboth : ∀ a b, ∀ x₀ ∈ W,
      HasDerivAt (fun s => H a b (s, x₀.2)) (H (a + 1) b x₀) x₀.1 ∧
      HasDerivAt (fun s => H a b (x₀.1, s)) (H a (b + 1) x₀) x₀.2 := by
    intro a b x₀ hx₀
    rcases Metric.isOpen_iff.mp hW x₀ hx₀ with ⟨R, hR, hRW⟩
    let r : ℝ := R / 4
    have hr : 0 < r := by positivity
    have h3r : Metric.closedBall x₀ (3 * r) ⊆ W :=
      (Metric.closedBall_subset_ball (by simp only [r]; linarith)).trans hRW
    -- Smooth compactly supported normalized 1D bump giving a product 2D mollifier
    let b₁ : ContDiffBump (0 : ℝ) :=
      { rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
    have hI_pos : 0 < ∫ s : ℝ, b₁ s := by
      have hint : Integrable (b₁ : ℝ → ℝ) volume :=
        b₁.continuous.integrable_of_hasCompactSupport b₁.hasCompactSupport
      have hpos : 0 < b₁ (0 : ℝ) := by
        rw [b₁.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))]; norm_num
      exact (integral_pos_iff_support_of_nonneg (fun _ => b₁.nonneg) hint).mpr (by
        have hsub : Metric.ball (0 : ℝ) (1 / 4) ⊆ Function.support b₁ := fun s hs => by
          rw [Function.mem_support, b₁.one_of_mem_closedBall (Metric.ball_subset_closedBall hs)]
          exact one_ne_zero
        exact lt_of_lt_of_le (Metric.measure_ball_pos volume 0 (by norm_num)) (measure_mono hsub))
    let c₀ : ℝ := (∫ s : ℝ, b₁ s)⁻¹
    let ψ₁ : ℝ → ℝ := fun s => c₀ * b₁ s
    let ψ : ℝ × ℝ → ℝ := fun y => ψ₁ y.1 * ψ₁ y.2
    have hψ_nonneg : ∀ y, 0 ≤ ψ y := fun y =>
      mul_nonneg (mul_nonneg (inv_nonneg.mpr hI_pos.le) b₁.nonneg)
        (mul_nonneg (inv_nonneg.mpr hI_pos.le) b₁.nonneg)
    have hψ_supp : ∀ y, 1 ≤ ‖y‖ → ψ y = 0 := by
      intro y hy
      rcases le_or_gt (1 / 2) |y.1| with h1 | h1
      · have : b₁ y.1 = 0 := b₁.zero_of_le_dist
          (by change dist y.1 0 ≥ 1 / 2; simpa [Real.dist_eq] using h1)
        simp [ψ, ψ₁, this]
      · have h2 : (1 / 2 : ℝ) ≤ |y.2| := by
          have : 1 ≤ max |y.1| |y.2| := hy
          rcases max_choice |y.1| |y.2| with hm | hm <;> linarith
        have : b₁ y.2 = 0 := b₁.zero_of_le_dist
          (by change dist y.2 0 ≥ 1 / 2; simpa [Real.dist_eq] using h2)
        simp [ψ, ψ₁, this]
    have hψ₁_int : Integrable ψ₁ volume :=
      (contDiff_const.mul (b₁.contDiff (n := (⊤ : ℕ∞)))).continuous.integrable_of_hasCompactSupport
        (b₁.hasCompactSupport.mul_left)
    have hψ_int1 : ∫ y : ℝ × ℝ, ψ y = 1 := by
      have hpm : (∫ y : ℝ × ℝ, ψ₁ y.1 * ψ₁ y.2 ∂(volume.prod volume)) =
          (∫ s : ℝ, ψ₁ s) * (∫ s : ℝ, ψ₁ s) :=
        MeasureTheory.integral_prod_mul ψ₁ ψ₁
      have h1 : ∫ s : ℝ, ψ₁ s = 1 := by
        simp only [ψ₁, integral_const_mul, c₀, inv_mul_cancel₀ hI_pos.ne']
      change (∫ y : ℝ × ℝ, ψ₁ y.1 * ψ₁ y.2 ∂(volume.prod volume)) = 1
      rw [hpm, h1, one_mul]
    have hψ_int : Integrable ψ volume := hψ₁_int.mul_prod hψ₁_int
    have hψ₁_cont : Continuous ψ₁ := (contDiff_const.mul (b₁.contDiff (n := (⊤ : ℕ∞)))).continuous
    have hψ_cont : Continuous ψ :=
      (hψ₁_cont.comp continuous_fst).mul (hψ₁_cont.comp continuous_snd)
    have hψ_zero : ∀ z : ℝ × ℝ, (1 / 2 : ℝ) < ‖z‖ → ψ z = 0 := fun z hzn => by
      have hzmax : (1 / 2 : ℝ) < max |z.1| |z.2| := by
        simpa only [Prod.norm_def, Real.norm_eq_abs] using hzn
      rcases max_choice |z.1| |z.2| with hm | hm
      · rw [hm] at hzmax
        have : b₁ z.1 = 0 := b₁.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hzmax.le)
        simp [ψ, ψ₁, this]
      · rw [hm] at hzmax
        have : b₁ z.2 = 0 := b₁.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hzmax.le)
        simp [ψ, ψ₁, this]
    -- Cleaner cutoff with rOut = (11/4) * r < 3 * r!
    let bcut : ContDiffBump x₀ :=
      { rIn := (5 / 2) * r, rOut := (11 / 4) * r,
        rIn_pos := by positivity, rIn_lt_rOut := by linarith }
    let G₀ : ℝ × ℝ → ℝ := fun z => if z ∈ Metric.ball x₀ (3 * r) then bcut z * G z else 0
    have hG₀_cont : Continuous G₀ := by
      refine continuous_iff_continuousAt.mpr fun z => ?_
      by_cases hz : z ∈ Metric.ball x₀ (3 * r)
      · have hcont : ContinuousOn (fun w => bcut w * G w) W :=
          bcut.continuous.continuousOn.mul (hH0 ▸ hH_cont 0 0)
        have hev : G₀ =ᶠ[𝓝 z] fun w => bcut w * G w :=
          eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw => if_pos hw
        exact (hcont.continuousAt (hW.mem_nhds (h3r (Metric.ball_subset_closedBall hz)))).congr
          hev.symm
      · have hge : 3 * r ≤ dist z x₀ := le_of_not_gt hz
        have hev : G₀ =ᶠ[𝓝 z] 0 :=
          Metric.eventually_nhds_iff.mpr ⟨r / 4, by positivity, fun w hw => by
            have hdw : (11 / 4) * r ≤ dist w x₀ := by
              have htri := dist_triangle z w x₀
              rw [dist_comm z w] at htri
              have hw' : dist w z < r / 4 := hw
              linarith
            have hb0 : bcut w = 0 := bcut.zero_of_le_dist hdw
            simp [G₀, hb0]⟩
        exact continuousAt_const.congr hev.symm
    have hG₀_eq : ∀ z ∈ Metric.closedBall x₀ ((5 / 2) * r), G₀ z = G z := by
      intro z hz
      have hball : z ∈ Metric.ball x₀ (3 * r) :=
        Metric.closedBall_subset_ball (by linarith) hz
      rw [show G₀ z = bcut z * G z from if_pos hball, bcut.one_of_mem_closedBall hz, one_mul]
    rcases isCompact_closedBall x₀ (3 * r) |>.exists_bound_of_continuousOn hG₀_cont.continuousOn
      with ⟨MG, hMG⟩
    have hG₀_bd : ∀ z, |G₀ z| ≤ max MG 0 := fun z => by
      by_cases hz : z ∈ Metric.closedBall x₀ (3 * r)
      · exact (show |G₀ z| ≤ MG by simpa [Real.norm_eq_abs] using hMG z hz).trans
          (le_max_left MG 0)
      · have : G₀ z = 0 := if_neg fun hb => hz (Metric.ball_subset_closedBall hb)
        rw [this, abs_zero]; exact le_max_right MG 0
    -- Mollified function Gε x = ∫ y, G₀ (x - ε • y) * ψ y
    let Gε : ℝ → ℝ × ℝ → ℝ := fun ε x => ∫ y : ℝ × ℝ, G₀ (x - ε • y) * ψ y
    have hGε_smooth : ∀ ε : ℝ, 0 < ε → ContDiff ℝ (⊤ : ℕ∞) (Gε ε) := fun ε hε =>
      mollifier_R2_smooth hG₀_cont
        (fun z hz => if_neg fun hb => hz (Metric.ball_subset_closedBall hb))
        (le_max_right MG 0) hG₀_bd (contDiff_const.mul (b₁.contDiff (n := (⊤ : ℕ∞))))
        hψ₁_int hε
    have hGε_dir : ∀ (v : ℝ × ℝ) (p : ℕ) (ε : ℝ), 0 < ε → ε < r / 2 →
        ∀ x ∈ Metric.closedBall x₀ r,
        iterDirDeriv v p (Gε ε) x = ∫ y : ℝ × ℝ, iterDirDeriv v p G (x - ε • y) * ψ y := by
      intro v p ε hε hεr x hx
      have hsub : ∀ q : ℕ, ∀ δ₁ : ℝ, 0 < δ₁ → δ₁ * (‖v‖ + 1) ≤ r / 2 →
          ∀ t ∈ Metric.ball (0 : ℝ) δ₁,
          iteratedDeriv q (fun s => Gε ε (x + s • v)) t =
            ∫ y : ℝ × ℝ, iterDirDeriv v q G (x + t • v - ε • y) * ψ y := by
        intro q
        induction q with
        | zero =>
          intro δ₁ _ hδ₁ t ht
          simp only [iteratedDeriv_zero, iterDirDeriv, Gε]
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          by_cases hy : ‖y‖ < 1
          · have hmem : x + t • v - ε • y ∈ Metric.closedBall x₀ ((5 / 2) * r) := by
              rw [Metric.mem_closedBall, dist_eq_norm]
              have hx' : ‖x - x₀‖ ≤ r := by simpa [dist_eq_norm] using hx
              have ht' : |t| * ‖v‖ ≤ r / 2 := by
                have : |t| < δ₁ := by simpa [Real.dist_eq] using ht
                calc |t| * ‖v‖ ≤ δ₁ * (‖v‖ + 1) :=
                      mul_le_mul this.le (by linarith) (norm_nonneg v) (by linarith)
                  _ ≤ r / 2 := hδ₁
              have hεy : ‖ε • y‖ ≤ r / 2 := by
                rw [norm_smul, Real.norm_of_nonneg hε.le]
                calc ε * ‖y‖ ≤ (r / 2) * 1 := mul_le_mul hεr.le hy.le (norm_nonneg y) (by linarith)
                  _ = r / 2 := mul_one _
              calc ‖x + t • v - ε • y - x₀‖ = ‖(x - x₀) + t • v - ε • y‖ := by congr 1; abel
                _ ≤ ‖(x - x₀) + t • v‖ + ‖ε • y‖ := norm_sub_le _ _
                _ ≤ ‖x - x₀‖ + ‖t • v‖ + ‖ε • y‖ := by linarith [norm_add_le (x - x₀) (t • v)]
                _ = ‖x - x₀‖ + |t| * ‖v‖ + ‖ε • y‖ := by rw [norm_smul, Real.norm_eq_abs]
                _ ≤ (5 / 2) * r := by linarith
            dsimp only; rw [hG₀_eq _ hmem, zero_smul, add_zero]
          · simp [hψ_supp y (le_of_not_gt hy)]
        | succ q ihq =>
          intro δ₁ hδ₁p hδ₁ t ht
          rw [iteratedDeriv_succ]
          have hev : iteratedDeriv q (fun s => Gε ε (x + s • v)) =ᶠ[𝓝 t]
              fun s => ∫ y : ℝ × ℝ, iterDirDeriv v q G (x + s • v - ε • y) * ψ y :=
            eventually_of_mem (Metric.isOpen_ball.mem_nhds ht) (ihq δ₁ hδ₁p hδ₁)
          rw [hev.deriv_eq]
          rcases isCompact_closedBall x₀ ((5 / 2) * r) |>.exists_bound_of_continuousOn
            ((iterDirDeriv_continuousOn hW hG (q + 1) v).mono
              ((Metric.closedBall_subset_closedBall (by linarith)).trans h3r)) with ⟨Mq, hMq⟩
          rcases isCompact_closedBall x₀ ((5 / 2) * r) |>.exists_bound_of_continuousOn
            ((iterDirDeriv_continuousOn hW hG q v).mono
              ((Metric.closedBall_subset_closedBall (by linarith)).trans h3r)) with ⟨Mq0, hMq0⟩
          have hball : Metric.ball t (δ₁ - |t|) ∈ 𝓝 t :=
            Metric.ball_mem_nhds t (by linarith [show |t| < δ₁ by simpa [Real.dist_eq] using ht])
          have hmem_of : ∀ s ∈ Metric.ball t (δ₁ - |t|), ∀ y : ℝ × ℝ, ‖y‖ < 1 →
              x + s • v - ε • y ∈ Metric.closedBall x₀ ((5 / 2) * r) := by
            intro s hs y hy
            have hs' : |s| < δ₁ := by
              have : |s - t| < δ₁ - |t| := by simpa [Real.dist_eq] using hs
              linarith [abs_sub_abs_le_abs_sub s t]
            rw [Metric.mem_closedBall, dist_eq_norm]
            have hx' : ‖x - x₀‖ ≤ r := by simpa [dist_eq_norm] using hx
            have htv : |s| * ‖v‖ ≤ r / 2 :=
              (mul_le_mul hs'.le (by linarith) (norm_nonneg v) hδ₁p.le).trans hδ₁
            have hεy : ‖ε • y‖ ≤ r / 2 := by
              rw [norm_smul, Real.norm_of_nonneg hε.le]
              calc ε * ‖y‖ ≤ (r / 2) * 1 := mul_le_mul hεr.le hy.le (norm_nonneg y) (by linarith)
                _ = r / 2 := mul_one _
            calc ‖x + s • v - ε • y - x₀‖ = ‖(x - x₀) + s • v - ε • y‖ := by congr 1; abel
              _ ≤ ‖x - x₀‖ + ‖s • v‖ + ‖ε • y‖ := by
                linarith [norm_sub_le ((x - x₀) + s • v) (ε • y), norm_add_le (x - x₀) (s • v)]
              _ = ‖x - x₀‖ + |s| * ‖v‖ + ‖ε • y‖ := by rw [norm_smul, Real.norm_eq_abs]
              _ ≤ (5 / 2) * r := by linarith
          have hmeas : ∀ (m : ℕ) (s : ℝ), s ∈ Metric.ball t (δ₁ - |t|) →
              AEStronglyMeasurable
                (fun y => iterDirDeriv v m G (x + s • v - ε • y) * ψ y) volume := fun m s hs =>
            mollifier_R2_trunc_meas hW (iterDirDeriv_continuousOn hW hG m v) hψ_cont hψ_zero
              hψ_supp fun y hy =>
                h3r (Metric.closedBall_subset_closedBall (by linarith) (hmem_of s hs y hy))
          exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
            (F := fun s y => iterDirDeriv v q G (x + s • v - ε • y) * ψ y)
            (F' := fun s y => iterDirDeriv v (q + 1) G (x + s • v - ε • y) * ψ y)
            (bound := fun y => max Mq 0 * ψ y) hball
            (eventually_of_mem hball (hmeas q))
            ((hψ_int.const_mul (max Mq0 0)).mono'
              (hmeas q t (Metric.mem_ball_self (by
                linarith [show |t| < δ₁ by simpa [Real.dist_eq] using ht])))
              (ae_of_all _ fun y => by
                by_cases hy : ‖y‖ < 1
                · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ_nonneg y)]
                  have htmem : t ∈ Metric.ball t (δ₁ - |t|) := Metric.mem_ball_self
                    (by linarith [show |t| < δ₁ by simpa [Real.dist_eq] using ht])
                  have c0 : |iterDirDeriv v q G (x + t • v - ε • y)| ≤ max Mq0 0 :=
                    (show |iterDirDeriv v q G _| ≤ Mq0 by
                      simpa [Real.norm_eq_abs] using hMq0 _ (hmem_of t htmem y hy)).trans
                      (le_max_left _ 0)
                  exact mul_le_mul_of_nonneg_right c0 (hψ_nonneg y)
                · simp [hψ_supp y (le_of_not_gt hy)]))
            (hmeas (q + 1) t (Metric.mem_ball_self (by
              linarith [show |t| < δ₁ by simpa [Real.dist_eq] using ht])))
            (ae_of_all _ fun y s hs => by
              by_cases hy : ‖y‖ < 1
              · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ_nonneg y)]
                have cq : |iterDirDeriv v (q + 1) G (x + s • v - ε • y)| ≤ max Mq 0 :=
                  (show |iterDirDeriv v (q + 1) G _| ≤ Mq by
                    simpa [Real.norm_eq_abs] using hMq _ (hmem_of s hs y hy)).trans
                    (le_max_left _ 0)
                exact mul_le_mul_of_nonneg_right cq (hψ_nonneg y)
              · simp [hψ_supp y (le_of_not_gt hy)])
            (hψ_int.const_mul _)
            (ae_of_all _ fun y s hs => by
              by_cases hy : ‖y‖ < 1
              · have hptW : x + s • v - ε • y ∈ W :=
                  h3r (Metric.closedBall_subset_closedBall (by linarith) (hmem_of s hs y hy))
                rcases line_contDiff_of_curveSmooth hW hG hptW v with ⟨η, hη, hcd⟩
                have hd0 : HasDerivAt
                    (fun u => iterDirDeriv v q G ((x - ε • y) + u • v))
                    (iterDirDeriv v (q + 1) G ((x - ε • y) + s • v)) s := by
                  simp_rw [iterDirDeriv_shift]
                  have hcd' : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => G ((x - ε • y) + u • v)) s := by
                    have h0s : ContDiffAt ℝ (⊤ : ℕ∞)
                        (fun u => G ((x + s • v - ε • y) + u • v)) (s - s) := by
                      rw [sub_self]; exact hcd.contDiffAt (Metric.ball_mem_nhds 0 hη)
                    have := ContDiffAt.comp (f := fun u : ℝ => u - s) s h0s
                      (contDiffAt_id.sub contDiffAt_const)
                    exact this.congr_of_eventuallyEq (Eventually.of_forall fun u => by
                      simp only [Function.comp_apply]; congr 1; ext <;> simp <;> ring)
                  change HasDerivAt (iteratedDeriv q fun u => G ((x - ε • y) + u • v))
                    (iteratedDeriv (q + 1) (fun u => G ((x - ε • y) + u • v)) s) s
                  rw [iteratedDeriv_succ]
                  exact ((smoothAt_iteratedDeriv hcd' q).differentiableAt (by simp)).hasDerivAt
                have heq' : ∀ u : ℝ, x + u • v - ε • y = (x - ε • y) + u • v := fun _ => by abel
                simp_rw [heq']
                exact hd0.mul_const (ψ y)
              · simp only [hψ_supp y (le_of_not_gt hy), mul_zero]
                exact hasDerivAt_const s 0)).2.deriv
      have := hsub p (r / (2 * (‖v‖ + 1))) (by positivity)
        (by rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (by positivity)]) 0
        (Metric.mem_ball_self (by positivity))
      simpa [iterDirDeriv] using this
    -- Uniform convergence of mixedPart c d (Gε ε) to H c d on closedBall x₀ r as ε → 0⁺
    have hunif : ∀ c d : ℕ, ∀ η > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
        ∀ x ∈ Metric.closedBall x₀ r, |mixedPart c d (Gε ε) x - H c d x| < η := by
      intro c d η hη
      have hunif_dir : ∀ v : ℝ × ℝ, ∀ p : ℕ, ∀ ρ > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
          ∀ x ∈ Metric.closedBall x₀ r,
          |iterDirDeriv v p (Gε ε) x - iterDirDeriv v p G x| < ρ := by
        intro v p ρ hρ
        have huc : UniformContinuousOn (iterDirDeriv v p G) (Metric.closedBall x₀ (2 * r)) :=
          (isCompact_closedBall x₀ (2 * r)).uniformContinuousOn_of_continuous
            ((iterDirDeriv_continuousOn hW hG p v).mono
              ((Metric.closedBall_subset_closedBall (by linarith)).trans h3r))
        rcases Metric.uniformContinuousOn_iff.mp huc (ρ / 2) (by linarith) with ⟨δu, hδu, hdu⟩
        refine ⟨min (r / 2) δu, lt_min (by linarith) hδu, fun ε hε hεlt x hx => ?_⟩
        have hεr : ε < r / 2 := lt_of_lt_of_le hεlt (min_le_left _ _)
        have hεδ : ε < δu := lt_of_lt_of_le hεlt (min_le_right _ _)
        rw [hGε_dir v p ε hε hεr x hx]
        have hsub_eq : (∫ y : ℝ × ℝ, iterDirDeriv v p G (x - ε • y) * ψ y) -
            iterDirDeriv v p G x =
            ∫ y : ℝ × ℝ, (iterDirDeriv v p G (x - ε • y) - iterDirDeriv v p G x) * ψ y := by
          have hmem_x : ∀ y : ℝ × ℝ, ‖y‖ < 1 → x - ε • y ∈ Metric.closedBall x₀ ((5 / 2) * r) := by
            intro y hy
            rw [Metric.mem_closedBall, dist_eq_norm]
            have hx' : ‖x - x₀‖ ≤ r := by simpa [dist_eq_norm] using hx
            have hεy : ‖ε • y‖ ≤ r / 2 := by
              rw [norm_smul, Real.norm_of_nonneg hε.le]
              exact (mul_le_mul hεr.le hy.le (norm_nonneg y) (by linarith)).trans (by linarith)
            calc ‖x - ε • y - x₀‖ = ‖(x - x₀) - ε • y‖ := by congr 1; abel
              _ ≤ ‖x - x₀‖ + ‖ε • y‖ := norm_sub_le _ _
              _ ≤ (5 / 2) * r := by linarith
          rcases (isCompact_closedBall x₀ ((5 / 2) * r)).exists_bound_of_continuousOn
            ((iterDirDeriv_continuousOn hW hG p v).mono fun z hz =>
              h3r (Metric.closedBall_subset_closedBall (by linarith) hz)) with ⟨Mp, hMp⟩
          have hmeas1 : AEStronglyMeasurable
              (fun y => iterDirDeriv v p G (x - ε • y) * ψ y) volume :=
            mollifier_R2_trunc_meas hW (iterDirDeriv_continuousOn hW hG p v) hψ_cont hψ_zero
              hψ_supp fun y hy =>
                h3r (Metric.closedBall_subset_closedBall (by linarith) (hmem_x y hy))
          have hint1 : Integrable (fun y => iterDirDeriv v p G (x - ε • y) * ψ y) volume :=
            (hψ_int.const_mul (max Mp 0)).mono' hmeas1 (ae_of_all _ fun y => by
              by_cases hy : ‖y‖ < 1
              · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ_nonneg y)]
                have c1 : |iterDirDeriv v p G (x - ε • y)| ≤ max Mp 0 :=
                  (show |iterDirDeriv v p G _| ≤ Mp by
                    simpa [Real.norm_eq_abs] using hMp _ (hmem_x y hy)).trans (le_max_left _ 0)
                exact mul_le_mul_of_nonneg_right c1 (hψ_nonneg y)
              · simp [hψ_supp y (le_of_not_gt hy)])
          have hint2 : Integrable (fun y => iterDirDeriv v p G x * ψ y) volume :=
            hψ_int.const_mul _
          have hc1 : iterDirDeriv v p G x = ∫ y : ℝ × ℝ, iterDirDeriv v p G x * ψ y := by
            rw [integral_const_mul, hψ_int1, mul_one]
          conv_lhs => rhs; rw [hc1]
          rw [← integral_sub hint1 hint2]
          congr 1; ext y; ring
        rw [hsub_eq]
        calc |∫ y : ℝ × ℝ, (iterDirDeriv v p G (x - ε • y) - iterDirDeriv v p G x) * ψ y|
            ≤ ∫ y : ℝ × ℝ, ‖(iterDirDeriv v p G (x - ε • y) - iterDirDeriv v p G x) * ψ y‖ := by
              rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
          _ ≤ ∫ y : ℝ × ℝ, (ρ / 2) * ψ y := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                (hψ_int.const_mul _) (ae_of_all _ fun y => ?_)
              dsimp only
              by_cases hy : ‖y‖ < 1
              · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ_nonneg y)]
                apply mul_le_mul_of_nonneg_right _ (hψ_nonneg y)
                have hm1 : x - ε • y ∈ Metric.closedBall x₀ (2 * r) := by
                  rw [Metric.mem_closedBall, dist_eq_norm]
                  have hx' : ‖x - x₀‖ ≤ r := by simpa [dist_eq_norm] using hx
                  have : ‖ε • y‖ ≤ r := by rw [norm_smul, Real.norm_of_nonneg hε.le]; nlinarith
                  calc ‖x - ε • y - x₀‖ = ‖(x - x₀) - ε • y‖ := by congr 1; abel
                    _ ≤ ‖x - x₀‖ + ‖ε • y‖ := norm_sub_le _ _
                    _ ≤ 2 * r := by linarith
                have hm2 : x ∈ Metric.closedBall x₀ (2 * r) :=
                  Metric.closedBall_subset_closedBall (by linarith) hx
                have hdist : dist (x - ε • y) x < δu := by
                  rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
                    Real.norm_of_nonneg hε.le]
                  calc ε * ‖y‖ ≤ ε * 1 := mul_le_mul_of_nonneg_left hy.le hε.le
                    _ < δu := by linarith
                exact le_of_lt (by simpa [Real.dist_eq] using hdu _ hm1 _ hm2 hdist)
              · simp [hψ_supp y (le_of_not_gt hy)]
          _ = ρ / 2 := by rw [integral_const_mul, hψ_int1, mul_one]
          _ < ρ := by linarith
      let Kcoef : ℝ := 1 + ∑ j : Fin (c + d + 1),
        |(Vmat (c + d))⁻¹ ⟨c, by omega⟩ j|
      have hKcoef : 0 < Kcoef := by
        have : (0 : ℝ) ≤ ∑ j : Fin (c + d + 1), |(Vmat (c + d))⁻¹ ⟨c, by omega⟩ j| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
      let ρ : ℝ := η * ((c + d).choose c : ℝ) / Kcoef
      have hρ : 0 < ρ := div_pos (mul_pos hη (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))) hKcoef
      choose εj hεj_pos hεj using fun j : Fin (c + d + 1) =>
        hunif_dir ((j.1 : ℝ), 1) (c + d) ρ hρ
      let ε₀ : ℝ :=
        (Finset.univ.image εj).min' ⟨εj 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
      have hε₀ : 0 < ε₀ := (Finset.lt_min'_iff _ _).mpr fun _ hy => by
        rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩; exact hεj_pos j
      refine ⟨ε₀, hε₀, fun ε hε hεlt x hx => ?_⟩
      rw [hH_smooth (Gε ε) (hGε_smooth ε hε) c d x, hH_eq c d x, ← mul_sub,
        ← Finset.sum_sub_distrib,
        abs_mul, abs_inv, abs_of_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)) :
          (0 : ℝ) < ((c + d).choose c : ℝ))]
      have hsum_le : |∑ j : Fin (c + d + 1),
          ((Vmat (c + d))⁻¹ ⟨c, by omega⟩ j * iterDirDeriv ((j.1 : ℝ), 1) (c + d) (Gε ε) x -
           (Vmat (c + d))⁻¹ ⟨c, by omega⟩ j * iterDirDeriv ((j.1 : ℝ), 1) (c + d) G x)| <
          Kcoef * ρ := by
        calc |∑ j : Fin (c + d + 1), _|
            ≤ ∑ j : Fin (c + d + 1),
              |(Vmat (c + d))⁻¹ ⟨c, by omega⟩ j| *
                |iterDirDeriv ((j.1 : ℝ), 1) (c + d) (Gε ε) x -
                 iterDirDeriv ((j.1 : ℝ), 1) (c + d) G x| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
              rw [← mul_sub, abs_mul]
          _ ≤ ∑ j : Fin (c + d + 1), |(Vmat (c + d))⁻¹ ⟨c, by omega⟩ j| * ρ := by
              refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              exact (hεj j ε hε (lt_of_lt_of_le hεlt
                (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))) x hx).le
          _ = (∑ j : Fin (c + d + 1), |(Vmat (c + d))⁻¹ ⟨c, by omega⟩ j|) * ρ :=
              (Finset.sum_mul _ _ _).symm
          _ < Kcoef * ρ := mul_lt_mul_of_pos_right (by simp only [Kcoef]; linarith) hρ
      have hch_pos : (0 : ℝ) < ((c + d).choose c : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      calc ((c + d).choose c : ℝ)⁻¹ * |∑ j, _|
          < ((c + d).choose c : ℝ)⁻¹ * (Kcoef * ρ) :=
            mul_lt_mul_of_pos_left hsum_le (inv_pos.mpr hch_pos)
        _ = η := by simp only [ρ]; field_simp
    refine ⟨?_, ?_⟩
    -- Goal 1: HasDerivAt in first variable via FTC limit
    · have hftc1 : ∀ h : ℝ, |h| ≤ r →
          H a b (x₀.1 + h, x₀.2) - H a b x₀ = ∫ τ in (0 : ℝ)..h, H (a + 1) b (x₀.1 + τ, x₀.2) := by
        intro h hh
        by_contra hne
        let η : ℝ := |H a b (x₀.1 + h, x₀.2) - H a b x₀ -
          ∫ τ in (0 : ℝ)..h, H (a + 1) b (x₀.1 + τ, x₀.2)|
        have hη : 0 < η := abs_pos.mpr (sub_ne_zero.mpr hne)
        rcases hunif a b (η / 4) (by positivity) with ⟨ε₁, hε₁, hu1⟩
        rcases hunif (a + 1) b (η / (4 * (r + 1))) (by positivity) with ⟨ε₂, hε₂, hu2⟩
        let ε := min ε₁ ε₂ / 2
        have hε : 0 < ε := by positivity
        have hmem : ∀ τ ∈ uIcc 0 h, (x₀.1 + τ, x₀.2) ∈ Metric.closedBall x₀ r := fun τ hτ => by
          rw [Metric.mem_closedBall, Prod.dist_eq]
          refine max_le ?_ (by simp [hr.le])
          simp only [Real.dist_eq, add_sub_cancel_left]
          rcases le_total 0 h with h0 | h0
          · rw [uIcc_of_le h0] at hτ; rw [abs_of_nonneg hτ.1]; linarith [abs_of_nonneg h0, hτ.2]
          · rw [uIcc_of_ge h0] at hτ; rw [abs_of_nonpos hτ.2]; linarith [abs_of_nonpos h0, hτ.1]
        have hftcε : mixedPart a b (Gε ε) (x₀.1 + h, x₀.2) - mixedPart a b (Gε ε) x₀ =
            ∫ τ in (0 : ℝ)..h, mixedPart (a + 1) b (Gε ε) (x₀.1 + τ, x₀.2) := by
          have hsm := hGε_smooth ε hε
          have := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun τ => mixedPart a b (Gε ε) (x₀.1 + τ, x₀.2))
            (f' := fun τ => mixedPart (a + 1) b (Gε ε) (x₀.1 + τ, x₀.2))
            (a := 0) (b := h)
            (fun τ _ => by
              have hd : HasDerivAt (fun s => mixedPart a b (Gε ε) (s, x₀.2))
                  (mixedPart (a + 1) b (Gε ε) (x₀.1 + τ, x₀.2)) (x₀.1 + τ) := by
                simp only [mixedPart]
                exact (((mixedPart_contDiff hsm a b).comp
                  (contDiff_id.prodMk contDiff_const)).differentiable
                  (by simp)).differentiableAt.hasDerivAt
              have hc := HasDerivAt.comp (h := fun q : ℝ => x₀.1 + q) τ hd
                ((hasDerivAt_id' τ).const_add x₀.1)
              rwa [mul_one] at hc)
            (((mixedPart_contDiff hsm (a + 1) b).continuous.comp
              ((continuous_const.add continuous_id).prodMk
                continuous_const)).intervalIntegrable 0 h)
          simpa using this.symm
        have e1 := hu1 ε hε
          (lt_of_lt_of_le (half_lt_self (lt_min hε₁ hε₂)) (min_le_left ε₁ ε₂)) (x₀.1 + h, x₀.2)
          (hmem h right_mem_uIcc)
        have e2 := hu1 ε hε (lt_of_lt_of_le (half_lt_self (lt_min hε₁ hε₂)) (min_le_left ε₁ ε₂))
          x₀ (Metric.mem_closedBall_self hr.le)
        have hint1 : IntervalIntegrable (fun τ => mixedPart (a + 1) b (Gε ε) (x₀.1 + τ, x₀.2))
            volume 0 h :=
          ((mixedPart_contDiff (hGε_smooth ε hε) (a + 1) b).continuous.comp
            ((continuous_const.add continuous_id).prodMk continuous_const)).intervalIntegrable 0 h
        have hint2 : IntervalIntegrable (fun τ => H (a + 1) b (x₀.1 + τ, x₀.2)) volume 0 h :=
          ((hH_cont (a + 1) b).comp
            (((continuous_const.add continuous_id).prodMk continuous_const).continuousOn)
            (fun τ hτ => h3r (Metric.closedBall_subset_closedBall (by linarith)
              (hmem τ hτ)))).intervalIntegrable
        have e3 : |(∫ τ in (0 : ℝ)..h, mixedPart (a + 1) b (Gε ε) (x₀.1 + τ, x₀.2)) -
            ∫ τ in (0 : ℝ)..h, H (a + 1) b (x₀.1 + τ, x₀.2)| ≤ η / 4 := by
          rw [← intervalIntegral.integral_sub hint1 hint2]
          have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h)
            (C := η / (4 * (r + 1))) fun τ hτ => by
              rw [Real.norm_eq_abs]
              exact (hu2 ε hε
                (lt_of_lt_of_le (half_lt_self (lt_min hε₁ hε₂)) (min_le_right ε₁ ε₂)) _
                (hmem τ (uIoc_subset_uIcc hτ))).le
          rw [Real.norm_eq_abs, sub_zero] at this
          refine this.trans ?_
          calc (η / (4 * (r + 1))) * |h| ≤ (η / (4 * (r + 1))) * (r + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = η / 4 := by field_simp
        have hdecomp : H a b (x₀.1 + h, x₀.2) - H a b x₀ -
            (∫ τ in (0 : ℝ)..h, H (a + 1) b (x₀.1 + τ, x₀.2)) =
            (H a b (x₀.1 + h, x₀.2) - mixedPart a b (Gε ε) (x₀.1 + h, x₀.2)) -
            (H a b x₀ - mixedPart a b (Gε ε) x₀) +
            ((∫ τ in (0 : ℝ)..h, mixedPart (a + 1) b (Gε ε) (x₀.1 + τ, x₀.2)) -
              ∫ τ in (0 : ℝ)..h, H (a + 1) b (x₀.1 + τ, x₀.2)) := by linarith [hftcε]
        have : η < (3 / 4) * η := by
          have hη_eq : η = |H a b (x₀.1 + h, x₀.2) - H a b x₀ -
              ∫ τ in (0 : ℝ)..h, H (a + 1) b (x₀.1 + τ, x₀.2)| := rfl
          rw [abs_sub_comm] at e1 e2
          have t1 := abs_add_le
            ((H a b (x₀.1 + h, x₀.2) - mixedPart a b (Gε ε) (x₀.1 + h, x₀.2)) -
              (H a b x₀ - mixedPart a b (Gε ε) x₀))
            ((∫ τ in (0 : ℝ)..h, mixedPart (a + 1) b (Gε ε) (x₀.1 + τ, x₀.2)) -
              ∫ τ in (0 : ℝ)..h, H (a + 1) b (x₀.1 + τ, x₀.2))
          have t2 := abs_sub (H a b (x₀.1 + h, x₀.2) - mixedPart a b (Gε ε) (x₀.1 + h, x₀.2))
            (H a b x₀ - mixedPart a b (Gε ε) x₀)
          rw [← hdecomp, ← hη_eq] at t1
          linarith
        linarith
      have hd0 : HasDerivAt (fun h => H a b (x₀.1 + h, x₀.2)) (H (a + 1) b x₀) 0 := by
        have hcg : ContinuousOn (fun τ : ℝ => H (a + 1) b (x₀.1 + τ, x₀.2)) (Metric.ball 0 r) :=
          (hH_cont (a + 1) b).comp
            (((continuous_const.add continuous_id').prodMk continuous_const).continuousOn)
            fun τ hτ => h3r (by
              have hτ' : |τ| < r := by simpa [Real.dist_eq] using hτ
              rw [Metric.mem_closedBall, Prod.dist_eq]
              exact max_le (by dsimp only; rw [Real.dist_eq, add_sub_cancel_left]; linarith)
                (by simp [hr.le]))
        have hd := hasDerivAt_of_eq_integral (f := fun h => H a b (x₀.1 + h, x₀.2))
          hr hcg fun h hh => by simpa only [add_zero] using hftc1 h hh.le
        simpa only [add_zero] using hd
      have hdc := HasDerivAt.comp (h := fun s : ℝ => s - x₀.1) x₀.1
        (by simpa only [sub_self] using hd0) ((hasDerivAt_id' x₀.1).sub_const x₀.1)
      rw [mul_one] at hdc
      exact hdc.congr_of_eventuallyEq (Eventually.of_forall fun s => by
        dsimp only [Function.comp_apply]; rw [add_sub_cancel])
    -- Goal 2: HasDerivAt in second variable via FTC limit
    · have hftc2 : ∀ h : ℝ, |h| ≤ r →
          H a b (x₀.1, x₀.2 + h) - H a b x₀ = ∫ τ in (0 : ℝ)..h, H a (b + 1) (x₀.1, x₀.2 + τ) := by
        intro h hh
        by_contra hne
        let η : ℝ := |H a b (x₀.1, x₀.2 + h) - H a b x₀ -
          ∫ τ in (0 : ℝ)..h, H a (b + 1) (x₀.1, x₀.2 + τ)|
        have hη : 0 < η := abs_pos.mpr (sub_ne_zero.mpr hne)
        rcases hunif a b (η / 4) (by positivity) with ⟨ε₁, hε₁, hu1⟩
        rcases hunif a (b + 1) (η / (4 * (r + 1))) (by positivity) with ⟨ε₂, hε₂, hu2⟩
        let ε := min ε₁ ε₂ / 2
        have hε : 0 < ε := by positivity
        have hmem : ∀ τ ∈ uIcc 0 h, (x₀.1, x₀.2 + τ) ∈ Metric.closedBall x₀ r := fun τ hτ => by
          rw [Metric.mem_closedBall, Prod.dist_eq]
          refine max_le (by simp [hr.le]) ?_
          simp only [Real.dist_eq, add_sub_cancel_left]
          rcases le_total 0 h with h0 | h0
          · rw [uIcc_of_le h0] at hτ; rw [abs_of_nonneg hτ.1]; linarith [abs_of_nonneg h0, hτ.2]
          · rw [uIcc_of_ge h0] at hτ; rw [abs_of_nonpos hτ.2]; linarith [abs_of_nonpos h0, hτ.1]
        have hftcε : mixedPart a b (Gε ε) (x₀.1, x₀.2 + h) - mixedPart a b (Gε ε) x₀ =
            ∫ τ in (0 : ℝ)..h, mixedPart a (b + 1) (Gε ε) (x₀.1, x₀.2 + τ) := by
          have hsm := hGε_smooth ε hε
          have := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun τ => mixedPart a b (Gε ε) (x₀.1, x₀.2 + τ))
            (f' := fun τ => mixedPart a (b + 1) (Gε ε) (x₀.1, x₀.2 + τ))
            (a := 0) (b := h)
            (fun τ _ => by
              have hd : HasDerivAt (fun s => mixedPart a b (Gε ε) (x₀.1, s))
                  (deriv (fun s => mixedPart a b (Gε ε) (x₀.1, s)) (x₀.2 + τ)) (x₀.2 + τ) :=
                (((mixedPart_contDiff hsm a b).comp
                  (contDiff_const.prodMk contDiff_id)).differentiable
                  (by simp)).differentiableAt.hasDerivAt
              rw [mixedPart_deriv_snd hsm a b (x₀.1, x₀.2 + τ)] at hd
              have hc := HasDerivAt.comp (h := fun q : ℝ => x₀.2 + q) τ hd
                ((hasDerivAt_id' τ).const_add x₀.2)
              rwa [mul_one] at hc)
            (((mixedPart_contDiff hsm a (b + 1)).continuous.comp
              (continuous_const.prodMk
                (continuous_const.add continuous_id))).intervalIntegrable 0 h)
          simpa using this.symm
        have e1 := hu1 ε hε
          (lt_of_lt_of_le (half_lt_self (lt_min hε₁ hε₂)) (min_le_left ε₁ ε₂)) (x₀.1, x₀.2 + h)
          (hmem h right_mem_uIcc)
        have e2 := hu1 ε hε (lt_of_lt_of_le (half_lt_self (lt_min hε₁ hε₂)) (min_le_left ε₁ ε₂))
          x₀ (Metric.mem_closedBall_self hr.le)
        have hint1 : IntervalIntegrable (fun τ => mixedPart a (b + 1) (Gε ε) (x₀.1, x₀.2 + τ))
            volume 0 h :=
          ((mixedPart_contDiff (hGε_smooth ε hε) a (b + 1)).continuous.comp
            (continuous_const.prodMk (continuous_const.add continuous_id))).intervalIntegrable 0 h
        have hint2 : IntervalIntegrable (fun τ => H a (b + 1) (x₀.1, x₀.2 + τ)) volume 0 h :=
          ((hH_cont a (b + 1)).comp
            ((continuous_const.prodMk (continuous_const.add continuous_id)).continuousOn)
            (fun τ hτ => h3r (Metric.closedBall_subset_closedBall (by linarith)
              (hmem τ hτ)))).intervalIntegrable
        have e3 : |(∫ τ in (0 : ℝ)..h, mixedPart a (b + 1) (Gε ε) (x₀.1, x₀.2 + τ)) -
            ∫ τ in (0 : ℝ)..h, H a (b + 1) (x₀.1, x₀.2 + τ)| ≤ η / 4 := by
          rw [← intervalIntegral.integral_sub hint1 hint2]
          have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h)
            (C := η / (4 * (r + 1))) fun τ hτ => by
              rw [Real.norm_eq_abs]
              exact (hu2 ε hε
                (lt_of_lt_of_le (half_lt_self (lt_min hε₁ hε₂)) (min_le_right ε₁ ε₂)) _
                (hmem τ (uIoc_subset_uIcc hτ))).le
          rw [Real.norm_eq_abs, sub_zero] at this
          refine this.trans ?_
          calc (η / (4 * (r + 1))) * |h| ≤ (η / (4 * (r + 1))) * (r + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = η / 4 := by field_simp
        have hdecomp : H a b (x₀.1, x₀.2 + h) - H a b x₀ -
            (∫ τ in (0 : ℝ)..h, H a (b + 1) (x₀.1, x₀.2 + τ)) =
            (H a b (x₀.1, x₀.2 + h) - mixedPart a b (Gε ε) (x₀.1, x₀.2 + h)) -
            (H a b x₀ - mixedPart a b (Gε ε) x₀) +
            ((∫ τ in (0 : ℝ)..h, mixedPart a (b + 1) (Gε ε) (x₀.1, x₀.2 + τ)) -
              ∫ τ in (0 : ℝ)..h, H a (b + 1) (x₀.1, x₀.2 + τ)) := by linarith [hftcε]
        have : η < (3 / 4) * η := by
          have hη_eq : η = |H a b (x₀.1, x₀.2 + h) - H a b x₀ -
              ∫ τ in (0 : ℝ)..h, H a (b + 1) (x₀.1, x₀.2 + τ)| := rfl
          rw [abs_sub_comm] at e1 e2
          have t1 := abs_add_le
            ((H a b (x₀.1, x₀.2 + h) - mixedPart a b (Gε ε) (x₀.1, x₀.2 + h)) -
              (H a b x₀ - mixedPart a b (Gε ε) x₀))
            ((∫ τ in (0 : ℝ)..h, mixedPart a (b + 1) (Gε ε) (x₀.1, x₀.2 + τ)) -
              ∫ τ in (0 : ℝ)..h, H a (b + 1) (x₀.1, x₀.2 + τ))
          have t2 := abs_sub (H a b (x₀.1, x₀.2 + h) - mixedPart a b (Gε ε) (x₀.1, x₀.2 + h))
            (H a b x₀ - mixedPart a b (Gε ε) x₀)
          rw [← hdecomp, ← hη_eq] at t1
          linarith
        linarith
      have hd0 : HasDerivAt (fun h => H a b (x₀.1, x₀.2 + h)) (H a (b + 1) x₀) 0 := by
        have hcg : ContinuousOn (fun τ : ℝ => H a (b + 1) (x₀.1, x₀.2 + τ)) (Metric.ball 0 r) :=
          (hH_cont a (b + 1)).comp
            ((continuous_const.prodMk (continuous_const.add continuous_id')).continuousOn)
            fun τ hτ => h3r (by
              have hτ' : |τ| < r := by simpa [Real.dist_eq] using hτ
              rw [Metric.mem_closedBall, Prod.dist_eq]
              exact max_le (by simp [hr.le])
                (by dsimp only; rw [Real.dist_eq, add_sub_cancel_left]; linarith))
        have hd := hasDerivAt_of_eq_integral (f := fun h => H a b (x₀.1, x₀.2 + h))
          hr hcg fun h hh => by simpa only [add_zero] using hftc2 h hh.le
        simpa only [add_zero] using hd
      have hdc := HasDerivAt.comp (h := fun s : ℝ => s - x₀.2) x₀.2
        (by simpa only [sub_self] using hd0) ((hasDerivAt_id' x₀.2).sub_const x₀.2)
      rw [mul_one] at hdc
      exact hdc.congr_of_eventuallyEq (Eventually.of_forall fun s => by
        dsimp only [Function.comp_apply]; rw [add_sub_cancel])

  exact contDiffOn_of_all_mixedPart hW H hH_cont
    (fun a b x hx => (hboth a b x hx).1) (fun a b x hx => (hboth a b x hx).2)
end Boman

/-! ### Section 4: Convenient chain rule and differentiation (Kriegl--Michor Theorem 3.18) -/

section ChainRule

lemma isConvenientSpace_prod {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
    (hE : IsConvenientSpace E) (hF : IsConvenientSpace F) :
    IsConvenientSpace (E × F) := by
  rintro x ⟨B, hB, hMC⟩
  have h1 : IsMackeyCauchy (fun n => (x n).1) :=
    ⟨Prod.fst '' B, hB.image (ContinuousLinearMap.fst ℝ E F), fun ε hε => by
      rcases hMC ε hε with ⟨N, hN⟩
      refine ⟨N, fun m hm n hn => ?_⟩
      rcases hN m hm n hn with ⟨b, hb, heq⟩
      exact ⟨b.1, ⟨b, hb, rfl⟩, congrArg Prod.fst heq⟩⟩
  have h2 : IsMackeyCauchy (fun n => (x n).2) :=
    ⟨Prod.snd '' B, hB.image (ContinuousLinearMap.snd ℝ E F), fun ε hε => by
      rcases hMC ε hε with ⟨N, hN⟩
      refine ⟨N, fun m hm n hn => ?_⟩
      rcases hN m hm n hn with ⟨b, hb, heq⟩
      exact ⟨b.2, ⟨b, hb, rfl⟩, congrArg Prod.snd heq⟩⟩
  rcases hE _ h1 with ⟨a₁, ha₁⟩
  rcases hF _ h2 with ⟨a₂, ha₂⟩
  exact ⟨(a₁, a₂), ha₁.prodMk_nhds ha₂⟩

lemma cDeriv_add_right {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
    {U : Set E} (hU : IsCInftyOpen U) {f : E → F} (hf : IsCSmoothMap U f)
    {x : E} (hx : x ∈ U) (v w : E) :
    cDeriv f x (v + w) = cDeriv f x v + cDeriv f x w := by
  apply eq_of_forall_dual_eq
  intro ℓ
  rw [map_add, clm_cDeriv ℓ hU hf hx, clm_cDeriv ℓ hU hf hx, clm_cDeriv ℓ hU hf hx]
  let g : E → ℝ := ℓ ∘ f
  have hg : IsCSmoothMap U g := fun c hc hcU => clm_isCSmoothCurve ℓ (hf c hc hcU)
  let Φ : ℝ × ℝ → E := fun p => x + p.1 • v + p.2 • w
  have hΦ_sm : ∀ c : ℝ → ℝ × ℝ, IsCSmoothCurve c → IsCSmoothCurve (Φ ∘ c) := fun c hc => by
    have hc' := isCSmoothCurve_R2_iff.mp hc
    exact isCSmoothCurve_add
      (isCSmoothCurve_add (isCSmoothCurve_const x)
        (isCSmoothCurve_smul (contDiff_fst.comp hc') (isCSmoothCurve_const v)))
      (isCSmoothCurve_smul (contDiff_snd.comp hc') (isCSmoothCurve_const w))
  have hW_open : IsOpen (Φ ⁻¹' U) := isOpen_of_isCInftyOpen_R2 fun c hc => hU _ (hΦ_sm c hc)
  have h0W : ((0 : ℝ), (0 : ℝ)) ∈ Φ ⁻¹' U := by simpa [Φ] using hx
  have hG_sm : IsCSmoothMap (Φ ⁻¹' U) (g ∘ Φ) := fun c hc hcW =>
    hg (Φ ∘ c) (hΦ_sm c hc) (by rintro _ ⟨s, rfl⟩; exact hcW ⟨s, rfl⟩)
  have hG_cd : ContDiffAt ℝ (⊤ : ℕ∞) (g ∘ Φ) (0, 0) :=
    (boman_R2 hW_open hG_sm).contDiffAt (hW_open.mem_nhds h0W)
  have hfd : HasFDerivAt (g ∘ Φ) (fderiv ℝ (g ∘ Φ) (0, 0)) (0, 0) :=
    (hG_cd.differentiableAt (by simp)).hasFDerivAt
  have hd1 : cDeriv g x v = fderiv ℝ (g ∘ Φ) (0, 0) (1, 0) := by
    have := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, (0 : ℝ))) (0 : ℝ) hfd
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    exact HasCurveDerivAt.cDeriv_eq (hasCurveDerivAt_real_iff.mpr
      (this.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [Φ])))
  have hd2 : cDeriv g x w = fderiv ℝ (g ∘ Φ) (0, 0) (0, 1) := by
    have := hfd.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id' (0 : ℝ)))
    exact HasCurveDerivAt.cDeriv_eq (hasCurveDerivAt_real_iff.mpr
      (this.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [Φ])))
  have hd12 : cDeriv g x (v + w) = fderiv ℝ (g ∘ Φ) (0, 0) (1, 1) := by
    have := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, t)) (0 : ℝ) hfd
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_id' (0 : ℝ)))
    exact HasCurveDerivAt.cDeriv_eq (hasCurveDerivAt_real_iff.mpr
      (this.congr_of_eventuallyEq
        (Eventually.of_forall fun t => by simp [Φ, smul_add, add_assoc])))
  have h11 : ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) := by ext <;> norm_num
  rw [hd12, hd1, hd2, h11, map_add]

lemma cDeriv_chain_curve {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
    (hE : IsConvenientSpace E) {U : Set E} (hU : IsCInftyOpen U)
    {f : E → F} (hf : IsCSmoothMap U f) {γ : ℝ → E} (hγ : IsCSmoothCurve γ)
    (hγU : range γ ⊆ U) {v : E} {t₀ : ℝ} (hv : HasCurveDerivAt γ v t₀) :
    HasCurveDerivAt (f ∘ γ) (cDeriv f (γ t₀) v) t₀ := by
  rcases hf γ hγ hγU 1 with ⟨dfγ, hdfγ⟩
  have hdfγ_t : HasCurveDerivAt (f ∘ γ) (dfγ t₀) t₀ := by
    cases hdfγ with
    | succ h0 h1 => cases h0; exact h1 t₀
  suffices dfγ t₀ = cDeriv f (γ t₀) v by rwa [← this]
  apply eq_of_forall_dual_eq
  intro ℓ
  rw [clm_cDeriv ℓ hU hf (hγU ⟨t₀, rfl⟩) v]
  let g : E → ℝ := ℓ ∘ f
  have hg : IsCSmoothMap U g := fun c hc hcU => clm_isCSmoothCurve ℓ (hf c hc hcU)
  let σ : ℝ → E := fun s => γ (t₀ + s)
  have hσ : IsCSmoothCurve σ := isCSmoothCurve_comp_real hγ (contDiff_const.add contDiff_id)
  have hσv : HasCurveDerivAt σ v 0 := by
    simpa [σ, HasCurveDerivAt, add_assoc] using hv
  rcases diffQuot_isCSmoothCurve hE hσ hσv with ⟨γ₁, hγ₁, hγ₁0, hσ_eq⟩
  let Φ : ℝ × ℝ → E := fun p => γ t₀ + p.2 • γ₁ p.1
  have hΦ_sm : ∀ c : ℝ → ℝ × ℝ, IsCSmoothCurve c → IsCSmoothCurve (Φ ∘ c) := fun c hc => by
    have hc' := isCSmoothCurve_R2_iff.mp hc
    exact isCSmoothCurve_add (isCSmoothCurve_const (γ t₀))
      (isCSmoothCurve_smul (contDiff_snd.comp hc')
        (isCSmoothCurve_comp_real hγ₁ (contDiff_fst.comp hc')))
  have hW_open : IsOpen (Φ ⁻¹' U) := isOpen_of_isCInftyOpen_R2 fun c hc => hU _ (hΦ_sm c hc)
  have h0W : ((0 : ℝ), (0 : ℝ)) ∈ Φ ⁻¹' U := by simpa [Φ] using hγU ⟨t₀, rfl⟩
  have hG_sm : IsCSmoothMap (Φ ⁻¹' U) (g ∘ Φ) := fun c hc hcW =>
    hg (Φ ∘ c) (hΦ_sm c hc) (by rintro _ ⟨s, rfl⟩; exact hcW ⟨s, rfl⟩)
  have hfd : HasFDerivAt (g ∘ Φ) (fderiv ℝ (g ∘ Φ) (0, 0)) (0, 0) :=
    (((boman_R2 hW_open hG_sm).contDiffAt (hW_open.mem_nhds h0W)).differentiableAt
      (by simp)).hasFDerivAt
  have hd1 : fderiv ℝ (g ∘ Φ) (0, 0) (1, 0) = 0 := by
    have := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, (0 : ℝ))) (0 : ℝ) hfd
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    have hconst : ((g ∘ Φ) ∘ fun s : ℝ => (s, (0 : ℝ))) = fun _ => g (γ t₀) := by
      ext s; simp [Φ]
    rw [hconst] at this
    exact this.unique (hasDerivAt_const 0 _)
  have hd2 : fderiv ℝ (g ∘ Φ) (0, 0) (0, 1) = cDeriv g (γ t₀) v := by
    have := hfd.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id' (0 : ℝ)))
    exact (HasCurveDerivAt.cDeriv_eq
      (hasCurveDerivAt_real_iff.mpr
        (this.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [Φ, hγ₁0])))).symm
  have hdiag : HasDerivAt (fun s : ℝ => g (σ s)) (cDeriv g (γ t₀) v) 0 := by
    have h1 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, t)) (0 : ℝ) hfd
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_id' (0 : ℝ)))
    have h11 : fderiv ℝ (g ∘ Φ) (0, 0) (1, 1) = cDeriv g (γ t₀) v := by
      rw [show ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) by ext <;> norm_num, map_add, hd1, hd2,
        zero_add]
    rw [h11] at h1
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    have hs1 : γ (t₀ + s) = γ t₀ + s • γ₁ s := by
      simpa only [σ, add_zero] using hσ_eq s
    dsimp only [Function.comp_apply, Φ, σ]
    rw [← hs1]
  have hℓd : HasDerivAt (fun s : ℝ => g (σ s)) (ℓ (dfγ t₀)) 0 := by
    apply hasCurveDerivAt_real_iff.mp
    have h1 : HasCurveDerivAt (ℓ ∘ (f ∘ γ)) (ℓ (dfγ t₀)) t₀ := clm_hasCurveDerivAt ℓ hdfγ_t
    simpa only [HasCurveDerivAt, g, σ, Function.comp_apply, zero_add, add_zero] using h1
  exact hℓd.unique hdiag

lemma cDeriv_comp {E F G : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G] [T2Space G]
    (hF : IsConvenientSpace F) {U : Set E} (hU : IsCInftyOpen U)
    {V : Set F} (hV : IsCInftyOpen V) {f : E → F} (hf : IsCSmoothMap U f)
    {g : F → G} (hg : IsCSmoothMap V g) (hUV : MapsTo f U V)
    {x : E} (hx : x ∈ U) (v : E) :
    cDeriv (g ∘ f) x v = cDeriv g (f x) (cDeriv f x v) := by
  rcases exists_cutoff_curve hU (isCSmoothCurve_affine x v) (t₀ := 0) (by simpa using hx) with
    ⟨ε, c, hε, hc, hcU, hceq⟩
  have hfc : IsCSmoothCurve (f ∘ c) := hf c hc hcU
  have hfcV : range (f ∘ c) ⊆ V := by rintro _ ⟨s, rfl⟩; exact hUV (hcU ⟨s, rfl⟩)
  have hfc_d : HasCurveDerivAt (f ∘ c) (cDeriv f x v) 0 :=
    hasCurveDerivAt_congr
      (Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun s hs => by
        simp [Function.comp_apply, hceq s (by simpa [Real.dist_eq] using hs)]⟩)
      (hasCurveDerivAt_cDeriv hU hf hx v)
  have hc0 : c 0 = x := by simpa using hceq 0 (by simpa using hε)
  have hgfc := cDeriv_chain_curve hF hV hg hfc hfcV hfc_d
  simp only [Function.comp_apply, hc0] at hgfc
  have hloc : (fun s => g (f (c s))) =ᶠ[𝓝 (0 : ℝ)] fun s => (g ∘ f) (x + s • v) :=
    Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun s hs => by
      simp [Function.comp_apply, hceq s (by simpa [Real.dist_eq] using hs)]⟩
  exact HasCurveDerivAt.cDeriv_eq (hasCurveDerivAt_congr hloc hgfc)

lemma cDeriv_isCSmoothMap {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
    (hF : IsConvenientSpace F) {U : Set E} (hU : IsCInftyOpen U)
    {f : E → F} (hf : IsCSmoothMap U f) :
    IsCSmoothMap {p : E × E | p.1 ∈ U} (fun p : E × E => cDeriv f p.1 p.2) := by
  intro c hc hcU
  rcases isCSmoothCurve_prod_iff.mp hc with ⟨hc₁, hc₂⟩
  refine isCSmoothCurve_of_scalarwise hF fun ℓ => ?_
  let g : E → ℝ := ℓ ∘ f
  have hg : IsCSmoothMap U g := fun γ hγ hγU => clm_isCSmoothCurve ℓ (hf γ hγ hγU)
  let Φ : ℝ × ℝ → E := fun p => (c p.1).1 + p.2 • (c p.1).2
  have hΦ_sm : ∀ γ : ℝ → ℝ × ℝ, IsCSmoothCurve γ → IsCSmoothCurve (Φ ∘ γ) := fun γ hγ => by
    have hγ' := isCSmoothCurve_R2_iff.mp hγ
    exact isCSmoothCurve_add (isCSmoothCurve_comp_real hc₁ (contDiff_fst.comp hγ'))
      (isCSmoothCurve_smul (contDiff_snd.comp hγ')
        (isCSmoothCurve_comp_real hc₂ (contDiff_fst.comp hγ')))
  have hW_open : IsOpen (Φ ⁻¹' U) := isOpen_of_isCInftyOpen_R2 fun γ hγ => hU _ (hΦ_sm γ hγ)
  have hG_cd : ContDiffOn ℝ (⊤ : ℕ∞) (g ∘ Φ) (Φ ⁻¹' U) :=
    boman_R2 hW_open fun γ hγ hγW =>
      hg (Φ ∘ γ) (hΦ_sm γ hγ) (by rintro _ ⟨s, rfl⟩; exact hγW ⟨s, rfl⟩)
  have htW : ∀ t : ℝ, (t, (0 : ℝ)) ∈ Φ ⁻¹' U := fun t => by
    simpa [Φ] using hcU ⟨t, rfl⟩
  have heq : (ℓ ∘ (fun p : E × E => cDeriv f p.1 p.2) ∘ c) =
      fun t : ℝ => fderiv ℝ (g ∘ Φ) (t, 0) (0, 1) := by
    ext t
    simp only [Function.comp_apply]
    rw [clm_cDeriv ℓ hU hf (hcU ⟨t, rfl⟩)]
    have hfd : HasFDerivAt (g ∘ Φ) (fderiv ℝ (g ∘ Φ) (t, 0)) (t, 0) :=
      ((hG_cd.contDiffAt (hW_open.mem_nhds (htW t))).differentiableAt
        (by simp)).hasFDerivAt
    have hd := hfd.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id' (0 : ℝ)))
    exact HasCurveDerivAt.cDeriv_eq (hasCurveDerivAt_real_iff.mpr
      (hd.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [Φ, g])))
  rw [heq]
  rw [contDiff_iff_contDiffAt]
  intro t
  have hcd_f : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ (g ∘ Φ)) (t, 0) :=
    (hG_cd.fderiv_of_isOpen hW_open (mod_cast le_top)).contDiffAt (hW_open.mem_nhds (htW t))
  exact (hcd_f.comp t (contDiff_id.prodMk contDiff_const).contDiffAt).clm_apply contDiffAt_const

lemma isCInftyOpen_fst {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {U : Set E} (hU : IsCInftyOpen U) : IsCInftyOpen {p : E × F | p.1 ∈ U} :=
  fun c hc => hU (Prod.fst ∘ c) (isCSmoothCurve_prod_iff.mp hc).1

lemma cDeriv_prod_mk {E F G : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [T2Space F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [T2Space G]
    {U : Set E} (hU : IsCInftyOpen U) {f : E → F} (hf : IsCSmoothMap U f)
    {g : E → G} (hg : IsCSmoothMap U g) {x : E} (hx : x ∈ U) (v : E) :
    cDeriv (fun z => (f z, g z)) x v = (cDeriv f x v, cDeriv g x v) :=
  HasCurveDerivAt.cDeriv_eq (hasCurveDerivAt_prod_iff.mpr
    ⟨hasCurveDerivAt_cDeriv hU hf hx v, hasCurveDerivAt_cDeriv hU hg hx v⟩)

/-- Iterated second directional derivative `d²f(x)(v, w) := d(z ↦ df(z)w)(x)v`. -/
noncomputable def cDeriv2 {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (f : E → ℝ) (x v w : E) : ℝ :=
  cDeriv (fun z => cDeriv f z w) x v

lemma cDeriv2_bilin {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    {U : Set E} (hU : IsCInftyOpen U) {f : E → ℝ} (hf : IsCSmoothMap U f)
    {x : E} (hx : x ∈ U) :
    (∀ v₁ v₂ w, cDeriv2 f x (v₁ + v₂) w = cDeriv2 f x v₁ w + cDeriv2 f x v₂ w) ∧
    (∀ (r : ℝ) v w, cDeriv2 f x (r • v) w = r * cDeriv2 f x v w) ∧
    (∀ v w₁ w₂, cDeriv2 f x v (w₁ + w₂) = cDeriv2 f x v w₁ + cDeriv2 f x v w₂) ∧
    (∀ (r : ℝ) v w, cDeriv2 f x v (r • w) = r * cDeriv2 f x v w) := by
  have hdf_sm : ∀ w : E, IsCSmoothMap U (fun z => cDeriv f z w) := fun w c hc hcU =>
    cDeriv_isCSmoothMap realConvenientSpace.convenient hU hf (fun t => (c t, w))
      (isCSmoothCurve_prod_iff.mpr ⟨hc, isCSmoothCurve_const w⟩)
      (by rintro _ ⟨t, rfl⟩; exact hcU ⟨t, rfl⟩)
  refine ⟨fun v₁ v₂ w => cDeriv_add_right hU (hdf_sm w) hx v₁ v₂,
    fun r v w => cDeriv_smul_right hU (hdf_sm w) hx r v,
    fun v w₁ w₂ => ?_, fun r v w => ?_⟩
  · have hcongr : cDeriv2 f x v (w₁ + w₂) =
        cDeriv (fun z => cDeriv f z w₁ + cDeriv f z w₂) x v :=
      cDeriv_congr hU (fun z hz => cDeriv_add_right hU hf hz w₁ w₂) hx v
    rw [hcongr]
    exact HasCurveDerivAt.cDeriv_eq (hasCurveDerivAt_add
      (hasCurveDerivAt_cDeriv hU (hdf_sm w₁) hx v)
      (hasCurveDerivAt_cDeriv hU (hdf_sm w₂) hx v))
  · have hcongr : cDeriv2 f x v (r • w) = cDeriv (fun z => r * cDeriv f z w) x v :=
      cDeriv_congr hU (fun z hz => cDeriv_smul_right hU hf hz r w) hx v
    rw [hcongr]
    have hd := hasCurveDerivAt_real_iff.mp (hasCurveDerivAt_cDeriv hU (hdf_sm w) hx v)
    exact HasCurveDerivAt.cDeriv_eq (hasCurveDerivAt_real_iff.mpr (hd.const_mul r))

lemma cDeriv_apply_field {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    (hE : IsConvenientSpace E) {U : Set E} (hU : IsCInftyOpen U)
    {f : E → ℝ} (hf : IsCSmoothMap U f) {Y : E → E} (hY : IsCSmoothMap U Y)
    {x : E} (hx : x ∈ U) (v : E) :
    cDeriv (fun z => cDeriv f z (Y z)) x v =
      cDeriv2 f x v (Y x) + cDeriv f x (cDeriv Y x v) := by
  let ψ : E × E → ℝ := fun p => cDeriv f p.1 p.2
  have hψ : IsCSmoothMap {p : E × E | p.1 ∈ U} ψ :=
    cDeriv_isCSmoothMap realConvenientSpace.convenient hU hf
  have hUY : IsCSmoothMap U (fun z => (z, Y z)) := fun c hc hcU =>
    isCSmoothCurve_prod_iff.mpr ⟨hc, hY c hc hcU⟩
  have hcomp := cDeriv_comp (isConvenientSpace_prod hE hE) hU (isCInftyOpen_fst hU) hUY hψ
    (fun z hz => hz) hx v
  have hdY : cDeriv (fun z => (z, Y z)) x v = (v, cDeriv Y x v) := by
    exact (cDeriv_prod_mk hU (f := id) (fun _ hc _ => hc) hY hx v).trans (by rw [cDeriv_id])
  change cDeriv (ψ ∘ fun z => (z, Y z)) x v = _
  rw [hcomp, hdY,
    show (v, cDeriv Y x v) = (v, (0 : E)) + ((0 : E), cDeriv Y x v) by ext <;> simp,
    cDeriv_add_right (isCInftyOpen_fst hU) hψ hx]
  have h1 : cDeriv ψ (x, Y x) (v, 0) = cDeriv2 f x v (Y x) := by
    simp only [cDeriv, cDeriv2, ψ]
    congr 2; funext t; simp
  have h2 : cDeriv ψ (x, Y x) (0, cDeriv Y x v) = cDeriv f x (cDeriv Y x v) := by
    apply HasCurveDerivAt.cDeriv_eq
    refine (tendsto_const_nhds (x := cDeriv f x (cDeriv Y x v))).congr'
      (eventually_of_mem self_mem_nhdsWithin fun s (hs : s ≠ 0) => ?_)
    dsimp only [ψ]
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, zero_smul, add_zero, zero_add]
    rw [cDeriv_add_right hU hf hx, cDeriv_smul_right hU hf hx,
      add_sub_cancel_left, inv_smul_smul₀ hs]
  rw [h1, h2]

lemma second_order_chain_scalar {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    (hE : IsConvenientSpace E) {U : Set E} (hU : IsCInftyOpen U)
    {f : E → ℝ} (hf : IsCSmoothMap U f) {γ : ℝ → E} (hγ : IsCSmoothCurve γ)
    (hγU : range γ ⊆ U) {d₁ d₂ : ℝ → E}
    (hd₁ : ∀ t, HasCurveDerivAt γ (d₁ t) t) (hd₁_sm : IsCSmoothCurve d₁)
    (hd₂ : HasCurveDerivAt d₁ (d₂ 0) 0) :
    deriv (f ∘ γ) 0 = cDeriv f (γ 0) (d₁ 0) ∧
    deriv (deriv (f ∘ γ)) 0 = cDeriv2 f (γ 0) (d₁ 0) (d₁ 0) + cDeriv f (γ 0) (d₂ 0) := by
  have hfirst : ∀ t : ℝ, deriv (f ∘ γ) t = cDeriv f (γ t) (d₁ t) := fun t =>
    (hasCurveDerivAt_real_iff.mp (cDeriv_chain_curve hE hU hf hγ hγU (hd₁ t))).deriv
  refine ⟨hfirst 0, ?_⟩
  rw [funext hfirst]
  let ψ : E × E → ℝ := fun p => cDeriv f p.1 p.2
  have hψ : IsCSmoothMap {p : E × E | p.1 ∈ U} ψ :=
    cDeriv_isCSmoothMap realConvenientSpace.convenient hU hf
  let Γ : ℝ → E × E := fun t => (γ t, d₁ t)
  have hΓ : IsCSmoothCurve Γ := isCSmoothCurve_prod_iff.mpr ⟨hγ, hd₁_sm⟩
  have hΓ_d : HasCurveDerivAt Γ (d₁ 0, d₂ 0) 0 := hasCurveDerivAt_prod_iff.mpr ⟨hd₁ 0, hd₂⟩
  have hch := (hasCurveDerivAt_real_iff.mp
    (cDeriv_chain_curve (isConvenientSpace_prod hE hE) (isCInftyOpen_fst hU) hψ hΓ
      (by rintro _ ⟨t, rfl⟩; exact hγU ⟨t, rfl⟩) hΓ_d)).deriv
  change deriv (ψ ∘ Γ) 0 = _
  rw [hch, show (d₁ 0, d₂ 0) = (d₁ 0, (0 : E)) + ((0 : E), d₂ 0) by ext <;> simp,
    cDeriv_add_right (isCInftyOpen_fst hU) hψ (hγU ⟨0, rfl⟩)]
  have h2 : cDeriv ψ (γ 0, d₁ 0) (0, d₂ 0) = cDeriv f (γ 0) (d₂ 0) := by
    apply HasCurveDerivAt.cDeriv_eq
    refine (tendsto_const_nhds (x := cDeriv f (γ 0) (d₂ 0))).congr'
      (eventually_of_mem self_mem_nhdsWithin fun s (hs : s ≠ 0) => ?_)
    dsimp only [ψ]
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, zero_smul, add_zero, zero_add]
    rw [cDeriv_add_right hU hf (hγU ⟨0, rfl⟩),
      cDeriv_smul_right hU hf (hγU ⟨0, rfl⟩), add_sub_cancel_left,
      inv_smul_smul₀ hs]
  have h1 : cDeriv ψ (Γ 0) (d₁ 0, 0) = cDeriv2 f (γ 0) (d₁ 0) (d₁ 0) := by
    simp only [cDeriv, cDeriv2, ψ, Γ]
    congr 2; funext t; simp
  rw [h1, h2]

end ChainRule

/-! ### Section 5: Convenient manifolds, connectors, covariant Hessian, and Taylor expansion -/

section Manifolds

private lemma subChartInv_pos {X : Type*} {A : Type*} (M : ConvenientManifold X A)
    (W : Set X) (p₀ : X) (hp₀ : p₀ ∈ W) (α : A) (z : (M.chart α).model.Carrier)
    (h : (M.chart α).invFun z ∈ W) :
    subChartInv M W p₀ hp₀ α z = ⟨(M.chart α).invFun z, h⟩ :=
  @dif_pos ((M.chart α).invFun z ∈ W) (Classical.propDecidable _) h _ _ _

private lemma realSubInv_pos (I : Set ℝ) (t₀ : ℝ) (ht₀ : t₀ ∈ I) (t : ℝ) (ht : t ∈ I) :
    realSubInv I t₀ ht₀ t = ⟨t, ht⟩ :=
  @dif_pos (t ∈ I) (Classical.propDecidable _) ht _ _ _

universe u v w u' v' w'

lemma cInftyOpen_inter {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {U V : Set E} (hU : IsCInftyOpen U) (hV : IsCInftyOpen V) : IsCInftyOpen (U ∩ V) :=
  fun c hc => (hU c hc).inter (hV c hc)

lemma chart_overlap_triple_open {X : Type v} {A : Type w}
    (M : ConvenientManifold.{u, v, w} X A) (α β γ : A) :
    IsCInftyOpen ((M.chart γ).toFun '' ((M.chart α).dom ∩ (M.chart β).dom ∩ (M.chart γ).dom)) := by
  have heq : (M.chart γ).toFun '' ((M.chart α).dom ∩ (M.chart β).dom ∩ (M.chart γ).dom) =
      ((M.chart γ).toFun '' ((M.chart γ).dom ∩ (M.chart α).dom)) ∩
      ((M.chart γ).toFun '' ((M.chart γ).dom ∩ (M.chart β).dom)) := by
    ext z; constructor
    · rintro ⟨x, ⟨⟨hα, hβ⟩, hγ⟩, rfl⟩
      exact ⟨⟨x, ⟨hγ, hα⟩, rfl⟩, ⟨x, ⟨hγ, hβ⟩, rfl⟩⟩
    · rintro ⟨⟨x₁, ⟨hγ₁, hα₁⟩, h₁⟩, ⟨x₂, ⟨hγ₂, hβ₂⟩, h₂⟩⟩
      have hx : x₁ = x₂ := by
        have := congrArg (M.chart γ).invFun (h₁.trans h₂.symm)
        rwa [(M.chart γ).left_inv hγ₁, (M.chart γ).left_inv hγ₂] at this
      subst hx
      exact ⟨x₁, ⟨⟨hα₁, hβ₂⟩, hγ₁⟩, h₁⟩
  rw [heq]
  exact cInftyOpen_inter (M.compat γ α).1 (M.compat γ β).1

lemma chart_self_cDeriv {X : Type v} {A : Type w} (M : ConvenientManifold.{u, v, w} X A)
    (α : A) {x : X} (hx : x ∈ (M.chart α).dom) (v : (M.chart α).model.Carrier) :
    cDeriv ((M.chart α).toFun ∘ (M.chart α).invFun) ((M.chart α).toFun x) v = v := by
  have hc : cDeriv ((M.chart α).toFun ∘ (M.chart α).invFun) ((M.chart α).toFun x) v =
      cDeriv id ((M.chart α).toFun x) v :=
    cDeriv_congr (M.chart α).target_open
      (fun z hz => (M.chart α).right_inv hz) ((M.chart α).mapsTo hx) v
  rw [hc, cDeriv_id]

lemma chart_cocycle_cDeriv {X : Type v} {A : Type w} (M : ConvenientManifold.{u, v, w} X A)
    (α β γ : A) {x : X} (hα : x ∈ (M.chart α).dom) (hβ : x ∈ (M.chart β).dom)
    (hγ : x ∈ (M.chart γ).dom) (v : (M.chart γ).model.Carrier) :
    cDeriv ((M.chart α).toFun ∘ (M.chart γ).invFun) ((M.chart γ).toFun x) v =
      cDeriv ((M.chart α).toFun ∘ (M.chart β).invFun) ((M.chart β).toFun x)
        (cDeriv ((M.chart β).toFun ∘ (M.chart γ).invFun) ((M.chart γ).toFun x) v) := by
  let U₃ := (M.chart γ).toFun '' ((M.chart α).dom ∩ (M.chart β).dom ∩ (M.chart γ).dom)
  have hU₃ : IsCInftyOpen U₃ := chart_overlap_triple_open M α β γ
  have hx₃ : (M.chart γ).toFun x ∈ U₃ := ⟨x, ⟨⟨hα, hβ⟩, hγ⟩, rfl⟩
  have heq : Set.EqOn ((M.chart α).toFun ∘ (M.chart γ).invFun)
      (((M.chart α).toFun ∘ (M.chart β).invFun) ∘ ((M.chart β).toFun ∘ (M.chart γ).invFun))
      U₃ := by
    rintro _ ⟨y, ⟨⟨_, hyβ⟩, hyγ⟩, rfl⟩
    simp only [Function.comp_apply, (M.chart γ).left_inv hyγ, (M.chart β).left_inv hyβ]
  rw [cDeriv_congr hU₃ heq hx₃ v,
    cDeriv_comp (M.chart β).model.convenient hU₃ (M.compat β α).1
      (fun c hc hcU => (M.compat γ β).2.2.1 c hc fun _ ⟨t, ht⟩ => by
        rcases hcU ⟨t, ht⟩ with ⟨y, ⟨⟨_, hyβ⟩, hyγ⟩, hy⟩
        exact ⟨y, ⟨hyγ, hyβ⟩, hy⟩)
      (M.compat β α).2.2.1
      (fun _ ⟨y, ⟨⟨hyα, hyβ⟩, hyγ⟩, hy⟩ => by
        rw [← hy]; simp only [Function.comp_apply, (M.chart γ).left_inv hyγ]
        exact ⟨y, ⟨hyβ, hyα⟩, rfl⟩)
      hx₃ v]
  simp only [Function.comp_apply, (M.chart γ).left_inv hγ]

lemma tangentRel_equivalence {X : Type v} {A : Type w}
    (M : ConvenientManifold.{u, v, w} X A) : Equivalence (TangentRel M) where
  refl a := ⟨rfl, (chart_self_cDeriv M a.chartIdx a.base_mem a.vec).symm⟩
  symm {a b} h := by
    rcases h with ⟨hbase, hvec⟩
    refine ⟨hbase.symm, ?_⟩
    have hcoc := chart_cocycle_cDeriv M b.chartIdx a.chartIdx b.chartIdx
      b.base_mem (hbase ▸ a.base_mem) b.base_mem b.vec
    rw [hvec, hbase, ← hcoc, chart_self_cDeriv M b.chartIdx b.base_mem b.vec]
  trans {a b c} h₁ h₂ := by
    rcases h₁ with ⟨hb₁, hv₁⟩
    rcases h₂ with ⟨hb₂, hv₂⟩
    refine ⟨hb₁.trans hb₂, ?_⟩
    rw [hv₁, hv₂, hb₂, ← chart_cocycle_cDeriv M a.chartIdx b.chartIdx c.chartIdx
      (hb₁.trans hb₂ ▸ a.base_mem) (hb₂ ▸ b.base_mem) c.base_mem c.vec]

lemma tangentRel_of_quot_eq {X : Type v} {A : Type w} (M : ConvenientManifold.{u, v, w} X A)
    {a b : TangentRep M} (h : Quot.mk (TangentRel M) a = Quot.mk (TangentRel M) b) :
    TangentRel M a b :=
  (Equivalence.eqvGen_iff (tangentRel_equivalence M)).mp (Quot.eq.mp h)

lemma tangentProj_mk {X : Type v} {A : Type w} (M : ConvenientManifold.{u, v, w} X A)
    (r : TangentRep M) : tangentProj M (Quot.mk (TangentRel M) r) = r.base := rfl

lemma tmFiberCoord_mk {X : Type v} {A : Type w} (M : ConvenientManifold.{u, v, w} X A)
    (α : A) {x : X} (hx : x ∈ (M.chart α).dom) (v : (M.chart α).model.Carrier) :
    tmFiberCoord M α (Quot.mk (TangentRel M) ⟨α, x, hx, v⟩) = v := by
  let ξ := Quot.mk (TangentRel M) ⟨α, x, hx, v⟩
  have hrel : TangentRel M ⟨α, x, hx, v⟩ (Classical.choose (Quot.exists_rep ξ)) :=
    tangentRel_of_quot_eq M (Classical.choose_spec (Quot.exists_rep ξ)).symm
  exact hrel.2.symm

lemma tmFiberCoord_change {X : Type v} {A : Type w} (M : ConvenientManifold.{u, v, w} X A)
    (α β : A) {ξ : TangentBundle M}
    (hα : tangentProj M ξ ∈ (M.chart α).dom) (hβ : tangentProj M ξ ∈ (M.chart β).dom) :
    tmFiberCoord M α ξ =
      cDeriv ((M.chart α).toFun ∘ (M.chart β).invFun)
        ((M.chart β).toFun (tangentProj M ξ)) (tmFiberCoord M β ξ) := by
  let r := Classical.choose (Quot.exists_rep ξ)
  have hr : Quot.mk (TangentRel M) r = ξ := Classical.choose_spec (Quot.exists_rep ξ)
  have hbase : r.base = tangentProj M ξ := by rw [← hr]; rfl
  change cDeriv ((M.chart α).toFun ∘ (M.chart r.chartIdx).invFun)
      ((M.chart r.chartIdx).toFun r.base) r.vec = _
  have hcoc := chart_cocycle_cDeriv M α β r.chartIdx
    (hbase.symm ▸ hα) (hbase.symm ▸ hβ) r.base_mem r.vec
  have hfb : tmFiberCoord M β ξ =
      cDeriv ((M.chart β).toFun ∘ (M.chart r.chartIdx).invFun)
        ((M.chart r.chartIdx).toFun r.base) r.vec := rfl
  rw [hcoc, ← hfb, hbase]

lemma quot_mk_tmFiberCoord {X : Type v} {A : Type w} (M : ConvenientManifold.{u, v, w} X A)
    (α : A) {ξ : TangentBundle M} (hα : tangentProj M ξ ∈ (M.chart α).dom) :
    Quot.mk (TangentRel M) ⟨α, tangentProj M ξ, hα, tmFiberCoord M α ξ⟩ = ξ := by
  let r := Classical.choose (Quot.exists_rep ξ)
  have hr : Quot.mk (TangentRel M) r = ξ := Classical.choose_spec (Quot.exists_rep ξ)
  have hbase : tangentProj M ξ = r.base := by rw [← hr]; exact tangentProj_mk M r
  conv_rhs => rw [← hr]
  apply Quot.sound
  exact ⟨hbase, rfl⟩

lemma chart_transition_linear {X : Type v} {A : Type w} (M : ConvenientManifold.{u, v, w} X A)
    (α β : A) {x : X} (hα : x ∈ (M.chart α).dom) (hβ : x ∈ (M.chart β).dom) :
    (∀ v₁ v₂, cDeriv ((M.chart α).toFun ∘ (M.chart β).invFun) ((M.chart β).toFun x) (v₁ + v₂) =
      cDeriv ((M.chart α).toFun ∘ (M.chart β).invFun) ((M.chart β).toFun x) v₁ +
      cDeriv ((M.chart α).toFun ∘ (M.chart β).invFun) ((M.chart β).toFun x) v₂) ∧
    (∀ (r : ℝ) v, cDeriv ((M.chart α).toFun ∘ (M.chart β).invFun) ((M.chart β).toFun x) (r • v) =
      r • cDeriv ((M.chart α).toFun ∘ (M.chart β).invFun) ((M.chart β).toFun x) v) :=
  ⟨cDeriv_add_right (M.compat β α).1 (M.compat β α).2.2.1 ⟨x, ⟨hβ, hα⟩, rfl⟩,
   cDeriv_smul_right (M.compat β α).1 (M.compat β α).2.2.1 ⟨x, ⟨hβ, hα⟩, rfl⟩⟩

lemma tmFiberCoord_add {X : Type v} {A : Type w} (M : ConvenientManifold.{u, v, w} X A)
    (α : A) {p : X} (hp : p ∈ (M.chart α).dom) {ξ η : TangentBundle M}
    (hξ : tangentProj M ξ = p) (hη : tangentProj M η = p) :
    tmFiberCoord M α (tangentAdd M ξ η) = tmFiberCoord M α ξ + tmFiberCoord M α η := by
  let β := Classical.choose (M.cover (tangentProj M ξ))
  have hβ : tangentProj M ξ ∈ (M.chart β).dom := Classical.choose_spec (M.cover (tangentProj M ξ))
  have hrel : Quot.mk (TangentRel M) ⟨α, p, hp, tmFiberCoord M α ξ + tmFiberCoord M α η⟩ =
      tangentAdd M ξ η := by
    apply Quot.sound
    refine ⟨hξ.symm, ?_⟩
    change tmFiberCoord M α ξ + tmFiberCoord M α η =
      cDeriv ((M.chart α).toFun ∘ (M.chart β).invFun) ((M.chart β).toFun (tangentProj M ξ))
        (tmFiberCoord M β ξ + tmFiberCoord M β η)
    rw [(chart_transition_linear M α β (hξ.symm ▸ hp) hβ).1,
      ← tmFiberCoord_change M α β (hξ.symm ▸ hp) hβ]
    have hηβ : tangentProj M η ∈ (M.chart β).dom := hη.symm ▸ hξ ▸ hβ
    have := tmFiberCoord_change M α β (hη.symm ▸ hp) hηβ
    rw [hη, ← hξ] at this
    rw [← this]
  rw [← hrel, tmFiberCoord_mk]

lemma tmFiberCoord_smul {X : Type v} {A : Type w} (M : ConvenientManifold.{u, v, w} X A)
    (α : A) {p : X} (hp : p ∈ (M.chart α).dom) (r : ℝ) {ξ : TangentBundle M}
    (hξ : tangentProj M ξ = p) :
    tmFiberCoord M α (tangentSMul M r ξ) = r • tmFiberCoord M α ξ := by
  let β := Classical.choose (M.cover (tangentProj M ξ))
  have hβ : tangentProj M ξ ∈ (M.chart β).dom := Classical.choose_spec (M.cover (tangentProj M ξ))
  have hrel : Quot.mk (TangentRel M) ⟨α, p, hp, r • tmFiberCoord M α ξ⟩ =
      tangentSMul M r ξ := by
    apply Quot.sound
    refine ⟨hξ.symm, ?_⟩
    change r • tmFiberCoord M α ξ =
      cDeriv ((M.chart α).toFun ∘ (M.chart β).invFun) ((M.chart β).toFun (tangentProj M ξ))
        (r • tmFiberCoord M β ξ)
    rw [(chart_transition_linear M α β (hξ.symm ▸ hp) hβ).2,
      ← tmFiberCoord_change M α β (hξ.symm ▸ hp) hβ]
  rw [← hrel, tmFiberCoord_mk]

lemma differential_eq_chart {X : Type v} {A : Type w} (M : ConvenientManifold.{u, v, w} X A)
    {ϕ : X → ℝ} (hϕ : IsSmoothScalar M ϕ) (α : A) {ξ : TangentBundle M}
    (hα : tangentProj M ξ ∈ (M.chart α).dom) :
    differential M ϕ ξ =
      cDeriv (ϕ ∘ (M.chart α).invFun) ((M.chart α).toFun (tangentProj M ξ))
        (tmFiberCoord M α ξ) := by
  let r := Classical.choose (Quot.exists_rep ξ)
  have hr : Quot.mk (TangentRel M) r = ξ := Classical.choose_spec (Quot.exists_rep ξ)
  have hbase : r.base = tangentProj M ξ := by rw [← hr]; rfl
  change cDeriv (ϕ ∘ (M.chart r.chartIdx).invFun) ((M.chart r.chartIdx).toFun r.base) r.vec = _
  let U₂ := (M.chart r.chartIdx).toFun '' ((M.chart r.chartIdx).dom ∩ (M.chart α).dom)
  have hU₂ : IsCInftyOpen U₂ := (M.compat r.chartIdx α).1
  have hx₂ : (M.chart r.chartIdx).toFun r.base ∈ U₂ :=
    ⟨r.base, ⟨r.base_mem, hbase.symm ▸ hα⟩, rfl⟩
  have heq : Set.EqOn (ϕ ∘ (M.chart r.chartIdx).invFun)
      ((ϕ ∘ (M.chart α).invFun) ∘ ((M.chart α).toFun ∘ (M.chart r.chartIdx).invFun)) U₂ := by
    rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
    simp only [Function.comp_apply, (M.chart r.chartIdx).left_inv hy1, (M.chart α).left_inv hy2]
  rw [cDeriv_congr hU₂ heq hx₂ r.vec,
    cDeriv_comp (M.chart α).model.convenient hU₂ (M.chart α).target_open
      (M.compat r.chartIdx α).2.2.1 (hϕ α)
      (fun _ ⟨y, ⟨hy1, hy2⟩, hy⟩ => by
        rw [← hy]; simp only [Function.comp_apply, (M.chart r.chartIdx).left_inv hy1]
        exact (M.chart α).mapsTo hy2)
      hx₂ r.vec]
  have hfa : tmFiberCoord M α ξ =
      cDeriv ((M.chart α).toFun ∘ (M.chart r.chartIdx).invFun)
        ((M.chart r.chartIdx).toFun r.base) r.vec := rfl
  simp only [Function.comp_apply, (M.chart r.chartIdx).left_inv r.base_mem]
  rw [← hfa, hbase]

lemma differential_mk {X : Type v} {A : Type w} (M : ConvenientManifold.{u, v, w} X A)
    {ϕ : X → ℝ} (hϕ : IsSmoothScalar M ϕ) (α : A) {x : X} (hx : x ∈ (M.chart α).dom)
    (v : (M.chart α).model.Carrier) :
    differential M ϕ (Quot.mk (TangentRel M) ⟨α, x, hx, v⟩) =
      cDeriv (ϕ ∘ (M.chart α).invFun) ((M.chart α).toFun x) v := by
  let ξ : TangentBundle M := Quot.mk (TangentRel M) ⟨α, x, hx, v⟩
  have hpr : tangentProj M ξ = x := tangentProj_mk M _
  rw [differential_eq_chart M hϕ α (ξ := ξ) (by rwa [hpr]), hpr, tmFiberCoord_mk]

lemma local_smooth_of_isManifoldSmooth {Y : Type v'} {B : Type w'} {X : Type v} {A : Type w}
    {N : ConvenientManifold.{u', v', w'} Y B} {M : ConvenientManifold.{u, v, w} X A}
    {g : Y → X} (hg : IsManifoldSmooth N M g) (q : Y) (γ : B) (hq : q ∈ (N.chart γ).dom)
    (α : A) (hgq : g q ∈ (M.chart α).dom) :
    ∃ U : Set (N.chart γ).model.Carrier,
      IsCInftyOpen U ∧ (N.chart γ).toFun q ∈ U ∧ U ⊆ (N.chart γ).target ∧
      (∀ z ∈ U, g ((N.chart γ).invFun z) ∈ (M.chart α).dom) ∧
      IsCSmoothMap U ((M.chart α).toFun ∘ g ∘ (N.chart γ).invFun) := by
  rcases hg q α hgq with ⟨δ, W, hqW, hWδ, hgW, hWo, hWsm⟩
  let U := ((N.chart γ).toFun '' ((N.chart γ).dom ∩ (N.chart δ).dom)) ∩
    (((N.chart δ).toFun ∘ (N.chart γ).invFun) ⁻¹' ((N.chart δ).toFun '' W))
  have hUo : IsCInftyOpen U := fun c hc => by
    have ho1 : IsOpen (c ⁻¹' ((N.chart γ).toFun '' ((N.chart γ).dom ∩ (N.chart δ).dom))) :=
      (N.compat γ δ).1 c hc
    rw [preimage_inter]
    refine isOpen_iff_mem_nhds.mpr fun t₀ ⟨ht1, ht2⟩ => ?_
    rcases exists_cutoff_curve (N.compat γ δ).1 hc ht1 with ⟨ε, σ, hε, hσ, hσU, hσeq⟩
    have hcomp_sm : IsCSmoothCurve (((N.chart δ).toFun ∘ (N.chart γ).invFun) ∘ σ) :=
      (N.compat γ δ).2.2.1 σ hσ hσU
    have ho2 : IsOpen ((((N.chart δ).toFun ∘ (N.chart γ).invFun) ∘ σ) ⁻¹'
        ((N.chart δ).toFun '' W)) := hWo _ hcomp_sm
    have h02 : (0 : ℝ) ∈ (((N.chart δ).toFun ∘ (N.chart γ).invFun) ∘ σ) ⁻¹'
        ((N.chart δ).toFun '' W) := by
      have : σ 0 = c t₀ := by simpa using hσeq 0 (by simpa using hε)
      simpa [Function.comp_apply, this] using ht2
    rcases Metric.isOpen_iff.mp ho2 0 h02 with ⟨η, hη, hηb⟩
    refine Filter.inter_mem (ho1.mem_nhds ht1)
      (Metric.eventually_nhds_iff.mpr ⟨min ε η, lt_min hε hη, fun t ht => ?_⟩)
    have hdt : |t - t₀| < min ε η := by simpa [Real.dist_eq] using ht
    have hceq : c t = σ (t - t₀) := by
      rw [hσeq (t - t₀) (lt_of_lt_of_le hdt (min_le_left _ _))]; ring_nf
    have hmem := hηb (a := t - t₀) (by
      simpa [Real.dist_eq] using lt_of_lt_of_le hdt (min_le_right _ _))
    simpa [Function.comp_apply, hceq] using hmem
  have hqU : (N.chart γ).toFun q ∈ U := by
    refine ⟨⟨q, ⟨hq, hWδ hqW⟩, rfl⟩, ?_⟩
    simp only [mem_preimage, Function.comp_apply, (N.chart γ).left_inv hq]
    exact ⟨q, hqW, rfl⟩
  have hinvW : ∀ z ∈ U, (N.chart γ).invFun z ∈ W := by
    rintro z ⟨⟨y, ⟨hyγ, hyδ⟩, rfl⟩, ⟨y', hy'W, hy'eq⟩⟩
    simp only [Function.comp_apply, (N.chart γ).left_inv hyγ] at hy'eq ⊢
    have : y' = y := by
      have := congrArg (N.chart δ).invFun hy'eq
      rwa [(N.chart δ).left_inv (hWδ hy'W), (N.chart δ).left_inv hyδ] at this
    rwa [← this]
  refine ⟨U, hUo, hqU, ?_, fun z hz => hgW (hinvW z hz), fun c hc hcU => ?_⟩
  · rintro _ ⟨⟨y, ⟨hyγ, _⟩, rfl⟩, _⟩; exact (N.chart γ).mapsTo hyγ
  · have hc1 : range c ⊆ (N.chart γ).toFun '' ((N.chart γ).dom ∩ (N.chart δ).dom) :=
      fun _ ⟨t, ht⟩ => (hcU ⟨t, ht⟩).1
    have htrans : IsCSmoothCurve (((N.chart δ).toFun ∘ (N.chart γ).invFun) ∘ c) :=
      (N.compat γ δ).2.2.1 c hc hc1
    have hc2 : range (((N.chart δ).toFun ∘ (N.chart γ).invFun) ∘ c) ⊆ (N.chart δ).toFun '' W :=
      fun _ ⟨t, ht⟩ => ht ▸ (hcU ⟨t, rfl⟩).2
    have hres := hWsm _ htrans hc2
    refine (show (((M.chart α).toFun ∘ g ∘ (N.chart δ).invFun) ∘
        (((N.chart δ).toFun ∘ (N.chart γ).invFun) ∘ c)) =
        (((M.chart α).toFun ∘ g ∘ (N.chart γ).invFun) ∘ c) from funext fun t => ?_) ▸ hres
    have hWmem : (N.chart γ).invFun (c t) ∈ W := hinvW (c t) (hcU ⟨t, rfl⟩)
    simp only [Function.comp_apply, (N.chart δ).left_inv (hWδ hWmem)]

lemma local_smooth_of_isSmoothToTM {Y : Type v'} {B : Type w'} {X : Type v} {A : Type w}
    {N : ConvenientManifold.{u', v', w'} Y B} {M : ConvenientManifold.{u, v, w} X A}
    {s : Y → TangentBundle M} (hs : IsSmoothToTM M N s) (q : Y) (γ : B)
    (hq : q ∈ (N.chart γ).dom) (α : A) (hsq : tangentProj M (s q) ∈ (M.chart α).dom) :
    ∃ U : Set (N.chart γ).model.Carrier,
      IsCInftyOpen U ∧ (N.chart γ).toFun q ∈ U ∧ U ⊆ (N.chart γ).target ∧
      (∀ z ∈ U, tangentProj M (s ((N.chart γ).invFun z)) ∈ (M.chart α).dom) ∧
      IsCSmoothMap U (tangentChartToFun M α ∘ s ∘ (N.chart γ).invFun) := by
  rcases hs q α hsq with ⟨δ, W, hqW, hWδ, hsW, hWo, hWsm⟩
  let U := ((N.chart γ).toFun '' ((N.chart γ).dom ∩ (N.chart δ).dom)) ∩
    (((N.chart δ).toFun ∘ (N.chart γ).invFun) ⁻¹' ((N.chart δ).toFun '' W))
  have hUo : IsCInftyOpen U := fun c hc => by
    have ho1 := (N.compat γ δ).1 c hc
    rw [preimage_inter]
    refine isOpen_iff_mem_nhds.mpr fun t₀ ⟨ht1, ht2⟩ => ?_
    rcases exists_cutoff_curve (N.compat γ δ).1 hc ht1 with ⟨ε, σ, hε, hσ, hσU, hσeq⟩
    have ho2 := hWo _ ((N.compat γ δ).2.2.1 σ hσ hσU)
    have h02 : (0 : ℝ) ∈ (((N.chart δ).toFun ∘ (N.chart γ).invFun) ∘ σ) ⁻¹'
        ((N.chart δ).toFun '' W) := by
      have : σ 0 = c t₀ := by simpa using hσeq 0 (by simpa using hε)
      simpa [Function.comp_apply, this] using ht2
    rcases Metric.isOpen_iff.mp ho2 0 h02 with ⟨η, hη, hηb⟩
    refine Filter.inter_mem (ho1.mem_nhds ht1)
      (Metric.eventually_nhds_iff.mpr ⟨min ε η, lt_min hε hη, fun t ht => ?_⟩)
    have hdt : |t - t₀| < min ε η := by simpa [Real.dist_eq] using ht
    have hceq : c t = σ (t - t₀) := by
      rw [hσeq (t - t₀) (lt_of_lt_of_le hdt (min_le_left _ _))]; ring_nf
    simpa [Function.comp_apply, hceq] using
      hηb (a := t - t₀) (by simpa [Real.dist_eq] using lt_of_lt_of_le hdt (min_le_right _ _))
  have hqU : (N.chart γ).toFun q ∈ U :=
    ⟨⟨q, ⟨hq, hWδ hqW⟩, rfl⟩, by
      simp only [mem_preimage, Function.comp_apply, (N.chart γ).left_inv hq]
      exact ⟨q, hqW, rfl⟩⟩
  have hinvW : ∀ z ∈ U, (N.chart γ).invFun z ∈ W := by
    rintro z ⟨⟨y, ⟨hyγ, hyδ⟩, rfl⟩, ⟨y', hy'W, hy'eq⟩⟩
    simp only [Function.comp_apply, (N.chart γ).left_inv hyγ] at hy'eq ⊢
    have : y' = y := by
      have := congrArg (N.chart δ).invFun hy'eq
      rwa [(N.chart δ).left_inv (hWδ hy'W), (N.chart δ).left_inv hyδ] at this
    rwa [← this]
  refine ⟨U, hUo, hqU, ?_, fun z hz => hsW _ (hinvW z hz), fun c hc hcU => ?_⟩
  · rintro _ ⟨⟨y, ⟨hyγ, _⟩, rfl⟩, _⟩; exact (N.chart γ).mapsTo hyγ
  · have htrans := (N.compat γ δ).2.2.1 c hc (fun _ ⟨t, ht⟩ => (hcU ⟨t, ht⟩).1)
    have hres := hWsm _ htrans (fun _ ⟨t, ht⟩ => ht ▸ (hcU ⟨t, rfl⟩).2)
    refine (show ((tangentChartToFun M α ∘ s ∘ (N.chart δ).invFun) ∘
        (((N.chart δ).toFun ∘ (N.chart γ).invFun) ∘ c)) =
        ((tangentChartToFun M α ∘ s ∘ (N.chart γ).invFun) ∘ c) from funext fun t => ?_) ▸ hres
    simp only [Function.comp_apply, (N.chart δ).left_inv (hWδ (hinvW (c t) (hcU ⟨t, rfl⟩)))]

lemma tangentTransition_smooth {X : Type v} {A : Type w}
    (M : ConvenientManifold.{u, v, w} X A) (α β : A) :
    IsCSmoothMap {p : (M.chart β).model.Carrier × (M.chart β).model.Carrier |
        p.1 ∈ (M.chart β).toFun '' ((M.chart β).dom ∩ (M.chart α).dom)}
      (tangentTransition M α β) := by
  intro c hc hcU
  refine isCSmoothCurve_prod_iff.mpr ⟨?_, ?_⟩
  · exact (M.compat β α).2.2.1 (Prod.fst ∘ c) (isCSmoothCurve_prod_iff.mp hc).1
      (by rintro _ ⟨t, rfl⟩; exact hcU ⟨t, rfl⟩)
  · exact cDeriv_isCSmoothMap (M.chart α).model.convenient (M.compat β α).1
      (M.compat β α).2.2.1 c hc hcU

lemma tangentMapToTM_mk {X : Type v} {A : Type w} {Y : Type v'} {B : Type w'}
    (M : ConvenientManifold.{u, v, w} X A) (N : ConvenientManifold.{u', v', w'} Y B)
    {s : Y → TangentBundle M} (hs : IsSmoothToTM M N s)
    (γ : B) {q : Y} (hq : q ∈ (N.chart γ).dom) (v : (N.chart γ).model.Carrier)
    (α : A) (hα : tangentProj M (s q) ∈ (M.chart α).dom) :
    let dloc := cDeriv (tangentChartToFun M α ∘ s ∘ (N.chart γ).invFun)
      ((N.chart γ).toFun q) v
    tangentMapToTM M N s (Quot.mk (TangentRel N) ⟨γ, q, hq, v⟩) =
      Quot.mk (DoubleTangentRel M)
        ⟨α, tangentProj M (s q), hα, tmFiberCoord M α (s q), dloc.1, dloc.2⟩ := by
  intro dloc
  let ζ := Quot.mk (TangentRel N) ⟨γ, q, hq, v⟩
  let r := Classical.choose (Quot.exists_rep ζ)
  have hr : TangentRel N r ⟨γ, q, hq, v⟩ :=
    tangentRel_of_quot_eq N (Classical.choose_spec (Quot.exists_rep ζ))
  have hrbase : r.base = q := hr.1
  let p := tangentProj M (s r.base)
  let β := Classical.choose (M.cover p)
  have hβ : p ∈ (M.chart β).dom := Classical.choose_spec (M.cover p)
  apply Quot.sound
  refine ⟨congrArg (fun z => tangentProj M (s z)) hrbase, ?_, ?_⟩
  · change tmFiberCoord M β (s r.base) =
      cDeriv ((M.chart β).toFun ∘ (M.chart α).invFun)
        ((M.chart α).toFun (tangentProj M (s q))) (tmFiberCoord M α (s q))
    rw [hrbase]
    exact tmFiberCoord_change M β α (ξ := s q) (by rwa [← hrbase]) hα
  · rcases local_smooth_of_isSmoothToTM hs q γ hq α hα with ⟨U₁, hU₁, hqU₁, _, hsU₁, hsm₁⟩
    rcases local_smooth_of_isSmoothToTM hs q γ hq β (by simpa [p, hrbase] using hβ) with
      ⟨U₂, hU₂, hqU₂, _, hsU₂, hsm₂⟩
    let U₃ := (N.chart γ).toFun '' ((N.chart γ).dom ∩ (N.chart r.chartIdx).dom)
    rcases local_smooth_of_isSmoothToTM hs r.base r.chartIdx r.base_mem β hβ with
      ⟨Vr, hVr, hrVr, _, _, hsmr⟩
    let U₀ := (U₁ ∩ U₂) ∩ (U₃ ∩ (((N.chart r.chartIdx).toFun ∘ (N.chart γ).invFun) ⁻¹' Vr))
    have hU₀ : IsCInftyOpen U₀ := by
      refine cInftyOpen_inter (cInftyOpen_inter hU₁ hU₂) (fun c hc => ?_)
      rw [preimage_inter]
      have ho1 := (N.compat γ r.chartIdx).1 c hc
      refine isOpen_iff_mem_nhds.mpr fun t₀ ⟨ht1, ht2⟩ => ?_
      rcases exists_cutoff_curve (N.compat γ r.chartIdx).1 hc ht1 with ⟨ε, σ, hε, hσ, hσU, hσeq⟩
      have ho2 := hVr _ ((N.compat γ r.chartIdx).2.2.1 σ hσ hσU)
      have h02 : (0 : ℝ) ∈ (((N.chart r.chartIdx).toFun ∘ (N.chart γ).invFun) ∘ σ) ⁻¹' Vr := by
        have : σ 0 = c t₀ := by simpa using hσeq 0 (by simpa using hε)
        simpa [Function.comp_apply, this] using ht2
      rcases Metric.isOpen_iff.mp ho2 0 h02 with ⟨η, hη, hηb⟩
      refine Filter.inter_mem (ho1.mem_nhds ht1)
        (Metric.eventually_nhds_iff.mpr ⟨min ε η, lt_min hε hη, fun t ht => ?_⟩)
      have hdt : |t - t₀| < min ε η := by simpa [Real.dist_eq] using ht
      have hceq : c t = σ (t - t₀) := by
        rw [hσeq (t - t₀) (lt_of_lt_of_le hdt (min_le_left _ _))]; ring_nf
      simpa [Function.comp_apply, hceq] using
        hηb (a := t - t₀) (by simpa [Real.dist_eq] using lt_of_lt_of_le hdt (min_le_right _ _))
    have hqU₀ : (N.chart γ).toFun q ∈ U₀ :=
      ⟨⟨hqU₁, hqU₂⟩, ⟨⟨q, ⟨hq, hrbase ▸ r.base_mem⟩, rfl⟩, by
        simp only [mem_preimage, Function.comp_apply, (N.chart γ).left_inv hq]
        rwa [← hrbase]⟩⟩
    -- LHS: cDeriv (Tu_β ∘ s ∘ u_r⁻¹) (u_r r.base) r.vec = cDeriv (Tu_β ∘ s ∘ u_γ⁻¹) (u_γ q) v
    have hlhs : cDeriv (tangentChartToFun M β ∘ s ∘ (N.chart r.chartIdx).invFun)
        ((N.chart r.chartIdx).toFun r.base) r.vec =
        cDeriv (tangentChartToFun M β ∘ s ∘ (N.chart γ).invFun) ((N.chart γ).toFun q) v := by
      rw [hr.2, hrbase]
      have hcomp := cDeriv_comp (N.chart r.chartIdx).model.convenient hU₀ hVr
        (fun c hc hcU => (N.compat γ r.chartIdx).2.2.1 c hc fun _ ⟨t, ht⟩ => (hcU ⟨t, ht⟩).2.1)
        hsmr (fun _ hz => hz.2.2) hqU₀ v
      simp only [Function.comp_apply, (N.chart γ).left_inv hq] at hcomp
      rw [← hcomp]
      refine cDeriv_congr hU₀ (fun z hz => ?_) hqU₀ v
      rcases hz.2.1 with ⟨y, ⟨hyγ, hyr⟩, rfl⟩
      simp only [Function.comp_apply, (N.chart γ).left_inv hyγ, (N.chart r.chartIdx).left_inv hyr]
    -- RHS: cDeriv (Tu_β ∘ s ∘ u_γ⁻¹) = cDeriv (Tu_{βα} ∘ (Tu_α ∘ s ∘ u_γ⁻¹))
    have hrhs : cDeriv (tangentChartToFun M β ∘ s ∘ (N.chart γ).invFun) ((N.chart γ).toFun q) v =
        cDeriv (tangentTransition M β α)
          ((M.chart α).toFun (tangentProj M (s q)), tmFiberCoord M α (s q)) dloc := by
      have heq : Set.EqOn (tangentChartToFun M β ∘ s ∘ (N.chart γ).invFun)
          (tangentTransition M β α ∘ (tangentChartToFun M α ∘ s ∘ (N.chart γ).invFun)) U₀ := by
        intro z hz
        have h1 : tangentProj M (s ((N.chart γ).invFun z)) ∈ (M.chart α).dom := hsU₁ z hz.1.1
        have h2 : tangentProj M (s ((N.chart γ).invFun z)) ∈ (M.chart β).dom := hsU₂ z hz.1.2
        simp only [Function.comp_apply, tangentChartToFun, tangentTransition,
          (M.chart α).left_inv h1, tmFiberCoord_change M β α h2 h1]
      rw [cDeriv_congr hU₀ heq hqU₀ v]
      have hcomp := cDeriv_comp
        (isConvenientSpace_prod (M.chart α).model.convenient (M.chart α).model.convenient)
        hU₀ (isCInftyOpen_fst (M.compat α β).1)
        (fun c hc hcU => hsm₁ c hc fun _ ⟨t, ht⟩ => (hcU ⟨t, ht⟩).1.1)
        (tangentTransition_smooth M β α)
        (fun z hz => ⟨tangentProj M (s ((N.chart γ).invFun z)),
          ⟨hsU₁ z hz.1.1, hsU₂ z hz.1.2⟩, rfl⟩)
        hqU₀ v
      simp only [Function.comp_apply, (N.chart γ).left_inv hq, tangentChartToFun] at hcomp
      exact hcomp
    exact hlhs.trans hrhs

/-- Local Christoffel bilinear map `Γ^α_x(ξ, y)` of a linear connector `K` in chart `α`. -/
noncomputable def localChristoffel {X : Type v} {A : Type w}
    (M : ConvenientManifold.{u, v, w} X A) (K : LinearConnector M)
    (α : A) (x : X) (hx : x ∈ (M.chart α).dom)
    (ξ y : (M.chart α).model.Carrier) : (M.chart α).model.Carrier :=
  tmFiberCoord M α (K.toFun (Quot.mk (DoubleTangentRel M) ⟨α, x, hx, y, ξ, 0⟩))

lemma connector_local_decomp {X : Type v} {A : Type w}
    (M : ConvenientManifold.{u, v, w} X A) (K : LinearConnector M)
    (α : A) (x : X) (hx : x ∈ (M.chart α).dom)
    (y ξ w : (M.chart α).model.Carrier) :
    tmFiberCoord M α (K.toFun (Quot.mk (DoubleTangentRel M) ⟨α, x, hx, y, ξ, w⟩)) =
      w + localChristoffel M K α x hx ξ y := by
  have hsplit : K.toFun (Quot.mk (DoubleTangentRel M) ⟨α, x, hx, y, ξ, w⟩) =
      tangentAdd M (K.toFun (Quot.mk (DoubleTangentRel M) ⟨α, x, hx, y, 0, w⟩))
        (K.toFun (Quot.mk (DoubleTangentRel M) ⟨α, x, hx, y, ξ, 0⟩)) := by
    have := K.linear₁_add α x hx y 0 w ξ 0
    simpa using this
  rw [hsplit, tmFiberCoord_add M α hx (K.proj_eq α x hx y 0 w) (K.proj_eq α x hx y ξ 0),
    K.comp_verticalLift α x hx y w, tmFiberCoord_mk]
  rfl

lemma localChristoffel_bilin {X : Type v} {A : Type w}
    (M : ConvenientManifold.{u, v, w} X A) (K : LinearConnector M)
    (α : A) (x : X) (hx : x ∈ (M.chart α).dom) :
    (∀ ξ₁ ξ₂ y, localChristoffel M K α x hx (ξ₁ + ξ₂) y =
      localChristoffel M K α x hx ξ₁ y + localChristoffel M K α x hx ξ₂ y) ∧
    (∀ (r : ℝ) ξ y, localChristoffel M K α x hx (r • ξ) y =
      r • localChristoffel M K α x hx ξ y) ∧
    (∀ ξ y₁ y₂, localChristoffel M K α x hx ξ (y₁ + y₂) =
      localChristoffel M K α x hx ξ y₁ + localChristoffel M K α x hx ξ y₂) ∧
    (∀ (r : ℝ) ξ y, localChristoffel M K α x hx ξ (r • y) =
      r • localChristoffel M K α x hx ξ y) := by
  refine ⟨fun ξ₁ ξ₂ y => ?_, fun r ξ y => ?_, fun ξ y₁ y₂ => ?_, fun r ξ y => ?_⟩
  · simp only [localChristoffel]
    have := K.linear₁_add α x hx y ξ₁ 0 ξ₂ 0
    rw [add_zero] at this; rw [this]
    exact tmFiberCoord_add M α hx (K.proj_eq _ _ _ _ _ _) (K.proj_eq _ _ _ _ _ _)
  · simp only [localChristoffel]
    have := K.linear₁_smul α x hx r y ξ 0
    rw [smul_zero] at this; rw [this]
    exact tmFiberCoord_smul M α hx r (K.proj_eq _ _ _ _ _ _)
  · simp only [localChristoffel]
    have := K.linear₂_add α x hx y₁ y₂ ξ 0 0
    rw [add_zero] at this; rw [this]
    exact tmFiberCoord_add M α hx (K.proj_eq _ _ _ _ _ _) (K.proj_eq _ _ _ _ _ _)
  · simp only [localChristoffel]
    have := K.linear₂_smul α x hx r y ξ 0
    rw [smul_zero] at this; rw [this]
    exact tmFiberCoord_smul M α hx r (K.proj_eq _ _ _ _ _ _)

lemma chart_dom_isManifoldOpen {X : Type v} {A : Type w}
    (M : ConvenientManifold.{u, v, w} X A) (α : A) :
    IsManifoldOpen M (M.chart α).dom := fun β => by
  rw [inter_comm]; exact (M.compat β α).1

lemma openSubTangentIncl_coord {X : Type v} {A : Type w}
    (M : ConvenientManifold.{u, v, w} X A) (W : Set X) (hW : IsManifoldOpen M W)
    (p₀ : X) (hp₀ : p₀ ∈ W) (α : A)
    {ξ : TangentBundle (openSubmanifold M W hW p₀ hp₀)}
    (hα : (tangentProj (openSubmanifold M W hW p₀ hp₀) ξ).1 ∈ (M.chart α).dom) :
    tmFiberCoord M α (openSubTangentIncl M W hW p₀ hp₀ ξ) =
      tmFiberCoord (openSubmanifold M W hW p₀ hp₀) α ξ := by
  let U := openSubmanifold M W hW p₀ hp₀
  let r := Classical.choose (Quot.exists_rep ξ)
  have hr : Quot.mk (TangentRel U) r = ξ := Classical.choose_spec (Quot.exists_rep ξ)
  have hrbase : r.base = tangentProj U ξ := by rw [← hr]; rfl
  have h1 : tmFiberCoord M α (openSubTangentIncl M W hW p₀ hp₀ ξ) =
      cDeriv ((M.chart α).toFun ∘ (M.chart r.chartIdx).invFun)
        ((M.chart r.chartIdx).toFun r.base.1) r.vec := by
    have heq : openSubTangentIncl M W hW p₀ hp₀ ξ =
        Quot.mk (TangentRel M) ⟨r.chartIdx, r.base.1, r.base_mem, r.vec⟩ := rfl
    let ξM : TangentBundle M := Quot.mk (TangentRel M) ⟨r.chartIdx, r.base.1, r.base_mem, r.vec⟩
    have hpM : tangentProj M ξM = r.base.1 := tangentProj_mk M _
    have hfm : tmFiberCoord M r.chartIdx ξM = r.vec :=
      tmFiberCoord_mk M r.chartIdx r.base_mem r.vec
    rw [show openSubTangentIncl M W hW p₀ hp₀ ξ = ξM from heq,
      tmFiberCoord_change M α r.chartIdx (ξ := ξM) (by rw [hpM, hrbase]; exact hα)
        (by rw [hpM]; exact r.base_mem),
      hfm, hpM]
  rw [h1]
  change _ = cDeriv ((U.chart α).toFun ∘ (U.chart r.chartIdx).invFun)
    ((M.chart r.chartIdx).toFun r.base.1) r.vec
  let Dom := (U.chart r.chartIdx).toFun ''
    ((U.chart r.chartIdx).dom ∩ (U.chart α).dom)
  have hmem_dom : (M.chart r.chartIdx).toFun r.base.1 ∈
      (U.chart r.chartIdx).toFun '' ((U.chart r.chartIdx).dom ∩ (U.chart α).dom) :=
    ⟨r.base, ⟨r.base_mem, hrbase.symm ▸ hα⟩, rfl⟩
  let Dom' : Set (M.chart r.chartIdx).model.Carrier :=
    (U.chart r.chartIdx).toFun '' ((U.chart r.chartIdx).dom ∩ (U.chart α).dom)
  have hDom' : IsCInftyOpen Dom' := (U.compat r.chartIdx α).1
  let g₂ : (M.chart r.chartIdx).model.Carrier → (M.chart α).model.Carrier :=
    (U.chart α).toFun ∘ (U.chart r.chartIdx).invFun
  change cDeriv ((M.chart α).toFun ∘ (M.chart r.chartIdx).invFun)
      ((M.chart r.chartIdx).toFun r.base.1) r.vec =
    cDeriv g₂ ((M.chart r.chartIdx).toFun r.base.1) r.vec
  refine cDeriv_congr hDom' (fun z hz => ?_) hmem_dom r.vec
  rcases hz with ⟨q, ⟨hq1, _⟩, rfl⟩
  change (M.chart α).toFun ((M.chart r.chartIdx).invFun ((M.chart r.chartIdx).toFun q.1)) =
    (M.chart α).toFun (subChartInv M W p₀ hp₀ r.chartIdx ((M.chart r.chartIdx).toFun q.1)).1
  have hinv : (M.chart r.chartIdx).invFun ((M.chart r.chartIdx).toFun q.1) = q.1 :=
    (M.chart r.chartIdx).left_inv hq1
  have hmem : (M.chart r.chartIdx).invFun ((M.chart r.chartIdx).toFun q.1) ∈ W :=
    hinv.symm ▸ q.2
  rw [subChartInv_pos M W p₀ hp₀ r.chartIdx _ hmem]

lemma openSubTangentIncl_isSmooth {X : Type v} {A : Type w}
    (M : ConvenientManifold.{u, v, w} X A) (W : Set X) (hW : IsManifoldOpen M W)
    (p₀ : X) (hp₀ : p₀ ∈ W)
    {Z : {q : X // q ∈ W} → TangentBundle (openSubmanifold M W hW p₀ hp₀)}
    (hZ : IsKinematicVectorField (openSubmanifold M W hW p₀ hp₀) Z) :
    IsSmoothToTM M (openSubmanifold M W hW p₀ hp₀)
      (openSubTangentIncl M W hW p₀ hp₀ ∘ Z) := by
  let U := openSubmanifold M W hW p₀ hp₀
  have hproj : ∀ q : {q : X // q ∈ W},
      tangentProj M (openSubTangentIncl M W hW p₀ hp₀ (Z q)) = q.1 := fun q => by
    let r := Classical.choose (Quot.exists_rep (Z q))
    have hr : Quot.mk (TangentRel U) r = Z q := Classical.choose_spec (Quot.exists_rep (Z q))
    have : r.base = q := (show r.base = tangentProj U (Z q) by rw [← hr]; rfl).trans (hZ.2 q)
    exact congrArg Subtype.val this
  intro q α hqα
  have hqα' : tangentProj U (Z q) ∈ (U.chart α).dom := by
    have h1 : q.1 ∈ (M.chart α).dom := by rw [← hproj q]; exact hqα
    rw [hZ.2 q]; exact h1
  rcases hZ.1 q α hqα' with ⟨γ, S, hqS, hSγ, hSα, hSo, hSsm⟩
  refine ⟨γ, S, hqS, hSγ, fun q' hq' => ?_, hSo, fun c hc hcS => ?_⟩
  · change tangentProj M (openSubTangentIncl M W hW p₀ hp₀ (Z q')) ∈ (M.chart α).dom
    rw [hproj q']; have := hSα q' hq'; rwa [hZ.2 q'] at this
  · have hres := hSsm c hc hcS
    refine (show ((tangentChartToFun U α ∘ Z ∘ (U.chart γ).invFun) ∘ c) =
        ((tangentChartToFun M α ∘ (openSubTangentIncl M W hW p₀ hp₀ ∘ Z) ∘ (U.chart γ).invFun) ∘
          c) from funext fun t => ?_) ▸ hres
    rcases hcS ⟨t, rfl⟩ with ⟨q', hq'S, hq'eq⟩
    have hinv : (U.chart γ).invFun (c t) = q' := by
      rw [← hq'eq]; exact (U.chart γ).left_inv (hSγ hq'S)
    have hq'α : (tangentProj U (Z q')).1 ∈ (M.chart α).dom := hSα q' hq'S
    have hfst : (U.chart α).toFun (tangentProj U (Z q')) =
        (M.chart α).toFun (tangentProj M (openSubTangentIncl M W hW p₀ hp₀ (Z q'))) := by
      rw [hZ.2 q', hproj q']; rfl
    have hsnd : tmFiberCoord U α (Z q') =
        tmFiberCoord M α (openSubTangentIncl M W hW p₀ hp₀ (Z q')) :=
      (openSubTangentIncl_coord M W hW p₀ hp₀ α hq'α).symm
    simp only [Function.comp_apply, hinv, tangentChartToFun]
    exact Prod.ext hfst hsnd

lemma constLocalField_isKinematic {X : Type v} {A : Type w}
    (M : ConvenientManifold.{u, v, w} X A) (α : A) (p : X) (hp : p ∈ (M.chart α).dom)
    (v₀ : (M.chart α).model.Carrier) :
    let U := openSubmanifold M (M.chart α).dom (chart_dom_isManifoldOpen M α) p hp
    IsKinematicVectorField U
      (fun q => Quot.mk (TangentRel U) ⟨α, q, q.2, v₀⟩) := by
  intro U
  let V : {q : X // q ∈ (M.chart α).dom} → TangentBundle U :=
    fun q => Quot.mk (TangentRel U) ⟨α, q, q.2, v₀⟩
  refine ⟨fun q β hqβ => ?_, fun _ => rfl⟩
  let S : Set {q : X // q ∈ (M.chart α).dom} := {q' | q'.1 ∈ (M.chart β).dom}
  refine ⟨α, S, hqβ, fun q' _ => q'.2, fun q' hq' => hq', ?_, ?_⟩
  · have := (U.compat α β).1
    convert this using 2; ext q'; exact ⟨fun h => ⟨q'.2, h⟩, fun h => h.2⟩
  · intro c hc hcS
    have hc' : range c ⊆ (U.chart α).toFun '' ((U.chart α).dom ∩ (U.chart β).dom) := by
      rintro _ ⟨t, rfl⟩
      rcases hcS ⟨t, rfl⟩ with ⟨q', hq', hq'eq⟩
      exact ⟨q', ⟨q'.2, hq'⟩, hq'eq⟩
    have h1 := (U.compat α β).2.2.1 c hc hc'
    have h2 := cDeriv_isCSmoothMap (U.chart β).model.convenient (U.compat α β).1
      (U.compat α β).2.2.1 (fun t => (c t, v₀))
      (isCSmoothCurve_prod_iff.mpr ⟨hc, isCSmoothCurve_const v₀⟩)
      (fun _ ⟨t, ht⟩ => ht ▸ hc' ⟨t, rfl⟩)
    refine (show (fun t => (((U.chart β).toFun ∘ (U.chart α).invFun) (c t),
          cDeriv ((U.chart β).toFun ∘ (U.chart α).invFun) (c t) v₀)) =
        ((tangentChartToFun U β ∘ V ∘ (U.chart α).invFun) ∘ c) from funext fun t => ?_) ▸
      isCSmoothCurve_prod_iff.mpr ⟨h1, h2⟩
    rcases hcS ⟨t, rfl⟩ with ⟨q', hq', hq'eq⟩
    have hinv : (U.chart α).invFun (c t) = q' := by
      rw [← hq'eq]; exact (U.chart α).left_inv q'.2
    have hpt : tangentProj U (V q') = q' := tangentProj_mk U _
    have hfst : ((U.chart β).toFun ∘ (U.chart α).invFun) (c t) =
        (U.chart β).toFun (tangentProj U (V q')) := by
      dsimp only [Function.comp_apply]; rw [hpt, hinv]
    have hsnd : cDeriv ((U.chart β).toFun ∘ (U.chart α).invFun) (c t) v₀ =
        tmFiberCoord U β (V q') := by
      have hfm : tmFiberCoord U α (V q') = v₀ := tmFiberCoord_mk U α q'.2 v₀
      rw [tmFiberCoord_change U β α (ξ := V q') (by rwa [hpt]) (by rw [hpt]; exact q'.2),
        hfm, hpt, hq'eq]
    change (((U.chart β).toFun ∘ (U.chart α).invFun) (c t),
        cDeriv ((U.chart β).toFun ∘ (U.chart α).invFun) (c t) v₀) =
      ((U.chart β).toFun (tangentProj U (V ((U.chart α).invFun (c t)))),
        tmFiberCoord U β (V ((U.chart α).invFun (c t))))
    rw [hinv]
    exact Prod.ext hfst hsnd

lemma differential_field_isSmooth {X : Type v} {A : Type w}
    (M : ConvenientManifold.{u, v, w} X A) {ϕ : X → ℝ} (hϕ : IsSmoothScalar M ϕ)
    (W : Set X) (hW : IsManifoldOpen M W) (p : X) (hp : p ∈ W)
    {Z : {q : X // q ∈ W} → TangentBundle (openSubmanifold M W hW p hp)}
    (hZ : IsKinematicVectorField (openSubmanifold M W hW p hp) Z) :
    let U := openSubmanifold M W hW p hp
    IsSmoothScalar U (differential M ϕ ∘ openSubTangentIncl M W hW p hp ∘ Z) := by
  intro U α c hc hcT
  let Z' := openSubTangentIncl M W hW p hp ∘ Z
  have hZ' : IsSmoothToTM M U Z' := openSubTangentIncl_isSmooth M W hW p hp hZ
  have hproj : ∀ q : {q : X // q ∈ W}, tangentProj M (Z' q) = q.1 := fun q => by
    let r := Classical.choose (Quot.exists_rep (Z q))
    have hr : Quot.mk (TangentRel U) r = Z q := Classical.choose_spec (Quot.exists_rep (Z q))
    have : r.base = q := (show r.base = tangentProj U (Z q) by rw [← hr]; rfl).trans (hZ.2 q)
    exact congrArg Subtype.val this
  refine isCSmoothCurve_of_locally_smooth fun t₀ => ?_
  rcases hcT ⟨t₀, rfl⟩ with ⟨q₀, ⟨hq₀W, hq₀α⟩, hq₀eq⟩
  rcases local_smooth_of_isSmoothToTM hZ' ⟨q₀, hq₀W⟩ α hq₀α α
    (by rw [hproj]; exact hq₀α) with ⟨S, hSo, hqS, hST, _, hSsm⟩
  have hct₀ : c t₀ ∈ S := hq₀eq ▸ hqS
  rcases exists_cutoff_curve hSo hc hct₀ with ⟨ε, σ, hε, hσ, hσS, hσeq⟩
  have hloc_sm : IsCSmoothCurve ((fun pr : (M.chart α).model.Carrier ×
      (M.chart α).model.Carrier => cDeriv (ϕ ∘ (M.chart α).invFun) pr.1 pr.2) ∘
      ((tangentChartToFun M α ∘ Z' ∘ (U.chart α).invFun) ∘ σ)) :=
    cDeriv_isCSmoothMap realConvenientSpace.convenient (M.chart α).target_open (hϕ α) _
      (hSsm σ hσ hσS) (by
        rintro _ ⟨s, rfl⟩
        rcases hST (hσS ⟨s, rfl⟩) with ⟨y, ⟨hyW, hyα⟩, hyeq⟩
        have hinv : (U.chart α).invFun (σ s) = ⟨y, hyW⟩ := by
          rw [← hyeq]; exact (U.chart α).left_inv (x := ⟨y, hyW⟩) hyα
        simp only [Function.comp_apply, hinv, tangentChartToFun, hproj]
        exact (M.chart α).mapsTo hyα)
  refine ⟨fun t => cDeriv (ϕ ∘ (M.chart α).invFun)
      ((tangentChartToFun M α (Z' ((U.chart α).invFun (σ (t - t₀))))).1)
      ((tangentChartToFun M α (Z' ((U.chart α).invFun (σ (t - t₀))))).2),
    isCSmoothCurve_comp_real hloc_sm (contDiff_id.sub contDiff_const),
    Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun t ht => ?_⟩⟩
  have hdt : |t - t₀| < ε := by simpa [Real.dist_eq] using ht
  have hceq : σ (t - t₀) = c t := by rw [hσeq (t - t₀) hdt]; ring_nf
  rcases hcT ⟨t, rfl⟩ with ⟨y, ⟨hyW, hyα⟩, hyeq⟩
  have hinv : (U.chart α).invFun (c t) = ⟨y, hyW⟩ := by
    rw [← hyeq]; exact (U.chart α).left_inv (x := ⟨y, hyW⟩) hyα
  simp only [Function.comp_apply, hceq, hinv, tangentChartToFun]
  exact differential_eq_chart M hϕ α (ξ := Z' ⟨y, hyW⟩) (by rw [hproj ⟨y, hyW⟩]; exact hyα)

lemma existsUnique_covariantHessian {X : Type v} {A : Type w}
    (M : ConvenientManifold.{u, v, w} X A) (K : LinearConnector M)
    {ϕ : X → ℝ} (hϕ : IsSmoothScalar M ϕ) (p : X) (α : A) (hp : p ∈ (M.chart α).dom) :
    let H₀ : TangentSpace M p → TangentSpace M p → ℝ := fun v y =>
      cDeriv2 (ϕ ∘ (M.chart α).invFun) ((M.chart α).toFun p)
        (tmFiberCoord M α v.1) (tmFiberCoord M α y.1) -
      cDeriv (ϕ ∘ (M.chart α).invFun) ((M.chart α).toFun p)
        (localChristoffel M K α p hp (tmFiberCoord M α v.1) (tmFiberCoord M α y.1))
    IsCovariantHessianAt M K ϕ p H₀ ∧
    ∀ H : TangentSpace M p → TangentSpace M p → ℝ, IsCovariantHessianAt M K ϕ p H → H = H₀ := by
  intro H₀
  let φloc := ϕ ∘ (M.chart α).invFun
  let x₀ := (M.chart α).toFun p
  have hx₀ : x₀ ∈ (M.chart α).target := (M.chart α).mapsTo hp
  have hφ_sm : IsCSmoothMap (M.chart α).target φloc := hϕ α
  have hd2 := cDeriv2_bilin (M.chart α).target_open hφ_sm hx₀
  have hΓ := localChristoffel_bilin M K α p hp
  have hd1_add := cDeriv_add_right (M.chart α).target_open hφ_sm hx₀
  have hd1_smul := cDeriv_smul_right (M.chart α).target_open hφ_sm hx₀
  have hH₀ : IsCovariantHessianAt M K ϕ p H₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v₁ v₂ y
      change cDeriv2 φloc x₀ (tmFiberCoord M α (tangentAdd M v₁.1 v₂.1)) (tmFiberCoord M α y.1) -
          cDeriv φloc x₀ (localChristoffel M K α p hp
            (tmFiberCoord M α (tangentAdd M v₁.1 v₂.1)) (tmFiberCoord M α y.1)) = _
      rw [tmFiberCoord_add M α hp v₁.2 v₂.2, hd2.1, hΓ.1, hd1_add]
      change _ = (cDeriv2 φloc x₀ _ _ - cDeriv φloc x₀ _) +
        (cDeriv2 φloc x₀ _ _ - cDeriv φloc x₀ _); ring
    · intro r v y
      change cDeriv2 φloc x₀ (tmFiberCoord M α (tangentSMul M r v.1)) (tmFiberCoord M α y.1) -
          cDeriv φloc x₀ (localChristoffel M K α p hp
            (tmFiberCoord M α (tangentSMul M r v.1)) (tmFiberCoord M α y.1)) = _
      rw [tmFiberCoord_smul M α hp r v.2, hd2.2.1, hΓ.2.1, hd1_smul, smul_eq_mul]
      change _ = r * (cDeriv2 φloc x₀ _ _ - cDeriv φloc x₀ _); ring
    · intro v y₁ y₂
      change cDeriv2 φloc x₀ (tmFiberCoord M α v.1) (tmFiberCoord M α (tangentAdd M y₁.1 y₂.1)) -
          cDeriv φloc x₀ (localChristoffel M K α p hp
            (tmFiberCoord M α v.1) (tmFiberCoord M α (tangentAdd M y₁.1 y₂.1))) = _
      rw [tmFiberCoord_add M α hp y₁.2 y₂.2, hd2.2.2.1, hΓ.2.2.1, hd1_add]
      change _ = (cDeriv2 φloc x₀ _ _ - cDeriv φloc x₀ _) +
        (cDeriv2 φloc x₀ _ _ - cDeriv φloc x₀ _); ring
    · intro r v y
      change cDeriv2 φloc x₀ (tmFiberCoord M α v.1) (tmFiberCoord M α (tangentSMul M r y.1)) -
          cDeriv φloc x₀ (localChristoffel M K α p hp
            (tmFiberCoord M α v.1) (tmFiberCoord M α (tangentSMul M r y.1))) = _
      rw [tmFiberCoord_smul M α hp r y.2, hd2.2.2.2, hΓ.2.2.2, hd1_smul, smul_eq_mul]
      change _ = r * (cDeriv2 φloc x₀ _ _ - cDeriv φloc x₀ _); ring
    · intro W hW hpW U V Z hV hZ Z' q₀
      have hprojZ' : ∀ q : {q : X // q ∈ W}, tangentProj M (Z' q) = q.1 := fun q => by
        let r := Classical.choose (Quot.exists_rep (Z q))
        have hr : Quot.mk (TangentRel U) r = Z q := Classical.choose_spec (Quot.exists_rep (Z q))
        exact congrArg Subtype.val
          ((show r.base = tangentProj U (Z q) by rw [← hr]; rfl).trans (hZ.2 q))
      have hZ'_sm : IsSmoothToTM M U Z' := openSubTangentIncl_isSmooth M W hW p hpW hZ
      let vα := tmFiberCoord U α (V q₀)
      let zα := tmFiberCoord U α (Z q₀)
      have hv_eq : tmFiberCoord M α (openSubTangentSpaceIncl M W hW p hpW ⟨V q₀, hV.2 q₀⟩).1 =
          vα := openSubTangentIncl_coord M W hW p hpW α (by rw [hV.2 q₀]; exact hp)
      have hz_eq : tmFiberCoord M α (openSubTangentSpaceIncl M W hW p hpW ⟨Z q₀, hZ.2 q₀⟩).1 =
          zα := openSubTangentIncl_coord M W hW p hpW α (by rw [hZ.2 q₀]; exact hp)
      let Zloc : (M.chart α).model.Carrier → (M.chart α).model.Carrier :=
        fun z => tmFiberCoord M α (Z' ((U.chart α).invFun z))
      rcases local_smooth_of_isSmoothToTM hZ'_sm q₀ α hp α (by rw [hprojZ']; exact hp) with
        ⟨S, hSo, hx₀S, hST, _, hSsm⟩
      have hZloc_sm : IsCSmoothMap S Zloc := fun c hc hcS =>
        (isCSmoothCurve_prod_iff.mp (hSsm c hc hcS)).2
      have hZloc_x₀ : Zloc x₀ = zα := by
        simp only [Zloc, x₀]
        have hinv : (U.chart α).invFun ((M.chart α).toFun p) = q₀ :=
          (U.chart α).left_inv (x := q₀) hp
        rw [hinv]; exact hz_eq
      -- Term 1: differential U (differential M ϕ ∘ Z') (V q₀)
      have hterm1 : differential U (differential M ϕ ∘ Z') (V q₀) =
          cDeriv2 φloc x₀ vα zα + cDeriv φloc x₀ (cDeriv Zloc x₀ vα) := by
        rw [differential_eq_chart U (differential_field_isSmooth M hϕ W hW p hpW hZ) α
          (by rw [hV.2 q₀]; exact hp)]
        have heq_base : (U.chart α).toFun (tangentProj U (V q₀)) = x₀ := by
          rw [hV.2 q₀]; rfl
        rw [heq_base]
        have hcongr : cDeriv ((differential M ϕ ∘ Z') ∘ (U.chart α).invFun) x₀ vα =
            cDeriv (fun z => cDeriv φloc z (Zloc z)) x₀ vα := by
          refine cDeriv_congr hSo (fun z hz => ?_) hx₀S vα
          rcases hST hz with ⟨y, ⟨hyW, hyα⟩, hyeq⟩
          have hinv : (U.chart α).invFun z = ⟨y, hyW⟩ := by
            rw [← hyeq]; exact (U.chart α).left_inv (x := ⟨y, hyW⟩) hyα
          simp only [Function.comp_apply, Zloc, hinv]
          rw [differential_eq_chart M hϕ α (ξ := Z' ⟨y, hyW⟩) (by rw [hprojZ']; exact hyα),
            hprojZ', hyeq]
        let S' : Set (M.chart α).model.Carrier := S
        have hSo' : IsCInftyOpen S' := hSo
        have hx₀S' : x₀ ∈ S' := hx₀S
        have happ := cDeriv_apply_field (M.chart α).model.convenient hSo'
          (fun c hc hcS => hφ_sm c hc fun _ ⟨t, ht⟩ => by
            rcases hST (hcS ⟨t, ht⟩) with ⟨y, ⟨_, hyα⟩, hyeq⟩
            exact hyeq ▸ (M.chart α).mapsTo hyα)
          hZloc_sm hx₀S' vα
        rw [hZloc_x₀] at happ
        exact hcongr.trans happ
      -- Term 2: differential M ϕ (covDeriv M K U Z' V q₀)
      have hterm2 : differential M ϕ (covDeriv M K U Z' V q₀) =
          cDeriv φloc x₀ (cDeriv Zloc x₀ vα) +
          cDeriv φloc x₀ (localChristoffel M K α p hp vα zα) := by
        have hVq₀ : V q₀ = Quot.mk (TangentRel U) ⟨α, q₀, hp, vα⟩ := by
          have h1 := (quot_mk_tmFiberCoord U α (ξ := V q₀) (by rw [hV.2 q₀]; exact hp)).symm
          have hcast : ∀ (q : {q : X // q ∈ W}) (hq : q = q₀) (hqm : q ∈ (U.chart α).dom),
              Quot.mk (TangentRel U) ⟨α, q, hqm, vα⟩ =
                Quot.mk (TangentRel U) ⟨α, q₀, hp, vα⟩ := by
            rintro _ rfl _; rfl
          have hvU : tmFiberCoord U α (V q₀) = vα := rfl
          rw [hvU] at h1
          exact h1.trans (hcast _ (hV.2 q₀) _)
        simp only [covDeriv, Function.comp_apply]
        rw [hVq₀, tangentMapToTM_mk M U hZ'_sm α hp vα α (by rw [hprojZ']; exact hp)]
        set dloc := cDeriv (tangentChartToFun M α ∘ Z' ∘ (U.chart α).invFun)
          ((U.chart α).toFun q₀) vα
        have hdloc : dloc.1 = vα ∧ dloc.2 = cDeriv Zloc x₀ vα := by
          have heq_pair : Set.EqOn (tangentChartToFun M α ∘ Z' ∘ (U.chart α).invFun)
              (fun z => (z, Zloc z)) S := by
            intro z hz
            rcases hST hz with ⟨y, ⟨hyW, hyα⟩, hyeq⟩
            have hinv : (U.chart α).invFun z = ⟨y, hyW⟩ := by
              rw [← hyeq]; exact (U.chart α).left_inv (x := ⟨y, hyW⟩) hyα
            simp only [Function.comp_apply, tangentChartToFun, Zloc, hinv, hprojZ', hyeq]
          have hpair : dloc = (vα, cDeriv Zloc x₀ vα) := by
            change cDeriv (tangentChartToFun M α ∘ Z' ∘ (U.chart α).invFun) x₀ vα = _
            have hc1 : cDeriv (tangentChartToFun M α ∘ Z' ∘ (U.chart α).invFun) x₀ vα =
                cDeriv (fun z => (z, Zloc z)) x₀ vα := cDeriv_congr hSo heq_pair hx₀S vα
            rw [hc1]
            exact (cDeriv_prod_mk hSo (f := id) (fun _ hc _ => hc) hZloc_sm hx₀S vα).trans
              (by rw [cDeriv_id]; rfl)
          exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
        have hpZ' : tangentProj M (Z' q₀) = p := hprojZ' q₀
        have hzZ' : tmFiberCoord M α (Z' q₀) = zα := hz_eq
        rw [differential_eq_chart M hϕ α (by rw [K.proj_eq, hpZ']; exact hp)]
        have hbase' : (M.chart α).toFun (tangentProj M (K.toFun (Quot.mk (DoubleTangentRel M)
            ⟨α, tangentProj M (Z' q₀), hpZ'.symm ▸ hp, tmFiberCoord M α (Z' q₀),
              dloc.1, dloc.2⟩))) = x₀ := by rw [K.proj_eq, hpZ']
        rw [hbase', connector_local_decomp, hdloc.1, hdloc.2, hzZ', hd1_add]
        congr 2
        have : ∀ (q : X) (hq : q = p) (hqm : q ∈ (M.chart α).dom),
            localChristoffel M K α q hqm vα zα = localChristoffel M K α p hp vα zα := by
          rintro _ rfl _; rfl
        exact this _ hpZ' _
      rw [hterm1, hterm2]
      change cDeriv2 φloc x₀ _ _ - cDeriv φloc x₀ (localChristoffel M K α p hp _ _) = _
      rw [hv_eq, hz_eq]; ring
  refine ⟨hH₀, fun H hH => ?_⟩
  ext v y
  let W := (M.chart α).dom
  have hW : IsManifoldOpen M W := chart_dom_isManifoldOpen M α
  let U := openSubmanifold M W hW p hp
  let V : {q : X // q ∈ W} → TangentBundle U :=
    fun q => Quot.mk (TangentRel U) ⟨α, q, q.2, tmFiberCoord M α v.1⟩
  let Z : {q : X // q ∈ W} → TangentBundle U :=
    fun q => Quot.mk (TangentRel U) ⟨α, q, q.2, tmFiberCoord M α y.1⟩
  have hVK : IsKinematicVectorField U V :=
    constLocalField_isKinematic M α p hp (tmFiberCoord M α v.1)
  have hZK : IsKinematicVectorField U Z :=
    constLocalField_isKinematic M α p hp (tmFiberCoord M α y.1)
  have h1 := hH.2.2.2.2 W hW hp V Z hVK hZK
  have h2 := hH₀.2.2.2.2 W hW hp V Z hVK hZK
  have heqv : openSubTangentSpaceIncl M W hW p hp ⟨V ⟨p, hp⟩, hVK.2 ⟨p, hp⟩⟩ = v := by
    apply Subtype.ext
    have hcoord := openSubTangentIncl_coord M W hW p hp α
      (ξ := V ⟨p, hp⟩) (by rw [hVK.2]; exact hp)
    have hmk : tmFiberCoord U α (V ⟨p, hp⟩) = tmFiberCoord M α v.1 := tmFiberCoord_mk U α hp _
    have hpr : tangentProj M (openSubTangentIncl M W hW p hp (V ⟨p, hp⟩)) = p :=
      (openSubTangentSpaceIncl M W hW p hp ⟨V ⟨p, hp⟩, hVK.2 ⟨p, hp⟩⟩).2
    have h1 := (quot_mk_tmFiberCoord M α
      (ξ := openSubTangentIncl M W hW p hp (V ⟨p, hp⟩)) (hpr.symm ▸ hp)).symm
    have h2 := quot_mk_tmFiberCoord M α (ξ := v.1) (v.2.symm ▸ hp)
    have hcast : ∀ (q : X) (hq : q = p) (hqm : q ∈ (M.chart α).dom),
        Quot.mk (TangentRel M) ⟨α, q, hqm, tmFiberCoord M α v.1⟩ =
          Quot.mk (TangentRel M) ⟨α, p, hp, tmFiberCoord M α v.1⟩ := by
      rintro _ rfl _; rfl
    rw [hcoord, hmk] at h1
    exact (h1.trans (hcast _ hpr _)).trans ((hcast _ v.2 _).symm.trans h2)
  have heqy : openSubTangentSpaceIncl M W hW p hp ⟨Z ⟨p, hp⟩, hZK.2 ⟨p, hp⟩⟩ = y := by
    apply Subtype.ext
    have hcoord := openSubTangentIncl_coord M W hW p hp α
      (ξ := Z ⟨p, hp⟩) (by rw [hZK.2]; exact hp)
    have hmk : tmFiberCoord U α (Z ⟨p, hp⟩) = tmFiberCoord M α y.1 := tmFiberCoord_mk U α hp _
    have hpr : tangentProj M (openSubTangentIncl M W hW p hp (Z ⟨p, hp⟩)) = p :=
      (openSubTangentSpaceIncl M W hW p hp ⟨Z ⟨p, hp⟩, hZK.2 ⟨p, hp⟩⟩).2
    have h1 := (quot_mk_tmFiberCoord M α
      (ξ := openSubTangentIncl M W hW p hp (Z ⟨p, hp⟩)) (hpr.symm ▸ hp)).symm
    have h2 := quot_mk_tmFiberCoord M α (ξ := y.1) (y.2.symm ▸ hp)
    have hcast : ∀ (q : X) (hq : q = p) (hqm : q ∈ (M.chart α).dom),
        Quot.mk (TangentRel M) ⟨α, q, hqm, tmFiberCoord M α y.1⟩ =
          Quot.mk (TangentRel M) ⟨α, p, hp, tmFiberCoord M α y.1⟩ := by
      rintro _ rfl _; rfl
    rw [hcoord, hmk] at h1
    exact (h1.trans (hcast _ hpr _)).trans ((hcast _ y.2 _).symm.trans h2)
  rw [← heqv, ← heqy, h1, h2]

lemma curveVelocityField_isSmooth {X : Type v} {A : Type w}
    (M : ConvenientManifold.{u, v, w} X A)
    (I : Set ℝ) (hI : IsOpen I) (t₀ : ℝ) (ht₀ : t₀ ∈ I) (F : {s : ℝ // s ∈ I} → X)
    (hF : IsManifoldSmooth (openRealManifold I hI t₀ ht₀) M F) :
    let N := openRealManifold I hI t₀ ht₀
    let fdot := curveVelocityField M I hI t₀ ht₀ F
    IsSmoothToTM M N fdot ∧
    (∀ s : {s : ℝ // s ∈ I}, tangentProj M (fdot s) = F s) ∧
    (∀ (s : {s : ℝ // s ∈ I}) (α : A), F s ∈ (M.chart α).dom →
      tmFiberCoord M α (fdot s) =
        cDeriv ((M.chart α).toFun ∘ F ∘ realSubInv I t₀ ht₀) s.1 1) := by
  intro N fdot
  have hunit : ∀ s : {s : ℝ // s ∈ I},
      let r := Classical.choose (Quot.exists_rep (realUnitField I hI t₀ ht₀ s))
      r.base = s ∧ (r.vec : ℝ) = (1 : ℝ) := fun s => by
    have hr : TangentRel N (Classical.choose (Quot.exists_rep (realUnitField I hI t₀ ht₀ s)))
        ⟨PUnit.unit, s, mem_univ s, (1 : ℝ)⟩ :=
      tangentRel_of_quot_eq N
        (Classical.choose_spec (Quot.exists_rep (realUnitField I hI t₀ ht₀ s)))
    refine ⟨hr.1, hr.2.trans ?_⟩
    exact chart_self_cDeriv N PUnit.unit (mem_univ s) (1 : ℝ)
  have hproj : ∀ s : {s : ℝ // s ∈ I}, tangentProj M (fdot s) = F s := fun s =>
    congrArg F (hunit s).1
  have hcoord : ∀ (s : {s : ℝ // s ∈ I}) (α : A), F s ∈ (M.chart α).dom →
      tmFiberCoord M α (fdot s) =
        cDeriv ((M.chart α).toFun ∘ F ∘ realSubInv I t₀ ht₀) s.1 1 := by
    intro s α hsα
    let r := Classical.choose (Quot.exists_rep (realUnitField I hI t₀ ht₀ s))
    have hrs := hunit s
    let β := Classical.choose (M.cover (F r.base))
    have hβ : F r.base ∈ (M.chart β).dom := Classical.choose_spec (M.cover (F r.base))
    let ξβ : TangentBundle M := Quot.mk (TangentRel M) ⟨β, F r.base, hβ,
      cDeriv ((M.chart β).toFun ∘ F ∘ realSubInv I t₀ ht₀) r.base.1 r.vec⟩
    have hpβ : tangentProj M ξβ = F r.base := tangentProj_mk M _
    change tmFiberCoord M α ξβ = _
    rw [tmFiberCoord_change M α β (ξ := ξβ) (by rw [hpβ, hrs.1]; exact hsα)
      (by rw [hpβ]; exact hβ),
      tmFiberCoord_mk, hpβ]
    rw [hrs.1, hrs.2]
    rcases local_smooth_of_isManifoldSmooth hF s PUnit.unit (mem_univ s) α hsα with
      ⟨U₁, hU₁, hsU₁, _, hFU₁, _⟩
    rcases local_smooth_of_isManifoldSmooth hF s PUnit.unit (mem_univ s) β (hrs.1 ▸ hβ) with
      ⟨U₂, hU₂, hsU₂, _, hFU₂, hsm₂⟩
    have hU₁₂ : IsCInftyOpen (U₁ ∩ U₂) := cInftyOpen_inter hU₁ hU₂
    have hs₁₂ : s.1 ∈ U₁ ∩ U₂ := ⟨hsU₁, hsU₂⟩
    have hcomp := cDeriv_comp (M.chart β).model.convenient hU₁₂ (M.compat β α).1
      (fun c hc hcU => hsm₂ c hc fun _ ⟨t, ht⟩ => (hcU ⟨t, ht⟩).2)
      (M.compat β α).2.2.1
      (fun z hz => ⟨F (realSubInv I t₀ ht₀ z), ⟨hFU₂ z hz.2, hFU₁ z hz.1⟩, rfl⟩)
      hs₁₂ (1 : ℝ)
    have hinv_s : realSubInv I t₀ ht₀ s.1 = s := realSubInv_pos I t₀ ht₀ s.1 s.2
    have hcomp' : cDeriv (((M.chart α).toFun ∘ (M.chart β).invFun) ∘
          ((M.chart β).toFun ∘ F ∘ realSubInv I t₀ ht₀)) s.1 (1 : ℝ) =
        cDeriv ((M.chart α).toFun ∘ (M.chart β).invFun)
          ((M.chart β).toFun (F (realSubInv I t₀ ht₀ s.1)))
          (cDeriv ((M.chart β).toFun ∘ F ∘ realSubInv I t₀ ht₀) s.1 (1 : ℝ)) := hcomp
    rw [hinv_s] at hcomp'
    rw [← hcomp']
    refine cDeriv_congr hU₁₂ (fun z hz => ?_) hs₁₂ (1 : ℝ)
    exact congrArg (M.chart α).toFun ((M.chart β).left_inv (hFU₂ z hz.2))
  refine ⟨fun s α hsα => ?_, hproj, hcoord⟩
  rw [hproj s] at hsα
  rcases hF s α hsα with ⟨_, W, hsW, _, hFW, hWo, hWsm⟩
  refine ⟨PUnit.unit, W, hsW, fun _ _ => mem_univ _, fun s' hs' => (hproj s').symm ▸ hFW hs',
    hWo, fun c hc hcW => ?_⟩
  have h1 := hWsm c hc hcW
  let W' : Set ℝ := W
  have hWo' : IsCInftyOpen W' := hWo
  have hWsm' : IsCSmoothMap W' ((M.chart α).toFun ∘ F ∘ realSubInv I t₀ ht₀) := hWsm
  have hc' : IsCSmoothCurve (c : ℝ → ℝ) := hc
  have h2 := cDeriv_isCSmoothMap (M.chart α).model.convenient hWo' hWsm'
    (fun t => ((c t : ℝ), (1 : ℝ)))
    (isCSmoothCurve_prod_iff.mpr ⟨hc', isCSmoothCurve_const (1 : ℝ)⟩)
    (by rintro _ ⟨t, rfl⟩; exact hcW ⟨t, rfl⟩)
  refine (show (fun t => (((M.chart α).toFun ∘ F ∘ realSubInv I t₀ ht₀) (c t),
        cDeriv ((M.chart α).toFun ∘ F ∘ realSubInv I t₀ ht₀) (c t) 1)) =
      ((tangentChartToFun M α ∘ fdot ∘ realSubInv I t₀ ht₀) ∘ c) from funext fun t => ?_) ▸
    isCSmoothCurve_prod_iff.mpr ⟨h1, h2⟩
  rcases hcW ⟨t, rfl⟩ with ⟨s', hs'W, hs'eq⟩
  have hs'eq' : s'.1 = c t := hs'eq
  have hinv : realSubInv I t₀ ht₀ (c t) = s' := by
    rw [← hs'eq']; exact realSubInv_pos I t₀ ht₀ s'.1 s'.2
  have hfst : (M.chart α).toFun (F (realSubInv I t₀ ht₀ (c t))) =
      (M.chart α).toFun (tangentProj M (fdot (realSubInv I t₀ ht₀ (c t)))) := by
    rw [hinv, hproj s']
  have hsnd : cDeriv ((M.chart α).toFun ∘ F ∘ realSubInv I t₀ ht₀) (c t) (1 : ℝ) =
      tmFiberCoord M α (fdot (realSubInv I t₀ ht₀ (c t))) := by
    rw [hinv, hcoord s' α (hFW hs'W), hs'eq']
  exact Prod.ext hfst hsnd

lemma second_order_peano_taylor {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    (fun t : ℝ => g t - (g 0 + t * deriv g 0 + (t ^ 2 / 2) * deriv (deriv g) 0))
      =o[𝓝 (0 : ℝ)] (fun t : ℝ => t ^ 2) := by
  have hg2 : ContDiff ℝ (2 : ℕ) g := contDiff_infty.mp hg 2
  have h := taylor_isLittleO_univ (f := g) (x₀ := 0) (n := 2) hg2
  have heval : ∀ t : ℝ, taylorWithinEval g 2 univ 0 t =
      g 0 + t * deriv g 0 + (t ^ 2 / 2) * deriv (deriv g) 0 := by
    intro t
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sub_zero,
      Nat.factorial, Nat.succ_eq_add_one, iteratedDerivWithin_univ,
      iteratedDeriv_zero, iteratedDeriv_succ, pow_zero, pow_one, smul_eq_mul]
    ring
  simpa only [heval, sub_zero] using h

end Manifolds

end MO497900Proof

open MO497900Proof OMA.S_mo_497900

theorem OMA.solution : type_of% @OMA.S_mo_497900.main := by
  intro X A M K ϕ hϕ f I hI hsub F hF hFf
  dsimp only
  set t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_refl 0, zero_le_one⟩⟩
  set s₀ : {s : ℝ // s ∈ I} := ⟨0, hsub t₀.2⟩
  set N := openRealManifold I hI 0 s₀.2
  set p : X := f t₀
  set fdot := curveVelocityField M I hI 0 s₀.2 F
  have hvel : tangentProj M (fdot s₀) = p :=
    (congrArg F (congrArg (tangentProj N)
      (Classical.choose_spec
        (Quot.exists_rep (realUnitField I hI 0 s₀.2 s₀))))).trans (hFf t₀)
  set vel : TangentSpace M p := ⟨fdot s₀, hvel⟩
  set a : TangentBundle M := covDeriv M K N fdot (realUnitField I hI 0 s₀.2) s₀
  rcases M.cover p with ⟨α, hpα⟩
  rcases existsUnique_covariantHessian M K hϕ p α hpα with ⟨hH₀, hHuniq⟩
  refine ⟨⟨_, hH₀, hHuniq⟩, fun H hH => ?_⟩
  rw [hHuniq H hH]
  have hFs₀ : F s₀ = p := hFf t₀
  rcases curveVelocityField_isSmooth M I hI 0 s₀.2 F hF with ⟨hfdot_sm, hfdot_proj, hfdot_coord⟩
  rcases local_smooth_of_isManifoldSmooth hF s₀ PUnit.unit (Set.mem_univ s₀) α
    (hFs₀.symm ▸ hpα) with ⟨U, hUo, h0U, hUI, hFU, hUsm⟩
  let U' : Set ℝ := U
  have hUo' : IsCInftyOpen U' := hUo
  have h0U' : (0 : ℝ) ∈ U' := h0U
  have hUopen : IsOpen U' := hUo' (fun t : ℝ => t) (isCSmoothCurve_real_iff.mpr contDiff_id)
  rcases Metric.isOpen_iff.mp hUopen (0 : ℝ) h0U' with ⟨δ, hδ, hδU⟩
  rcases exists_smooth_cutoff hδ with ⟨ρ, hρ, hρ_lt, hρ_id⟩
  have hρU : Set.range ρ ⊆ U := by
    rintro _ ⟨t, rfl⟩; exact hδU (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hρ_lt t)
  let γ : ℝ → (M.chart α).model.Carrier :=
    ((M.chart α).toFun ∘ F ∘ realSubInv I 0 s₀.2) ∘ ρ
  have hγ : IsCSmoothCurve γ := hUsm ρ (isCSmoothCurve_real_iff.mpr hρ) hρU
  have hγT : Set.range γ ⊆ (M.chart α).target := by
    rintro _ ⟨t, rfl⟩
    exact (M.chart α).mapsTo (hFU (ρ t) (hρU ⟨t, rfl⟩))
  have hγ_eq : ∀ t : ℝ, |t| < δ / 3 →
      γ t = (M.chart α).toFun (F (realSubInv I 0 s₀.2 t)) := fun t ht => by
    simp [γ, hρ_id t ht]
  have hγ0 : γ 0 = (M.chart α).toFun p := by
    rw [hγ_eq 0 (by simp; linarith)]
    have : realSubInv I 0 s₀.2 0 = s₀ := dif_pos s₀.2
    rw [this, hFs₀]
  rcases hγ 1 with ⟨d₁, hd₁_it⟩
  have hd₁ : ∀ t : ℝ, HasCurveDerivAt γ (d₁ t) t := by
    cases hd₁_it with
    | succ h0 h1 => cases h0; exact h1
  have hd₁_sm : IsCSmoothCurve d₁ := fun k => by
    rcases hγ (k + 1) with ⟨d, hd⟩
    exact ⟨d, hasIterCurveDeriv_shift hd₁ hd⟩
  rcases hd₁_sm 1 with ⟨d₂, hd₂_it⟩
  have hd₂ : ∀ t : ℝ, HasCurveDerivAt d₁ (d₂ t) t := by
    cases hd₂_it with
    | succ h0 h1 => cases h0; exact h1
  have hd₁_eq : ∀ t : ℝ, |t| < δ / 3 →
      d₁ t = cDeriv ((M.chart α).toFun ∘ F ∘ realSubInv I 0 s₀.2) t 1 := by
    intro t ht
    have hloc : (fun s : ℝ => γ (t + s)) =ᶠ[𝓝 (0 : ℝ)]
        fun s : ℝ => ((M.chart α).toFun ∘ F ∘ realSubInv I 0 s₀.2) (t + s • (1 : ℝ)) :=
      Metric.eventually_nhds_iff.mpr ⟨δ / 3 - |t|, by linarith, fun s hs => by
        have hs' : |s| < δ / 3 - |t| := by simpa [Real.dist_eq] using hs
        have hts : |t + s| < δ / 3 := by linarith [abs_add_le t s]
        simp [hγ_eq (t + s) hts]⟩
    exact (HasCurveDerivAt.cDeriv_eq (hasCurveDerivAt_congr hloc (by
      simpa [HasCurveDerivAt, add_assoc] using hd₁ t))).symm
  have hvel_coord : tmFiberCoord M α vel.1 = d₁ 0 := by
    change tmFiberCoord M α (fdot s₀) = d₁ 0
    rw [hfdot_coord s₀ α (hFs₀.symm ▸ hpα), hd₁_eq 0 (by simp; linarith)]
  have ha_coord : tmFiberCoord M α a =
      d₂ 0 + localChristoffel M K α p hpα (d₁ 0) (d₁ 0) := by
    simp only [a, covDeriv, Function.comp_apply, realUnitField]
    rw [tangentMapToTM_mk M N hfdot_sm PUnit.unit (Set.mem_univ s₀) (1 : ℝ) α
      (by rw [hfdot_proj, hFs₀]; exact hpα)]
    set dloc := cDeriv (tangentChartToFun M α ∘ fdot ∘ realSubInv I 0 s₀.2) 0 1
    have hdloc : dloc = (d₁ 0, d₂ 0) := by
      apply HasCurveDerivAt.cDeriv_eq
      have hloc : (fun t : ℝ => (γ t, d₁ t)) =ᶠ[𝓝 (0 : ℝ)]
          fun t : ℝ => (tangentChartToFun M α ∘ fdot ∘ realSubInv I 0 s₀.2) (0 + t • (1 : ℝ)) :=
        Metric.eventually_nhds_iff.mpr ⟨δ / 3, by linarith, fun t ht => by
          have ht' : |t| < δ / 3 := by simpa [Real.dist_eq] using ht
          have htI : t ∈ I := hUI (hδU (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith))
          have hinv : realSubInv I 0 s₀.2 t = ⟨t, htI⟩ := realSubInv_pos I 0 s₀.2 t htI
          have hFt : F ⟨t, htI⟩ ∈ (M.chart α).dom := by
            rw [← hinv]
            exact hFU t (hδU (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith))
          change (γ t, d₁ t) =
            ((M.chart α).toFun (tangentProj M (fdot (realSubInv I 0 s₀.2 (0 + t * 1)))),
              tmFiberCoord M α (fdot (realSubInv I 0 s₀.2 (0 + t * 1))))
          rw [zero_add, mul_one, hγ_eq t ht', hd₁_eq t ht', hinv, hfdot_proj,
            hfdot_coord ⟨t, htI⟩ α hFt]⟩
      exact hasCurveDerivAt_congr hloc (hasCurveDerivAt_prod_iff.mpr ⟨hd₁ 0, hd₂ 0⟩)
    have hps₀ : tangentProj M (fdot s₀) = p := by rw [hfdot_proj, hFs₀]
    have hfs₀ : tmFiberCoord M α (fdot s₀) = d₁ 0 := hvel_coord
    rw [connector_local_decomp]
    have hd1_eq : (cDeriv (tangentChartToFun M α ∘ fdot ∘ (N.chart PUnit.unit).invFun)
        ((N.chart PUnit.unit).toFun s₀) (1 : ℝ)).1 = d₁ 0 := congrArg Prod.fst hdloc
    have hd2_eq : (cDeriv (tangentChartToFun M α ∘ fdot ∘ (N.chart PUnit.unit).invFun)
        ((N.chart PUnit.unit).toFun s₀) (1 : ℝ)).2 = d₂ 0 := congrArg Prod.snd hdloc
    rw [hd1_eq, hd2_eq, hfs₀]
    congr 1
    have : ∀ (q : X) (hq : q = p) (hqm : q ∈ (M.chart α).dom),
        localChristoffel M K α q hqm (d₁ 0) (d₁ 0) =
          localChristoffel M K α p hpα (d₁ 0) (d₁ 0) := by
      rintro _ rfl _; rfl
    exact this _ hps₀ _
  have ha_proj : tangentProj M a = p := by
    simp only [a, covDeriv, Function.comp_apply, realUnitField]
    rw [tangentMapToTM_mk M N hfdot_sm PUnit.unit (Set.mem_univ s₀) (1 : ℝ) α
      (by rw [hfdot_proj, hFs₀]; exact hpα), K.proj_eq, hfdot_proj, hFs₀]
  let φloc := ϕ ∘ (M.chart α).invFun
  let g : ℝ → ℝ := φloc ∘ γ
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := isCSmoothCurve_real_iff.mp (hϕ α γ hγ hγT)
  rcases second_order_chain_scalar (M.chart α).model.convenient (M.chart α).target_open
    (hϕ α) hγ hγT hd₁ hd₁_sm (hd₂ 0) with ⟨hg1, hg2⟩
  have hg0 : g 0 = ϕ p := by simp [g, φloc, hγ0, (M.chart α).left_inv hpα]
  have hdϕ_v : differential M ϕ vel.1 = deriv g 0 := by
    rw [differential_eq_chart M hϕ α (vel.2.symm ▸ hpα), vel.2, hvel_coord, hg1, hγ0]
  have hdϕ_a : differential M ϕ a =
      cDeriv φloc ((M.chart α).toFun p) (d₂ 0) +
      cDeriv φloc ((M.chart α).toFun p) (localChristoffel M K α p hpα (d₁ 0) (d₁ 0)) := by
    rw [differential_eq_chart M hϕ α (ha_proj.symm ▸ hpα), ha_proj, ha_coord]
    exact cDeriv_add_right (M.chart α).target_open (hϕ α) ((M.chart α).mapsTo hpα) _ _
  have hsum2 : (cDeriv2 φloc ((M.chart α).toFun p) (tmFiberCoord M α vel.1)
        (tmFiberCoord M α vel.1) -
      cDeriv φloc ((M.chart α).toFun p)
        (localChristoffel M K α p hpα (tmFiberCoord M α vel.1) (tmFiberCoord M α vel.1))) +
      differential M ϕ a = deriv (deriv g) 0 := by
    rw [hvel_coord, hdϕ_a, hg2, hγ0]; ring
  have hpeano : Asymptotics.IsLittleO (𝓝 t₀)
      (fun t : Set.Icc (0 : ℝ) 1 =>
        g (t : ℝ) - (g 0 + (t : ℝ) * deriv g 0 + ((t : ℝ) ^ 2 / 2) * deriv (deriv g) 0))
      (fun t : Set.Icc (0 : ℝ) 1 => (t : ℝ) ^ 2) :=
    (second_order_peano_taylor hg).comp_tendsto
      (continuous_subtype_val.continuousAt (x := t₀))
  refine hpeano.congr' (Metric.eventually_nhds_iff.mpr ⟨δ / 3, by linarith, fun t ht => ?_⟩)
    EventuallyEq.rfl
  have ht' : |(t : ℝ)| < δ / 3 := by simpa [Subtype.dist_eq, t₀, Real.dist_eq] using ht
  have hgt : g (t : ℝ) = ϕ (f t) := by
    simp only [g, φloc, Function.comp_apply, hγ_eq (t : ℝ) ht']
    have hinv : realSubInv I 0 s₀.2 (t : ℝ) = ⟨t.1, hsub t.2⟩ :=
      realSubInv_pos I 0 s₀.2 (t : ℝ) (hsub t.2)
    have hFt : F (realSubInv I 0 s₀.2 (t : ℝ)) ∈ (M.chart α).dom :=
      hFU (t : ℝ) (hδU (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith))
    rw [(M.chart α).left_inv hFt, hinv, hFf t]
  change g (t : ℝ) - (g 0 + (t : ℝ) * deriv g 0 + ((t : ℝ) ^ 2 / 2) * deriv (deriv g) 0) =
    ϕ (f t) - (ϕ p + (t : ℝ) * differential M ϕ vel.1 +
      ((t : ℝ) ^ 2 / 2) * ((cDeriv2 φloc ((M.chart α).toFun p)
          (tmFiberCoord M α vel.1) (tmFiberCoord M α vel.1) -
        cDeriv φloc ((M.chart α).toFun p)
          (localChristoffel M K α p hpα (tmFiberCoord M α vel.1) (tmFiberCoord M α vel.1))) +
        differential M ϕ a))
  rw [hgt, hg0, hdϕ_v, ← hsum2]
