import OMAStatements.S_mo_489123
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
# Proof that flow-generated compactly supported diffeomorphisms are meager

This file proves the main theorem in `OMAStatements.S_mo_489123`:
1. `k = 0` (`d ≥ 1`): Lipschitz flow time-one maps are globally `exp(L)`-Lipschitz by
   Gronwall's inequality, and each bounded-Lipschitz slice is closed and nowhere dense
   via explicit radial piecewise-linear homeomorphism perturbations.
2. `d = 1, k = 1`: On a dense open union of rational-bracketed hyperbolic-pair windows `V_τ`,
   any `C^1` flow time-one map satisfies `ratioH τ n φ → 1` via ODE uniqueness and the
   linearization identity `exp(X'(a)) = φ'(a)`. Finite disjoint local derivative wiggles
   along a backward orbit escape every band `1/2 ≤ ratioH τ n φ ≤ 2`.
3. `d ≥ 2`, finite `k ≥ 1` and `k = ∞`: Shrinking inside a ball and composing with a
   compactly supported smooth periodic-contraction bump produces an open `C^1` neighborhood
   whose elements possess a contracting ball for `f^[N]` disjoint from `f(B)`, ruling out
   even merely continuous one-parameter flows.
-/
namespace Mo489123Proof

open OMA.S_mo_489123 Filter Metric Set Topology

private lemma isNowhereDense_of_local_avoid {X : Type*} [TopologicalSpace X] {S : Set X}
    (h : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ y ∈ U, ∃ V ∈ 𝓝 y, Disjoint V S) :
    IsNowhereDense S := by
  rw [IsNowhereDense, eq_empty_iff_forall_notMem]
  intro x hx
  have hU : interior (closure S) ∈ 𝓝 x := isOpen_interior.mem_nhds hx
  obtain ⟨y, hy, V, hV, hdisj⟩ := h x (interior (closure S)) hU
  have hy_cl : y ∈ closure S := interior_subset hy
  rw [mem_closure_iff_nhds] at hy_cl
  obtain ⟨z, hzV, hzS⟩ := hy_cl V hV
  exact hdisj.notMem_of_mem_left hzV hzS

private lemma isNowhereDense_of_closed_in_open {X : Type*} [TopologicalSpace X] {V F : Set X}
    (hclosed : ∀ x ∈ V, x ∈ closure F → x ∈ F)
    (hempty : ∀ x ∈ F, ∀ U ∈ 𝓝 x, ∃ y ∈ U ∩ V, y ∉ F) :
    IsNowhereDense F := by
  rw [IsNowhereDense, eq_empty_iff_forall_notMem]
  intro x hx
  have hWopen : IsOpen (interior (closure F)) := isOpen_interior
  have hx_cl : x ∈ closure F := interior_subset hx
  rw [mem_closure_iff_nhds] at hx_cl
  obtain ⟨z, hzW, hzF⟩ := hx_cl (interior (closure F)) (hWopen.mem_nhds hx)
  obtain ⟨y, ⟨hyW, hyV⟩, hyF⟩ := hempty z hzF (interior (closure F)) (hWopen.mem_nhds hzW)
  exact hyF (hclosed y hyV (interior_subset hyW))

private lemma mem_nhds_uniformFun_iff {α β : Type*} [PseudoMetricSpace β]
    {f : α → β} {s : Set (UniformFun α β)} :
    s ∈ 𝓝 (UniformFun.ofFun f) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ g : α → β, (∀ x : α, dist (g x) (f x) < ε) →
        UniformFun.ofFun g ∈ s := by
  rw [(UniformFun.hasBasis_nhds (f := UniformFun.ofFun f)).mem_iff]
  constructor
  · rintro ⟨U, hU, hsub⟩
    rw [Metric.mem_uniformity_dist] at hU
    obtain ⟨ε, hε, hεU⟩ := hU
    refine ⟨ε, hε, fun g hg => hsub ?_⟩
    intro x
    exact hεU (by rw [dist_comm]; exact hg x)
  · rintro ⟨ε, hε, hsub⟩
    refine ⟨{p : β × β | dist p.1 p.2 < ε}, Metric.dist_mem_uniformity hε, ?_⟩
    intro g hg
    apply hsub (UniformFun.toFun g)
    intro x
    rw [dist_comm]
    exact hg x

private lemma mem_nhds_homeoCompact_iff {d : ℕ} {φ : HomeoCompact d}
    {U : Set (HomeoCompact d)} :
    U ∈ 𝓝 φ ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ ψ : HomeoCompact d,
        (∀ x : Rn d, ‖ψ.toHomeomorph x - φ.toHomeomorph x‖ < ε) →
        (∀ x : Rn d, ‖ψ.toHomeomorph.symm x - φ.toHomeomorph.symm x‖ < ε) →
        ψ ∈ U := by
  change U ∈ @nhds _ (TopologicalSpace.induced _ inferInstance) φ ↔ _
  rw [nhds_induced, mem_comap]
  constructor
  · rintro ⟨W, hW, hsub⟩
    rw [nhds_prod_eq, mem_prod_iff] at hW
    obtain ⟨W₁, hW₁, W₂, hW₂, hWsub⟩ := hW
    rw [mem_nhds_uniformFun_iff] at hW₁ hW₂
    obtain ⟨ε₁, hε₁, h1⟩ := hW₁
    obtain ⟨ε₂, hε₂, h2⟩ := hW₂
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ψ hψ1 hψ2 => hsub (hWsub ⟨?_, ?_⟩)⟩
    · exact h1 _ (fun x => by
        rw [dist_eq_norm]; exact lt_of_lt_of_le (hψ1 x) (min_le_left _ _))
    · exact h2 _ (fun x => by
        rw [dist_eq_norm]; exact lt_of_lt_of_le (hψ2 x) (min_le_right _ _))
  · rintro ⟨ε, hε, hsub⟩
    let S₁ : Set (UniformFun (Rn d) (Rn d)) :=
      {p | ∀ x : Rn d, dist (UniformFun.toFun p x) (φ.toHomeomorph x) < ε}
    let S₂ : Set (UniformFun (Rn d) (Rn d)) :=
      {q | ∀ x : Rn d, dist (UniformFun.toFun q x) (φ.toHomeomorph.symm x) < ε}
    refine ⟨S₁ ×ˢ S₂, ?_, ?_⟩
    · exact prod_mem_nhds
        (mem_nhds_uniformFun_iff.mpr ⟨ε, hε, fun g hg => hg⟩)
        (mem_nhds_uniformFun_iff.mpr ⟨ε, hε, fun g hg => hg⟩)
    · intro ψ hψ
      exact hsub ψ
        (fun x => by simpa [S₁, dist_eq_norm] using hψ.1 x)
        (fun x => by simpa [S₂, dist_eq_norm] using hψ.2 x)

private lemma mem_nhds_homeoBall_iff {d : ℕ} {R : ℝ} {φ : HomeoBall d R}
    {U : Set (HomeoBall d R)} :
    U ∈ 𝓝 φ ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ ψ : HomeoBall d R,
        (∀ x : Rn d, ‖ψ.1.toHomeomorph x - φ.1.toHomeomorph x‖ < ε) →
        (∀ x : Rn d, ‖ψ.1.toHomeomorph.symm x - φ.1.toHomeomorph.symm x‖ < ε) →
        ψ ∈ U := by
  rw [nhds_subtype_eq_comap, mem_comap]
  constructor
  · rintro ⟨W, hW, hsub⟩
    rw [mem_nhds_homeoCompact_iff] at hW
    obtain ⟨ε, hε, hεW⟩ := hW
    exact ⟨ε, hε, fun ψ h1 h2 => hsub (hεW ψ.1 h1 h2)⟩
  · rintro ⟨ε, hε, hsub⟩
    refine ⟨{ψ : HomeoCompact d |
      (∀ x, ‖ψ.toHomeomorph x - φ.1.toHomeomorph x‖ < ε) ∧
      (∀ x, ‖ψ.toHomeomorph.symm x - φ.1.toHomeomorph.symm x‖ < ε)}, ?_, ?_⟩
    · exact mem_nhds_homeoCompact_iff.mpr ⟨ε, hε, fun ψ h1 h2 => ⟨h1, h2⟩⟩
    · rintro ψ ⟨h1, h2⟩; exact hsub ψ h1 h2

private lemma gronwall_exp_bound {u u' : ℝ → ℝ} {C a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt u (u' t) t)
    (hle : ∀ t ∈ Icc a b, u' t ≤ C * u t) :
    u b ≤ Real.exp (C * (b - a)) * u a := by
  let v : ℝ → ℝ := fun t => Real.exp (-C * t) * u t
  have hv_deriv : ∀ t ∈ Icc a b,
      HasDerivAt v (Real.exp (-C * t) * (u' t - C * u t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => Real.exp (-C * s)) (Real.exp (-C * t) * (-C)) t := by
      have hlin : HasDerivAt (fun s : ℝ => -C * s) (-C) t := by
        simpa using (hasDerivAt_id t).const_mul (-C)
      exact hlin.exp
    have hm := h1.mul (hderiv t ht)
    have hval : Real.exp (-C * t) * (-C) * u t + Real.exp (-C * t) * u' t =
        Real.exp (-C * t) * (u' t - C * u t) := by ring
    rwa [hval] at hm
  have hba : v b ≤ v a := by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope v
        (fun t => Real.exp (-C * t) * (u' t - C * u t)) hlt
        (fun t ht => (hv_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => hv_deriv t ⟨ht.1.le, ht.2.le⟩)
      have hnonpos : Real.exp (-C * c) * (u' c - C * u c) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (sub_nonpos.mpr (hle c ⟨hc.1.le, hc.2.le⟩))
      rw [hslope, div_le_iff₀ (sub_pos.mpr hlt), zero_mul] at hnonpos
      linarith
  dsimp [v] at hba
  have hexp_pos : 0 < Real.exp (C * b) := Real.exp_pos _
  calc u b = Real.exp (C * b) * (Real.exp (-C * b) * u b) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (C * b) * (Real.exp (-C * a) * u a) :=
        mul_le_mul_of_nonneg_left hba hexp_pos.le
    _ = Real.exp (C * (b - a)) * u a := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma lipschitz_of_isLipschitzFlowTimeOne {d : ℕ} {φ : Rn d → Rn d}
    (hφ : IsLipschitzFlowTimeOne φ) :
    ∃ m : ℕ, ∀ x y : Rn d, ‖φ x - φ y‖ ≤ (m : ℝ) * ‖x - y‖ := by
  obtain ⟨X, L, Φ, hLip, h0, _, hderiv, h1⟩ := hφ
  refine ⟨⌈Real.exp (L : ℝ)⌉₊, fun x y => ?_⟩
  let w : ℝ → Rn d := fun t => Φ t x - Φ t y
  let u : ℝ → ℝ := fun t => ‖w t‖ ^ 2
  have hu_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt u (2 * @inner ℝ (Rn d) _ (w t) (X (Φ t x) - X (Φ t y))) t := by
    intro t _
    have hw : HasDerivAt w (X (Φ t x) - X (Φ t y)) t := (hderiv t x).sub (hderiv t y)
    have hinner := hw.inner ℝ hw
    have heq : (fun s => @inner ℝ (Rn d) _ (w s) (w s)) = u := by
      ext s; exact real_inner_self_eq_norm_sq (w s)
    have hsum : @inner ℝ (Rn d) _ (w t) (X (Φ t x) - X (Φ t y)) +
        @inner ℝ (Rn d) _ (X (Φ t x) - X (Φ t y)) (w t) =
        2 * @inner ℝ (Rn d) _ (w t) (X (Φ t x) - X (Φ t y)) := by
      rw [real_inner_comm (X (Φ t x) - X (Φ t y)) (w t)]; ring
    simpa only [heq, hsum] using hinner
  have hu_le : ∀ t ∈ Icc (0 : ℝ) 1,
      2 * @inner ℝ (Rn d) _ (w t) (X (Φ t x) - X (Φ t y)) ≤ (2 * (L : ℝ)) * u t := by
    intro t _
    have hcs : @inner ℝ (Rn d) _ (w t) (X (Φ t x) - X (Φ t y)) ≤
        ‖w t‖ * ‖X (Φ t x) - X (Φ t y)‖ := real_inner_le_norm _ _
    have hL : ‖X (Φ t x) - X (Φ t y)‖ ≤ (L : ℝ) * ‖w t‖ := by
      simpa [w, dist_eq_norm] using hLip.dist_le_mul (Φ t x) (Φ t y)
    have hmul : ‖w t‖ * ‖X (Φ t x) - X (Φ t y)‖ ≤ (L : ℝ) * ‖w t‖ ^ 2 := by
      calc ‖w t‖ * ‖X (Φ t x) - X (Φ t y)‖
          ≤ ‖w t‖ * ((L : ℝ) * ‖w t‖) := mul_le_mul_of_nonneg_left hL (norm_nonneg _)
        _ = (L : ℝ) * ‖w t‖ ^ 2 := by ring
    dsimp [u]
    linarith
  have hgb := gronwall_exp_bound (show (0 : ℝ) ≤ 1 by norm_num) hu_deriv hu_le
  have hsq : ‖φ x - φ y‖ ^ 2 ≤ (Real.exp (L : ℝ) * ‖x - y‖) ^ 2 := by
    have h1' : u 1 = ‖φ x - φ y‖ ^ 2 := by simp [u, w, h1]
    have h0' : u 0 = ‖x - y‖ ^ 2 := by simp [u, w, h0]
    rw [h1', h0'] at hgb
    calc ‖φ x - φ y‖ ^ 2 ≤ Real.exp (2 * (L : ℝ) * (1 - 0)) * ‖x - y‖ ^ 2 := hgb
      _ = (Real.exp (L : ℝ) * ‖x - y‖) ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hnorm : ‖φ x - φ y‖ ≤ Real.exp (L : ℝ) * ‖x - y‖ := by
    have hnn : 0 ≤ Real.exp (L : ℝ) * ‖x - y‖ := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    nlinarith [sq_nonneg (‖φ x - φ y‖ - Real.exp (L : ℝ) * ‖x - y‖)]
  calc ‖φ x - φ y‖ ≤ Real.exp (L : ℝ) * ‖x - y‖ := hnorm
    _ ≤ (⌈Real.exp (L : ℝ)⌉₊ : ℝ) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil _) (norm_nonneg _)

private lemma uniform_scale_close_pair {d : ℕ} (f g : Rn d → Rn d)
    (hf : Continuous f) (hg : Continuous g)
    {R : ℝ} (hsupp_f : ∀ x : Rn d, R ≤ ‖x‖ → f x = x)
    (hsupp_g : ∀ x : Rn d, R ≤ ‖x‖ → g x = x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      (∀ x : Rn d, ‖r • f (r⁻¹ • x) - f x‖ < ε) ∧
      (∀ x : Rn d, ‖r • g (r⁻¹ • x) - g x‖ < ε) := by
  let K : Set (ℝ × Rn d) := Icc (1 / 2 : ℝ) 1 ×ˢ closedBall (0 : Rn d) R
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 R)
  let F : ℝ × Rn d → Rn d × Rn d :=
    fun p => (p.1 • f (p.1⁻¹ • p.2) - f p.2, p.1 • g (p.1⁻¹ • p.2) - g p.2)
  have hinv : ContinuousOn (fun p : ℝ × Rn d => p.1⁻¹ • p.2) K :=
    (continuousOn_fst.inv₀ (fun p hp => by linarith [hp.1.1])).smul continuousOn_snd
  have hF_cont : ContinuousOn F K :=
    ((continuousOn_fst.smul (hf.comp_continuousOn hinv)).sub
      (hf.comp_continuousOn continuousOn_snd)).prodMk
    ((continuousOn_fst.smul (hg.comp_continuousOn hinv)).sub
      (hg.comp_continuousOn continuousOn_snd))
  have huc : UniformContinuousOn F K := hK.uniformContinuousOn_of_continuous hF_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_prop⟩ := huc ε hε
  let r : ℝ := max (1 / 2) (1 - δ / 2)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := max_lt (by norm_num) (by linarith)
  have hr_ge : (1 / 2 : ℝ) ≤ r := le_max_left _ _
  have hr_dist : |r - 1| < δ := by
    rw [abs_of_neg (by linarith)]
    have : 1 - δ / 2 ≤ r := le_max_right _ _
    linarith
  refine ⟨r, hr_pos, hr_lt, fun x => ?_, fun x => ?_⟩
  · by_cases hx : ‖x‖ ≤ R
    · have hp1 : (r, x) ∈ K := ⟨⟨hr_ge, hr_lt.le⟩, by simpa [mem_closedBall, dist_zero_right]⟩
      have hp2 : (1, x) ∈ K := ⟨⟨by norm_num, le_rfl⟩, by simpa [mem_closedBall, dist_zero_right]⟩
      have hdist : dist (r, x) (1, x) < δ := by simp [Prod.dist_eq, Real.dist_eq, hr_dist]
      have hpr := hδ_prop (r, x) hp1 (1, x) hp2 hdist
      have h1 : dist (F (r, x)).1 (F (1, x)).1 < ε :=
        lt_of_le_of_lt (le_max_left _ _) hpr
      simpa [F, dist_eq_norm] using h1
    · push Not at hx
      have hrx : R ≤ ‖r⁻¹ • x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
        have h1 : 1 ≤ r⁻¹ := (one_le_inv₀ hr_pos).mpr hr_lt.le
        nlinarith [norm_nonneg x]
      rw [hsupp_f _ hrx, hsupp_f x hx.le, smul_inv_smul₀ hr_pos.ne', sub_self, norm_zero]
      exact hε
  · by_cases hx : ‖x‖ ≤ R
    · have hp1 : (r, x) ∈ K := ⟨⟨hr_ge, hr_lt.le⟩, by simpa [mem_closedBall, dist_zero_right]⟩
      have hp2 : (1, x) ∈ K := ⟨⟨by norm_num, le_rfl⟩, by simpa [mem_closedBall, dist_zero_right]⟩
      have hdist : dist (r, x) (1, x) < δ := by simp [Prod.dist_eq, Real.dist_eq, hr_dist]
      have hpr := hδ_prop (r, x) hp1 (1, x) hp2 hdist
      have h2 : dist (F (r, x)).2 (F (1, x)).2 < ε :=
        lt_of_le_of_lt (le_max_right _ _) hpr
      simpa [F, dist_eq_norm] using h2
    · push Not at hx
      have hrx : R ≤ ‖r⁻¹ • x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
        have h1 : 1 ≤ r⁻¹ := (one_le_inv₀ hr_pos).mpr hr_lt.le
        nlinarith [norm_nonneg x]
      rw [hsupp_g _ hrx, hsupp_g x hx.le, smul_inv_smul₀ hr_pos.ne', sub_self, norm_zero]
      exact hε

private noncomputable def radialMap1D (a b ρ r : ℝ) : ℝ :=
  if r ≤ a then (b / a) * r
  else if r ≤ ρ then b + ((ρ - b) / (ρ - a)) * (r - a)
  else r

private noncomputable def radialFactor (a b ρ r : ℝ) : ℝ :=
  if r ≤ a then b / a
  else if r ≤ ρ then (b + ((ρ - b) / (ρ - a)) * (r - a)) / max r a
  else 1

private lemma radialFactor_mul_eq {a b ρ r : ℝ} (ha : 0 < a) :
    radialFactor a b ρ r * r = radialMap1D a b ρ r := by
  unfold radialFactor radialMap1D
  split_ifs with h1 h2
  · rfl
  · have hmax : max r a = r := max_eq_left (le_of_not_ge h1)
    have hr0 : r ≠ 0 := by linarith [not_le.mp h1]
    rw [hmax, div_mul_cancel₀ _ hr0]
  · ring

private lemma radialFactor_nonneg {a b ρ r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haρ : a < ρ) (hbρ : b < ρ) :
    0 ≤ radialFactor a b ρ r := by
  unfold radialFactor
  split_ifs with h1 h2
  · positivity
  · have h3 : 0 ≤ r - a := by linarith [not_le.mp h1]
    have h4 : 0 < ρ - a := by linarith
    have h5 : 0 < ρ - b := by linarith
    have h6 : 0 < max r a := lt_of_lt_of_le ha (le_max_right _ _)
    positivity
  · norm_num

private lemma radialFactor_continuous {a b ρ : ℝ} (ha : 0 < a) (haρ : a < ρ) :
    Continuous (radialFactor a b ρ) := by
  have ha0 : a ≠ 0 := ha.ne'
  have hρ0 : ρ ≠ 0 := (ha.trans haρ).ne'
  have hra : ρ - a ≠ 0 := (sub_pos.mpr haρ).ne'
  let mid : ℝ → ℝ := fun r => (b + ((ρ - b) / (ρ - a)) * (r - a)) / max r a
  have hmid_cont : Continuous mid := by
    refine Continuous.div ?_ (continuous_id.max continuous_const) ?_
    · fun_prop
    · intro r; exact (lt_of_lt_of_le ha (le_max_right r a)).ne'
  have hinner : Continuous (fun r => if r ≤ ρ then mid r else 1) := by
    refine Continuous.if_le hmid_cont continuous_const continuous_id continuous_const ?_
    intro r hr
    dsimp [mid]
    rw [hr, max_eq_left haρ.le]
    field_simp [hra, hρ0]
    ring
  refine Continuous.if_le continuous_const hinner continuous_id continuous_const ?_
  intro r hr
  rw [hr, if_pos haρ.le, max_eq_left le_rfl]
  simp

private lemma radialMap1D_comp {a b ρ r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haρ : a < ρ) (hbρ : b < ρ) :
    radialMap1D b a ρ (radialMap1D a b ρ r) = r := by
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne'
  have hra : ρ - a ≠ 0 := (sub_pos.mpr haρ).ne'
  have hrb : ρ - b ≠ 0 := (sub_pos.mpr hbρ).ne'
  unfold radialMap1D
  by_cases h1 : r ≤ a
  · rw [if_pos h1]
    have hle : b / a * r ≤ b := by
      calc b / a * r ≤ b / a * a := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = b := div_mul_cancel₀ b ha0
    rw [if_pos hle]
    field_simp [ha0, hb0]
  · push Not at h1
    rw [if_neg (not_le.mpr h1)]
    by_cases h2 : r ≤ ρ
    · rw [if_pos h2]
      set y := b + (ρ - b) / (ρ - a) * (r - a)
      have hy_gt : b < y := by
        have : 0 < (ρ - b) / (ρ - a) * (r - a) := by
          have := sub_pos.mpr h1; have := sub_pos.mpr haρ; have := sub_pos.mpr hbρ; positivity
        linarith
      have hy_le : y ≤ ρ := by
        have hmul : (ρ - b) / (ρ - a) * (r - a) ≤ (ρ - b) / (ρ - a) * (ρ - a) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) (by linarith))
        rw [div_mul_cancel₀ _ hra] at hmul
        linarith
      rw [if_neg (not_le.mpr hy_gt), if_pos hy_le]
      dsimp [y]
      field_simp [hra, hrb]
      ring
    · push Not at h2
      rw [if_neg (not_le.mpr h2), if_neg (not_le.mpr (hbρ.trans h2)), if_neg (not_le.mpr h2)]

private lemma radialMap1D_sub_le {a b ρ r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haρ : a < ρ) (hbρ : b < ρ) (hr : 0 ≤ r) :
    |radialMap1D a b ρ r - r| ≤ ρ := by
  unfold radialMap1D
  split_ifs with h1 h2
  · have hnonneg : 0 ≤ b / a * r := by positivity
    have hle : b / a * r ≤ b := by
      calc b / a * r ≤ b / a * a := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = b := div_mul_cancel₀ b ha.ne'
    rw [abs_le]; constructor <;> linarith
  · have hpos : 0 < r - a := sub_pos.mpr (not_le.mp h1)
    have hnn : 0 ≤ (ρ - b) / (ρ - a) * (r - a) :=
      mul_nonneg (div_nonneg (by linarith) (by linarith)) hpos.le
    have hle : (ρ - b) / (ρ - a) * (r - a) ≤ ρ - b := by
      calc (ρ - b) / (ρ - a) * (r - a) ≤ (ρ - b) / (ρ - a) * (ρ - a) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) (by linarith))
        _ = ρ - b := div_mul_cancel₀ _ (sub_pos.mpr haρ).ne'
    rw [abs_le]; constructor <;> linarith
  · rw [sub_self, abs_zero]; linarith

private noncomputable def radialHomeo {d : ℕ} (x₀ : Rn d) {a b ρ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (haρ : a < ρ) (hbρ : b < ρ) : Rn d ≃ₜ Rn d where
  toFun x := x₀ + radialFactor a b ρ ‖x - x₀‖ • (x - x₀)
  invFun y := x₀ + radialFactor b a ρ ‖y - x₀‖ • (y - x₀)
  left_inv x := by
    set v := x - x₀
    have hnorm : ‖radialFactor a b ρ ‖v‖ • v‖ = radialMap1D a b ρ ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (radialFactor_nonneg ha hb haρ hbρ),
          radialFactor_mul_eq ha]
    have hsub : x₀ + radialFactor a b ρ ‖v‖ • v - x₀ = radialFactor a b ρ ‖v‖ • v := by abel
    dsimp only; rw [hsub, hnorm, smul_smul]
    by_cases hv : v = 0
    · rw [hv, smul_zero, add_zero]; exact (sub_eq_zero.mp hv).symm
    · have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hfac : radialFactor b a ρ (radialMap1D a b ρ ‖v‖) * radialFactor a b ρ ‖v‖ = 1 := by
        apply mul_right_cancel₀ hvp.ne'
        rw [mul_assoc, radialFactor_mul_eq ha, radialFactor_mul_eq hb,
            radialMap1D_comp ha hb haρ hbρ, one_mul]
      rw [hfac, one_smul]; dsimp [v]; abel
  right_inv y := by
    set v := y - x₀
    have hnorm : ‖radialFactor b a ρ ‖v‖ • v‖ = radialMap1D b a ρ ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg (radialFactor_nonneg hb ha hbρ haρ),
          radialFactor_mul_eq hb]
    have hsub : x₀ + radialFactor b a ρ ‖v‖ • v - x₀ = radialFactor b a ρ ‖v‖ • v := by abel
    dsimp only; rw [hsub, hnorm, smul_smul]
    by_cases hv : v = 0
    · rw [hv, smul_zero, add_zero]; exact (sub_eq_zero.mp hv).symm
    · have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hfac : radialFactor a b ρ (radialMap1D b a ρ ‖v‖) * radialFactor b a ρ ‖v‖ = 1 := by
        apply mul_right_cancel₀ hvp.ne'
        rw [mul_assoc, radialFactor_mul_eq hb, radialFactor_mul_eq ha,
            radialMap1D_comp hb ha hbρ haρ, one_mul]
      rw [hfac, one_smul]; dsimp [v]; abel
  continuous_toFun := by
    exact continuous_const.add
      (((radialFactor_continuous ha haρ).comp (continuous_id.sub continuous_const).norm).smul
        (continuous_id.sub continuous_const))
  continuous_invFun := by
    exact continuous_const.add
      (((radialFactor_continuous hb hbρ).comp (continuous_id.sub continuous_const).norm).smul
        (continuous_id.sub continuous_const))

private lemma radialHomeo_eq_self {d : ℕ} (x₀ : Rn d) {a b ρ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (haρ : a < ρ) (hbρ : b < ρ) {x : Rn d} (hx : ρ < ‖x - x₀‖) :
    radialHomeo x₀ ha hb haρ hbρ x = x := by
  change x₀ + radialFactor a b ρ ‖x - x₀‖ • (x - x₀) = x
  have : radialFactor a b ρ ‖x - x₀‖ = 1 := by
    unfold radialFactor
    rw [if_neg (not_le.mpr (haρ.trans hx)), if_neg (not_le.mpr hx)]
  rw [this, one_smul]; abel

private lemma radialHomeo_symm_eq_self {d : ℕ} (x₀ : Rn d) {a b ρ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (haρ : a < ρ) (hbρ : b < ρ) {x : Rn d} (hx : ρ < ‖x - x₀‖) :
    (radialHomeo x₀ ha hb haρ hbρ).symm x = x := by
  change x₀ + radialFactor b a ρ ‖x - x₀‖ • (x - x₀) = x
  have : radialFactor b a ρ ‖x - x₀‖ = 1 := by
    unfold radialFactor
    rw [if_neg (not_le.mpr (hbρ.trans hx)), if_neg (not_le.mpr hx)]
  rw [this, one_smul]; abel

private lemma radialHomeo_norm_sub_le {d : ℕ} (x₀ : Rn d) {a b ρ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (haρ : a < ρ) (hbρ : b < ρ) (x : Rn d) :
    ‖radialHomeo x₀ ha hb haρ hbρ x - x‖ ≤ ρ := by
  change ‖x₀ + radialFactor a b ρ ‖x - x₀‖ • (x - x₀) - x‖ ≤ ρ
  have heq : x₀ + radialFactor a b ρ ‖x - x₀‖ • (x - x₀) - x =
      (radialFactor a b ρ ‖x - x₀‖ - 1) • (x - x₀) := by rw [sub_smul, one_smul]; abel
  rw [heq, norm_smul, Real.norm_eq_abs]
  calc |radialFactor a b ρ ‖x - x₀‖ - 1| * ‖x - x₀‖
      = |radialFactor a b ρ ‖x - x₀‖ * ‖x - x₀‖ - ‖x - x₀‖| := by
        rw [show radialFactor a b ρ ‖x - x₀‖ * ‖x - x₀‖ - ‖x - x₀‖ =
          (radialFactor a b ρ ‖x - x₀‖ - 1) * ‖x - x₀‖ by ring,
          abs_mul, abs_of_nonneg (norm_nonneg (x - x₀))]
    _ = |radialMap1D a b ρ ‖x - x₀‖ - ‖x - x₀‖| := by rw [radialFactor_mul_eq ha]
    _ ≤ ρ := radialMap1D_sub_le ha hb haρ hbρ (norm_nonneg _)

private lemma radialHomeo_symm_norm_sub_le {d : ℕ} (x₀ : Rn d) {a b ρ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (haρ : a < ρ) (hbρ : b < ρ) (x : Rn d) :
    ‖(radialHomeo x₀ ha hb haρ hbρ).symm x - x‖ ≤ ρ := by
  change ‖x₀ + radialFactor b a ρ ‖x - x₀‖ • (x - x₀) - x‖ ≤ ρ
  have heq : x₀ + radialFactor b a ρ ‖x - x₀‖ • (x - x₀) - x =
      (radialFactor b a ρ ‖x - x₀‖ - 1) • (x - x₀) := by rw [sub_smul, one_smul]; abel
  rw [heq, norm_smul, Real.norm_eq_abs]
  calc |radialFactor b a ρ ‖x - x₀‖ - 1| * ‖x - x₀‖
      = |radialFactor b a ρ ‖x - x₀‖ * ‖x - x₀‖ - ‖x - x₀‖| := by
        rw [show radialFactor b a ρ ‖x - x₀‖ * ‖x - x₀‖ - ‖x - x₀‖ =
          (radialFactor b a ρ ‖x - x₀‖ - 1) * ‖x - x₀‖ by ring,
          abs_mul, abs_of_nonneg (norm_nonneg (x - x₀))]
    _ = |radialMap1D b a ρ ‖x - x₀‖ - ‖x - x₀‖| := by rw [radialFactor_mul_eq hb]
    _ ≤ ρ := radialMap1D_sub_le hb ha hbρ haρ (norm_nonneg _)

private noncomputable def scaleHomeo {d : ℕ} (φ : Rn d ≃ₜ Rn d) {r : ℝ} (hr : 0 < r) :
    Rn d ≃ₜ Rn d where
  toFun x := r • φ (r⁻¹ • x)
  invFun y := r • φ.symm (r⁻¹ • y)
  left_inv x := by simp [hr.ne']
  right_inv y := by simp [hr.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma exists_nonlip_near_ball {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R)
    (m : ℕ) (φ : HomeoBall d R) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : HomeoBall d R,
      (∀ x, ‖ψ.1.toHomeomorph x - φ.1.toHomeomorph x‖ < ε) ∧
      (∀ x, ‖ψ.1.toHomeomorph.symm x - φ.1.toHomeomorph.symm x‖ < ε) ∧
      ∃ x y : Rn d, (m : ℝ) * ‖x - y‖ < ‖ψ.1.toHomeomorph x - ψ.1.toHomeomorph y‖ := by
  have hsupp_inv : ∀ x : Rn d, R ≤ ‖x‖ → φ.1.toHomeomorph.symm x = x := by
    intro x hx
    exact (φ.1.toHomeomorph.symm_apply_eq).mpr (φ.2 x hx).symm
  obtain ⟨r, hr0, hr1, hrf, hrg⟩ := uniform_scale_close_pair
    φ.1.toHomeomorph.toFun φ.1.toHomeomorph.invFun
    φ.1.toHomeomorph.continuous φ.1.toHomeomorph.symm.continuous
    φ.2 hsupp_inv (half_pos hε)
  let e₀ : Rn d := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let c : ℝ := (1 + r) / 2 * R
  let x₀ : Rn d := c • e₀
  have hx₀_norm : ‖x₀‖ = c := by
    rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (by positivity)]
  let ρ : ℝ := min ((1 - r) / 4 * R) (ε / 4)
  have hρ_pos : 0 < ρ := lt_min (by nlinarith) (by linarith)
  have hρ_lt1 : ρ < (1 - r) / 2 * R := by
    have : ρ ≤ (1 - r) / 4 * R := min_le_left _ _; nlinarith
  have hρ_lt2 : ρ < ε / 2 := by
    have : ρ ≤ ε / 4 := min_le_right _ _; linarith
  let a : ℝ := ρ / (2 * ((m : ℝ) + 1))
  let b : ℝ := ρ / 2
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have haρ : a < ρ := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
    dsimp [a]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hbρ : b < ρ := by dsimp [b]; linarith
  let σ : Rn d ≃ₜ Rn d := radialHomeo x₀ ha_pos hb_pos haρ hbρ
  let φr : Rn d ≃ₜ Rn d := scaleHomeo φ.1.toHomeomorph hr0
  let h : Rn d ≃ₜ Rn d := φr.trans σ
  have hφr_eq : ∀ x : Rn d, r * R ≤ ‖x‖ → φr x = x := by
    intro x hx
    change r • φ.1.toHomeomorph (r⁻¹ • x) = x
    have hrx : R ≤ ‖r⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le)]
      calc R = r⁻¹ * (r * R) := by field_simp [hr0.ne']
        _ ≤ r⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hr0.le)
    rw [φ.2 _ hrx, smul_inv_smul₀ hr0.ne']
  have hφr_inv_eq : ∀ x : Rn d, r * R ≤ ‖x‖ → φr.symm x = x := by
    intro x hx
    exact (φr.symm_apply_eq).mpr (hφr_eq x hx).symm
  have hdisj : ∀ x : Rn d, ‖x - x₀‖ ≤ ρ → r * R < ‖x‖ ∧ ‖x‖ < R := by
    intro x hx
    constructor
    · have := norm_sub_norm_le x₀ x
      rw [norm_sub_rev] at this
      rw [hx₀_norm] at this
      dsimp [c] at this
      linarith
    · calc ‖x‖ = ‖(x - x₀) + x₀‖ := by abel_nf
        _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ ρ + c := by linarith [hx₀_norm]
        _ < R := by dsimp [c]; linarith
  have hsupp_h : ∀ x : Rn d, R ≤ ‖x‖ → h x = x := by
    intro x hx
    have h1 : φr x = x := hφr_eq x (by nlinarith)
    have h2 : ρ < ‖x - x₀‖ := by
      by_contra hle; push Not at hle; linarith [(hdisj x hle).2]
    change σ (φr x) = x
    rw [h1, radialHomeo_eq_self x₀ ha_pos hb_pos haρ hbρ h2]
  refine ⟨⟨⟨h, R, hR, hsupp_h⟩, hsupp_h⟩, ?_, ?_, ?_⟩
  · intro x
    calc ‖h x - φ.1.toHomeomorph x‖
        = ‖(σ (φr x) - φr x) + (φr x - φ.1.toHomeomorph x)‖ := by
          have hhx : h x = σ (φr x) := rfl
          rw [hhx]; abel_nf
      _ ≤ ‖σ (φr x) - φr x‖ + ‖φr x - φ.1.toHomeomorph x‖ := norm_add_le _ _
      _ ≤ ρ + ‖φr x - φ.1.toHomeomorph x‖ := by
          gcongr; exact radialHomeo_norm_sub_le x₀ ha_pos hb_pos haρ hbρ (φr x)
      _ < ε / 2 + ε / 2 := add_lt_add hρ_lt2 (hrf x)
      _ = ε := add_halves ε
  · intro x
    have hsymm : h.symm x = φr.symm (σ.symm x) := rfl
    rw [hsymm]
    by_cases hx : ‖x - x₀‖ ≤ ρ
    · have hσ_in : ‖σ.symm x - x₀‖ ≤ ρ := by
        change ‖x₀ + radialFactor b a ρ ‖x - x₀‖ • (x - x₀) - x₀‖ ≤ ρ
        have : x₀ + radialFactor b a ρ ‖x - x₀‖ • (x - x₀) - x₀ =
            radialFactor b a ρ ‖x - x₀‖ • (x - x₀) := by abel
        rw [this, norm_smul, Real.norm_of_nonneg (radialFactor_nonneg hb_pos ha_pos hbρ haρ),
            radialFactor_mul_eq hb_pos]
        unfold radialMap1D
        split_ifs with h1
        · calc a / b * ‖x - x₀‖ ≤ a / b * b := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = a := div_mul_cancel₀ a hb_pos.ne'
            _ ≤ ρ := haρ.le
        · have hmul : (ρ - a) / (ρ - b) * (‖x - x₀‖ - b) ≤ (ρ - a) / (ρ - b) * (ρ - b) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) (by linarith))
          rw [div_mul_cancel₀ _ (sub_pos.mpr hbρ).ne'] at hmul
          linarith
      have hφ1 : φr.symm (σ.symm x) = σ.symm x := hφr_inv_eq _ (hdisj _ hσ_in).1.le
      have hφ2 : φr.symm x = x := hφr_inv_eq x (hdisj x hx).1.le
      rw [hφ1]
      calc ‖σ.symm x - φ.1.toHomeomorph.symm x‖
          = ‖(σ.symm x - x) + (φr.symm x - φ.1.toHomeomorph.symm x)‖ := by rw [hφ2]; abel_nf
        _ ≤ ‖σ.symm x - x‖ + ‖φr.symm x - φ.1.toHomeomorph.symm x‖ := norm_add_le _ _
        _ ≤ ρ + ‖φr.symm x - φ.1.toHomeomorph.symm x‖ := by
            gcongr; exact radialHomeo_symm_norm_sub_le x₀ ha_pos hb_pos haρ hbρ x
        _ < ε / 2 + ε / 2 := add_lt_add hρ_lt2 (hrg x)
        _ = ε := add_halves ε
    · push Not at hx
      rw [radialHomeo_symm_eq_self x₀ ha_pos hb_pos haρ hbρ hx]
      exact lt_trans (hrg x) (half_lt_self hε)
  · refine ⟨x₀ + a • e₀, x₀, ?_⟩
    have hnorm_diff : ‖(x₀ + a • e₀) - x₀‖ = a := by
      simp [norm_smul, he₀, Real.norm_of_nonneg ha_pos.le]
    have hφ_y : φr (x₀ + a • e₀) = x₀ + a • e₀ :=
      hφr_eq _ (hdisj _ (by rw [hnorm_diff]; exact haρ.le)).1.le
    have hφ_x : φr x₀ = x₀ :=
      hφr_eq _ (hdisj _ (by simp [hρ_pos.le])).1.le
    have hσ_x : σ x₀ = x₀ := by change x₀ + radialFactor a b ρ ‖x₀ - x₀‖ • (x₀ - x₀) = x₀; simp
    have hσ_y : σ (x₀ + a • e₀) = x₀ + b • e₀ := by
      change x₀ + radialFactor a b ρ ‖(x₀ + a • e₀) - x₀‖ • ((x₀ + a • e₀) - x₀) = x₀ + b • e₀
      rw [hnorm_diff]
      have hf : radialFactor a b ρ a = b / a := by unfold radialFactor; rw [if_pos le_rfl]
      rw [hf]
      have hsub : (x₀ + a • e₀) - x₀ = a • e₀ := by abel
      rw [hsub, smul_smul, div_mul_cancel₀ b ha_pos.ne']
    have hhy : h (x₀ + a • e₀) = x₀ + b • e₀ := by change σ (φr _) = _; rw [hφ_y, hσ_y]
    have hhx : h x₀ = x₀ := by change σ (φr _) = _; rw [hφ_x, hσ_x]
    change (m : ℝ) * ‖(x₀ + a • e₀) - x₀‖ < ‖h (x₀ + a • e₀) - h x₀‖
    rw [hhy, hhx, hnorm_diff]
    have hnorm_b : ‖(x₀ + b • e₀) - x₀‖ = b := by
      simp [norm_smul, he₀, Real.norm_of_nonneg hb_pos.le]
    rw [hnorm_b]
    have hba : b = ((m : ℝ) + 1) * a := by
      dsimp [a, b]; field_simp [(show (m : ℝ) + 1 ≠ 0 by positivity)]
    rw [hba]
    nlinarith

private lemma isClosed_lipSet_ball {d : ℕ} (R : ℝ) (m : ℕ) :
    IsClosed {φ : HomeoBall d R |
      ∀ x y : Rn d, ‖φ.1.toHomeomorph x - φ.1.toHomeomorph y‖ ≤ (m : ℝ) * ‖x - y‖} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro φ hφ
  simp only [mem_compl_iff, mem_ofPred_eq] at hφ
  push Not at hφ
  obtain ⟨x, y, hxy⟩ := hφ
  let δ : ℝ := (‖φ.1.toHomeomorph x - φ.1.toHomeomorph y‖ - (m : ℝ) * ‖x - y‖) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  rw [mem_nhds_homeoBall_iff]
  refine ⟨δ, hδ, fun ψ hψ1 _ => ?_⟩
  simp only [mem_compl_iff, mem_ofPred_eq]
  push Not
  refine ⟨x, y, ?_⟩
  have htri : ‖φ.1.toHomeomorph x - φ.1.toHomeomorph y‖ ≤
      ‖ψ.1.toHomeomorph x - φ.1.toHomeomorph x‖ +
      ‖ψ.1.toHomeomorph x - ψ.1.toHomeomorph y‖ +
      ‖ψ.1.toHomeomorph y - φ.1.toHomeomorph y‖ := by
    have : φ.1.toHomeomorph x - φ.1.toHomeomorph y =
        -(ψ.1.toHomeomorph x - φ.1.toHomeomorph x) +
        (ψ.1.toHomeomorph x - ψ.1.toHomeomorph y) +
        (ψ.1.toHomeomorph y - φ.1.toHomeomorph y) := by abel
    calc ‖φ.1.toHomeomorph x - φ.1.toHomeomorph y‖
        = ‖-(ψ.1.toHomeomorph x - φ.1.toHomeomorph x) +
            (ψ.1.toHomeomorph x - ψ.1.toHomeomorph y) +
            (ψ.1.toHomeomorph y - φ.1.toHomeomorph y)‖ := by rw [this]
      _ ≤ ‖-(ψ.1.toHomeomorph x - φ.1.toHomeomorph x) +
            (ψ.1.toHomeomorph x - ψ.1.toHomeomorph y)‖ +
            ‖ψ.1.toHomeomorph y - φ.1.toHomeomorph y‖ := norm_add_le _ _
      _ ≤ (‖-(ψ.1.toHomeomorph x - φ.1.toHomeomorph x)‖ +
            ‖ψ.1.toHomeomorph x - ψ.1.toHomeomorph y‖) +
            ‖ψ.1.toHomeomorph y - φ.1.toHomeomorph y‖ := by gcongr; exact norm_add_le _ _
      _ = _ := by rw [norm_neg]
  dsimp only [δ] at *; linarith [hψ1 x, hψ1 y]

private lemma isClosed_lipSet_compact {d : ℕ} (m : ℕ) :
    IsClosed {φ : HomeoCompact d |
      ∀ x y : Rn d, ‖φ.toHomeomorph x - φ.toHomeomorph y‖ ≤ (m : ℝ) * ‖x - y‖} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro φ hφ
  simp only [mem_compl_iff, mem_ofPred_eq] at hφ
  push Not at hφ
  obtain ⟨x, y, hxy⟩ := hφ
  let δ : ℝ := (‖φ.toHomeomorph x - φ.toHomeomorph y‖ - (m : ℝ) * ‖x - y‖) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  rw [mem_nhds_homeoCompact_iff]
  refine ⟨δ, hδ, fun ψ hψ1 _ => ?_⟩
  simp only [mem_compl_iff, mem_ofPred_eq]
  push Not
  refine ⟨x, y, ?_⟩
  have htri : ‖φ.toHomeomorph x - φ.toHomeomorph y‖ ≤
      ‖ψ.toHomeomorph x - φ.toHomeomorph x‖ +
      ‖ψ.toHomeomorph x - ψ.toHomeomorph y‖ +
      ‖ψ.toHomeomorph y - φ.toHomeomorph y‖ := by
    have : φ.toHomeomorph x - φ.toHomeomorph y =
        -(ψ.toHomeomorph x - φ.toHomeomorph x) +
        (ψ.toHomeomorph x - ψ.toHomeomorph y) +
        (ψ.toHomeomorph y - φ.toHomeomorph y) := by abel
    calc ‖φ.toHomeomorph x - φ.toHomeomorph y‖
        = ‖-(ψ.toHomeomorph x - φ.toHomeomorph x) +
            (ψ.toHomeomorph x - ψ.toHomeomorph y) +
            (ψ.toHomeomorph y - φ.toHomeomorph y)‖ := by rw [this]
      _ ≤ ‖-(ψ.toHomeomorph x - φ.toHomeomorph x) +
            (ψ.toHomeomorph x - ψ.toHomeomorph y)‖ +
            ‖ψ.toHomeomorph y - φ.toHomeomorph y‖ := norm_add_le _ _
      _ ≤ (‖-(ψ.toHomeomorph x - φ.toHomeomorph x)‖ +
            ‖ψ.toHomeomorph x - ψ.toHomeomorph y‖) +
            ‖ψ.toHomeomorph y - φ.toHomeomorph y‖ := by gcongr; exact norm_add_le _ _
      _ = _ := by rw [norm_neg]
  dsimp only [δ] at *; linarith [hψ1 x, hψ1 y]

private lemma meagre_lipschitz_ball (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R) :
    IsMeagre {φ : HomeoBall d R | IsLipschitzFlowTimeOne φ.1.toHomeomorph.toFun} := by
  let F : ℕ → Set (HomeoBall d R) := fun m =>
    {φ | ∀ x y : Rn d, ‖φ.1.toHomeomorph x - φ.1.toHomeomorph y‖ ≤ (m : ℝ) * ‖x - y‖}
  have hsub : {φ : HomeoBall d R | IsLipschitzFlowTimeOne φ.1.toHomeomorph.toFun} ⊆ ⋃ m, F m := by
    intro φ hφ
    obtain ⟨m, hm⟩ := lipschitz_of_isLipschitzFlowTimeOne hφ
    exact mem_iUnion.mpr ⟨m, hm⟩
  refine (isMeagre_iUnion fun m => ?_).mono hsub
  have hnd : IsNowhereDense (F m) := by
    rw [IsNowhereDense, (isClosed_lipSet_ball R m).closure_eq, eq_empty_iff_forall_notMem]
    intro φ hφ
    have hU : interior (F m) ∈ 𝓝 φ := isOpen_interior.mem_nhds hφ
    rw [mem_nhds_homeoBall_iff] at hU
    obtain ⟨ε, hε, hεU⟩ := hU
    obtain ⟨ψ, h1, h2, x, y, hxy⟩ := exists_nonlip_near_ball hd hR m φ hε
    have hψ : ψ ∈ F m := interior_subset (hεU ψ h1 h2)
    linarith [hψ x y]
  exact hnd.isMeagre

private lemma meagre_lipschitz_compact (d : ℕ) (hd : 1 ≤ d) :
    IsMeagre {φ : HomeoCompact d | IsLipschitzFlowTimeOne φ.toHomeomorph.toFun} := by
  let F : ℕ → Set (HomeoCompact d) := fun m =>
    {φ | ∀ x y : Rn d, ‖φ.toHomeomorph x - φ.toHomeomorph y‖ ≤ (m : ℝ) * ‖x - y‖}
  have hsub : {φ : HomeoCompact d | IsLipschitzFlowTimeOne φ.toHomeomorph.toFun} ⊆ ⋃ m, F m := by
    intro φ hφ
    obtain ⟨m, hm⟩ := lipschitz_of_isLipschitzFlowTimeOne hφ
    exact mem_iUnion.mpr ⟨m, hm⟩
  refine (isMeagre_iUnion fun m => ?_).mono hsub
  have hnd : IsNowhereDense (F m) := by
    rw [IsNowhereDense, (isClosed_lipSet_compact m).closure_eq, eq_empty_iff_forall_notMem]
    intro φ hφ
    have hU : interior (F m) ∈ 𝓝 φ := isOpen_interior.mem_nhds hφ
    rw [mem_nhds_homeoCompact_iff] at hU
    obtain ⟨ε, hε, hεU⟩ := hU
    obtain ⟨R, hR, hsupp⟩ := φ.exists_support
    obtain ⟨ψ, h1, h2, x, y, hxy⟩ := exists_nonlip_near_ball hd hR m ⟨φ, hsupp⟩ hε
    have hψ : ψ.1 ∈ F m := interior_subset (hεU ψ.1 h1 h2)
    linarith [hψ x y]
  exact hnd.isMeagre

end Mo489123Proof

namespace Mo489123Part2

open OMA.S_mo_489123 Filter Metric Set Topology

private lemma nat_le_top_enat (j : ℕ) : (j : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)

private lemma top_add_nat_enat (j : ℕ) :
    ((⊤ : ℕ∞) : WithTop ℕ∞) + (j : WithTop ℕ∞) = ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  have h : (⊤ : ℕ∞) + (j : ℕ∞) = ⊤ := top_add _
  exact_mod_cast h

private lemma isNowhereDense_of_local_avoid {X : Type*} [TopologicalSpace X] {S : Set X}
    (h : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ y ∈ U, ∃ V ∈ 𝓝 y, Disjoint V S) :
    IsNowhereDense S := by
  rw [IsNowhereDense, eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨y, hy, V, hV, hdisj⟩ := h x (interior (closure S)) (isOpen_interior.mem_nhds hx)
  have hy_cl : y ∈ closure S := interior_subset hy
  rw [mem_closure_iff_nhds] at hy_cl
  obtain ⟨z, hzV, hzS⟩ := hy_cl V hV
  exact hdisj.notMem_of_mem_left hzV hzS

private lemma mem_nhds_uniformFun_iff {α β : Type*} [PseudoMetricSpace β]
    {f : α → β} {s : Set (UniformFun α β)} :
    s ∈ 𝓝 (UniformFun.ofFun f) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ g : α → β, (∀ x : α, dist (g x) (f x) < ε) →
        UniformFun.ofFun g ∈ s := by
  rw [(UniformFun.hasBasis_nhds (f := UniformFun.ofFun f)).mem_iff]
  constructor
  · rintro ⟨U, hU, hsub⟩
    rw [Metric.mem_uniformity_dist] at hU
    obtain ⟨ε, hε, hεU⟩ := hU
    exact ⟨ε, hε, fun g hg => hsub fun x => hεU (by rw [dist_comm]; exact hg x)⟩
  · rintro ⟨ε, hε, hsub⟩
    refine ⟨{p : β × β | dist p.1 p.2 < ε}, Metric.dist_mem_uniformity hε, fun g hg => ?_⟩
    exact hsub (UniformFun.toFun g) fun x => by rw [dist_comm]; exact hg x

private lemma mem_nhds_diffCompact_iff {d k : ℕ} {φ : DiffCompact d k}
    {U : Set (DiffCompact d k)} :
    U ∈ 𝓝 φ ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ ψ : DiffCompact d k,
        (∀ j : Fin (k + 1), ∀ x : Rn d,
          ‖iteratedFDeriv ℝ j.val ψ.toHomeomorph.toFun x -
           iteratedFDeriv ℝ j.val φ.toHomeomorph.toFun x‖ < ε) →
        ψ ∈ U := by
  change U ∈ @nhds _ (TopologicalSpace.induced _ inferInstance) φ ↔ _
  rw [nhds_induced, mem_comap, nhds_pi]
  constructor
  · rintro ⟨t, ht, hsub⟩
    rw [Filter.mem_pi] at ht
    obtain ⟨_, _, W, hW, hWsub⟩ := ht
    have hεj : ∀ j : Fin (k + 1), ∃ ε : ℝ, 0 < ε ∧
        ∀ g : Rn d → Rn d [×j.val]→L[ℝ] Rn d,
          (∀ x, dist (g x) (iteratedFDeriv ℝ j.val φ.toHomeomorph.toFun x) < ε) →
          UniformFun.ofFun g ∈ W j :=
      fun j => mem_nhds_uniformFun_iff.mp (hW j)
    choose εf hεf_pos hεf_mem using hεj
    let S : Finset (Fin (k + 1)) := Finset.univ
    have hSne : S.Nonempty := Finset.univ_nonempty
    let ε : ℝ := S.inf' hSne εf
    have hε : 0 < ε := (Finset.lt_inf'_iff hSne).mpr fun j _ => hεf_pos j
    refine ⟨ε, hε, fun ψ hψ => hsub (hWsub ?_)⟩
    intro j _
    exact hεf_mem j _ fun x => by
      rw [dist_eq_norm]
      exact lt_of_lt_of_le (hψ j x) (Finset.inf'_le εf (Finset.mem_univ j))
  · rintro ⟨ε, hε, hsub⟩
    let W : ∀ j : Fin (k + 1), Set (UniformFun (Rn d) (Rn d [×j.val]→L[ℝ] Rn d)) :=
      fun j => {p | ∀ x, dist (UniformFun.toFun p x)
        (iteratedFDeriv ℝ j.val φ.toHomeomorph.toFun x) < ε}
    refine ⟨Set.univ.pi W, Filter.mem_pi.mpr ⟨Set.univ, Set.toFinite _, W,
      fun j => mem_nhds_uniformFun_iff.mpr ⟨ε, hε, fun g hg => hg⟩, subset_rfl⟩, ?_⟩
    intro ψ hψ
    exact hsub ψ fun j x => by
      simpa [W, dist_eq_norm] using hψ j (mem_univ j) x

private lemma mem_nhds_diffBall_iff {d k : ℕ} {R : ℝ} {φ : DiffBall d k R}
    {U : Set (DiffBall d k R)} :
    U ∈ 𝓝 φ ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ ψ : DiffBall d k R,
        (∀ j : Fin (k + 1), ∀ x : Rn d,
          ‖iteratedFDeriv ℝ j.val ψ.1.toHomeomorph.toFun x -
           iteratedFDeriv ℝ j.val φ.1.toHomeomorph.toFun x‖ < ε) →
        ψ ∈ U := by
  rw [nhds_subtype_eq_comap, mem_comap]
  constructor
  · rintro ⟨W, hW, hsub⟩
    rw [mem_nhds_diffCompact_iff] at hW
    obtain ⟨ε, hε, hεW⟩ := hW
    exact ⟨ε, hε, fun ψ hψ => hsub (hεW ψ.1 hψ)⟩
  · rintro ⟨ε, hε, hsub⟩
    refine ⟨{ψ | ∀ j : Fin (k + 1), ∀ x,
      ‖iteratedFDeriv ℝ j.val ψ.toHomeomorph.toFun x -
       iteratedFDeriv ℝ j.val φ.1.toHomeomorph.toFun x‖ < ε},
      mem_nhds_diffCompact_iff.mpr ⟨ε, hε, fun ψ h => h⟩,
      fun ψ h => hsub ψ h⟩

private lemma mem_nhds_diffCompactSmooth_iff {d : ℕ} {φ : DiffCompactSmooth d}
    {U : Set (DiffCompactSmooth d)} :
    U ∈ 𝓝 φ ↔
      ∃ (k : ℕ) (ε : ℝ), 1 ≤ k ∧ 0 < ε ∧ ∀ ψ : DiffCompactSmooth d,
        (∀ j : ℕ, j ≤ k → ∀ x : Rn d,
          ‖iteratedFDeriv ℝ j ψ.toHomeomorph.toFun x -
           iteratedFDeriv ℝ j φ.toHomeomorph.toFun x‖ < ε) →
        ψ ∈ U := by
  change U ∈ @nhds _ (TopologicalSpace.induced _ inferInstance) φ ↔ _
  rw [nhds_induced, mem_comap, nhds_pi]
  constructor
  · rintro ⟨t, ht, hsub⟩
    rw [Filter.mem_pi] at ht
    obtain ⟨I, hIfin, W, hW, hWsub⟩ := ht
    have hεj : ∀ j : ℕ, ∃ ε : ℝ, 0 < ε ∧
        ∀ g : Rn d → Rn d [×j]→L[ℝ] Rn d,
          (∀ x, dist (g x) (iteratedFDeriv ℝ j φ.toHomeomorph.toFun x) < ε) →
          UniformFun.ofFun g ∈ W j :=
      fun j => mem_nhds_uniformFun_iff.mp (hW j)
    choose εf hεf_pos hεf_mem using hεj
    let S : Finset ℕ := hIfin.toFinset ∪ {1}
    have hSne : S.Nonempty := ⟨1, Finset.mem_union_right _ (Finset.mem_singleton_self 1)⟩
    let k : ℕ := S.sup id
    have hk1 : 1 ≤ k := Finset.le_sup (f := id)
      (Finset.mem_union_right _ (Finset.mem_singleton_self 1))
    let ε : ℝ := S.inf' hSne εf
    have hε : 0 < ε := (Finset.lt_inf'_iff hSne).mpr fun j _ => hεf_pos j
    refine ⟨k, ε, hk1, hε, fun ψ hψ => hsub (hWsub ?_)⟩
    intro j hjI
    have hjS : j ∈ S := Finset.mem_union_left _ (hIfin.mem_toFinset.mpr hjI)
    have hjk : j ≤ k := Finset.le_sup (f := id) hjS
    exact hεf_mem j _ fun x => by
      rw [dist_eq_norm]
      exact lt_of_lt_of_le (hψ j hjk x) (Finset.inf'_le εf hjS)
  · rintro ⟨k, ε, _, hε, hsub⟩
    let I : Set ℕ := {j | j ≤ k}
    have hIfin : I.Finite := Set.finite_le_nat k
    let W : ∀ j : ℕ, Set (UniformFun (Rn d) (Rn d [×j]→L[ℝ] Rn d)) :=
      fun j => {p | ∀ x, dist (UniformFun.toFun p x)
        (iteratedFDeriv ℝ j φ.toHomeomorph.toFun x) < ε}
    refine ⟨I.pi W, Filter.mem_pi.mpr ⟨I, hIfin, W,
      fun j => mem_nhds_uniformFun_iff.mpr ⟨ε, hε, fun g hg => hg⟩, subset_rfl⟩, ?_⟩
    intro ψ hψ
    exact hsub ψ fun j hjk x => by
      simpa [W, dist_eq_norm] using hψ j hjk x

private lemma mem_nhds_diffBallSmooth_iff {d : ℕ} {R : ℝ} {φ : DiffBallSmooth d R}
    {U : Set (DiffBallSmooth d R)} :
    U ∈ 𝓝 φ ↔
      ∃ (k : ℕ) (ε : ℝ), 1 ≤ k ∧ 0 < ε ∧ ∀ ψ : DiffBallSmooth d R,
        (∀ j : ℕ, j ≤ k → ∀ x : Rn d,
          ‖iteratedFDeriv ℝ j ψ.1.toHomeomorph.toFun x -
           iteratedFDeriv ℝ j φ.1.toHomeomorph.toFun x‖ < ε) →
        ψ ∈ U := by
  rw [nhds_subtype_eq_comap, mem_comap]
  constructor
  · rintro ⟨W, hW, hsub⟩
    rw [mem_nhds_diffCompactSmooth_iff] at hW
    obtain ⟨k, ε, hk, hε, hεW⟩ := hW
    exact ⟨k, ε, hk, hε, fun ψ hψ => hsub (hεW ψ.1 hψ)⟩
  · rintro ⟨k, ε, hk, hε, hsub⟩
    refine ⟨{ψ | ∀ j ≤ k, ∀ x,
      ‖iteratedFDeriv ℝ j ψ.toHomeomorph.toFun x -
       iteratedFDeriv ℝ j φ.1.toHomeomorph.toFun x‖ < ε},
      mem_nhds_diffCompactSmooth_iff.mpr ⟨k, ε, hk, hε, fun ψ h => h⟩,
      fun ψ h => hsub ψ h⟩

-- Smooth cutoff chi(t) = 1 for 0 ≤ t ≤ 1/4, 0 for t ≥ 1
private noncomputable def chiBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1, by norm_num, by norm_num⟩

private noncomputable def chi (t : ℝ) : ℝ := chiBump t

private lemma chi_contDiff : ContDiff ℝ (⊤ : ℕ∞) chi := chiBump.contDiff

private lemma chi_eq_one {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 4) : chi t = 1 :=
  chiBump.one_of_mem_closedBall (by
    rw [mem_closedBall, dist_zero_right, Real.norm_of_nonneg ht0]; exact ht)

private lemma chi_eq_zero {t : ℝ} (ht : 1 ≤ t) : chi t = 0 :=
  chiBump.zero_of_le_dist (by
    rw [dist_zero_right, Real.norm_of_nonneg (by linarith)]; exact ht)

-- Relating norm of iteratedFDeriv 0 and 1 to value and fderiv
private lemma norm_sub_eq_iteratedFDeriv_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f g : E → F) (x : E) :
    ‖f x - g x‖ = ‖iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 g x‖ := by
  have heq : f x - g x = (iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 g x) Fin.elim0 := by
    simp [iteratedFDeriv_zero_apply]
  refine le_antisymm ?_ ?_
  · calc ‖f x - g x‖
        = ‖(iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 g x) Fin.elim0‖ := by rw [heq]
      _ ≤ ‖iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 g x‖ * ∏ i : Fin 0, ‖Fin.elim0 i‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 g x‖ := by simp
  · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m => ?_
    have hm : m = Fin.elim0 := Subsingleton.elim _ _
    subst hm
    simp [← heq]

private lemma norm_fderiv_sub_eq_iteratedFDeriv_one {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f g : E → F) (x : E) :
    ‖fderiv ℝ f x - fderiv ℝ g x‖ = ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 g x‖ := by
  have hcur : (continuousMultilinearCurryFin1 ℝ E F).symm (fderiv ℝ f x - fderiv ℝ g x) =
      iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 g x := by
    ext m; simp [iteratedFDeriv_one_apply]
  rw [← hcur, LinearIsometryEquiv.norm_map]

-- Continuity of det on Rn d →L[ℝ] Rn d
private lemma continuous_det_clm {d : ℕ} :
    Continuous (fun L : Rn d →L[ℝ] Rn d => LinearMap.det L.toLinearMap) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have heq : (fun L : Rn d →L[ℝ] Rn d => LinearMap.det L.toLinearMap) =
      fun L => Matrix.det (LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap) := by
    ext L; exact (LinearMap.det_toMatrix b.toBasis L.toLinearMap).symm
  rw [heq]
  refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
  have hentry : (fun L : Rn d →L[ℝ] Rn d =>
      LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap i j) =
      fun L => (L (b.toBasis j)).ofLp i := by
    ext L; simp [LinearMap.toMatrix_apply, b]
  rw [hentry]
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
    (ContinuousLinearMap.apply ℝ (Rn d) (b.toBasis j)).continuous

-- Orientation preservation along a C¹ isotopy starting at id
private lemma det_pos_of_isotopy {d : ℕ} (H : ℝ → Rn d → Rn d)
    (hH0 : ∀ x, H 0 x = x)
    (hcont : ∀ x, ContinuousOn (fun t => fderiv ℝ (H t) x) (Icc 0 1))
    (hinv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Function.Injective (fderiv ℝ (H t) x))
    (x : Rn d) :
    0 < LinearMap.det (fderiv ℝ (H 1) x).toLinearMap := by
  let g : ℝ → ℝ := fun t => LinearMap.det (fderiv ℝ (H t) x).toLinearMap
  have hg_cont : ContinuousOn g (Icc 0 1) := continuous_det_clm.comp_continuousOn (hcont x)
  have hg0 : g 0 = 1 := by
    have : H 0 = id := funext hH0
    simp [g, this]
  have hg_ne : ∀ t ∈ Icc (0 : ℝ) 1, g t ≠ 0 := by
    intro t ht hzero
    have hker : LinearMap.ker (fderiv ℝ (H t) x).toLinearMap = ⊥ :=
      LinearMap.ker_eq_bot.mpr (hinv t ht x)
    have hu : IsUnit (fderiv ℝ (H t) x).toLinearMap :=
      (LinearMap.isUnit_iff_ker_eq_bot _).mpr hker
    exact ((LinearMap.isUnit_iff_isUnit_det _).mp hu).ne_zero hzero
  by_contra hle
  push Not at hle
  have hlt : g 1 < 0 := lt_of_le_of_ne hle (hg_ne 1 (by norm_num))
  have h0mem : (0 : ℝ) ∈ Icc (g 1) (g 0) := ⟨hlt.le, by linarith [hg0]⟩
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hg_cont h0mem
  exact hg_ne t ht hgt

-- ContinuousLinearEquiv from ‖L - id‖ < 1 in finite dimension
private lemma injective_of_norm_sub_id_lt_one {d : ℕ} (L : Rn d →L[ℝ] Rn d)
    (hL : ‖L - ContinuousLinearMap.id ℝ (Rn d)‖ < 1) :
    Function.Injective L := by
  intro u v huv
  have hzero : L (u - v) = 0 := by rw [map_sub, huv, sub_self]
  by_contra hne
  have hpos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have h1 : ‖u - v‖ = ‖(L - ContinuousLinearMap.id ℝ (Rn d)) (u - v)‖ := by
    simp [hzero, norm_sub_rev]
  have h2 : ‖(L - ContinuousLinearMap.id ℝ (Rn d)) (u - v)‖ ≤
      ‖L - ContinuousLinearMap.id ℝ (Rn d)‖ * ‖u - v‖ :=
    ContinuousLinearMap.le_opNorm _ _
  nlinarith

private noncomputable def cleOfNormSubIdLtOne {d : ℕ} (L : Rn d →L[ℝ] Rn d)
    (hL : ‖L - ContinuousLinearMap.id ℝ (Rn d)‖ < 1) : Rn d ≃L[ℝ] Rn d :=
  (LinearEquiv.ofInjectiveEndo L.toLinearMap
    (injective_of_norm_sub_id_lt_one L hL)).toContinuousLinearEquiv

private lemma coe_cleOfNormSubIdLtOne {d : ℕ} (L : Rn d →L[ℝ] Rn d)
    (hL : ‖L - ContinuousLinearMap.id ℝ (Rn d)‖ < 1) :
    (cleOfNormSubIdLtOne L hL : Rn d →L[ℝ] Rn d) = L := by
  ext v; rfl

-- iteratedFDeriv of scaled map x ↦ r • f (r⁻¹ • x)
private lemma iteratedFDeriv_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {m₀ : ℕ} (hf : ContDiff ℝ (m₀ : WithTop ℕ∞) f) (r : ℝ) :
    ∀ (j : ℕ), j ≤ m₀ → ∀ (x : E) (m : Fin j → E),
      iteratedFDeriv ℝ j (fun y => r • f (r⁻¹ • y)) x m =
        (r * (r⁻¹) ^ j) • iteratedFDeriv ℝ j f (r⁻¹ • x) m := by
  intro j
  induction j with
  | zero =>
    intro _ x m; simp [iteratedFDeriv_zero_apply]
  | succ j ih =>
    intro hjk x m
    have hj_le : j ≤ m₀ := Nat.le_of_succ_le hjk
    have hfun : iteratedFDeriv ℝ j (fun y => r • f (r⁻¹ • y)) =
        (r * (r⁻¹) ^ j) • fun y => iteratedFDeriv ℝ j f (r⁻¹ • y) := by
      ext y v; exact ih hj_le y v
    have hlt : (j : WithTop ℕ∞) < (m₀ : WithTop ℕ∞) := by exact_mod_cast Nat.lt_of_succ_le hjk
    have hdiff_j : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) (r⁻¹ • x) :=
      hf.differentiable_iteratedFDeriv hlt (r⁻¹ • x)
    have h1 : HasFDerivAt (fun y : E => iteratedFDeriv ℝ j f (r⁻¹ • y))
        ((fderiv ℝ (iteratedFDeriv ℝ j f) (r⁻¹ • x)).comp
          (r⁻¹ • ContinuousLinearMap.id ℝ E)) x :=
      hdiff_j.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul r⁻¹)
    have h2 := h1.const_smul (r * (r⁻¹) ^ j)
    rw [iteratedFDeriv_succ_apply_left, hfun, h2.fderiv]
    simp [iteratedFDeriv_succ_apply_left, pow_succ, smul_smul, mul_assoc]

-- iteratedFDeriv in x of a C^∞ parameterized map F : ℝ × E → G
private lemma iteratedFDeriv_prod_right {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : ℝ × E → G) (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ∀ (j : ℕ) (t : ℝ) (x : E) (m : Fin j → E),
      iteratedFDeriv ℝ j (fun y => F (t, y)) x m =
        iteratedFDeriv ℝ j F (t, x) (fun i => (0, m i)) := by
  intro j
  induction j with
  | zero =>
    intro t x m; simp [iteratedFDeriv_zero_apply]
  | succ j ih =>
    intro t x m
    let L : ((ℝ × E) [×j]→L[ℝ] G) →L[ℝ] (E [×j]→L[ℝ] G) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => ContinuousLinearMap.inr ℝ ℝ E)
    have hfun : iteratedFDeriv ℝ j (fun y => F (t, y)) =
        fun y => L (iteratedFDeriv ℝ j F (t, y)) := by
      ext y v; exact ih t y v
    have hFj : ContDiff ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ j F) :=
      hF.iteratedFDeriv_right (by rw [top_add_nat_enat])
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ j F) (t, x) :=
      hFj.differentiable (by simp) (t, x)
    have hcomp : HasFDerivAt (fun y : E => L (iteratedFDeriv ℝ j F (t, y)))
        (L.comp ((fderiv ℝ (iteratedFDeriv ℝ j F) (t, x)).comp
          (ContinuousLinearMap.inr ℝ ℝ E))) x :=
      L.hasFDerivAt.comp x (hdiff.hasFDerivAt.comp x
        ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)))
    rw [iteratedFDeriv_succ_apply_left, hfun, hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, L,
      ContinuousMultilinearMap.compContinuousLinearMapL_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDeriv_succ_apply_left]; rfl

private lemma continuous_iteratedFDeriv_param {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : ℝ × E → G) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (j : ℕ) :
    Continuous (fun p : ℝ × E => iteratedFDeriv ℝ j (fun y => F (p.1, y)) p.2) := by
  let L : ((ℝ × E) [×j]→L[ℝ] G) →L[ℝ] (E [×j]→L[ℝ] G) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => ContinuousLinearMap.inr ℝ ℝ E)
  have heq : (fun p : ℝ × E => iteratedFDeriv ℝ j (fun y => F (p.1, y)) p.2) =
      fun p => L (iteratedFDeriv ℝ j F p) := by
    ext p m; exact iteratedFDeriv_prod_right F hF j p.1 p.2 m
  rw [heq]
  exact L.continuous.comp (hF.continuous_iteratedFDeriv (nat_le_top_enat j))

-- iteratedFDeriv of L ∘ f for constant linear map L
private lemma iteratedFDeriv_clm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) (f : E → E) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∀ (j : ℕ) (x : E),
      iteratedFDeriv ℝ j (L ∘ f) x = L.compContinuousMultilinearMap (iteratedFDeriv ℝ j f x) := by
  intro j
  induction j with
  | zero =>
    intro x; ext m; simp [iteratedFDeriv_zero_apply]
  | succ j ih =>
    intro x
    ext m
    let compL : (E [×j]→L[ℝ] E) →L[ℝ] (E [×j]→L[ℝ] E) :=
      ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin j => E) E E L
    have hfun : iteratedFDeriv ℝ j (L ∘ f) = fun y => compL (iteratedFDeriv ℝ j f y) :=
      funext ih
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) x :=
      (hf.iteratedFDeriv_right (m := (⊤ : ℕ∞))
        (by rw [top_add_nat_enat])).differentiable (by simp) x
    have hc : HasFDerivAt (fun y => compL (iteratedFDeriv ℝ j f y))
        (compL.comp (fderiv ℝ (iteratedFDeriv ℝ j f) x)) x :=
      compL.hasFDerivAt.comp x hdiff.hasFDerivAt
    rw [iteratedFDeriv_succ_apply_left, hfun, hc.fderiv]
    simp [compL, iteratedFDeriv_succ_apply_left]

-- Uniform C^k closeness of scaling x ↦ r • f (r⁻¹ • x)
private lemma uniform_scale_close_ck {d : ℕ} {f : Rn d → Rn d} {m : ℕ}
    (hf : ContDiff ℝ (m : WithTop ℕ∞) f) {R : ℝ}
    (hsupp : ∀ x : Rn d, R ≤ ‖x‖ → f x = x) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ j : ℕ, j ≤ m → ∀ x : Rn d,
        ‖iteratedFDeriv ℝ j (fun y => r • f (r⁻¹ • y)) x - iteratedFDeriv ℝ j f x‖ < ε := by
  have hsingle : ∀ j : ℕ, j ≤ m → ∃ δ : ℝ, 0 < δ ∧
      ∀ r : ℝ, (1 / 2 : ℝ) ≤ r → r ≤ 1 → |r - 1| < δ → ∀ x : Rn d,
        ‖iteratedFDeriv ℝ j (fun y => r • f (r⁻¹ • y)) x - iteratedFDeriv ℝ j f x‖ < ε := by
    intro j hjm
    let K : Set (ℝ × Rn d) := Icc (1 / 2 : ℝ) 1 ×ˢ closedBall (0 : Rn d) R
    have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 R)
    let G : ℝ × Rn d → Rn d [×j]→L[ℝ] Rn d :=
      fun p => (p.1 * (p.1⁻¹) ^ j) • iteratedFDeriv ℝ j f (p.1⁻¹ • p.2) -
        iteratedFDeriv ℝ j f p.2
    have hfj_cont : Continuous (iteratedFDeriv ℝ j f) :=
      hf.continuous_iteratedFDeriv (by exact_mod_cast hjm)
    have hinv : ContinuousOn (fun p : ℝ × Rn d => p.1⁻¹ • p.2) K :=
      (continuousOn_fst.inv₀ (fun p hp => by linarith [hp.1.1])).smul continuousOn_snd
    have hsc : ContinuousOn (fun p : ℝ × Rn d => p.1 * (p.1⁻¹) ^ j) K :=
      continuousOn_fst.mul ((continuousOn_fst.inv₀ (fun p hp => by linarith [hp.1.1])).pow j)
    have hG_cont : ContinuousOn G K :=
      (hsc.smul (hfj_cont.comp_continuousOn hinv)).sub (hfj_cont.comp_continuousOn continuousOn_snd)
    have huc := hK.uniformContinuousOn_of_continuous hG_cont
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ, hδ_prop⟩ := huc ε hε
    refine ⟨δ, hδ, fun r hr1 hr2 hrdist x => ?_⟩
    have hr0 : 0 < r := by linarith
    by_cases hx : ‖x‖ ≤ R
    · have hp1 : (r, x) ∈ K := ⟨⟨hr1, hr2⟩, by simpa [mem_closedBall, dist_zero_right]⟩
      have hp2 : (1, x) ∈ K := ⟨⟨by norm_num, le_rfl⟩, by simpa [mem_closedBall, dist_zero_right]⟩
      have hd : dist (r, x) (1, x) < δ := by simp [Prod.dist_eq, Real.dist_eq, hrdist]
      have hpr := hδ_prop (r, x) hp1 (1, x) hp2 hd
      have hG1 : G (1, x) = 0 := by simp [G]
      rw [hG1, dist_zero_right] at hpr
      have hEq : iteratedFDeriv ℝ j (fun y => r • f (r⁻¹ • y)) x =
          (r * (r⁻¹) ^ j) • iteratedFDeriv ℝ j f (r⁻¹ • x) := by
        refine ContinuousMultilinearMap.ext fun v => iteratedFDeriv_scale hf r j hjm x v
      simpa [G, hEq] using hpr
    · push Not at hx
      have hev1 : (fun y => r • f (r⁻¹ • y)) =ᶠ[𝓝 x] id := by
        have hopen : IsOpen {y : Rn d | R < ‖y‖} := isOpen_lt continuous_const continuous_norm
        filter_upwards [hopen.mem_nhds hx] with y hy
        have hry : R ≤ ‖r⁻¹ • y‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le)]
          have h1 : 1 ≤ r⁻¹ := (one_le_inv₀ hr0).mpr hr2
          nlinarith [norm_nonneg y]
        simp [hsupp _ hry, smul_inv_smul₀ hr0.ne']
      have hev2 : f =ᶠ[𝓝 x] id := by
        have hopen : IsOpen {y : Rn d | R < ‖y‖} := isOpen_lt continuous_const continuous_norm
        filter_upwards [hopen.mem_nhds hx] with y hy
        exact hsupp y hy.le
      rw [(hev1.iteratedFDeriv ℝ j).self_of_nhds, (hev2.iteratedFDeriv ℝ j).self_of_nhds,
          sub_self, norm_zero]
      exact hε
  have hchoice : ∀ j : Fin (m + 1), ∃ δ : ℝ, 0 < δ ∧
      ∀ r : ℝ, (1 / 2 : ℝ) ≤ r → r ≤ 1 → |r - 1| < δ → ∀ x : Rn d,
        ‖iteratedFDeriv ℝ j.val (fun y => r • f (r⁻¹ • y)) x -
          iteratedFDeriv ℝ j.val f x‖ < ε :=
    fun j => hsingle j.val (Nat.lt_succ_iff.mp j.isLt)
  choose δf hδf_pos hδf_prop using hchoice
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δf
  have hδ : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ => hδf_pos j
  let r : ℝ := max (1 / 2) (1 - δ / 2)
  refine ⟨r, by positivity, max_lt (by norm_num) (by linarith), fun j hjm x => ?_⟩
  have hdist : |r - 1| < δ := by
    rw [abs_of_neg (by
      linarith [max_lt (show (1 / 2 : ℝ) < 1 by norm_num) (by linarith : 1 - δ / 2 < 1)])]
    linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2)]
  exact hδf_prop ⟨j, Nat.lt_succ_of_le hjm⟩ r (le_max_left _ _)
    (max_lt (by norm_num) (by linarith)).le
    (lt_of_lt_of_le hdist (Finset.inf'_le δf (Finset.mem_univ _))) x

-- Planar rotation in coordinates 0 and 1 (for d ≥ 2)
private noncomputable def rot2Fun {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) (x : Rn d) : Rn d :=
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  let e₀ : Rn d := EuclideanSpace.single i₀ 1
  let e₁ : Rn d := EuclideanSpace.single i₁ 1
  x + ((Real.cos θ - 1) * x.ofLp i₀ - Real.sin θ * x.ofLp i₁) • e₀
    + (Real.sin θ * x.ofLp i₀ + (Real.cos θ - 1) * x.ofLp i₁) • e₁

private lemma rot2Fun_apply_i0 {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) (x : Rn d) :
    (rot2Fun hd θ x).ofLp ⟨0, by omega⟩ =
      Real.cos θ * x.ofLp ⟨0, by omega⟩ - Real.sin θ * x.ofLp ⟨1, by omega⟩ := by
  simp [rot2Fun]; ring

private lemma rot2Fun_apply_i1 {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) (x : Rn d) :
    (rot2Fun hd θ x).ofLp ⟨1, by omega⟩ =
      Real.sin θ * x.ofLp ⟨0, by omega⟩ + Real.cos θ * x.ofLp ⟨1, by omega⟩ := by
  simp [rot2Fun]; ring

private lemma rot2Fun_apply_other {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) (x : Rn d)
    {i : Fin d} (h0 : i ≠ ⟨0, by omega⟩) (h1 : i ≠ ⟨1, by omega⟩) :
    (rot2Fun hd θ x).ofLp i = x.ofLp i := by
  simp [rot2Fun, h0, h1]

private lemma rot2Fun_zero {d : ℕ} (hd : 2 ≤ d) (x : Rn d) :
    rot2Fun hd 0 x = x := by simp [rot2Fun]

private lemma rot2Fun_two_pi {d : ℕ} (hd : 2 ≤ d) (x : Rn d) :
    rot2Fun hd (2 * Real.pi) x = x := by simp [rot2Fun]

private lemma rot2Fun_add {d : ℕ} (hd : 2 ≤ d) (θ₁ θ₂ : ℝ) (x : Rn d) :
    rot2Fun hd (θ₁ + θ₂) x = rot2Fun hd θ₁ (rot2Fun hd θ₂ x) := by
  ext i
  by_cases h0 : i = ⟨0, by omega⟩
  · subst h0
    rw [rot2Fun_apply_i0, rot2Fun_apply_i0, rot2Fun_apply_i0, rot2Fun_apply_i1,
        Real.cos_add, Real.sin_add]; ring
  · by_cases h1 : i = ⟨1, by omega⟩
    · subst h1
      rw [rot2Fun_apply_i1, rot2Fun_apply_i1, rot2Fun_apply_i0, rot2Fun_apply_i1,
          Real.cos_add, Real.sin_add]; ring
    · rw [rot2Fun_apply_other hd _ _ h0 h1, rot2Fun_apply_other hd _ _ h0 h1,
          rot2Fun_apply_other hd _ _ h0 h1]

private lemma rot2Fun_norm {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) (x : Rn d) :
    ‖rot2Fun hd θ x‖ = ‖x‖ := by
  have hsq : ‖rot2Fun hd θ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    let S : Finset (Fin d) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    rw [← Finset.sum_sdiff (Finset.subset_univ S),
        ← Finset.sum_sdiff (Finset.subset_univ S)]
    have hrest : ∑ i ∈ Finset.univ \ S, ‖(rot2Fun hd θ x).ofLp i‖ ^ 2 =
        ∑ i ∈ Finset.univ \ S, ‖x.ofLp i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hnot : i ∉ S := (Finset.mem_sdiff.mp hi).2
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [rot2Fun_apply_other hd θ x hnot.1 hnot.2]
    rw [hrest]
    congr 1
    simp only [S, Finset.sum_pair h01, Real.norm_eq_abs, sq_abs]
    rw [rot2Fun_apply_i0, rot2Fun_apply_i1]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  nlinarith [norm_nonneg (rot2Fun hd θ x), norm_nonneg x]

private lemma rot2Fun_contDiff {d : ℕ} (hd : 2 ≤ d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Rn d => rot2Fun hd p.1 p.2) := by
  unfold rot2Fun
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hp0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Rn d => p.2.ofLp i₀) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i₀).contDiff.comp contDiff_snd
  have hp1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Rn d => p.2.ofLp i₁) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i₁).contDiff.comp contDiff_snd
  have hcos : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Rn d => Real.cos p.1) :=
    Real.contDiff_cos.comp contDiff_fst
  have hsin : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Rn d => Real.sin p.1) :=
    Real.contDiff_sin.comp contDiff_fst
  exact (contDiff_snd.add
    ((((hcos.sub contDiff_const).mul hp0).sub (hsin.mul hp1)).smul contDiff_const)).add
    (((hsin.mul hp0).add ((hcos.sub contDiff_const).mul hp1)).smul contDiff_const)

private noncomputable def rot2CLM {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) : Rn d →L[ℝ] Rn d :=
  LinearMap.toContinuousLinearMap
    { toFun := rot2Fun hd θ
      map_add' := fun x y => by
        ext i
        by_cases h0 : i = ⟨0, by omega⟩
        · subst h0; simp [rot2Fun_apply_i0]; ring
        · by_cases h1 : i = ⟨1, by omega⟩
          · subst h1; simp [rot2Fun_apply_i1]; ring
          · simp [rot2Fun_apply_other hd θ _ h0 h1]
      map_smul' := fun c x => by
        ext i
        by_cases h0 : i = ⟨0, by omega⟩
        · subst h0; simp [rot2Fun_apply_i0]; ring
        · by_cases h1 : i = ⟨1, by omega⟩
          · subst h1; simp [rot2Fun_apply_i1]; ring
          · simp [rot2Fun_apply_other hd θ _ h0 h1] }

private lemma rot2CLM_norm_le {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) : ‖rot2CLM hd θ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
  change ‖rot2Fun hd θ x‖ ≤ 1 * ‖x‖
  rw [rot2Fun_norm, one_mul]

private lemma rot2Fun_sub {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) (x y : Rn d) :
    rot2Fun hd θ (x - y) = rot2Fun hd θ x - rot2Fun hd θ y :=
  (rot2CLM hd θ).map_sub x y

private lemma rot2Fun_add_vec {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) (x y : Rn d) :
    rot2Fun hd θ (x + y) = rot2Fun hd θ x + rot2Fun hd θ y :=
  (rot2CLM hd θ).map_add x y

private lemma rot2Fun_smul {d : ℕ} (hd : 2 ≤ d) (θ c : ℝ) (x : Rn d) :
    rot2Fun hd θ (c • x) = c • rot2Fun hd θ x :=
  (rot2CLM hd θ).map_smul c x

-- Smooth twist map supported in closedBall x₀ ρ
private noncomputable def twistFun {d : ℕ} (hd : 2 ≤ d) (x₀ : Rn d) (ρ θ : ℝ) (x : Rn d) : Rn d :=
  x₀ + rot2Fun hd (θ * chi (‖x - x₀‖ ^ 2 / ρ ^ 2)) (x - x₀)

private lemma twistFun_contDiff_joint {d : ℕ} (hd : 2 ≤ d) (x₀ : Rn d) (ρ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Rn d => twistFun hd x₀ ρ p.1 p.2) := by
  unfold twistFun
  have hsub : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Rn d => p.2 - x₀) :=
    contDiff_snd.sub contDiff_const
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Rn d => ‖p.2 - x₀‖ ^ 2 / ρ ^ 2) :=
    (hsub.norm_sq ℝ).div_const (ρ ^ 2)
  have hang : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Rn d => p.1 * chi (‖p.2 - x₀‖ ^ 2 / ρ ^ 2)) :=
    contDiff_fst.mul (chi_contDiff.comp hsq)
  exact contDiff_const.add ((rot2Fun_contDiff hd).comp (hang.prodMk hsub))

private lemma twistFun_contDiff {d : ℕ} (hd : 2 ≤ d) (x₀ : Rn d) (ρ θ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (twistFun hd x₀ ρ θ) := by
  unfold twistFun
  have hsub : ContDiff ℝ (⊤ : ℕ∞) (fun x : Rn d => x - x₀) := contDiff_id.sub contDiff_const
  have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun x : Rn d => ‖x - x₀‖ ^ 2 / ρ ^ 2) :=
    (hsub.norm_sq ℝ).div_const (ρ ^ 2)
  have hang : ContDiff ℝ (⊤ : ℕ∞) (fun x : Rn d => θ * chi (‖x - x₀‖ ^ 2 / ρ ^ 2)) :=
    contDiff_const.mul (chi_contDiff.comp hsq)
  exact contDiff_const.add ((rot2Fun_contDiff hd).comp (hang.prodMk hsub))

private lemma twistFun_inv {d : ℕ} (hd : 2 ≤ d) (x₀ : Rn d) (ρ θ : ℝ) (x : Rn d) :
    twistFun hd x₀ ρ (-θ) (twistFun hd x₀ ρ θ x) = x := by
  unfold twistFun
  have hsub : x₀ + rot2Fun hd (θ * chi (‖x - x₀‖ ^ 2 / ρ ^ 2)) (x - x₀) - x₀ =
      rot2Fun hd (θ * chi (‖x - x₀‖ ^ 2 / ρ ^ 2)) (x - x₀) := by abel
  rw [hsub, rot2Fun_norm, ← rot2Fun_add]
  have hzero : (-θ) * chi (‖x - x₀‖ ^ 2 / ρ ^ 2) + θ * chi (‖x - x₀‖ ^ 2 / ρ ^ 2) = 0 := by ring
  rw [hzero, rot2Fun_zero]; abel

private lemma twistFun_eq_self {d : ℕ} (hd : 2 ≤ d) (x₀ : Rn d) {ρ : ℝ} (hρ : 0 < ρ)
    (θ : ℝ) {x : Rn d} (hx : ρ ≤ ‖x - x₀‖) :
    twistFun hd x₀ ρ θ x = x := by
  unfold twistFun
  have h1 : 1 ≤ ‖x - x₀‖ ^ 2 / ρ ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hρ)]; nlinarith
  rw [chi_eq_zero h1, mul_zero, rot2Fun_zero]; abel

private lemma twistFun_eq_rot {d : ℕ} (hd : 2 ≤ d) (x₀ : Rn d) {ρ : ℝ} (hρ : 0 < ρ)
    (θ : ℝ) {x : Rn d} (hx : ‖x - x₀‖ ≤ ρ / 2) :
    twistFun hd x₀ ρ θ x = x₀ + rot2Fun hd θ (x - x₀) := by
  unfold twistFun
  have h0 : 0 ≤ ‖x - x₀‖ ^ 2 / ρ ^ 2 := by positivity
  have h1 : ‖x - x₀‖ ^ 2 / ρ ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hρ) (by norm_num)]
    nlinarith [norm_nonneg (x - x₀)]
  rw [chi_eq_one h0 h1, mul_one]

private lemma fderiv_injective_of_left_inv {d : ℕ} {f g : Rn d → Rn d} {x : Rn d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x))
    (hinv : ∀ y, g (f y) = y) : Function.Injective (fderiv ℝ f x) := by
  have hcomp : HasFDerivAt (g ∘ f) ((fderiv ℝ g (f x)).comp (fderiv ℝ f x)) x :=
    hg.hasFDerivAt.comp x hf.hasFDerivAt
  have hid : g ∘ f = id := funext hinv
  rw [hid] at hcomp
  have heq : (fderiv ℝ g (f x)).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ (Rn d) :=
    hcomp.fderiv.symm.trans fderiv_id
  intro u v huv
  have hu := congrArg (fun L : Rn d →L[ℝ] Rn d => L u) heq
  have hv := congrArg (fun L : Rn d →L[ℝ] Rn d => L v) heq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu hv
  rw [← hu, ← hv, huv]

private lemma continuous_fderiv_param {d : ℕ} (F : ℝ × Rn d → Rn d)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (x : Rn d) :
    Continuous (fun t : ℝ => fderiv ℝ (fun y => F (t, y)) x) := by
  have hc := (continuous_iteratedFDeriv_param F hF 1).comp
    (continuous_id.prodMk (continuous_const (y := x)))
  have hcur : (fun t : ℝ => fderiv ℝ (fun y => F (t, y)) x) =
      fun t => continuousMultilinearCurryFin1 ℝ (Rn d) (Rn d)
        (iteratedFDeriv ℝ 1 (fun y => F (t, y)) x) := by
    ext t v; simp [iteratedFDeriv_one_apply]
  rw [hcur]
  exact (continuousMultilinearCurryFin1 ℝ (Rn d) (Rn d)).continuous.comp hc

private lemma twistFun_orient {d : ℕ} (hd : 2 ≤ d) (x₀ : Rn d) (ρ θ : ℝ) (x : Rn d) :
    0 < LinearMap.det (fderiv ℝ (twistFun hd x₀ ρ θ) x).toLinearMap := by
  let H : ℝ → Rn d → Rn d := fun t y => twistFun hd x₀ ρ (t * θ) y
  have hH_joint : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Rn d => H p.1 p.2) := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Rn d =>
      x₀ + rot2Fun hd ((p.1 * θ) * chi (‖p.2 - x₀‖ ^ 2 / ρ ^ 2)) (p.2 - x₀))
    have hsub : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Rn d => p.2 - x₀) :=
      contDiff_snd.sub contDiff_const
    have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Rn d => ‖p.2 - x₀‖ ^ 2 / ρ ^ 2) :=
      (hsub.norm_sq ℝ).div_const (ρ ^ 2)
    have hang : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Rn d =>
        (p.1 * θ) * chi (‖p.2 - x₀‖ ^ 2 / ρ ^ 2)) :=
      (contDiff_fst.mul contDiff_const).mul (chi_contDiff.comp hsq)
    exact contDiff_const.add ((rot2Fun_contDiff hd).comp (hang.prodMk hsub))
  have hH1 : H 1 = twistFun hd x₀ ρ θ := by ext y; simp [H]
  rw [← hH1]
  refine det_pos_of_isotopy H (fun y => by simp [H, twistFun, rot2Fun_zero])
    (fun y => (continuous_fderiv_param (fun p => H p.1 p.2) hH_joint y).continuousOn)
    (fun t _ y => fderiv_injective_of_left_inv
      ((twistFun_contDiff hd x₀ ρ (t * θ)).differentiable (by simp) y)
      ((twistFun_contDiff hd x₀ ρ (-(t * θ))).differentiable (by simp) _)
      (twistFun_inv hd x₀ ρ (t * θ))) x

private lemma twistFun_close_ck {d : ℕ} (hd : 2 ≤ d) (x₀ : Rn d) {ρ : ℝ} (hρ : 0 < ρ)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, |θ| < θ₀ →
      ∀ j : ℕ, j ≤ m → ∀ x : Rn d,
        ‖iteratedFDeriv ℝ j (twistFun hd x₀ ρ θ) x - iteratedFDeriv ℝ j id x‖ < ε := by
  let F : ℝ × Rn d → Rn d := fun p => twistFun hd x₀ ρ p.1 p.2 - p.2
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := (twistFun_contDiff_joint hd x₀ ρ).sub contDiff_snd
  have hsingle : ∀ j : Fin (m + 1), ∃ δ : ℝ, 0 < δ ∧
      ∀ θ : ℝ, |θ| ≤ 1 → |θ| < δ → ∀ x : Rn d,
        ‖iteratedFDeriv ℝ j.val (twistFun hd x₀ ρ θ) x - iteratedFDeriv ℝ j.val id x‖ < ε := by
    intro j
    let K : Set (ℝ × Rn d) := Icc (-1 : ℝ) 1 ×ˢ closedBall x₀ ρ
    have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall x₀ ρ)
    let G : ℝ × Rn d → Rn d [×j.val]→L[ℝ] Rn d :=
      fun p => iteratedFDeriv ℝ j.val (fun y => F (p.1, y)) p.2
    have hG_cont : Continuous G := continuous_iteratedFDeriv_param F hF j.val
    have huc := hK.uniformContinuousOn_of_continuous hG_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ, hδ_prop⟩ := huc ε hε
    refine ⟨δ, hδ, fun θ hθ1 hθd x => ?_⟩
    have hsub : iteratedFDeriv ℝ j.val (twistFun hd x₀ ρ θ) x - iteratedFDeriv ℝ j.val id x =
        G (θ, x) := by
      symm
      exact iteratedFDeriv_sub_apply
        ((twistFun_contDiff hd x₀ ρ θ).contDiffAt.of_le (nat_le_top_enat j.val))
        (contDiff_id.contDiffAt.of_le (nat_le_top_enat j.val))
    rw [hsub]
    by_cases hx : ‖x - x₀‖ ≤ ρ
    · have hp1 : (θ, x) ∈ K := ⟨abs_le.mp hθ1, by simpa [mem_closedBall, dist_eq_norm]⟩
      have hp2 : (0, x) ∈ K := ⟨by norm_num, by simpa [mem_closedBall, dist_eq_norm]⟩
      have hdist : dist (θ, x) (0, x) < δ := by
        simp [Prod.dist_eq, hθd]
      have hpr := hδ_prop (θ, x) hp1 (0, x) hp2 hdist
      have hG0 : G (0, x) = 0 := by
        have hzero : (fun y : Rn d => F (0, y)) = 0 := by
          ext y; simp [F, twistFun, rot2Fun_zero]
        simp [G, hzero]
      rwa [hG0, dist_zero_right] at hpr
    · push Not at hx
      have hev : (fun y : Rn d => F (θ, y)) =ᶠ[𝓝 x] (fun _ => (0 : Rn d)) := by
        have hopen : IsOpen {y : Rn d | ρ < ‖y - x₀‖} :=
          isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
        filter_upwards [hopen.mem_nhds hx] with y hy
        simp [F, twistFun_eq_self hd x₀ hρ θ hy.le]
      dsimp [G]
      rw [(hev.iteratedFDeriv ℝ j.val).self_of_nhds, iteratedFDeriv_fun_zero]
      simpa using hε
  choose δf hδf_pos hδf_prop using hsingle
  let θ₀ : ℝ := min 1 (Finset.univ.inf' Finset.univ_nonempty δf)
  have hθ₀ : 0 < θ₀ := lt_min (by norm_num)
    ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ => hδf_pos j)
  refine ⟨θ₀, hθ₀, fun θ hθ j hjm x => ?_⟩
  exact hδf_prop ⟨j, Nat.lt_succ_of_le hjm⟩ θ
    (le_trans hθ.le (min_le_left _ _))
    (lt_of_lt_of_le hθ (le_trans (min_le_right _ _) (Finset.inf'_le δf (Finset.mem_univ _)))) x

-- Smooth radial contraction bump supported in closedBall p₀ δ
private noncomputable def hBump {d : ℕ} (p₀ : Rn d) (δ : ℝ) (x : Rn d) : Rn d :=
  chi (‖x - p₀‖ ^ 2 / δ ^ 2) • (x - p₀)

private lemma hBump_contDiff {d : ℕ} (p₀ : Rn d) (δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (hBump p₀ δ) := by
  unfold hBump
  have hsub : ContDiff ℝ (⊤ : ℕ∞) (fun x : Rn d => x - p₀) := contDiff_id.sub contDiff_const
  exact (chi_contDiff.comp ((hsub.norm_sq ℝ).div_const (δ ^ 2))).smul hsub

private lemma hBump_eq_zero {d : ℕ} (p₀ : Rn d) {δ : ℝ} (hδ : 0 < δ)
    {x : Rn d} (hx : δ ≤ ‖x - p₀‖) : hBump p₀ δ x = 0 := by
  unfold hBump
  have h1 : 1 ≤ ‖x - p₀‖ ^ 2 / δ ^ 2 := by rw [one_le_div (sq_pos_of_pos hδ)]; nlinarith
  rw [chi_eq_zero h1, zero_smul]

private lemma hBump_eq_sub {d : ℕ} (p₀ : Rn d) {δ : ℝ} (hδ : 0 < δ)
    {x : Rn d} (hx : ‖x - p₀‖ ≤ δ / 2) : hBump p₀ δ x = x - p₀ := by
  unfold hBump
  have h0 : 0 ≤ ‖x - p₀‖ ^ 2 / δ ^ 2 := by positivity
  have h1 : ‖x - p₀‖ ^ 2 / δ ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hδ) (by norm_num)]
    nlinarith [norm_nonneg (x - p₀)]
  rw [chi_eq_one h0 h1, one_smul]

private lemma hBump_iteratedFDeriv_bound {d : ℕ} (p₀ : Rn d) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ j : ℕ, j ≤ m → ∀ x : Rn d,
      ‖iteratedFDeriv ℝ j (hBump p₀ δ) x‖ ≤ M := by
  have hsingle : ∀ j : Fin (m + 1), ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Rn d,
      ‖iteratedFDeriv ℝ j.val (hBump p₀ δ) x‖ ≤ M := by
    intro j
    have hK : IsCompact (closedBall p₀ δ) := isCompact_closedBall p₀ δ
    have hcont : Continuous (fun x => ‖iteratedFDeriv ℝ j.val (hBump p₀ δ) x‖) :=
      ((hBump_contDiff p₀ δ).continuous_iteratedFDeriv (nat_le_top_enat j.val)).norm
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx : ‖x - p₀‖ ≤ δ
    · have hmem : x ∈ closedBall p₀ δ := by simpa [mem_closedBall, dist_eq_norm] using hx
      have := hC x hmem
      rw [Real.norm_of_nonneg (norm_nonneg _)] at this
      exact le_trans this (le_max_left _ _)
    · push Not at hx
      have hev : hBump p₀ δ =ᶠ[𝓝 x] (fun _ => (0 : Rn d)) := by
        have hopen : IsOpen {y : Rn d | δ < ‖y - p₀‖} :=
          isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
        filter_upwards [hopen.mem_nhds hx] with y hy
        exact hBump_eq_zero p₀ hδ hy.le
      rw [(hev.iteratedFDeriv ℝ j.val).self_of_nhds, iteratedFDeriv_fun_zero]
      simp
  choose Mf _ hMf using hsingle
  let M : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty Mf)
  refine ⟨M, by positivity, fun j hjm x => ?_⟩
  exact le_trans (hMf ⟨j, Nat.lt_succ_of_le hjm⟩ x)
    (le_trans (Finset.le_sup' Mf (Finset.mem_univ _)) (le_max_right _ _))

private noncomputable def contractFun {d : ℕ} (p₀ : Rn d) (δ α : ℝ) (x : Rn d) : Rn d :=
  x - α • hBump p₀ δ x

private lemma contractFun_contDiff {d : ℕ} (p₀ : Rn d) (δ α : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (contractFun p₀ δ α) :=
  contDiff_id.sub ((hBump_contDiff p₀ δ).const_smul α)

private lemma contractFun_isDiffeo {d : ℕ} (p₀ : Rn d) (δ α : ℝ)
    (hα : ∀ x : Rn d, ‖fderiv ℝ (fun y => α • hBump p₀ δ y) x‖ ≤ 1 / 2) :
    ∃ e : Rn d ≃ₜ Rn d,
      e.toFun = contractFun p₀ δ α ∧
      ContDiff ℝ (⊤ : ℕ∞) e.invFun ∧
      ∀ x : Rn d, 0 < LinearMap.det (fderiv ℝ e.toFun x).toLinearMap := by
  let g : Rn d → Rn d := fun y => α • hBump p₀ δ y
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := (hBump_contDiff p₀ δ).const_smul α
  have hg_lip : LipschitzWith (1 / 2 : NNReal) g := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hg_cd.differentiable (by simp) z)
      (fun z _ => hα z) (mem_univ y) (mem_univ x)
    simpa [NNReal.coe_ofNat] using this
  have hfix : ∀ z : Rn d, ∃ x : Rn d, contractFun p₀ δ α x = z := by
    intro z
    let T : Rn d → Rn d := fun x => z + g x
    have hT : ContractingWith (1 / 2 : NNReal) T := by
      refine ⟨by norm_num, ?_⟩
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      simpa [T, dist_eq_norm] using hg_lip.dist_le_mul x y
    obtain ⟨x, hx, _, _⟩ := hT.exists_fixedPoint 0 (by simp)
    refine ⟨x, ?_⟩
    change x - g x = z
    have : z + g x = x := hx
    exact sub_eq_of_eq_add this.symm
  have hlower : ∀ x y : Rn d,
      (1 / 2 : ℝ) * ‖x - y‖ ≤ ‖contractFun p₀ δ α x - contractFun p₀ δ α y‖ := by
    intro x y
    have h1 : ‖g x - g y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
      simpa [dist_eq_norm] using hg_lip.dist_le_mul x y
    have htri : ‖x - y‖ ≤ ‖contractFun p₀ δ α x - contractFun p₀ δ α y‖ + ‖g x - g y‖ := by
      have heq : x - y = (contractFun p₀ δ α x - contractFun p₀ δ α y) + (g x - g y) := by
        dsimp [contractFun, g]; abel
      calc ‖x - y‖ = ‖(contractFun p₀ δ α x - contractFun p₀ δ α y) + (g x - g y)‖ := by rw [heq]
        _ ≤ _ := norm_add_le _ _
    linarith
  have hinj : Function.Injective (contractFun p₀ δ α) := by
    intro x y hxy
    have := hlower x y
    rw [hxy, sub_self, norm_zero] at this
    have h0 : ‖x - y‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  let eqv : Rn d ≃ Rn d := Equiv.ofBijective (contractFun p₀ δ α) ⟨hinj, hfix⟩
  have hinv_cont : Continuous eqv.symm := by
    refine LipschitzWith.continuous (K := 2) (LipschitzWith.of_dist_le_mul fun u v => ?_)
    rw [dist_eq_norm, dist_eq_norm]
    have := hlower (eqv.symm u) (eqv.symm v)
    have hu : contractFun p₀ δ α (eqv.symm u) = u := eqv.apply_symm_apply u
    have hv : contractFun p₀ δ α (eqv.symm v) = v := eqv.apply_symm_apply v
    rw [hu, hv] at this
    push_cast; linarith
  let e : Rn d ≃ₜ Rn d :=
    { toEquiv := eqv
      continuous_toFun := (contractFun_contDiff p₀ δ α).continuous
      continuous_invFun := hinv_cont }
  have hinv_cd : ContDiff ℝ (⊤ : ℕ∞) e.invFun := by
    rw [contDiff_iff_contDiffAt]
    intro y
    let x := e.symm y
    have hfd_sub : fderiv ℝ (contractFun p₀ δ α) x - ContinuousLinearMap.id ℝ (Rn d) =
        -fderiv ℝ g x := by
      have h1 := (hasFDerivAt_id x).sub (hg_cd.differentiable (by simp) x).hasFDerivAt
      change HasFDerivAt (contractFun p₀ δ α) _ x at h1
      rw [h1.fderiv]; abel
    have hnorm_lt : ‖fderiv ℝ (contractFun p₀ δ α) x - ContinuousLinearMap.id ℝ (Rn d)‖ < 1 := by
      rw [hfd_sub, norm_neg]; linarith [hα x]
    let f' : Rn d ≃L[ℝ] Rn d := cleOfNormSubIdLtOne (fderiv ℝ (contractFun p₀ δ α) x) hnorm_lt
    have hf' : HasFDerivAt (contractFun p₀ δ α) (f' : Rn d →L[ℝ] Rn d) x := by
      rw [coe_cleOfNormSubIdLtOne]
      exact (contractFun_contDiff p₀ δ α).differentiable (by simp) x |>.hasFDerivAt
    have hcdx := (contractFun_contDiff p₀ δ α).contDiffAt (x := x)
    have htop0 : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
    have hloc := hcdx.to_localInverse hf' htop0
    have hfx : contractFun p₀ δ α x = y := eqv.apply_symm_apply y
    rw [hfx] at hloc
    refine hloc.congr_of_eventuallyEq ?_
    have hright : ∀ᶠ z in 𝓝 (contractFun p₀ δ α x),
        contractFun p₀ δ α (hcdx.localInverse hf' htop0 z) = z :=
      (hcdx.hasStrictFDerivAt' hf' (by simp)).eventually_right_inverse
    rw [hfx] at hright
    filter_upwards [hright] with z hz
    exact hinj ((eqv.apply_symm_apply z).trans hz.symm)
  have horient : ∀ x : Rn d, 0 < LinearMap.det (fderiv ℝ e.toFun x).toLinearMap := by
    intro x
    let H : ℝ → Rn d → Rn d := fun t y => contractFun p₀ δ (t * α) y
    have hH_joint : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Rn d => H p.1 p.2) :=
      contDiff_snd.sub ((contDiff_fst.mul contDiff_const).smul
        ((hBump_contDiff p₀ δ).comp contDiff_snd))
    have hH1 : H 1 = e.toFun := by
      funext y; change contractFun p₀ δ (1 * α) y = contractFun p₀ δ α y; rw [one_mul]
    rw [← hH1]
    refine det_pos_of_isotopy H (fun y => by simp [H, contractFun])
      (fun y => (continuous_fderiv_param (fun p => H p.1 p.2) hH_joint y).continuousOn)
      (fun t ht y => ?_) x
    refine injective_of_norm_sub_id_lt_one _ ?_
    have hsub : fderiv ℝ (H t) y - ContinuousLinearMap.id ℝ (Rn d) =
        -(t • fderiv ℝ g y) := by
      have hgd := (hg_cd.differentiable (by simp) y).hasFDerivAt
      have htgd : HasFDerivAt (fun z => (t * α) • hBump p₀ δ z) (t • fderiv ℝ g y) y := by
        have hsm := hgd.const_smul t
        have heq : (t • g) = fun z => (t * α) • hBump p₀ δ z := by
          funext z; simp [g, mul_smul]
        rwa [heq] at hsm
      have hHt : HasFDerivAt (H t) (ContinuousLinearMap.id ℝ (Rn d) - t • fderiv ℝ g y) y :=
        (hasFDerivAt_id y).sub htgd
      rw [hHt.fderiv]; abel
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
    have := hα y
    nlinarith [ht.2, norm_nonneg (fderiv ℝ g y)]
  exact ⟨e, rfl, hinv_cd, horient⟩

-- Flow iteration lemma
private lemma flow_iterate {d : ℕ} {Φ : ℝ → Rn d → Rn d} {f : Rn d → Rn d}
    (h0 : ∀ x, Φ 0 x = x) (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (h1 : ∀ x, Φ 1 x = f x) : ∀ (n : ℕ) (x : Rn d), f^[n] x = Φ (n : ℝ) x := by
  intro n
  induction n with
  | zero => intro x; simp [h0]
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply', ih, ← h1, ← hadd]
    congr 1; push_cast; ring

private lemma contDiff_iterate' {d : ℕ} {f : Rn d → Rn d} {k : WithTop ℕ∞}
    (hf : ContDiff ℝ k f) (n : ℕ) : ContDiff ℝ k (f^[n]) := by
  induction n with
  | zero => exact contDiff_id
  | succ m ihm => rw [Function.iterate_succ']; exact hf.comp ihm

private lemma no_continuous_flow_of_contracting_ball {d : ℕ} {f : Rn d → Rn d}
    (hf : ∀ x, DifferentiableAt ℝ f x) {N : ℕ} {p₀ : Rn d} {r K : ℝ}
    (hr : 0 < r) (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hmap : ∀ x ∈ closedBall p₀ r, ‖f^[N] x - p₀‖ < r)
    (hcontr : ∀ x ∈ closedBall p₀ r, ‖fderiv ℝ (f^[N]) x‖ ≤ K)
    (hsep : ∀ x ∈ closedBall p₀ r, r < ‖f x - p₀‖) :
    ¬ IsContinuousFlowTimeOne f := by
  rintro ⟨Φ, hcont, h0, hadd, h1⟩
  have hfn_diff : ∀ x, DifferentiableAt ℝ (f^[N]) x := by
    clear hmap hcontr
    induction N with
    | zero => intro x; exact differentiableAt_id
    | succ n ih => intro x; rw [Function.iterate_succ']; exact (hf _).comp x (ih x)
  let B := closedBall p₀ r
  let T : B → B := fun x => ⟨f^[N] x.1, by
    rw [mem_closedBall, dist_eq_norm]; exact (hmap x.1 x.2).le⟩
  let Knn : NNReal := ⟨K, hK0⟩
  have hT_contr : ContractingWith Knn T := by
    refine ⟨hK1, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (f^[N] x.1) (f^[N] y.1) ≤ K * dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_closedBall p₀ r).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hfn_diff z) hcontr y.2 x.2
  obtain ⟨q, hq_fix, _, _⟩ := hT_contr.exists_fixedPoint ⟨p₀, mem_closedBall_self hr.le⟩ (by simp)
  have hqN : f^[N] q.1 = q.1 := congrArg Subtype.val hq_fix
  have hq_lt : ‖q.1 - p₀‖ < r := by rw [← hqN]; exact hmap q.1 q.2
  have hfq_gt : r < ‖f q.1 - p₀‖ := hsep q.1 q.2
  let γ : ℝ → ℝ := fun t => ‖Φ t q.1 - p₀‖
  have hγ_cont : Continuous γ :=
    ((hcont.comp (continuous_id.prodMk continuous_const)).sub continuous_const).norm
  have hγ0 : γ 0 < r := by simpa [γ, h0] using hq_lt
  have hγ1 : r < γ 1 := by simpa [γ, h1] using hfq_gt
  obtain ⟨t, _, hγt⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    hγ_cont.continuousOn ⟨hγ0.le, hγ1.le⟩
  have hmem : Φ t q.1 ∈ closedBall p₀ r := by rw [mem_closedBall, dist_eq_norm]; exact hγt.le
  have hfix_t : f^[N] (Φ t q.1) = Φ t q.1 := by
    rw [flow_iterate h0 hadd h1, ← hadd, add_comm, hadd, ← flow_iterate h0 hadd h1, hqN]
  have hlt := hmap (Φ t q.1) hmem
  rw [hfix_t] at hlt
  linarith [hγt]

private lemma iterate_c1_close {d : ℕ} (g : Rn d → Rn d) (hg : ContDiff ℝ (1 : WithTop ℕ∞) g)
    (Rg : ℝ) (hsupp : ∀ x, Rg ≤ ‖x‖ → g x = x) :
    ∀ (N : ℕ) (S : Set (Rn d)), IsCompact S → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ f : Rn d → Rn d, ContDiff ℝ (1 : WithTop ℕ∞) f →
        (∀ x, ‖f x - g x‖ < δ) →
        (∀ x, ‖fderiv ℝ f x - fderiv ℝ g x‖ < δ) →
        (∀ x ∈ S, ‖f^[N] x - g^[N] x‖ < ε) ∧
        (∀ x ∈ S, ‖fderiv ℝ (f^[N]) x - fderiv ℝ (g^[N]) x‖ < ε) := by
  intro N
  induction N with
  | zero =>
    intro S _ ε hε
    exact ⟨1, by norm_num, fun f _ _ _ => ⟨fun x _ => by simpa using hε,
      fun x _ => by simpa using hε⟩⟩
  | succ N ih =>
    intro S hS ε hε
    have hg_cont : Continuous g := hg.continuous
    have hdg_cont : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
    have hdg_bdd : ∃ M : ℝ, 0 < M ∧ ∀ x, ‖fderiv ℝ g x‖ ≤ M := by
      obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Rn d) Rg).exists_bound_of_continuousOn
        hdg_cont.norm.continuousOn
      refine ⟨max (max C 1) 1, by positivity, fun x => ?_⟩
      by_cases hx : ‖x‖ ≤ Rg
      · have := hC x (by simpa [mem_closedBall, dist_zero_right] using hx)
        rw [Real.norm_of_nonneg (norm_nonneg _)] at this
        exact le_trans this (le_trans (le_max_left _ _) (le_max_left _ _))
      · push Not at hx
        have hev : g =ᶠ[𝓝 x] id := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
          exact hsupp y hy.le
        rw [hev.fderiv_eq, fderiv_id]
        exact le_trans ContinuousLinearMap.norm_id_le (le_max_right _ _)
    obtain ⟨Mg, hMg_pos, hMg⟩ := hdg_bdd
    have hgn_cd : ContDiff ℝ (1 : WithTop ℕ∞) (g^[N]) := contDiff_iterate' hg N
    have hdgn_bdd : ∃ Mn : ℝ, 0 < Mn ∧ ∀ x ∈ S, ‖fderiv ℝ (g^[N]) x‖ ≤ Mn := by
      obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn
        (hgn_cd.continuous_fderiv (by simp)).norm.continuousOn
      exact ⟨max C 1, by positivity, fun x hx => by
        have := hC x hx
        rw [Real.norm_of_nonneg (norm_nonneg _)] at this
        exact le_trans this (le_max_left _ _)⟩
    obtain ⟨Mn, hMn_pos, hMn⟩ := hdgn_bdd
    have hdg_uc : UniformContinuous (fderiv ℝ g) := by
      rw [Metric.uniformContinuous_iff]
      intro η hη
      have huc := (isCompact_closedBall (0 : Rn d) (Rg + 1)).uniformContinuousOn_of_continuous
        hdg_cont.continuousOn
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨ρ, hρ, hρ_prop⟩ := huc η hη
      refine ⟨min ρ (1 / 2), lt_min hρ (by norm_num), fun x y hxy => ?_⟩
      by_cases hx : ‖x‖ ≤ Rg + 1 / 2
      · have hx' : x ∈ closedBall (0 : Rn d) (Rg + 1) := by
          rw [mem_closedBall, dist_zero_right]; linarith
        have hy' : y ∈ closedBall (0 : Rn d) (Rg + 1) := by
          rw [mem_closedBall, dist_zero_right]
          have := norm_sub_norm_le y x
          rw [dist_eq_norm, norm_sub_rev] at hxy
          linarith [lt_of_lt_of_le hxy (min_le_right _ _)]
        exact hρ_prop x hx' y hy' (lt_of_lt_of_le hxy (min_le_left _ _))
      · push Not at hx
        have hy : Rg < ‖y‖ := by
          have := norm_sub_norm_le x y
          rw [dist_eq_norm] at hxy
          linarith [lt_of_lt_of_le hxy (min_le_right _ _)]
        have hevx : g =ᶠ[𝓝 x] id := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
            (by linarith : Rg < ‖x‖)] with z hz; exact hsupp z hz.le
        have hevy : g =ᶠ[𝓝 y] id := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy]
            with z hz; exact hsupp z hz.le
        rw [hevx.fderiv_eq, hevy.fderiv_eq, fderiv_id, fderiv_id, dist_self]
        exact hη
    rw [Metric.uniformContinuous_iff] at hdg_uc
    let η₁ : ℝ := ε / (3 * Mn)
    obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := hdg_uc η₁ (by positivity)
    let ε' : ℝ := min (min (ε / (2 * Mg)) ρ₁) (ε / (3 * (Mg + 1)))
    have hε' : 0 < ε' := lt_min (lt_min (by positivity) hρ₁_pos) (by positivity)
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := ih S hS ε' hε'
    let δ : ℝ := min (min δ₀ (ε / 2)) (min (ε / (3 * Mn)) 1)
    have hδ : 0 < δ :=
      lt_min (lt_min hδ₀_pos (by positivity)) (lt_min (by positivity) (by norm_num))
    refine ⟨δ, hδ, fun f hf hf0 hf1 => ?_⟩
    have hf0' : ∀ x, ‖f x - g x‖ < δ₀ := fun x =>
      lt_of_lt_of_le (hf0 x) (le_trans (min_le_left _ _) (min_le_left _ _))
    have hf1' : ∀ x, ‖fderiv ℝ f x - fderiv ℝ g x‖ < δ₀ := fun x =>
      lt_of_lt_of_le (hf1 x) (le_trans (min_le_left _ _) (min_le_left _ _))
    obtain ⟨ih0, ih1⟩ := hδ₀ f hf hf0' hf1'
    have hfn_cd : ContDiff ℝ (1 : WithTop ℕ∞) (f^[N]) := contDiff_iterate' hf N
    constructor
    · intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hlip : ‖g (f^[N] x) - g (g^[N] x)‖ ≤ Mg * ‖f^[N] x - g^[N] x‖ :=
        convex_univ.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ => hg.differentiable (by simp) z) (fun z _ => hMg z) (mem_univ _) (mem_univ _)
      have h1 : ‖f (f^[N] x) - g (f^[N] x)‖ < ε / 2 :=
        lt_of_lt_of_le (hf0 _) (le_trans (min_le_left _ _) (min_le_right _ _))
      have h2 : Mg * ‖f^[N] x - g^[N] x‖ < ε / 2 := by
        have hlt : ‖f^[N] x - g^[N] x‖ < ε / (2 * Mg) :=
          lt_of_lt_of_le (ih0 x hx) (le_trans (min_le_left _ _) (min_le_left _ _))
        calc Mg * ‖f^[N] x - g^[N] x‖ < Mg * (ε / (2 * Mg)) :=
              mul_lt_mul_of_pos_left hlt hMg_pos
          _ = ε / 2 := by field_simp [hMg_pos.ne']
      calc ‖f (f^[N] x) - g (g^[N] x)‖
          = ‖(f (f^[N] x) - g (f^[N] x)) + (g (f^[N] x) - g (g^[N] x))‖ := by abel_nf
        _ ≤ ‖f (f^[N] x) - g (f^[N] x)‖ + ‖g (f^[N] x) - g (g^[N] x)‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add h1 (lt_of_le_of_lt hlip h2)
        _ = ε := add_halves ε
    · intro x hx
      have hfc : fderiv ℝ (f^[N + 1]) x = (fderiv ℝ f (f^[N] x)).comp (fderiv ℝ (f^[N]) x) := by
        rw [Function.iterate_succ']
        exact ((hf.differentiable (by simp) _).hasFDerivAt.comp x
          (hfn_cd.differentiable (by simp) x).hasFDerivAt).fderiv
      have hgc : fderiv ℝ (g^[N + 1]) x = (fderiv ℝ g (g^[N] x)).comp (fderiv ℝ (g^[N]) x) := by
        rw [Function.iterate_succ']
        exact ((hg.differentiable (by simp) _).hasFDerivAt.comp x
          (hgn_cd.differentiable (by simp) x).hasFDerivAt).fderiv
      rw [hfc, hgc]
      set Af := fderiv ℝ f (f^[N] x)
      set Ag1 := fderiv ℝ g (f^[N] x)
      set Ag2 := fderiv ℝ g (g^[N] x)
      set Bf := fderiv ℝ (f^[N]) x
      set Bg := fderiv ℝ (g^[N]) x
      have hdecomp : Af.comp Bf - Ag2.comp Bg =
          Af.comp (Bf - Bg) + (Af - Ag1).comp Bg + (Ag1 - Ag2).comp Bg := by
        ext v; simp [sub_eq_add_neg]
      rw [hdecomp]
      have hAf_le : ‖Af‖ ≤ Mg + 1 := by
        have h1 : ‖Af - Ag1‖ < 1 :=
          lt_of_lt_of_le (hf1 _) (le_trans (min_le_right _ _) (min_le_right _ _))
        have h2 : ‖Ag1‖ ≤ Mg := hMg _
        have htri : ‖Af‖ ≤ ‖Af - Ag1‖ + ‖Ag1‖ := by
          calc ‖Af‖ = ‖(Af - Ag1) + Ag1‖ := by abel_nf
            _ ≤ _ := norm_add_le _ _
        linarith
      have ht1 : ‖Af.comp (Bf - Bg)‖ < ε / 3 := by
        have hlt : ‖Bf - Bg‖ < ε / (3 * (Mg + 1)) :=
          lt_of_lt_of_le (ih1 x hx) (min_le_right _ _)
        calc ‖Af.comp (Bf - Bg)‖ ≤ ‖Af‖ * ‖Bf - Bg‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (Mg + 1) * ‖Bf - Bg‖ := mul_le_mul_of_nonneg_right hAf_le (norm_nonneg _)
          _ < (Mg + 1) * (ε / (3 * (Mg + 1))) := mul_lt_mul_of_pos_left hlt (by linarith)
          _ = ε / 3 := by field_simp [(show Mg + 1 ≠ 0 by linarith)]
      have ht2 : ‖(Af - Ag1).comp Bg‖ < ε / 3 := by
        have hlt : ‖Af - Ag1‖ < ε / (3 * Mn) :=
          lt_of_lt_of_le (hf1 _) (le_trans (min_le_right _ _) (min_le_left _ _))
        calc ‖(Af - Ag1).comp Bg‖ ≤ ‖Af - Ag1‖ * ‖Bg‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖Af - Ag1‖ * Mn := mul_le_mul_of_nonneg_left (hMn x hx) (norm_nonneg _)
          _ < (ε / (3 * Mn)) * Mn := mul_lt_mul_of_pos_right hlt hMn_pos
          _ = ε / 3 := by field_simp [hMn_pos.ne']
      have ht3 : ‖(Ag1 - Ag2).comp Bg‖ < ε / 3 := by
        have hdist : dist (f^[N] x) (g^[N] x) < ρ₁ := by
          rw [dist_eq_norm]
          exact lt_of_lt_of_le (ih0 x hx) (le_trans (min_le_left _ _) (min_le_right _ _))
        have hlt : ‖Ag1 - Ag2‖ < η₁ := by simpa [dist_eq_norm] using hρ₁ hdist
        calc ‖(Ag1 - Ag2).comp Bg‖ ≤ ‖Ag1 - Ag2‖ * ‖Bg‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖Ag1 - Ag2‖ * Mn := mul_le_mul_of_nonneg_left (hMn x hx) (norm_nonneg _)
          _ < η₁ * Mn := mul_lt_mul_of_pos_right hlt hMn_pos
          _ = ε / 3 := by dsimp [η₁]; field_simp [hMn_pos.ne']
      calc ‖Af.comp (Bf - Bg) + (Af - Ag1).comp Bg + (Ag1 - Ag2).comp Bg‖
          ≤ ‖Af.comp (Bf - Bg) + (Af - Ag1).comp Bg‖ + ‖(Ag1 - Ag2).comp Bg‖ := norm_add_le _ _
        _ ≤ (‖Af.comp (Bf - Bg)‖ + ‖(Af - Ag1).comp Bg‖) + ‖(Ag1 - Ag2).comp Bg‖ := by
            gcongr; exact norm_add_le _ _
        _ < ε / 3 + ε / 3 + ε / 3 := by linarith
        _ = ε := by ring

-- Master smooth bump diffeomorphism in an empty ball B(x₀, ρ) (d ≥ 2)
private lemma exists_smooth_periodic_bump {d : ℕ} (hd : 2 ≤ d) (x₀ : Rn d)
    {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ (σ : Rn d ≃ₜ Rn d) (N : ℕ) (p₀ : Rn d) (r α : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) σ.toFun ∧
      ContDiff ℝ (⊤ : ℕ∞) σ.invFun ∧
      (∀ x, 0 < LinearMap.det (fderiv ℝ σ.toFun x).toLinearMap) ∧
      (∀ x, ρ ≤ ‖x - x₀‖ → σ x = x) ∧
      (∀ j : ℕ, j ≤ m → ∀ x, ‖iteratedFDeriv ℝ j σ.toFun x - iteratedFDeriv ℝ j id x‖ < ε) ∧
      2 ≤ N ∧ 0 < r ∧ 0 < α ∧ α < 1 / 2 ∧
      (∀ x ∈ closedBall p₀ r, σ^[N] x = p₀ + (1 - α) • (x - p₀)) ∧
      (∀ x ∈ closedBall p₀ r, fderiv ℝ (σ^[N]) x = (1 - α) • ContinuousLinearMap.id ℝ (Rn d)) ∧
      (∀ x ∈ closedBall p₀ r, 2 * r < ‖σ x - p₀‖) ∧
      closedBall p₀ r ⊆ closedBall x₀ ρ := by
  obtain ⟨θ₀, hθ₀, htwist_close⟩ := twistFun_close_ck hd x₀ hρ m (half_pos hε)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max (2 : ℝ) (2 * Real.pi / θ₀))
  have hN2 : 2 ≤ N := by
    have : (2 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN_gt
    exact_mod_cast this.le
  have hN_pos : (0 : ℝ) < N := by positivity
  let θ : ℝ := 2 * Real.pi / N
  have hθ_pos : 0 < θ := div_pos Real.two_pi_pos hN_pos
  have hθ_lt : |θ| < θ₀ := by
    rw [abs_of_pos hθ_pos]
    have h1 : 2 * Real.pi / θ₀ < N := lt_of_le_of_lt (le_max_right _ _) hN_gt
    have h2 : 2 * Real.pi < N * θ₀ := (div_lt_iff₀ hθ₀).mp h1
    rw [div_lt_iff₀ hN_pos]
    linarith
  let e₀ : Rn d := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let v₀ : Rn d := (ρ / 4) • e₀
  have hv₀_norm : ‖v₀‖ = ρ / 4 := by
    rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (by positivity)]
  let p : ℕ → Rn d := fun j => x₀ + rot2Fun hd ((j : ℝ) * θ) v₀
  have hp_dist : ∀ j : ℕ, ‖p j - x₀‖ = ρ / 4 := by
    intro j; simp [p, rot2Fun_norm, hv₀_norm]
  have hp_ne : ∀ j : ℕ, 1 ≤ j → j < N → 0 < ‖p j - p 0‖ := by
    intro j hj1 hjN
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun heq => ?_)
    have hrot : rot2Fun hd ((j : ℝ) * θ) v₀ = v₀ := by
      have h0 : p 0 = x₀ + v₀ := by simp [p, rot2Fun_zero]
      rw [h0] at heq
      exact add_left_cancel heq
    have hc := congrArg (fun z : Rn d => z.ofLp ⟨0, by omega⟩) hrot
    rw [rot2Fun_apply_i0] at hc
    have hv0 : v₀.ofLp ⟨0, by omega⟩ = ρ / 4 := by simp [v₀, e₀]
    have hv1 : v₀.ofLp ⟨1, by omega⟩ = 0 := by
      have h01 : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
      simp [v₀, e₀, h01]
    rw [hv0, hv1, mul_zero, sub_zero] at hc
    have hcos1 : Real.cos ((j : ℝ) * θ) = 1 :=
      mul_right_cancel₀ (show ρ / 4 ≠ 0 by positivity) (by linarith)
    have hlt1 : Real.cos ((j : ℝ) * θ) < 1 := by
      have hgt0 : 0 < (j : ℝ) * θ := by positivity
      have hlt2pi : (j : ℝ) * θ < 2 * Real.pi := by
        dsimp [θ]
        calc (j : ℝ) * (2 * Real.pi / N) = ((j : ℝ) / N) * (2 * Real.pi) := by ring
          _ < 1 * (2 * Real.pi) := by
              gcongr
              rw [div_lt_one hN_pos]; exact_mod_cast hjN
          _ = 2 * Real.pi := one_mul _
      rw [← Real.cos_zero]
      by_cases hpi : (j : ℝ) * θ ≤ Real.pi
      · exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hgt0.le, hpi⟩ hgt0
      · push Not at hpi
        have hsym : Real.cos ((j : ℝ) * θ) = Real.cos (2 * Real.pi - (j : ℝ) * θ) := by
          rw [Real.cos_two_pi_sub]
        rw [hsym]
        exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨by linarith, by linarith⟩ (by linarith)
    linarith
  let J : Finset ℕ := Finset.Ico 1 N
  have hJne : J.Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  let dmin : ℝ := J.inf' hJne fun j => ‖p j - p 0‖
  have hdmin_pos : 0 < dmin := (Finset.lt_inf'_iff hJne).mpr fun j hj =>
    hp_ne j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
  let δ : ℝ := min (ρ / 8) (dmin / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_rho : δ ≤ ρ / 8 := min_le_left _ _
  have hδ_sep : ∀ j : ℕ, 1 ≤ j → j < N → 4 * δ ≤ ‖p j - p 0‖ := by
    intro j hj1 hjN
    have hle : dmin ≤ ‖p j - p 0‖ := Finset.inf'_le _ (Finset.mem_Ico.mpr ⟨hj1, hjN⟩)
    have : δ ≤ dmin / 4 := min_le_right _ _
    linarith
  obtain ⟨M, hM_pos, hM⟩ := hBump_iteratedFDeriv_bound (p 0) hδ_pos m
  let α : ℝ := min (1 / 4) (min (1 / (2 * M)) (ε / (4 * M)))
  have hα_pos : 0 < α := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hα_lt : α < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hαM_half : α * M ≤ 1 / 2 := by
    have : α ≤ 1 / (2 * M) := le_trans (min_le_right _ _) (min_le_left _ _)
    calc α * M ≤ (1 / (2 * M)) * M := mul_le_mul_of_nonneg_right this hM_pos.le
      _ = 1 / 2 := by field_simp [hM_pos.ne']
  have hαM_eps : α * M < ε / 2 := by
    have : α ≤ ε / (4 * M) := le_trans (min_le_right _ _) (min_le_right _ _)
    calc α * M ≤ (ε / (4 * M)) * M := mul_le_mul_of_nonneg_right this hM_pos.le
      _ = ε / 4 := by field_simp [hM_pos.ne']
      _ < ε / 2 := by linarith
  have hα_fderiv : ∀ x : Rn d, ‖fderiv ℝ (fun y => α • hBump (p 0) δ y) x‖ ≤ 1 / 2 := by
    intro x
    have h1 := ((hBump_contDiff (p 0) δ).differentiable (by simp) x).hasFDerivAt.const_smul α
    change ‖fderiv ℝ (α • hBump (p 0) δ) x‖ ≤ 1 / 2
    rw [h1.fderiv, norm_smul, Real.norm_of_nonneg hα_pos.le]
    have hfn : ‖fderiv ℝ (hBump (p 0) δ) x‖ = ‖iteratedFDeriv ℝ 1 (hBump (p 0) δ) x‖ := by
      have := norm_fderiv_sub_eq_iteratedFDeriv_one (hBump (p 0) δ) (fun _ => 0) x
      rw [fderiv_const_apply, show iteratedFDeriv ℝ 1 (fun _ : Rn d => (0 : Rn d)) x = 0 from
        congrFun iteratedFDeriv_fun_zero x, sub_zero, sub_zero] at this
      exact this
    rw [hfn]
    exact le_trans (mul_le_mul_of_nonneg_left (hM 1 hm x) hα_pos.le) hαM_half
  obtain ⟨ηe, hη_to, hη_inv_cd, hη_orient⟩ := contractFun_isDiffeo (p 0) δ α hα_fderiv
  let tw : Rn d ≃ₜ Rn d :=
    { toFun := twistFun hd x₀ ρ θ
      invFun := twistFun hd x₀ ρ (-θ)
      left_inv := twistFun_inv hd x₀ ρ θ
      right_inv := fun y => by simpa using twistFun_inv hd x₀ ρ (-θ) y
      continuous_toFun := (twistFun_contDiff hd x₀ ρ θ).continuous
      continuous_invFun := (twistFun_contDiff hd x₀ ρ (-θ)).continuous }
  let σ : Rn d ≃ₜ Rn d := ηe.trans tw
  have hη_in_rot : ∀ x : Rn d, ‖x - p 0‖ ≤ δ →
      ‖x - x₀‖ ≤ ρ / 2 ∧ ‖ηe x - x₀‖ ≤ ρ / 2 := by
    intro x hx
    have hx_x0 : ‖x - x₀‖ ≤ ρ / 2 := by
      calc ‖x - x₀‖ = ‖(x - p 0) + (p 0 - x₀)‖ := by abel_nf
        _ ≤ ‖x - p 0‖ + ‖p 0 - x₀‖ := norm_add_le _ _
        _ ≤ δ + ρ / 4 := by rw [hp_dist 0]; linarith
        _ ≤ ρ / 2 := by linarith
    have hη_p0 : ‖ηe x - p 0‖ ≤ δ := by
      have hval : ηe x = contractFun (p 0) δ α x := congrFun hη_to x
      rw [hval]
      dsimp [contractFun, hBump]
      have : x - α • chi (‖x - p 0‖ ^ 2 / δ ^ 2) • (x - p 0) - p 0 =
          (1 - α * chi (‖x - p 0‖ ^ 2 / δ ^ 2)) • (x - p 0) := by
        rw [smul_smul, sub_smul, one_smul]; abel
      rw [this, norm_smul, Real.norm_of_nonneg]
      · have hc0 : 0 ≤ chi (‖x - p 0‖ ^ 2 / δ ^ 2) := chiBump.nonneg
        have hle1 : 1 - α * chi (‖x - p 0‖ ^ 2 / δ ^ 2) ≤ 1 := by nlinarith
        calc (1 - α * chi (‖x - p 0‖ ^ 2 / δ ^ 2)) * ‖x - p 0‖
            ≤ 1 * δ := mul_le_mul hle1 hx (norm_nonneg _) (by norm_num)
          _ = δ := one_mul _
      · have hc1 : chi (‖x - p 0‖ ^ 2 / δ ^ 2) ≤ 1 := chiBump.le_one
        nlinarith
    have hη_x0 : ‖ηe x - x₀‖ ≤ ρ / 2 := by
      calc ‖ηe x - x₀‖ = ‖(ηe x - p 0) + (p 0 - x₀)‖ := by abel_nf
        _ ≤ ‖ηe x - p 0‖ + ‖p 0 - x₀‖ := norm_add_le _ _
        _ ≤ δ + ρ / 4 := by rw [hp_dist 0]; linarith
        _ ≤ ρ / 2 := by linarith
    exact ⟨hx_x0, hη_x0⟩
  have hσ_sub_tw : ∀ x : Rn d, σ x - tw x = -(α • rot2Fun hd θ (hBump (p 0) δ x)) := by
    intro x
    change tw (ηe x) - tw x = _
    by_cases hx : ‖x - p 0‖ ≤ δ
    · have ⟨h1, h2⟩ := hη_in_rot x hx
      change twistFun hd x₀ ρ θ (ηe x) - twistFun hd x₀ ρ θ x = _
      rw [twistFun_eq_rot hd x₀ hρ θ h1, twistFun_eq_rot hd x₀ hρ θ h2]
      have hηx : ηe x = x - α • hBump (p 0) δ x := congrFun hη_to x
      rw [hηx]
      have hsub1 : (x₀ + rot2Fun hd θ (x - α • hBump (p 0) δ x - x₀)) -
          (x₀ + rot2Fun hd θ (x - x₀)) =
          rot2Fun hd θ ((x - α • hBump (p 0) δ x - x₀) - (x - x₀)) := by
        rw [add_sub_add_left_eq_sub, ← rot2Fun_sub]
      rw [hsub1, show (x - α • hBump (p 0) δ x - x₀) - (x - x₀) =
        -(α • hBump (p 0) δ x) by abel, show -(α • hBump (p 0) δ x) = (-α) • hBump (p 0) δ x by
        simp [neg_smul], rot2Fun_smul, neg_smul]
    · push Not at hx
      have hb0 : hBump (p 0) δ x = 0 := hBump_eq_zero (p 0) hδ_pos hx.le
      have hηx : ηe x = x := by
        change ηe.toFun x = x
        rw [congrFun hη_to x]; dsimp [contractFun]; rw [hb0, smul_zero, sub_zero]
      rw [hηx, hb0, show rot2Fun hd θ 0 = 0 from (rot2CLM hd θ).map_zero,
          smul_zero, neg_zero, sub_self]
  let r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) ηe.toFun := by
    rw [hη_to]; exact contractFun_contDiff (p 0) δ α
  have hσ_cd : ContDiff ℝ (⊤ : ℕ∞) σ.toFun :=
    (twistFun_contDiff hd x₀ ρ θ).comp hη_cd
  have hσ_inv_cd : ContDiff ℝ (⊤ : ℕ∞) σ.invFun :=
    hη_inv_cd.comp (twistFun_contDiff hd x₀ ρ (-θ))
  have hσ_orient : ∀ x : Rn d, 0 < LinearMap.det (fderiv ℝ σ.toFun x).toLinearMap := by
    intro x
    have hcomp : HasFDerivAt σ.toFun
        ((fderiv ℝ tw.toFun (ηe x)).comp (fderiv ℝ ηe.toFun x)) x :=
      ((twistFun_contDiff hd x₀ ρ θ).differentiable (by simp) _).hasFDerivAt.comp x
        ((by rw [hη_to]; exact contractFun_contDiff (p 0) δ α :
          ContDiff ℝ (⊤ : ℕ∞) ηe.toFun).differentiable (by simp) x).hasFDerivAt
    rw [hcomp.fderiv]
    have hdet :
        LinearMap.det (((fderiv ℝ tw.toFun (ηe x)).comp (fderiv ℝ ηe.toFun x)).toLinearMap) =
        LinearMap.det (fderiv ℝ tw.toFun (ηe x)).toLinearMap *
        LinearMap.det (fderiv ℝ ηe.toFun x).toLinearMap := by
      exact map_mul LinearMap.det _ _
    rw [hdet]
    exact mul_pos (twistFun_orient hd x₀ ρ θ (ηe x)) (hη_orient x)
  have hσ_supp : ∀ x : Rn d, ρ ≤ ‖x - x₀‖ → σ x = x := by
    intro x hx
    have hxp : δ < ‖x - p 0‖ := by
      have := norm_sub_norm_le (x - x₀) (p 0 - x₀)
      rw [show (x - x₀) - (p 0 - x₀) = x - p 0 by abel, hp_dist 0] at this
      linarith
    have hηx : ηe x = x := by
      change ηe.toFun x = x
      rw [congrFun hη_to x]; dsimp [contractFun]
      rw [hBump_eq_zero (p 0) hδ_pos hxp.le, smul_zero, sub_zero]
    change twistFun hd x₀ ρ θ (ηe x) = x
    rw [hηx, twistFun_eq_self hd x₀ hρ θ hx]
  have hσ_close : ∀ j : ℕ, j ≤ m → ∀ x : Rn d,
      ‖iteratedFDeriv ℝ j σ.toFun x - iteratedFDeriv ℝ j id x‖ < ε := by
    intro j hjm x
    have h1 : iteratedFDeriv ℝ j σ.toFun x - iteratedFDeriv ℝ j tw.toFun x =
        (-α) • (rot2CLM hd θ).compContinuousMultilinearMap
          (iteratedFDeriv ℝ j (hBump (p 0) δ) x) := by
      rw [← iteratedFDeriv_sub_apply
            (hσ_cd.contDiffAt.of_le (nat_le_top_enat j))
            ((twistFun_contDiff hd x₀ ρ θ).contDiffAt.of_le (nat_le_top_enat j))]
      have hfn : σ.toFun - tw.toFun =
          (-α) • ((rot2CLM hd θ : Rn d → Rn d) ∘ hBump (p 0) δ) := by
        funext y; change σ y - tw y = _; rw [hσ_sub_tw y]; simp [rot2CLM, neg_smul]
      change iteratedFDeriv ℝ j (σ.toFun - tw.toFun) x = _
      rw [hfn, iteratedFDeriv_const_smul_apply
            (((rot2CLM hd θ).contDiff.comp (hBump_contDiff (p 0) δ)).contDiffAt.of_le
              (nat_le_top_enat j)),
          iteratedFDeriv_clm_comp (rot2CLM hd θ) (hBump (p 0) δ) (hBump_contDiff (p 0) δ)]
    have hn1 : ‖iteratedFDeriv ℝ j σ.toFun x - iteratedFDeriv ℝ j tw.toFun x‖ < ε / 2 := by
      rw [h1, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hα_pos]
      have hcm : ‖(rot2CLM hd θ).compContinuousMultilinearMap
            (iteratedFDeriv ℝ j (hBump (p 0) δ) x)‖ ≤
          ‖rot2CLM hd θ‖ * ‖iteratedFDeriv ℝ j (hBump (p 0) δ) x‖ :=
        ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      calc α * ‖(rot2CLM hd θ).compContinuousMultilinearMap
              (iteratedFDeriv ℝ j (hBump (p 0) δ) x)‖
          ≤ α * (‖rot2CLM hd θ‖ * ‖iteratedFDeriv ℝ j (hBump (p 0) δ) x‖) :=
            mul_le_mul_of_nonneg_left hcm hα_pos.le
        _ ≤ α * (1 * M) := by
            gcongr; exact rot2CLM_norm_le hd θ; exact hM j hjm x
        _ = α * M := by ring
        _ < ε / 2 := hαM_eps
    have hn2 : ‖iteratedFDeriv ℝ j tw.toFun x - iteratedFDeriv ℝ j id x‖ < ε / 2 :=
      htwist_close θ hθ_lt j hjm x
    calc ‖iteratedFDeriv ℝ j σ.toFun x - iteratedFDeriv ℝ j id x‖
        = ‖(iteratedFDeriv ℝ j σ.toFun x - iteratedFDeriv ℝ j tw.toFun x) +
           (iteratedFDeriv ℝ j tw.toFun x - iteratedFDeriv ℝ j id x)‖ := by abel_nf
      _ ≤ ‖iteratedFDeriv ℝ j σ.toFun x - iteratedFDeriv ℝ j tw.toFun x‖ +
          ‖iteratedFDeriv ℝ j tw.toFun x - iteratedFDeriv ℝ j id x‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hn1 hn2
      _ = ε := add_halves ε
  -- Trace σ^[j] on closedBall (p 0) r for 1 ≤ j ≤ N
  have htrace : ∀ j : ℕ, 1 ≤ j → j ≤ N → ∀ x : Rn d, ‖x - p 0‖ ≤ r →
      σ^[j] x = p j + (1 - α) • rot2Fun hd ((j : ℝ) * θ) (x - p 0) := by
    intro j hj1 hjN
    induction j with
    | zero => omega
    | succ j ih =>
      intro x hx
      rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hjpos
      · rw [zero_add, Function.iterate_one, Nat.cast_one, one_mul]
        change twistFun hd x₀ ρ θ (ηe x) = _
        have hηx : ηe x = p 0 + (1 - α) • (x - p 0) := by
          change ηe.toFun x = _
          rw [congrFun hη_to x]; dsimp [contractFun]
          rw [hBump_eq_sub (p 0) hδ_pos (show ‖x - p 0‖ ≤ δ / 2 from hx), sub_smul, one_smul]; abel
        rw [hηx]
        have hnorm_in : ‖p 0 + (1 - α) • (x - p 0) - x₀‖ ≤ ρ / 2 := by
          calc ‖p 0 + (1 - α) • (x - p 0) - x₀‖
              = ‖(1 - α) • (x - p 0) + (p 0 - x₀)‖ := by abel_nf
            _ ≤ ‖(1 - α) • (x - p 0)‖ + ‖p 0 - x₀‖ := norm_add_le _ _
            _ = (1 - α) * ‖x - p 0‖ + ρ / 4 := by
                rw [norm_smul, Real.norm_of_nonneg (by linarith), hp_dist 0]
            _ ≤ 1 * r + ρ / 4 := by nlinarith [norm_nonneg (x - p 0)]
            _ ≤ ρ / 2 := by dsimp [r]; linarith
        rw [twistFun_eq_rot hd x₀ hρ θ hnorm_in]
        have hp0 : p 0 - x₀ = v₀ := by simp [p, rot2Fun_zero]
        rw [show p 0 + (1 - α) • (x - p 0) - x₀ = v₀ + (1 - α) • (x - p 0) by
              rw [← hp0]; abel,
            rot2Fun_add_vec,
            show rot2Fun hd θ ((1 - α) • (x - p 0)) = (1 - α) • rot2Fun hd θ (x - p 0) from
              rot2Fun_smul hd θ _ _]
        simp [p, add_assoc]
      · rw [Function.iterate_succ_apply', ih hjpos (by omega) x hx]
        set y := p j + (1 - α) • rot2Fun hd ((j : ℝ) * θ) (x - p 0)
        have hypj : ‖y - p j‖ ≤ r := by
          dsimp [y]
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith), rot2Fun_norm]
          nlinarith [norm_nonneg (x - p 0)]
        have hyp0 : δ ≤ ‖y - p 0‖ := by
          have hsep := hδ_sep j hjpos (by omega)
          have htri := norm_sub_norm_le (p j - p 0) (p j - y)
          rw [show (p j - p 0) - (p j - y) = y - p 0 by abel, norm_sub_rev (p j) y] at htri
          dsimp [r] at hypj; linarith
        have hηy : ηe y = y := by
          change ηe.toFun y = y
          rw [congrFun hη_to y]; dsimp [contractFun]
          rw [hBump_eq_zero (p 0) hδ_pos hyp0, smul_zero, sub_zero]
        have hyx0 : ‖y - x₀‖ ≤ ρ / 2 := by
          calc ‖y - x₀‖ = ‖(y - p j) + (p j - x₀)‖ := by abel_nf
            _ ≤ ‖y - p j‖ + ‖p j - x₀‖ := norm_add_le _ _
            _ ≤ r + ρ / 4 := by rw [hp_dist j]; linarith
            _ ≤ ρ / 2 := by dsimp [r]; linarith
        change twistFun hd x₀ ρ θ (ηe y) = _
        rw [hηy, twistFun_eq_rot hd x₀ hρ θ hyx0]
        have hpj : p j - x₀ = rot2Fun hd ((j : ℝ) * θ) v₀ := add_sub_cancel_left x₀ _
        rw [show y - x₀ = rot2Fun hd ((j : ℝ) * θ) v₀ +
              (1 - α) • rot2Fun hd ((j : ℝ) * θ) (x - p 0) by dsimp [y]; rw [← hpj]; abel,
            rot2Fun_add_vec]
        have hr1 : rot2Fun hd θ (rot2Fun hd ((j : ℝ) * θ) v₀) =
            rot2Fun hd (((j + 1 : ℕ) : ℝ) * θ) v₀ := by
          rw [← rot2Fun_add]; congr 1; push_cast; ring
        have hr2 : rot2Fun hd θ ((1 - α) • rot2Fun hd ((j : ℝ) * θ) (x - p 0)) =
            (1 - α) • rot2Fun hd (((j + 1 : ℕ) : ℝ) * θ) (x - p 0) := by
          rw [rot2Fun_smul, ← rot2Fun_add]; congr 2; push_cast; ring
        rw [hr1, hr2]; dsimp [p]; abel
  have hσN_eq : ∀ x : Rn d, ‖x - p 0‖ ≤ r → σ^[N] x = p 0 + (1 - α) • (x - p 0) := by
    intro x hx
    have h := htrace N (by omega) le_rfl x hx
    have hNθ : (N : ℝ) * θ = 2 * Real.pi := by dsimp [θ]; field_simp [hN_pos.ne']
    rw [hNθ, rot2Fun_two_pi] at h
    have hpN : p N = p 0 := by simp [p, hNθ, rot2Fun_two_pi, rot2Fun_zero]
    rwa [hpN] at h
  -- Wait: hσN_eq even holds on a slightly larger ball if we shrink r to δ / 4!
  let r' : ℝ := δ / 4
  have hr'_pos : 0 < r' := by positivity
  refine ⟨σ, N, p 0, r', α, hσ_cd, hσ_inv_cd, hσ_orient, hσ_supp, hσ_close,
    hN2, hr'_pos, hα_pos, hα_lt, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hσN_eq x (by rw [mem_closedBall, dist_eq_norm] at hx; dsimp [r, r'] at *; linarith)
  · intro x hx
    have hopen_mem : x ∈ ball (p 0) r := by
      rw [mem_closedBall, dist_eq_norm] at hx
      rw [mem_ball, dist_eq_norm]; dsimp [r, r'] at *; linarith
    have hev : σ^[N] =ᶠ[𝓝 x] fun y => p 0 + (1 - α) • (y - p 0) := by
      filter_upwards [isOpen_ball.mem_nhds hopen_mem] with y hy
      exact hσN_eq y (by rw [mem_ball, dist_eq_norm] at hy; exact hy.le)
    rw [hev.fderiv_eq]
    have hd1 : HasFDerivAt (fun y : Rn d => p 0 + (1 - α) • (y - p 0))
        ((1 - α) • ContinuousLinearMap.id ℝ (Rn d)) x := by
      have h1 : HasFDerivAt (fun y : Rn d => p 0 + (1 - α) • (y - p 0))
          (0 + (1 - α) • (ContinuousLinearMap.id ℝ (Rn d) - 0)) x :=
        (hasFDerivAt_const (p 0) x).add
          (((hasFDerivAt_id (𝕜 := ℝ) x).sub (hasFDerivAt_const (p 0) x)).const_smul (1 - α))
      rwa [sub_zero, zero_add] at h1
    exact hd1.fderiv
  · intro x hx
    have hx_le : ‖x - p 0‖ ≤ r := by
      rw [mem_closedBall, dist_eq_norm] at hx; dsimp [r, r'] at *; linarith
    have h1 := htrace 1 le_rfl (by omega) x hx_le
    simp only [Function.iterate_one, Nat.cast_one, one_mul] at h1
    rw [h1]
    have hsep1 := hδ_sep 1 le_rfl (by omega)
    have htri := norm_sub_norm_le (p 1 - p 0) (-((1 - α) • rot2Fun hd θ (x - p 0)))
    rw [show (p 1 - p 0) - (-((1 - α) • rot2Fun hd θ (x - p 0))) =
          p 1 + (1 - α) • rot2Fun hd θ (x - p 0) - p 0 by abel,
        norm_neg, norm_smul, Real.norm_of_nonneg (by linarith), rot2Fun_norm] at htri
    rw [mem_closedBall, dist_eq_norm] at hx
    dsimp [r'] at *
    nlinarith [norm_nonneg (x - p 0)]
  · intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx ⊢
    calc ‖x - x₀‖ = ‖(x - p 0) + (p 0 - x₀)‖ := by abel_nf
      _ ≤ ‖x - p 0‖ + ‖p 0 - x₀‖ := norm_add_le _ _
      _ ≤ r' + ρ / 4 := by rw [hp_dist 0]; linarith
      _ ≤ ρ := by dsimp [r']; linarith

-- Perturbation theorem for any DiffBall d k R (d ≥ 2, k ≥ 1, R > 0)
private lemma exists_avoid_ball_ck {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k)
    {R : ℝ} (hR : 0 < R) (φ : DiffBall d k R) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ψ : DiffBall d k R) (δ₀ : ℝ), 0 < δ₀ ∧
      (∀ j : Fin (k + 1), ∀ x : Rn d,
        ‖iteratedFDeriv ℝ j.val ψ.1.toHomeomorph.toFun x -
         iteratedFDeriv ℝ j.val φ.1.toHomeomorph.toFun x‖ < ε) ∧
      ∀ f : Rn d → Rn d, ContDiff ℝ (1 : WithTop ℕ∞) f →
        (∀ x, ‖f x - ψ.1.toHomeomorph.toFun x‖ < δ₀) →
        (∀ x, ‖fderiv ℝ f x - fderiv ℝ ψ.1.toHomeomorph.toFun x‖ < δ₀) →
        ¬ IsContinuousFlowTimeOne f := by
  obtain ⟨r, hr0, hr1, hr_close⟩ := uniform_scale_close_ck
    φ.1.contDiff_toFun φ.2 (half_pos hε)
  let e₀ : Rn d := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let c : ℝ := (1 + r) / 2 * R
  let x₀ : Rn d := c • e₀
  have hx₀_norm : ‖x₀‖ = c := by
    rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (by positivity)]
  let ρ : ℝ := (1 - r) / 4 * R
  have hρ_pos : 0 < ρ := by dsimp [ρ]; nlinarith
  have hdisj : ∀ x : Rn d, ‖x - x₀‖ ≤ ρ → r * R < ‖x‖ ∧ ‖x‖ < R := by
    intro x hx
    constructor
    · have := norm_sub_norm_le x₀ x
      rw [norm_sub_rev, hx₀_norm] at this; dsimp [c, ρ] at *; linarith
    · calc ‖x‖ = ‖(x - x₀) + x₀‖ := by abel_nf
        _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ ρ + c := by linarith [hx₀_norm]
        _ < R := by dsimp [c, ρ]; nlinarith
  obtain ⟨σ, N, p₀, rb, α, hσ_cd, hσ_inv_cd, hσ_orient, hσ_supp, hσ_close,
    _, hrb_pos, hα_pos, hα_lt, hσN, hσN_fd, hσ_sep, hBsub⟩ :=
    exists_smooth_periodic_bump hd x₀ hρ_pos k hk (half_pos hε)
  let φr : Rn d ≃ₜ Rn d :=
    { toFun := fun x => r • φ.1.toHomeomorph (r⁻¹ • x)
      invFun := fun y => r • φ.1.toHomeomorph.symm (r⁻¹ • y)
      left_inv := fun x => by simp [hr0.ne']
      right_inv := fun y => by simp [hr0.ne']
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hφr_cd : ContDiff ℝ (k : WithTop ℕ∞) φr.toFun :=
    (φ.1.contDiff_toFun.comp (contDiff_id.const_smul r⁻¹)).const_smul r
  have hφr_inv_cd : ContDiff ℝ (k : WithTop ℕ∞) φr.invFun :=
    (φ.1.contDiff_invFun.comp (contDiff_id.const_smul r⁻¹)).const_smul r
  have hφr_orient : ∀ x, 0 < LinearMap.det (fderiv ℝ φr.toFun x).toLinearMap := by
    intro x
    have hfd : fderiv ℝ φr.toFun x = fderiv ℝ φ.1.toHomeomorph.toFun (r⁻¹ • x) := by
      have h1 : HasFDerivAt (fun y : Rn d => φ.1.toHomeomorph.toFun (r⁻¹ • y))
          ((fderiv ℝ φ.1.toHomeomorph.toFun (r⁻¹ • x)).comp
            (r⁻¹ • ContinuousLinearMap.id ℝ (Rn d))) x :=
        (φ.1.contDiff_toFun.differentiable (by exact_mod_cast (by omega : k ≠ 0))
          (r⁻¹ • x)).hasFDerivAt.comp x
          ((hasFDerivAt_id x).const_smul r⁻¹)
      have h2 := h1.const_smul r
      change fderiv ℝ (r • fun y : Rn d => φ.1.toHomeomorph.toFun (r⁻¹ • y)) x = _
      rw [h2.fderiv]
      ext v; simp [smul_smul, mul_inv_cancel₀ hr0.ne']
    rw [hfd]; exact φ.1.orient_pres (r⁻¹ • x)
  have hφr_eq : ∀ x, r * R ≤ ‖x‖ → φr x = x := by
    intro x hx
    change r • φ.1.toHomeomorph (r⁻¹ • x) = x
    have hrx : R ≤ ‖r⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le)]
      calc R = r⁻¹ * (r * R) := by field_simp [hr0.ne']
        _ ≤ r⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hr0.le)
    rw [φ.2 _ hrx, smul_inv_smul₀ hr0.ne']
  have hσ_out : ∀ x, ‖x‖ ≤ r * R → σ x = x := fun x hx =>
    hσ_supp x (by by_contra hlt; push Not at hlt; linarith [(hdisj x hlt.le).1])
  let h : Rn d ≃ₜ Rn d := φr.trans σ
  have hh_cd : ContDiff ℝ (k : WithTop ℕ∞) h.toFun :=
    (hσ_cd.of_le (nat_le_top_enat k)).comp hφr_cd
  have hh_inv_cd : ContDiff ℝ (k : WithTop ℕ∞) h.invFun :=
    hφr_inv_cd.comp (hσ_inv_cd.of_le (nat_le_top_enat k))
  have hh_orient : ∀ x, 0 < LinearMap.det (fderiv ℝ h.toFun x).toLinearMap := by
    intro x
    have h1 := ((hσ_cd.differentiable (by simp) _).hasFDerivAt.comp x
      (hφr_cd.differentiable (by exact_mod_cast (by omega : k ≠ 0)) x).hasFDerivAt).fderiv
    change fderiv ℝ h.toFun x = _ at h1
    rw [h1]
    have hdet : LinearMap.det (((fderiv ℝ σ.toFun (φr.toFun x)).comp
          (fderiv ℝ φr.toFun x)).toLinearMap) =
        LinearMap.det (fderiv ℝ σ.toFun (φr.toFun x)).toLinearMap *
        LinearMap.det (fderiv ℝ φr.toFun x).toLinearMap :=
      map_mul LinearMap.det _ _
    rw [hdet]
    exact mul_pos (hσ_orient _) (hφr_orient x)
  have hh_supp : ∀ x, R ≤ ‖x‖ → h x = x := by
    intro x hx
    change σ (φr x) = x
    rw [hφr_eq x (by nlinarith)]
    exact hσ_supp x (by by_contra hlt; push Not at hlt; linarith [(hdisj x hlt.le).2])
  have hh_eq_σ : ∀ x, r * R < ‖x‖ → h =ᶠ[𝓝 x] σ := by
    intro x hx
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    change σ (φr y) = σ y; rw [hφr_eq y hy.le]
  have hh_eq_φr : ∀ x, ρ < ‖x - x₀‖ → h =ᶠ[𝓝 x] φr := by
    intro x hx
    -- If ‖x‖ < r*R then φr y stays in ball of radius r*R; if ‖x‖ ≥ r*R then φr y = y near x?
    by_cases hxr : ‖x‖ ≤ r * R
    · have hopen : IsOpen {y : Rn d | ρ < ‖φr y - x₀‖} :=
        isOpen_lt continuous_const ((φr.continuous.sub continuous_const).norm)
      have hx_in : ρ < ‖φr x - x₀‖ := by
        by_contra hle; push Not at hle
        have hgt := (hdisj (φr x) hle).1
        have hsym := hφr_eq (φr x) hgt.le
        have heq := φr.injective hsym
        rw [heq] at hgt; linarith
      filter_upwards [hopen.mem_nhds hx_in] with y hy
      change σ (φr y) = φr y; exact hσ_supp (φr y) hy.le
    · push Not at hxr
      have hopen : IsOpen ({y : Rn d | r * R < ‖y‖} ∩ {y : Rn d | ρ < ‖y - x₀‖}) :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
      filter_upwards [hopen.mem_nhds ⟨hxr, hx⟩] with y ⟨hy1, hy2⟩
      change σ (φr y) = φr y; rw [hφr_eq y hy1.le, hσ_supp y hy2.le]
  have hh_close : ∀ j : Fin (k + 1), ∀ x : Rn d,
      ‖iteratedFDeriv ℝ j.val h.toFun x - iteratedFDeriv ℝ j.val φ.1.toHomeomorph.toFun x‖ < ε := by
    intro j x
    have hjk : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
    have h1 : ‖iteratedFDeriv ℝ j.val h.toFun x - iteratedFDeriv ℝ j.val φr.toFun x‖ < ε / 2 := by
      by_cases hx : ‖x - x₀‖ ≤ ρ
      · have hgt : r * R < ‖x‖ := (hdisj x hx).1
        have hev1 : h.toFun =ᶠ[𝓝 x] σ.toFun := hh_eq_σ x hgt
        have hev2 : φr.toFun =ᶠ[𝓝 x] id := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
          exact hφr_eq y hy.le
        rw [(hev1.iteratedFDeriv ℝ j.val).self_of_nhds, (hev2.iteratedFDeriv ℝ j.val).self_of_nhds]
        exact hσ_close j.val hjk x
      · push Not at hx
        have hev : h.toFun =ᶠ[𝓝 x] φr.toFun := hh_eq_φr x hx
        rw [(hev.iteratedFDeriv ℝ j.val).self_of_nhds, sub_self, norm_zero]
        exact half_pos hε
    have h2 : ‖iteratedFDeriv ℝ j.val φr.toFun x -
        iteratedFDeriv ℝ j.val φ.1.toHomeomorph.toFun x‖ < ε / 2 := hr_close j.val hjk x
    calc ‖iteratedFDeriv ℝ j.val h.toFun x - iteratedFDeriv ℝ j.val φ.1.toHomeomorph.toFun x‖
        = ‖(iteratedFDeriv ℝ j.val h.toFun x - iteratedFDeriv ℝ j.val φr.toFun x) +
           (iteratedFDeriv ℝ j.val φr.toFun x -
            iteratedFDeriv ℝ j.val φ.1.toHomeomorph.toFun x)‖ := by abel_nf
      _ ≤ _ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  -- On closedBall x₀ ρ, σ preserves closedBall x₀ ρ and h = σ, so h^[n] = σ^[n]
  have hσ_pres : ∀ x, ‖x - x₀‖ ≤ ρ → ‖σ x - x₀‖ ≤ ρ := by
    intro x hx
    by_contra hgt; push Not at hgt
    have := hσ_supp (σ x) hgt.le
    have := σ.injective this
    rw [this] at hgt; linarith
  have hh_iter_eq : ∀ (n : ℕ) (x : Rn d), ‖x - x₀‖ ≤ ρ → h^[n] x = σ^[n] x := by
    intro n
    induction n with
    | zero => intro x _; rfl
    | succ n ih =>
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih x hx]
      have hmem : ‖σ^[n] x - x₀‖ ≤ ρ := by
        clear ih; induction n with
        | zero => exact hx
        | succ m ihm => rw [Function.iterate_succ_apply']; exact hσ_pres _ ihm
      change σ (φr (σ^[n] x)) = σ (σ^[n] x)
      rw [hφr_eq _ (hdisj _ hmem).1.le]
  have hh_fd_eq : ∀ x ∈ closedBall p₀ rb, fderiv ℝ (h^[N]) x = fderiv ℝ (σ^[N]) x := by
    intro x hx
    have hx_open : r * R < ‖x‖ :=
      (hdisj x (by simpa [mem_closedBall, dist_eq_norm] using hBsub hx)).1
    have hopen : IsOpen {y : Rn d | r * R < ‖y‖} := isOpen_lt continuous_const continuous_norm
    have hiter_ev : ∀ n : ℕ, h^[n] =ᶠ[𝓝 x] σ^[n] := by
      intro n
      induction n with
      | zero => exact EventuallyEq.rfl
      | succ n ih =>
        have hsn_in : ‖σ^[n] x - x₀‖ ≤ ρ := by
          have hx0 : ‖x - x₀‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hBsub hx
          clear ih; induction n with
          | zero => exact hx0
          | succ m ihm => rw [Function.iterate_succ_apply']; exact hσ_pres _ ihm
        have hsn_gt : r * R < ‖σ^[n] x‖ := (hdisj _ hsn_in).1
        have hpre : {y : Rn d | r * R < ‖σ^[n] y‖} ∈ 𝓝 x :=
          (hopen.preimage (σ.continuous.iterate n)).mem_nhds hsn_gt
        filter_upwards [ih, hpre] with y hy hgt
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hy]
        change σ (φr (σ^[n] y)) = σ (σ^[n] y)
        rw [hφr_eq _ hgt.le]
    exact (hiter_ev N).fderiv_eq
  let η_tol : ℝ := min (α * rb / 2) (α / 2)
  have hη_tol : 0 < η_tol := lt_min (by positivity) (by positivity)
  have hh_c1 : ContDiff ℝ (1 : WithTop ℕ∞) h.toFun := hh_cd.of_le (by exact_mod_cast hk)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := iterate_c1_close h.toFun hh_c1 R hh_supp N
    (closedBall p₀ rb) (isCompact_closedBall p₀ rb) η_tol hη_tol
  let δ₀ : ℝ := min δ₁ rb
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₁_pos hrb_pos
  let ψ : DiffBall d k R := ⟨⟨h, hh_cd, hh_inv_cd, hh_orient, R, hR, hh_supp⟩, hh_supp⟩
  refine ⟨ψ, δ₀, hδ₀_pos, hh_close, fun f hf hf0 hf1 => ?_⟩
  have ⟨hc0, hc1⟩ := hδ₁ f hf
    (fun x => lt_of_lt_of_le (hf0 x) (min_le_left _ _))
    (fun x => lt_of_lt_of_le (hf1 x) (min_le_left _ _))
  refine no_continuous_flow_of_contracting_ball (hf.differentiable (by simp))
    (N := N) (p₀ := p₀) (r := rb) (K := 1 - α / 2) hrb_pos (by linarith) (by linarith) ?_ ?_ ?_
  · intro x hx
    have hhx : h^[N] x = p₀ + (1 - α) • (x - p₀) := by
      rw [hh_iter_eq N x (by simpa [mem_closedBall, dist_eq_norm] using hBsub hx), hσN x hx]
    have hdiff : ‖f^[N] x - h^[N] x‖ < α * rb / 2 :=
      lt_of_lt_of_le (hc0 x hx) (min_le_left _ _)
    have hnorm_hx : ‖h^[N] x - p₀‖ ≤ (1 - α) * rb := by
      rw [hhx, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith)]
      rw [mem_closedBall, dist_eq_norm] at hx
      exact mul_le_mul_of_nonneg_left hx (by linarith)
    calc ‖f^[N] x - p₀‖ = ‖(f^[N] x - h^[N] x) + (h^[N] x - p₀)‖ := by abel_nf
      _ ≤ ‖f^[N] x - h^[N] x‖ + ‖h^[N] x - p₀‖ := norm_add_le _ _
      _ < α * rb / 2 + (1 - α) * rb := add_lt_add_of_lt_of_le hdiff hnorm_hx
      _ = (1 - α / 2) * rb := by ring
      _ < rb := by nlinarith
  · intro x hx
    have hfdh : fderiv ℝ (h^[N]) x = (1 - α) • ContinuousLinearMap.id ℝ (Rn d) := by
      rw [hh_fd_eq x hx, hσN_fd x hx]
    have hdiff : ‖fderiv ℝ (f^[N]) x - fderiv ℝ (h^[N]) x‖ < α / 2 :=
      lt_of_lt_of_le (hc1 x hx) (min_le_right _ _)
    have hnh : ‖fderiv ℝ (h^[N]) x‖ ≤ 1 - α := by
      rw [hfdh, norm_smul, Real.norm_of_nonneg (by linarith)]
      exact mul_le_of_le_one_right (by linarith) ContinuousLinearMap.norm_id_le
    calc ‖fderiv ℝ (f^[N]) x‖
        = ‖(fderiv ℝ (f^[N]) x - fderiv ℝ (h^[N]) x) + fderiv ℝ (h^[N]) x‖ := by abel_nf
      _ ≤ ‖fderiv ℝ (f^[N]) x - fderiv ℝ (h^[N]) x‖ + ‖fderiv ℝ (h^[N]) x‖ := norm_add_le _ _
      _ ≤ α / 2 + (1 - α) := by linarith
      _ = 1 - α / 2 := by ring
  · intro x hx
    have h1 : h x = σ x := hh_iter_eq 1 x (by simpa [mem_closedBall, dist_eq_norm] using hBsub hx)
    have hsep := hσ_sep x hx
    have hfx : ‖f x - h x‖ < rb := lt_of_lt_of_le (hf0 x) (min_le_right _ _)
    have htri := norm_sub_norm_le (h x - p₀) (h x - f x)
    rw [show (h x - p₀) - (h x - f x) = f x - p₀ by abel, norm_sub_rev (h x) (f x), h1] at htri
    rw [h1] at hfx
    linarith

private lemma nowhereDense_diffBall (d k : ℕ) (hd : 2 ≤ d) (hk : 1 ≤ k) (R : ℝ) (hR : 0 < R) :
    IsNowhereDense {φ : DiffBall d k R | IsContinuousFlowTimeOne φ.1.toHomeomorph.toFun} := by
  refine isNowhereDense_of_local_avoid fun φ U hU => ?_
  rw [mem_nhds_diffBall_iff] at hU
  obtain ⟨ε, hε, hεU⟩ := hU
  obtain ⟨ψ, δ₀, hδ₀, hclose, havoid⟩ := exists_avoid_ball_ck hd hk hR φ hε
  refine ⟨ψ, hεU ψ hclose,
    {g : DiffBall d k R | ∀ j : Fin (k + 1), ∀ x,
      ‖iteratedFDeriv ℝ j.val g.1.toHomeomorph.toFun x -
       iteratedFDeriv ℝ j.val ψ.1.toHomeomorph.toFun x‖ < δ₀},
    mem_nhds_diffBall_iff.mpr ⟨δ₀, hδ₀, fun g hg => hg⟩, ?_⟩
  rw [Set.disjoint_left]
  intro g hg hflow
  refine havoid g.1.toHomeomorph.toFun (g.1.contDiff_toFun.of_le (by exact_mod_cast hk))
    (fun x => by
      rw [norm_sub_eq_iteratedFDeriv_zero]
      exact hg ⟨0, Nat.zero_lt_succ k⟩ x)
    (fun x => by
      rw [norm_fderiv_sub_eq_iteratedFDeriv_one]
      exact hg ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero (by omega))⟩ x)
    hflow

private lemma nowhereDense_diffCompact (d k : ℕ) (hd : 2 ≤ d) (hk : 1 ≤ k) :
    IsNowhereDense {φ : DiffCompact d k | IsContinuousFlowTimeOne φ.toHomeomorph.toFun} := by
  refine isNowhereDense_of_local_avoid fun φ U hU => ?_
  rw [mem_nhds_diffCompact_iff] at hU
  obtain ⟨ε, hε, hεU⟩ := hU
  obtain ⟨R, hR, hsupp⟩ := φ.exists_support
  obtain ⟨ψ, δ₀, hδ₀, hclose, havoid⟩ := exists_avoid_ball_ck hd hk hR ⟨φ, hsupp⟩ hε
  refine ⟨ψ.1, hεU ψ.1 hclose,
    {g : DiffCompact d k | ∀ j : Fin (k + 1), ∀ x,
      ‖iteratedFDeriv ℝ j.val g.toHomeomorph.toFun x -
       iteratedFDeriv ℝ j.val ψ.1.toHomeomorph.toFun x‖ < δ₀},
    mem_nhds_diffCompact_iff.mpr ⟨δ₀, hδ₀, fun g hg => hg⟩, ?_⟩
  rw [Set.disjoint_left]
  intro g hg hflow
  refine havoid g.toHomeomorph.toFun (g.contDiff_toFun.of_le (by exact_mod_cast hk))
    (fun x => by
      rw [norm_sub_eq_iteratedFDeriv_zero]
      exact hg ⟨0, Nat.zero_lt_succ k⟩ x)
    (fun x => by
      rw [norm_fderiv_sub_eq_iteratedFDeriv_one]
      exact hg ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero (by omega))⟩ x)
    hflow

-- C^∞ version: identical construction because φr and σ are both C^∞!
private lemma exists_avoid_ball_smooth {d : ℕ} (hd : 2 ≤ d)
    {R : ℝ} (hR : 0 < R) (φ : DiffBallSmooth d R) (k : ℕ) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ψ : DiffBallSmooth d R) (δ₀ : ℝ), 0 < δ₀ ∧
      (∀ j : ℕ, j ≤ k → ∀ x : Rn d,
        ‖iteratedFDeriv ℝ j ψ.1.toHomeomorph.toFun x -
         iteratedFDeriv ℝ j φ.1.toHomeomorph.toFun x‖ < ε) ∧
      ∀ f : Rn d → Rn d, ContDiff ℝ (1 : WithTop ℕ∞) f →
        (∀ x, ‖f x - ψ.1.toHomeomorph.toFun x‖ < δ₀) →
        (∀ x, ‖fderiv ℝ f x - fderiv ℝ ψ.1.toHomeomorph.toFun x‖ < δ₀) →
        ¬ IsContinuousFlowTimeOne f := by
  obtain ⟨r, hr0, hr1, hr_close⟩ := uniform_scale_close_ck
    (φ.1.contDiff_toFun.of_le (nat_le_top_enat k)) φ.2 (half_pos hε)
  let e₀ : Rn d := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let c : ℝ := (1 + r) / 2 * R
  let x₀ : Rn d := c • e₀
  have hx₀_norm : ‖x₀‖ = c := by
    rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg (by positivity)]
  let ρ : ℝ := (1 - r) / 4 * R
  have hρ_pos : 0 < ρ := by dsimp [ρ]; nlinarith
  have hdisj : ∀ x : Rn d, ‖x - x₀‖ ≤ ρ → r * R < ‖x‖ ∧ ‖x‖ < R := by
    intro x hx
    constructor
    · have := norm_sub_norm_le x₀ x
      rw [norm_sub_rev, hx₀_norm] at this; dsimp [c, ρ] at *; linarith
    · calc ‖x‖ = ‖(x - x₀) + x₀‖ := by abel_nf
        _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ ρ + c := by linarith [hx₀_norm]
        _ < R := by dsimp [c, ρ]; nlinarith
  obtain ⟨σ, N, p₀, rb, α, hσ_cd, hσ_inv_cd, hσ_orient, hσ_supp, hσ_close,
    _, hrb_pos, hα_pos, hα_lt, hσN, hσN_fd, hσ_sep, hBsub⟩ :=
    exists_smooth_periodic_bump hd x₀ hρ_pos k hk (half_pos hε)
  let φr : Rn d ≃ₜ Rn d :=
    { toFun := fun x => r • φ.1.toHomeomorph (r⁻¹ • x)
      invFun := fun y => r • φ.1.toHomeomorph.symm (r⁻¹ • y)
      left_inv := fun x => by simp [hr0.ne']
      right_inv := fun y => by simp [hr0.ne']
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hφr_cd : ContDiff ℝ (⊤ : ℕ∞) φr.toFun :=
    (φ.1.contDiff_toFun.comp (contDiff_id.const_smul r⁻¹)).const_smul r
  have hφr_inv_cd : ContDiff ℝ (⊤ : ℕ∞) φr.invFun :=
    (φ.1.contDiff_invFun.comp (contDiff_id.const_smul r⁻¹)).const_smul r
  have hφr_orient : ∀ x, 0 < LinearMap.det (fderiv ℝ φr.toFun x).toLinearMap := by
    intro x
    have hfd : fderiv ℝ φr.toFun x = fderiv ℝ φ.1.toHomeomorph.toFun (r⁻¹ • x) := by
      have h1 : HasFDerivAt (fun y : Rn d => φ.1.toHomeomorph.toFun (r⁻¹ • y))
          ((fderiv ℝ φ.1.toHomeomorph.toFun (r⁻¹ • x)).comp
            (r⁻¹ • ContinuousLinearMap.id ℝ (Rn d))) x :=
        (φ.1.contDiff_toFun.differentiable (by simp) (r⁻¹ • x)).hasFDerivAt.comp x
          ((hasFDerivAt_id x).const_smul r⁻¹)
      have h2 := h1.const_smul r
      change fderiv ℝ (r • fun y : Rn d => φ.1.toHomeomorph.toFun (r⁻¹ • y)) x = _
      rw [h2.fderiv]; ext v; simp [smul_smul, mul_inv_cancel₀ hr0.ne']
    rw [hfd]; exact φ.1.orient_pres (r⁻¹ • x)
  have hφr_eq : ∀ x, r * R ≤ ‖x‖ → φr x = x := by
    intro x hx
    change r • φ.1.toHomeomorph (r⁻¹ • x) = x
    have hrx : R ≤ ‖r⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le)]
      calc R = r⁻¹ * (r * R) := by field_simp [hr0.ne']
        _ ≤ r⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hr0.le)
    rw [φ.2 _ hrx, smul_inv_smul₀ hr0.ne']
  let h : Rn d ≃ₜ Rn d := φr.trans σ
  have hh_cd : ContDiff ℝ (⊤ : ℕ∞) h.toFun := hσ_cd.comp hφr_cd
  have hh_inv_cd : ContDiff ℝ (⊤ : ℕ∞) h.invFun := hφr_inv_cd.comp hσ_inv_cd
  have hh_orient : ∀ x, 0 < LinearMap.det (fderiv ℝ h.toFun x).toLinearMap := by
    intro x
    have h1 := ((hσ_cd.differentiable (by simp) _).hasFDerivAt.comp x
      (hφr_cd.differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ h.toFun x = _ at h1
    rw [h1]
    have hdet : LinearMap.det (((fderiv ℝ σ.toFun (φr.toFun x)).comp
          (fderiv ℝ φr.toFun x)).toLinearMap) =
        LinearMap.det (fderiv ℝ σ.toFun (φr.toFun x)).toLinearMap *
        LinearMap.det (fderiv ℝ φr.toFun x).toLinearMap :=
      map_mul LinearMap.det _ _
    rw [hdet]
    exact mul_pos (hσ_orient _) (hφr_orient x)
  have hh_supp : ∀ x, R ≤ ‖x‖ → h x = x := by
    intro x hx
    change σ (φr x) = x
    rw [hφr_eq x (by nlinarith)]
    exact hσ_supp x (by by_contra hlt; push Not at hlt; linarith [(hdisj x hlt.le).2])
  have hh_eq_σ : ∀ x, r * R < ‖x‖ → h =ᶠ[𝓝 x] σ := by
    intro x hx
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    change σ (φr y) = σ y; rw [hφr_eq y hy.le]
  have hh_eq_φr : ∀ x, ρ < ‖x - x₀‖ → h =ᶠ[𝓝 x] φr := by
    intro x hx
    by_cases hxr : ‖x‖ ≤ r * R
    · have hopen : IsOpen {y : Rn d | ρ < ‖φr y - x₀‖} :=
        isOpen_lt continuous_const ((φr.continuous.sub continuous_const).norm)
      have hx_in : ρ < ‖φr x - x₀‖ := by
        by_contra hle; push Not at hle
        have hgt := (hdisj (φr x) hle).1
        have heq := φr.injective (hφr_eq (φr x) hgt.le)
        rw [heq] at hgt; linarith
      filter_upwards [hopen.mem_nhds hx_in] with y hy
      change σ (φr y) = φr y; exact hσ_supp (φr y) hy.le
    · push Not at hxr
      have hopen : IsOpen ({y : Rn d | r * R < ‖y‖} ∩ {y : Rn d | ρ < ‖y - x₀‖}) :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
      filter_upwards [hopen.mem_nhds ⟨hxr, hx⟩] with y ⟨hy1, hy2⟩
      change σ (φr y) = φr y; rw [hφr_eq y hy1.le, hσ_supp y hy2.le]
  have hh_close : ∀ j : ℕ, j ≤ k → ∀ x : Rn d,
      ‖iteratedFDeriv ℝ j h.toFun x - iteratedFDeriv ℝ j φ.1.toHomeomorph.toFun x‖ < ε := by
    intro j hjk x
    have h1 : ‖iteratedFDeriv ℝ j h.toFun x - iteratedFDeriv ℝ j φr.toFun x‖ < ε / 2 := by
      by_cases hx : ‖x - x₀‖ ≤ ρ
      · have hgt : r * R < ‖x‖ := (hdisj x hx).1
        have hev1 : h.toFun =ᶠ[𝓝 x] σ.toFun := hh_eq_σ x hgt
        have hev2 : φr.toFun =ᶠ[𝓝 x] id := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with y hy
          exact hφr_eq y hy.le
        rw [(hev1.iteratedFDeriv ℝ j).self_of_nhds,
            (hev2.iteratedFDeriv ℝ j).self_of_nhds]
        exact hσ_close j hjk x
      · push Not at hx
        have hev1 : h.toFun =ᶠ[𝓝 x] φr.toFun := hh_eq_φr x hx
        rw [(hev1.iteratedFDeriv ℝ j).self_of_nhds, sub_self, norm_zero]
        exact half_pos hε
    calc ‖iteratedFDeriv ℝ j h.toFun x - iteratedFDeriv ℝ j φ.1.toHomeomorph.toFun x‖
        = ‖(iteratedFDeriv ℝ j h.toFun x - iteratedFDeriv ℝ j φr.toFun x) +
           (iteratedFDeriv ℝ j φr.toFun x -
            iteratedFDeriv ℝ j φ.1.toHomeomorph.toFun x)‖ := by abel_nf
      _ ≤ _ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 (hr_close j hjk x)
      _ = ε := add_halves ε
  have hσ_pres : ∀ x, ‖x - x₀‖ ≤ ρ → ‖σ x - x₀‖ ≤ ρ := by
    intro x hx; by_contra hgt; push Not at hgt
    have := σ.injective (hσ_supp (σ x) hgt.le); rw [this] at hgt; linarith
  have hh_iter_eq : ∀ (n : ℕ) (x : Rn d), ‖x - x₀‖ ≤ ρ → h^[n] x = σ^[n] x := by
    intro n; induction n with
    | zero => intro x _; rfl
    | succ n ih =>
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih x hx]
      have hmem : ‖σ^[n] x - x₀‖ ≤ ρ := by
        clear ih; induction n with
        | zero => exact hx
        | succ m ihm => rw [Function.iterate_succ_apply']; exact hσ_pres _ ihm
      change σ (φr (σ^[n] x)) = σ (σ^[n] x); rw [hφr_eq _ (hdisj _ hmem).1.le]
  have hh_fd_eq : ∀ x ∈ closedBall p₀ rb, fderiv ℝ (h^[N]) x = fderiv ℝ (σ^[N]) x := by
    intro x hx
    have hopen : IsOpen {y : Rn d | r * R < ‖y‖} := isOpen_lt continuous_const continuous_norm
    have hiter_ev : ∀ n : ℕ, h^[n] =ᶠ[𝓝 x] σ^[n] := by
      intro n; induction n with
      | zero => exact EventuallyEq.rfl
      | succ n ih =>
        have hsn_in : ‖σ^[n] x - x₀‖ ≤ ρ := by
          have hx0 : ‖x - x₀‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hBsub hx
          clear ih; induction n with
          | zero => exact hx0
          | succ m ihm => rw [Function.iterate_succ_apply']; exact hσ_pres _ ihm
        have hpre : {y : Rn d | r * R < ‖σ^[n] y‖} ∈ 𝓝 x :=
          (hopen.preimage (σ.continuous.iterate n)).mem_nhds (hdisj _ hsn_in).1
        filter_upwards [ih, hpre] with y hy hgt
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hy]
        change σ (φr (σ^[n] y)) = σ (σ^[n] y); rw [hφr_eq _ hgt.le]
    exact (hiter_ev N).fderiv_eq
  let η_tol : ℝ := min (α * rb / 2) (α / 2)
  have hh_c1 : ContDiff ℝ (1 : WithTop ℕ∞) h.toFun := hh_cd.of_le (nat_le_top_enat 1)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := iterate_c1_close h.toFun hh_c1 R hh_supp N
    (closedBall p₀ rb) (isCompact_closedBall p₀ rb) η_tol (lt_min (by positivity) (by positivity))
  let δ₀ : ℝ := min δ₁ rb
  let ψ : DiffBallSmooth d R := ⟨⟨h, hh_cd, hh_inv_cd, hh_orient, R, hR, hh_supp⟩, hh_supp⟩
  refine ⟨ψ, δ₀, lt_min hδ₁_pos hrb_pos, hh_close, fun f hf hf0 hf1 => ?_⟩
  have ⟨hc0, hc1⟩ := hδ₁ f hf
    (fun x => lt_of_lt_of_le (hf0 x) (min_le_left _ _))
    (fun x => lt_of_lt_of_le (hf1 x) (min_le_left _ _))
  refine no_continuous_flow_of_contracting_ball (hf.differentiable (by simp))
    (N := N) (p₀ := p₀) (r := rb) (K := 1 - α / 2) hrb_pos (by linarith) (by linarith) ?_ ?_ ?_
  · intro x hx
    have hhx : h^[N] x = p₀ + (1 - α) • (x - p₀) := by
      rw [hh_iter_eq N x (by simpa [mem_closedBall, dist_eq_norm] using hBsub hx), hσN x hx]
    have hdiff : ‖f^[N] x - h^[N] x‖ < α * rb / 2 := lt_of_lt_of_le (hc0 x hx) (min_le_left _ _)
    have hnorm_hx : ‖h^[N] x - p₀‖ ≤ (1 - α) * rb := by
      rw [hhx, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith)]
      rw [mem_closedBall, dist_eq_norm] at hx
      exact mul_le_mul_of_nonneg_left hx (by linarith)
    calc ‖f^[N] x - p₀‖ = ‖(f^[N] x - h^[N] x) + (h^[N] x - p₀)‖ := by abel_nf
      _ ≤ _ := norm_add_le _ _
      _ < α * rb / 2 + (1 - α) * rb := add_lt_add_of_lt_of_le hdiff hnorm_hx
      _ = (1 - α / 2) * rb := by ring
      _ < rb := by nlinarith
  · intro x hx
    have hfdh : fderiv ℝ (h^[N]) x = (1 - α) • ContinuousLinearMap.id ℝ (Rn d) := by
      rw [hh_fd_eq x hx, hσN_fd x hx]
    have hdiff : ‖fderiv ℝ (f^[N]) x - fderiv ℝ (h^[N]) x‖ < α / 2 :=
      lt_of_lt_of_le (hc1 x hx) (min_le_right _ _)
    have hnh : ‖fderiv ℝ (h^[N]) x‖ ≤ 1 - α := by
      rw [hfdh, norm_smul, Real.norm_of_nonneg (by linarith)]
      exact mul_le_of_le_one_right (by linarith) ContinuousLinearMap.norm_id_le
    calc ‖fderiv ℝ (f^[N]) x‖
        = ‖(fderiv ℝ (f^[N]) x - fderiv ℝ (h^[N]) x) + fderiv ℝ (h^[N]) x‖ := by abel_nf
      _ ≤ _ := norm_add_le _ _
      _ ≤ α / 2 + (1 - α) := by linarith
      _ = 1 - α / 2 := by ring
  · intro x hx
    have h1 : h x = σ x := hh_iter_eq 1 x (by simpa [mem_closedBall, dist_eq_norm] using hBsub hx)
    have hsep := hσ_sep x hx
    have hfx : ‖f x - h x‖ < rb := lt_of_lt_of_le (hf0 x) (min_le_right _ _)
    have htri := norm_sub_norm_le (h x - p₀) (h x - f x)
    rw [show (h x - p₀) - (h x - f x) = f x - p₀ by abel, norm_sub_rev (h x) (f x), h1] at htri
    rw [h1] at hfx
    linarith

private lemma nowhereDense_diffBallSmooth (d : ℕ) (hd : 2 ≤ d) (R : ℝ) (hR : 0 < R) :
    IsNowhereDense {φ : DiffBallSmooth d R |
      IsContinuousFlowTimeOne φ.1.toHomeomorph.toFun} := by
  refine isNowhereDense_of_local_avoid fun φ U hU => ?_
  rw [mem_nhds_diffBallSmooth_iff] at hU
  obtain ⟨k, ε, hk, hε, hεU⟩ := hU
  obtain ⟨ψ, δ₀, hδ₀, hclose, havoid⟩ := exists_avoid_ball_smooth hd hR φ k hk hε
  refine ⟨ψ, hεU ψ hclose,
    {g : DiffBallSmooth d R | ∀ j ≤ 1, ∀ x,
      ‖iteratedFDeriv ℝ j g.1.toHomeomorph.toFun x -
       iteratedFDeriv ℝ j ψ.1.toHomeomorph.toFun x‖ < δ₀},
    mem_nhds_diffBallSmooth_iff.mpr ⟨1, δ₀, le_rfl, hδ₀, fun g hg => hg⟩, ?_⟩
  rw [Set.disjoint_left]
  intro g hg hflow
  exact havoid g.1.toHomeomorph.toFun (g.1.contDiff_toFun.of_le (nat_le_top_enat 1))
    (fun x => by rw [norm_sub_eq_iteratedFDeriv_zero]; exact hg 0 (by omega) x)
    (fun x => by rw [norm_fderiv_sub_eq_iteratedFDeriv_one]; exact hg 1 le_rfl x)
    hflow

private lemma nowhereDense_diffCompactSmooth (d : ℕ) (hd : 2 ≤ d) :
    IsNowhereDense {φ : DiffCompactSmooth d |
      IsContinuousFlowTimeOne φ.toHomeomorph.toFun} := by
  refine isNowhereDense_of_local_avoid fun φ U hU => ?_
  rw [mem_nhds_diffCompactSmooth_iff] at hU
  obtain ⟨k, ε, hk, hε, hεU⟩ := hU
  obtain ⟨R, hR, hsupp⟩ := φ.exists_support
  obtain ⟨ψ, δ₀, hδ₀, hclose, havoid⟩ := exists_avoid_ball_smooth hd hR ⟨φ, hsupp⟩ k hk hε
  refine ⟨ψ.1, hεU ψ.1 hclose,
    {g : DiffCompactSmooth d | ∀ j ≤ 1, ∀ x,
      ‖iteratedFDeriv ℝ j g.toHomeomorph.toFun x -
       iteratedFDeriv ℝ j ψ.1.toHomeomorph.toFun x‖ < δ₀},
    mem_nhds_diffCompactSmooth_iff.mpr ⟨1, δ₀, le_rfl, hδ₀, fun g hg => hg⟩, ?_⟩
  rw [Set.disjoint_left]
  intro g hg hflow
  exact havoid g.toHomeomorph.toFun (g.contDiff_toFun.of_le (nat_le_top_enat 1))
    (fun x => by rw [norm_sub_eq_iteratedFDeriv_zero]; exact hg 0 (by omega) x)
    (fun x => by rw [norm_fderiv_sub_eq_iteratedFDeriv_one]; exact hg 1 le_rfl x)
    hflow

end Mo489123Part2

namespace Mo489123Part3

open OMA.S_mo_489123 Filter Metric Set Topology

private lemma gronwall_exp {u u' : ℝ → ℝ} {C a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt u (u' t) t)
    (hle : ∀ t ∈ Icc a b, u' t ≤ C * u t) :
    u b ≤ Real.exp (C * (b - a)) * u a := by
  let v : ℝ → ℝ := fun t => Real.exp (-C * t) * u t
  have hv_deriv : ∀ t ∈ Icc a b,
      HasDerivAt v (Real.exp (-C * t) * (u' t - C * u t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => Real.exp (-C * s)) (Real.exp (-C * t) * (-C)) t := by
      have hlin : HasDerivAt (fun s : ℝ => -C * s) (-C) t := by
        simpa using (hasDerivAt_id t).const_mul (-C)
      exact hlin.exp
    have hm := h1.mul (hderiv t ht)
    have hval : Real.exp (-C * t) * (-C) * u t + Real.exp (-C * t) * u' t =
        Real.exp (-C * t) * (u' t - C * u t) := by ring
    rwa [hval] at hm
  have hba : v b ≤ v a := by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope v
        (fun t => Real.exp (-C * t) * (u' t - C * u t)) hlt
        (fun t ht => (hv_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => hv_deriv t ⟨ht.1.le, ht.2.le⟩)
      have hnonpos : Real.exp (-C * c) * (u' c - C * u c) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (sub_nonpos.mpr (hle c ⟨hc.1.le, hc.2.le⟩))
      rw [hslope, div_le_iff₀ (sub_pos.mpr hlt), zero_mul] at hnonpos
      linarith
  dsimp [v] at hba
  calc u b = Real.exp (C * b) * (Real.exp (-C * b) * u b) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (C * b) * (Real.exp (-C * a) * u a) :=
        mul_le_mul_of_nonneg_left hba (Real.exp_pos _).le
    _ = Real.exp (C * (b - a)) * u a := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma gronwall_exp_lower {u u' : ℝ → ℝ} {C a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt u (u' t) t)
    (hge : ∀ t ∈ Icc a b, C * u t ≤ u' t) :
    Real.exp (C * (b - a)) * u a ≤ u b := by
  have h := gronwall_exp (u := fun t => -u t) (u' := fun t => -u' t) (C := C) hab
    (fun t ht => (hderiv t ht).neg) (fun t ht => by linarith [hge t ht])
  linarith

private lemma hasDerivAt_sub_const_sq {f : ℝ → ℝ} {f' r t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s - r) ^ 2) (2 * (f t - r) * f') t := by
  have h1 := h.sub_const r
  have h2 := h1.mul h1
  have hfun : ((fun x => f x - r) * fun x => f x - r) = fun s => (f s - r) ^ 2 :=
    funext fun s => (sq _).symm
  rw [hfun] at h2
  have hval : f' * (f t - r) + (f t - r) * f' = 2 * (f t - r) * f' := by ring
  rwa [hval] at h2

-- Uniqueness at an equilibrium of a C¹ vector field on ℝ
private lemma ode_eq_const_of_zero {X : ℝ → ℝ} (hX : ContDiff ℝ (1 : WithTop ℕ∞) X)
    {y : ℝ → ℝ} {a b r : ℝ} (_hab : a ≤ b) (hXr : X r = 0)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (X (y t)) t) (hya : y a = r) :
    ∀ t ∈ Icc a b, y t = r := by
  have hy_cont : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hy_cont).isBounded.subset_closedBall r
  obtain ⟨K, hK⟩ := (isCompact_closedBall r (max M 1)).exists_bound_of_continuousOn
    (hX.continuous_deriv (by simp)).norm.continuousOn
  let K' : ℝ := max K 0
  have hX_lip : ∀ z ∈ closedBall r (max M 1), |X z| ≤ K' * |z - r| := by
    intro z hz
    rcases eq_or_ne z r with rfl | hne
    · simp [hXr]
    · have hseg : ∀ w ∈ uIcc r z, |deriv X w| ≤ K' := by
        intro w hw
        have hw_mem : w ∈ closedBall r (max M 1) := by
          rw [mem_closedBall, Real.dist_eq] at hz ⊢
          rcases le_or_gt r z with hrz | hzr
          · rw [uIcc_of_le hrz] at hw; rw [abs_le] at hz ⊢; constructor <;> linarith [hw.1, hw.2]
          · rw [uIcc_of_ge hzr.le] at hw; rw [abs_le] at hz ⊢; constructor <;> linarith [hw.1, hw.2]
        have := hK w hw_mem
        rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs] at this
        exact le_trans this (le_max_left _ _)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope X (deriv X) hlt
          (hX.continuous.continuousOn) (fun w _ => (hX.differentiable (by simp) w).hasDerivAt)
        rw [hXr] at hslope
        have hc_mem : c ∈ uIcc r z := by
          rw [uIcc_of_ge hlt.le]; exact ⟨hc.1.le, hc.2.le⟩
        have hderiv_le : |deriv X c| ≤ K' := hseg c hc_mem
        have h1 : |X z| = |deriv X c| * |z - r| := by
          have : X z = -(deriv X c * (r - z)) := by
            have := (div_eq_iff (sub_pos.mpr hlt).ne').mp hslope.symm; linarith
          rw [this, abs_neg, abs_mul, abs_sub_comm]
        rw [h1]
        exact mul_le_mul_of_nonneg_right hderiv_le (abs_nonneg _)
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope X (deriv X) hgt
          (hX.continuous.continuousOn) (fun w _ => (hX.differentiable (by simp) w).hasDerivAt)
        rw [hXr, sub_zero] at hslope
        have hc_mem : c ∈ uIcc r z := by
          rw [uIcc_of_le hgt.le]; exact ⟨hc.1.le, hc.2.le⟩
        have h1 : |X z| = |deriv X c| * |z - r| := by
          have : X z = deriv X c * (z - r) :=
            (div_eq_iff (sub_pos.mpr hgt).ne').mp hslope.symm
          rw [this, abs_mul]
        rw [h1]
        exact mul_le_mul_of_nonneg_right (hseg c hc_mem) (abs_nonneg _)
  let u : ℝ → ℝ := fun t => (y t - r) ^ 2
  have hu_d : ∀ t ∈ Icc a b, HasDerivAt u (2 * (y t - r) * X (y t)) t :=
    fun t ht => hasDerivAt_sub_const_sq (hy t ht)
  have hu_le : ∀ t ∈ Icc a b, 2 * (y t - r) * X (y t) ≤ (2 * K') * u t := by
    intro t ht
    have hyt : y t ∈ closedBall r (max M 1) := by
      have hm := hM ⟨t, ht, rfl⟩
      exact closedBall_subset_closedBall (le_max_left _ _) hm
    have h1 : |y t - r| * |X (y t)| ≤ K' * (y t - r) ^ 2 := by
      calc |y t - r| * |X (y t)| ≤ |y t - r| * (K' * |y t - r|) :=
            mul_le_mul_of_nonneg_left (hX_lip _ hyt) (abs_nonneg _)
        _ = K' * |y t - r| ^ 2 := by ring
        _ = K' * (y t - r) ^ 2 := by rw [sq_abs]
    have h2 : (y t - r) * X (y t) ≤ |y t - r| * |X (y t)| := by
      rw [← abs_mul]; exact le_abs_self _
    dsimp [u]; linarith
  intro t ht
  have hgb := gronwall_exp ht.1 (fun s hs => hu_d s ⟨hs.1, hs.2.trans ht.2⟩)
    (fun s hs => hu_le s ⟨hs.1, hs.2.trans ht.2⟩)
  have hua : u a = 0 := by simp [u, hya]
  rw [hua, mul_zero] at hgb
  have h0 : (y t - r) ^ 2 = 0 := le_antisymm hgb (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)

-- Replace the 2 tiny h0 placeholders directly with parameter h0:
private lemma flow_eq_const_of_zero {X : ℝ → ℝ} (hX : ContDiff ℝ (1 : WithTop ℕ∞) X)
    {Φ : ℝ → ℝ → ℝ} (h0 : ∀ x, Φ 0 x = x)
    (hderiv : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t)
    {r : ℝ} (hXr : X r = 0) : ∀ t : ℝ, Φ t r = r := by
  intro t
  by_cases ht : 0 ≤ t
  · exact ode_eq_const_of_zero hX ht hXr (fun s _ => hderiv s r) (h0 r) t ⟨ht, le_rfl⟩
  · push Not at ht
    have hneg : ∀ s : ℝ, HasDerivAt (fun u => Φ (-u) r) ((-X) (Φ (-s) r)) s := by
      intro s
      have h1 : HasDerivAt (fun u => Φ (-u) r) (X (Φ (-s) r) * (-1)) s :=
        (hderiv (-s) r).comp s (hasDerivAt_neg s)
      rw [mul_neg_one] at h1
      exact h1
    have hXr' : (-X) r = 0 := by simp [hXr]
    have h := ode_eq_const_of_zero (X := -X) hX.neg (y := fun u => Φ (-u) r) (r := r)
      (by linarith : 0 ≤ -t) hXr' (fun s _ => hneg s) (by simp [h0 r]) (-t) ⟨by linarith, le_rfl⟩
    simpa using h

private lemma flow_strictMono_of_pos {X : ℝ → ℝ} (hX : ContDiff ℝ (1 : WithTop ℕ∞) X)
    {Φ : ℝ → ℝ → ℝ} (h0 : ∀ x, Φ 0 x = x)
    (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hderiv : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t)
    {r : ℝ} (hgt : r < Φ 1 r) : 0 < X r := by
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with hzero | hneg
  · linarith [flow_eq_const_of_zero hX h0 hderiv hzero 1]
  · have hne : ∀ t ∈ Icc (0 : ℝ) 1, X (Φ t r) ≠ 0 := by
      intro t _ hXt
      have hc := flow_eq_const_of_zero hX h0 hderiv hXt (-t)
      rw [← hadd, neg_add_cancel, h0] at hc
      rw [← hc] at hXt
      linarith
    have hneg_all : ∀ t ∈ Icc (0 : ℝ) 1, X (Φ t r) < 0 := by
      intro t ht
      by_contra hge
      push Not at hge
      have hcont : ContinuousOn (fun s => X (Φ s r)) (Icc 0 t) :=
        hX.continuous.comp_continuousOn fun s _ => (hderiv s r).continuousAt.continuousWithinAt
      have h0mem : (0 : ℝ) ∈ Icc (X (Φ 0 r)) (X (Φ t r)) := by
        rw [h0]; exact ⟨hneg.le, hge⟩
      obtain ⟨s, hs, hXs⟩ := intermediate_value_Icc ht.1 hcont h0mem
      exact hne s ⟨hs.1, hs.2.trans ht.2⟩ hXs
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => Φ s r)
      (fun s => X (Φ s r)) (by norm_num : (0 : ℝ) < 1)
      (fun s _ => (hderiv s r).continuousAt.continuousWithinAt)
      (fun s _ => hderiv s r)
    rw [sub_zero, div_one, h0] at hslope
    linarith [hneg_all c ⟨hc.1.le, hc.2.le⟩]

-- Key 1D identity: at a fixed point a of a C¹ flow with Φ t a = a, exp(X'(a)) = φ'(a)
private lemma exp_deriv_eq_deriv_timeOne {X φ : ℝ → ℝ}
    (hX : ContDiff ℝ (1 : WithTop ℕ∞) X) (hφ_diff : Differentiable ℝ φ)
    {Φ : ℝ → ℝ → ℝ} (h0 : ∀ x, Φ 0 x = x)
    (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hderiv : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t)
    (h1 : ∀ x, Φ 1 x = φ x) {a : ℝ} (hfix : ∀ t : ℝ, Φ t a = a) :
    Real.exp (deriv X a) = deriv φ a := by
  have hXa : X a = 0 := by
    have hd := hderiv 0 a
    have hconst : HasDerivAt (fun _ : ℝ => a) 0 0 := hasDerivAt_const 0 a
    have heq : (fun s => Φ s a) = fun _ => a := funext hfix
    rw [heq] at hd
    simpa [hfix 0] using hd.unique hconst
  set c := deriv X a
  have hXc : HasDerivAt X c a := (hX.differentiable (by simp) a).hasDerivAt
  obtain ⟨K, hK⟩ := (isCompact_closedBall a 1).exists_bound_of_continuousOn
    (hX.continuous_deriv (by simp)).norm.continuousOn
  let K' : ℝ := max K 1
  have hK'_pos : 0 < K' := by positivity
  have hX_bound : ∀ y ∈ closedBall a 1, |X y| ≤ K' * |y - a| := by
    intro y hy
    rcases eq_or_ne y a with rfl | hne
    · simp [hXa]
    · have hseg : ∀ w ∈ uIcc a y, |deriv X w| ≤ K' := fun w hw => by
        have hw' : w ∈ closedBall a 1 := by
          rw [mem_closedBall, Real.dist_eq] at hy ⊢
          rcases le_or_gt a y with hay | hya
          · rw [uIcc_of_le hay] at hw; rw [abs_le] at hy ⊢; constructor <;> linarith [hw.1, hw.2]
          · rw [uIcc_of_ge hya.le] at hw; rw [abs_le] at hy ⊢; constructor <;> linarith [hw.1, hw.2]
        have := hK w hw'
        rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs] at this
        exact le_trans this (le_max_left _ _)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨w, hw, hsl⟩ := exists_hasDerivAt_eq_slope X (deriv X) hlt
          hX.continuous.continuousOn (fun z _ => (hX.differentiable (by simp) z).hasDerivAt)
        rw [hXa] at hsl
        have : X y = -(deriv X w * (a - y)) := by
          have := (div_eq_iff (sub_pos.mpr hlt).ne').mp hsl.symm; linarith
        rw [this, abs_neg, abs_mul, abs_sub_comm]
        exact mul_le_mul_of_nonneg_right
          (hseg w (by rw [uIcc_of_ge hlt.le]; exact ⟨hw.1.le, hw.2.le⟩)) (abs_nonneg _)
      · obtain ⟨w, hw, hsl⟩ := exists_hasDerivAt_eq_slope X (deriv X) hgt
          hX.continuous.continuousOn (fun z _ => (hX.differentiable (by simp) z).hasDerivAt)
        rw [hXa, sub_zero] at hsl
        have : X y = deriv X w * (y - a) :=
          (div_eq_iff (sub_pos.mpr hgt).ne').mp hsl.symm
        rw [this, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (hseg w (by rw [uIcc_of_le hgt.le]; exact ⟨hw.1.le, hw.2.le⟩)) (abs_nonneg _)
  have hstay : ∀ x : ℝ, |x - a| < Real.exp (-K') → ∀ t ∈ Icc (0 : ℝ) 1,
      |Φ t x - a| ≤ Real.exp (K' * t) * |x - a| := by
    intro x hx
    -- Show Φ t x ∈ closedBall a 1 for all t ∈ [0, 1] by first exit time
    have hin : ∀ t ∈ Icc (0 : ℝ) 1, |Φ t x - a| < 1 := by
      by_contra hnot
      push Not at hnot
      let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | 1 ≤ |Φ t x - a|}
      have hSne : S.Nonempty := hnot
      have hScl : IsClosed S :=
        isClosed_Icc.inter (isClosed_le continuous_const
          ((continuous_iff_continuousAt.mpr fun t =>
            (hderiv t x).continuousAt).sub continuous_const).abs)
      have hSbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
      let t₀ := sInf S
      have ht₀_mem : t₀ ∈ S := hScl.csInf_mem hSne hSbdd
      have ht₀_pos : 0 < t₀ := by
        rcases eq_or_lt_of_le ht₀_mem.1.1 with heq | hlt
        · have : 1 ≤ |x - a| := by simpa [← heq, h0] using ht₀_mem.2
          have : Real.exp (-K') ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          linarith
        · exact hlt
      have hsub : ∀ s ∈ Icc 0 t₀, |Φ s x - a| ≤ 1 := by
        intro s hs
        by_contra hgt
        push Not at hgt
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · -- by continuity get s' < t₀ with |Φ s' x - a| > 1
          have hcont_at : ContinuousAt (fun u => |Φ u x - a|) t₀ :=
            ((hderiv t₀ x).continuousAt.sub continuousAt_const).abs
          have hmem : {u | 1 < |Φ u x - a|} ∈ 𝓝 t₀ :=
            hcont_at.preimage_mem_nhds ((isOpen_lt continuous_const continuous_id).mem_nhds hgt)
          rw [Metric.mem_nhds_iff] at hmem
          obtain ⟨δ, hδ, hδm⟩ := hmem
          let s' := max 0 (t₀ - δ / 2)
          have hs'_lt : s' < t₀ := max_lt ht₀_pos (by linarith)
          have hs'_in : s' ∈ S := ⟨⟨le_max_left _ _, hs'_lt.le.trans ht₀_mem.1.2⟩,
            (hδm (by
              rw [mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
              linarith [le_max_right 0 (t₀ - δ / 2)])).le⟩
          exact not_lt_of_ge (csInf_le hSbdd hs'_in) hs'_lt
        · exact not_lt_of_ge (csInf_le hSbdd ⟨⟨hs.1, hlt.le.trans ht₀_mem.1.2⟩, hgt.le⟩) hlt
      let u : ℝ → ℝ := fun s => (Φ s x - a) ^ 2
      have hgb := gronwall_exp ht₀_mem.1.1 (C := 2 * K')
        (u := u) (u' := fun s => 2 * (Φ s x - a) * X (Φ s x))
        (fun s _ => hasDerivAt_sub_const_sq (hderiv s x))
        (fun s hs => by
          have hb := hX_bound (Φ s x) (by simpa [mem_closedBall, Real.dist_eq] using hsub s hs)
          have h1 : (Φ s x - a) * X (Φ s x) ≤ |Φ s x - a| * |X (Φ s x)| := by
            rw [← abs_mul]; exact le_abs_self _
          have h2 : |Φ s x - a| * |X (Φ s x)| ≤ K' * (Φ s x - a) ^ 2 := by
            calc |Φ s x - a| * |X (Φ s x)| ≤ |Φ s x - a| * (K' * |Φ s x - a|) :=
                  mul_le_mul_of_nonneg_left hb (abs_nonneg _)
              _ = K' * |Φ s x - a| ^ 2 := by ring
              _ = K' * (Φ s x - a) ^ 2 := by rw [sq_abs]
          dsimp [u]; linarith)
      have h1 : (1 : ℝ) ≤ u t₀ := by
        dsimp [u]; nlinarith [ht₀_mem.2, abs_nonneg (Φ t₀ x - a), sq_abs (Φ t₀ x - a)]
      have h2 : u 0 < Real.exp (-2 * K') := by
        dsimp [u]; rw [h0, ← sq_abs]
        have : |x - a| ^ 2 < Real.exp (-K') ^ 2 :=
          sq_lt_sq' (by linarith [abs_nonneg (x - a), Real.exp_pos (-K')]) hx
        calc |x - a| ^ 2 < Real.exp (-K') ^ 2 := this
          _ = Real.exp (-2 * K') := by rw [← Real.exp_nat_mul]; congr 1; ring
      have h3 : Real.exp (2 * K' * (t₀ - 0)) ≤ Real.exp (2 * K') :=
        Real.exp_le_exp.mpr (by nlinarith [ht₀_mem.1.2])
      have h4 : Real.exp (2 * K' * (t₀ - 0)) * u 0 < 1 := by
        calc Real.exp (2 * K' * (t₀ - 0)) * u 0
            ≤ Real.exp (2 * K') * u 0 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
          _ < Real.exp (2 * K') * Real.exp (-2 * K') :=
              mul_lt_mul_of_pos_left h2 (Real.exp_pos _)
          _ = 1 := by rw [← Real.exp_add]; simp
      linarith
    intro t ht
    let u : ℝ → ℝ := fun s => (Φ s x - a) ^ 2
    have hgb := gronwall_exp ht.1 (C := 2 * K')
      (u := u) (u' := fun s => 2 * (Φ s x - a) * X (Φ s x))
      (fun s _ => hasDerivAt_sub_const_sq (hderiv s x))
      (fun s hs => by
        have hb := hX_bound (Φ s x)
          (by simpa [mem_closedBall, Real.dist_eq] using (hin s ⟨hs.1, hs.2.trans ht.2⟩).le)
        have h1 : (Φ s x - a) * X (Φ s x) ≤ |Φ s x - a| * |X (Φ s x)| := by
          rw [← abs_mul]; exact le_abs_self _
        have h2 : |Φ s x - a| * |X (Φ s x)| ≤ K' * (Φ s x - a) ^ 2 := by
          calc |Φ s x - a| * |X (Φ s x)| ≤ |Φ s x - a| * (K' * |Φ s x - a|) :=
                mul_le_mul_of_nonneg_left hb (abs_nonneg _)
            _ = K' * |Φ s x - a| ^ 2 := by ring
            _ = K' * (Φ s x - a) ^ 2 := by rw [sq_abs]
        dsimp [u]; linarith)
    dsimp [u] at hgb; rw [h0, sub_zero] at hgb
    have hsq : |Φ t x - a| ^ 2 ≤ (Real.exp (K' * t) * |x - a|) ^ 2 := by
      rw [sq_abs, mul_pow, sq_abs, ← Real.exp_nat_mul]
      simpa [show (2 : ℝ) * (K' * t) = 2 * K' * t by ring] using hgb
    have hnn : 0 ≤ Real.exp (K' * t) * |x - a| := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
    nlinarith [sq_nonneg (|Φ t x - a| - Real.exp (K' * t) * |x - a|)]
  -- Now squeeze deriv φ a between exp(c - η) and exp(c + η) for all η > 0
  have hbound_eta : ∀ η : ℝ, 0 < η →
      Real.exp (c - η) ≤ deriv φ a ∧ deriv φ a ≤ Real.exp (c + η) := by
    intro η hη
    have hXc_tend := hXc.tendsto_slope_zero
    rw [Metric.tendsto_nhds] at hXc_tend
    have hev := hXc_tend η hη
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := hev
    let δ₂ : ℝ := min (Real.exp (-K')) (δ₁ * Real.exp (-K'))
    have hδ₂ : 0 < δ₂ := lt_min (Real.exp_pos _) (by positivity)
    have hstep : ∀ x : ℝ, a < x → x - a < δ₂ →
        Real.exp (c - η) * (x - a) ≤ φ x - a ∧ φ x - a ≤ Real.exp (c + η) * (x - a) := by
      intro x hax hxδ
      have hxa_pos : 0 < x - a := sub_pos.mpr hax
      have hpos_t : ∀ t ∈ Icc (0 : ℝ) 1, a < Φ t x := by
        intro t ht
        by_contra hle
        push Not at hle
        have hcont : ContinuousOn (fun s => Φ s x) (Icc 0 t) :=
          fun s _ => (hderiv s x).continuousAt.continuousWithinAt
        obtain ⟨s, _, hFs⟩ := intermediate_value_Icc' ht.1 hcont ⟨hle, by rw [h0]; exact hax.le⟩
        have hc := flow_eq_const_of_zero hX h0 hderiv hXa (-s)
        have hback : Φ (-s) (Φ s x) = x := by rw [← hadd, neg_add_cancel, h0]
        dsimp only at hFs; rw [hFs] at hback
        linarith
      have hclose_t : ∀ t ∈ Icc (0 : ℝ) 1, |Φ t x - a| < δ₁ := by
        intro t ht
        have h1 := hstay x
          (by rw [abs_of_pos hxa_pos]; exact lt_of_lt_of_le hxδ (min_le_left _ _)) t ht
        have h2 : Real.exp (K' * t) ≤ Real.exp K' := Real.exp_le_exp.mpr (by nlinarith [ht.2])
        calc |Φ t x - a| ≤ Real.exp (K' * t) * |x - a| := h1
          _ ≤ Real.exp K' * (x - a) := by rw [abs_of_pos hxa_pos]; gcongr
          _ < Real.exp K' * (δ₁ * Real.exp (-K')) :=
              mul_lt_mul_of_pos_left (lt_of_lt_of_le hxδ (min_le_right _ _)) (Real.exp_pos _)
          _ = δ₁ := by rw [mul_comm δ₁, ← mul_assoc, ← Real.exp_add]; simp
      have hX_sq : ∀ t ∈ Icc (0 : ℝ) 1,
          (c - η) * (Φ t x - a) ≤ X (Φ t x) ∧ X (Φ t x) ≤ (c + η) * (Φ t x - a) := by
        intro t ht
        set h := Φ t x - a
        have hh_pos : 0 < h := sub_pos.mpr (hpos_t t ht)
        have hh_lt : dist h 0 < δ₁ := by simpa [Real.dist_eq] using hclose_t t ht
        have hsl := hδ₁_prop hh_lt (mem_compl_singleton_iff.mpr hh_pos.ne')
        rw [Real.dist_eq, smul_eq_mul, show a + h = Φ t x by dsimp [h]; ring, hXa, sub_zero] at hsl
        rw [abs_lt] at hsl
        constructor
        · have hm := mul_le_mul_of_nonneg_right hsl.1.le hh_pos.le
          rw [sub_mul, mul_comm h⁻¹, mul_assoc, inv_mul_cancel₀ hh_pos.ne', mul_one] at hm
          linarith
        · have hm := mul_le_mul_of_nonneg_right hsl.2.le hh_pos.le
          rw [sub_mul, mul_comm h⁻¹, mul_assoc, inv_mul_cancel₀ hh_pos.ne', mul_one] at hm
          linarith
      constructor
      · have := gronwall_exp_lower (show (0 : ℝ) ≤ 1 by norm_num)
          (u := fun t => Φ t x - a) (u' := fun t => X (Φ t x)) (C := c - η)
          (fun t _ => (hderiv t x).sub_const a) (fun t ht => (hX_sq t ht).1)
        simpa [h0, h1] using this
      · have := gronwall_exp (show (0 : ℝ) ≤ 1 by norm_num)
          (u := fun t => Φ t x - a) (u' := fun t => X (Φ t x)) (C := c + η)
          (fun t _ => (hderiv t x).sub_const a) (fun t ht => (hX_sq t ht).2)
        simpa [h0, h1] using this
    have hφa : φ a = a := by rw [← h1, hfix 1]
    have htend : Tendsto (fun t : ℝ => t⁻¹ * (φ (a + t) - a)) (𝓝[>] 0) (𝓝 (deriv φ a)) := by
      have := (hφ_diff a).hasDerivAt.tendsto_slope_zero_right
      simpa [smul_eq_mul, hφa] using this
    constructor
    · refine ge_of_tendsto htend ?_
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      refine ⟨δ₂, hδ₂, fun t ht htp => ?_⟩
      have htp' : 0 < t := htp
      have h := (hstep (a + t) (by linarith) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos htp'] at ht; linarith)).1
      rw [add_sub_cancel_left] at h
      calc Real.exp (c - η) = t⁻¹ * (Real.exp (c - η) * t) := by field_simp [htp'.ne']
        _ ≤ t⁻¹ * (φ (a + t) - a) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr htp'.le)
    · refine le_of_tendsto htend ?_
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      refine ⟨δ₂, hδ₂, fun t ht htp => ?_⟩
      have htp' : 0 < t := htp
      have h := (hstep (a + t) (by linarith) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos htp'] at ht; linarith)).2
      rw [add_sub_cancel_left] at h
      calc t⁻¹ * (φ (a + t) - a) ≤ t⁻¹ * (Real.exp (c + η) * t) :=
            mul_le_mul_of_nonneg_left h (inv_nonneg.mpr htp'.le)
        _ = Real.exp (c + η) := by field_simp [htp'.ne']
  have hl : Real.exp c ≤ deriv φ a := by
    have ht : Tendsto (fun n : ℕ => Real.exp (c - (1 : ℝ) / (n + 1))) atTop (𝓝 (Real.exp c)) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hsub : Tendsto (fun n : ℕ => c - (1 : ℝ) / (n + 1)) atTop (𝓝 c) := by
        simpa [sub_zero] using (tendsto_const_nhds (x := c)).sub h0
      exact (Real.continuous_exp.tendsto c).comp hsub
    exact le_of_tendsto ht (Eventually.of_forall fun n => (hbound_eta _ (by positivity)).1)
  have hu : deriv φ a ≤ Real.exp c := by
    have ht : Tendsto (fun n : ℕ => Real.exp (c + (1 : ℝ) / (n + 1))) atTop (𝓝 (Real.exp c)) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hadd' : Tendsto (fun n : ℕ => c + (1 : ℝ) / (n + 1)) atTop (𝓝 c) := by
        simpa [add_zero] using (tendsto_const_nhds (x := c)).add h0
      exact (Real.continuous_exp.tendsto c).comp hadd'
    exact ge_of_tendsto ht (Eventually.of_forall fun n => (hbound_eta _ (by positivity)).2)
  exact le_antisymm hl hu

-- Shared helper from part1/part2 (already proved green):
private lemma isNowhereDense_of_closed_in_open {X : Type*} [TopologicalSpace X]
    {V F : Set X} (hV : IsOpen V) (hFsub : F ⊆ V)
    (hFcl : ∀ x ∈ V, x ∈ closure F → x ∈ F)
    (hAvoid : ∀ x ∈ F, ∀ U ∈ 𝓝 x, ∃ y ∈ U, y ∈ V ∧ y ∉ F) :
    IsNowhereDense F := by
  rw [IsNowhereDense, interior_eq_empty_iff_dense_compl, dense_iff_inter_open]
  intro U hU hUne
  by_cases hUV : (U ∩ V).Nonempty
  · obtain ⟨x, hxU, hxV⟩ := hUV
    by_cases hxcl : x ∈ closure F
    · have hxF : x ∈ F := hFcl x hxV hxcl
      obtain ⟨y, hyU, hyV, hyF⟩ := hAvoid x hxF (U ∩ V) ((hU.inter hV).mem_nhds ⟨hxU, hxV⟩)
      have hy_not_cl : y ∉ closure F := fun h => hyF (hFcl y hyV h)
      exact ⟨y, hyU.1, hy_not_cl⟩
    · exact ⟨x, hxU, hxcl⟩
  · obtain ⟨x, hxU⟩ := hUne
    refine ⟨x, hxU, fun hxcl => ?_⟩
    rw [_root_.mem_closure_iff] at hxcl
    obtain ⟨y, hyU, hyF⟩ := hxcl U hU hxU
    exact hUV ⟨y, hyU, hFsub hyF⟩

-- Linear isometry between ℝ¹ and ℝ
private noncomputable def e1 : Rn 1 ≃ₗᵢ[ℝ] ℝ where
  toFun x := x.ofLp 0
  invFun t := EuclideanSpace.single 0 t
  left_inv x := by ext i; fin_cases i; simp
  right_inv t := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq]
    change |x.ofLp 0| = _
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma hasDerivAt_e1_comp {f : ℝ → Rn 1} {v : Rn 1} {t : ℝ}
    (hf : HasDerivAt f v t) : HasDerivAt (fun s => e1 (f s)) (e1 v) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have hcomp := e1.continuous.continuousAt.tendsto.comp hf
  refine hcomp.congr fun s => ?_
  change e1 (s⁻¹ • (f (t + s) - f t)) = s⁻¹ • (e1 (f (t + s)) - e1 (f t))
  rw [map_smul, map_sub]

private lemma e1_symm_eq_smul (t : ℝ) : e1.symm t = t • e1.symm 1 := by
  have := e1.symm.map_smul t (1 : ℝ)
  simpa using this

private lemma clm_rn1_eq_smul (L : Rn 1 →L[ℝ] Rn 1) (v : Rn 1) :
    L v = (e1 (L (e1.symm 1))) • v := by
  have hv : v = (e1 v) • e1.symm 1 := by
    conv_lhs => rw [← e1.symm_apply_apply v]
    exact e1_symm_eq_smul (e1 v)
  have h1 : L (e1.symm 1) = (e1 (L (e1.symm 1))) • e1.symm 1 := by
    conv_lhs => rw [← e1.symm_apply_apply (L (e1.symm 1))]
    exact e1_symm_eq_smul _
  conv_lhs => rw [hv, L.map_smul, h1, smul_smul, mul_comm, ← smul_smul, ← hv]

private lemma clm_rn1_opNorm (L : Rn 1 →L[ℝ] Rn 1) :
    ‖L‖ = |e1 (L (e1.symm 1))| := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound L (abs_nonneg _) fun v => ?_
    rw [clm_rn1_eq_smul L v, norm_smul, Real.norm_eq_abs]
  · calc |e1 (L (e1.symm 1))| = ‖L (e1.symm 1)‖ := by rw [← Real.norm_eq_abs, e1.norm_map]
      _ ≤ ‖L‖ * ‖e1.symm 1‖ := L.le_opNorm _
      _ = ‖L‖ := by rw [e1.symm.norm_map]; simp

private lemma clm_rn1_det (L : Rn 1 →L[ℝ] Rn 1) :
    LinearMap.det L.toLinearMap = e1 (L (e1.symm 1)) := by
  have hL : L.toLinearMap = (e1 (L (e1.symm 1))) • LinearMap.id := by
    ext v; exact congrArg (fun z : Rn 1 => z.ofLp _) (clm_rn1_eq_smul L v)
  rw [hL, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin, pow_one]

private noncomputable def to1D (φ : DiffCompact 1 1) : ℝ ≃ₜ ℝ where
  toFun t := e1 (φ.toHomeomorph (e1.symm t))
  invFun t := e1 (φ.toHomeomorph.symm (e1.symm t))
  left_inv t := by simp
  right_inv t := by simp
  continuous_toFun := e1.continuous.comp (φ.toHomeomorph.continuous.comp e1.symm.continuous)
  continuous_invFun := e1.continuous.comp (φ.toHomeomorph.symm.continuous.comp e1.symm.continuous)

private lemma to1D_contDiff (φ : DiffCompact 1 1) :
    ContDiff ℝ (1 : WithTop ℕ∞) (to1D φ) :=
  e1.toContinuousLinearEquiv.contDiff.comp
    (φ.contDiff_toFun.comp e1.symm.toContinuousLinearEquiv.contDiff)

private lemma to1D_hasDerivAt (φ : DiffCompact 1 1) (t : ℝ) :
    HasDerivAt (to1D φ) (e1 (fderiv ℝ φ.toHomeomorph.toFun (e1.symm t) (e1.symm 1))) t := by
  have h0 : HasDerivAt (fun s : ℝ => e1.symm s) (e1.symm 1) t := by
    simpa using e1.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
  have h1 : HasFDerivAt φ.toHomeomorph.toFun
      (fderiv ℝ φ.toHomeomorph.toFun (e1.symm t)) (e1.symm t) :=
    (φ.contDiff_toFun.differentiable (by simp) (e1.symm t)).hasFDerivAt
  have h2 := h1.comp_hasDerivAt t h0
  exact hasDerivAt_e1_comp h2

private lemma to1D_deriv (φ : DiffCompact 1 1) (t : ℝ) :
    deriv (to1D φ) t = e1 (fderiv ℝ φ.toHomeomorph.toFun (e1.symm t) (e1.symm 1)) :=
  (to1D_hasDerivAt φ t).deriv

private lemma to1D_deriv_pos (φ : DiffCompact 1 1) (t : ℝ) : 0 < deriv (to1D φ) t := by
  rw [to1D_deriv, ← clm_rn1_det]; exact φ.orient_pres (e1.symm t)

private lemma to1D_strictMono (φ : DiffCompact 1 1) : StrictMono (to1D φ) :=
  strictMono_of_deriv_pos (to1D_deriv_pos φ)

private lemma to1D_dist_eq (φ ψ : DiffCompact 1 1) (t : ℝ) :
    |to1D φ t - to1D ψ t| =
      ‖φ.toHomeomorph.toFun (e1.symm t) - ψ.toHomeomorph.toFun (e1.symm t)‖ := by
  change |e1 (φ.toHomeomorph.toFun (e1.symm t)) - e1 (ψ.toHomeomorph.toFun (e1.symm t))| = _
  rw [← map_sub, ← Real.norm_eq_abs, e1.norm_map]

private lemma to1D_deriv_dist_eq (φ ψ : DiffCompact 1 1) (t : ℝ) :
    |deriv (to1D φ) t - deriv (to1D ψ) t| =
      ‖fderiv ℝ φ.toHomeomorph.toFun (e1.symm t) - fderiv ℝ ψ.toHomeomorph.toFun (e1.symm t)‖ := by
  rw [to1D_deriv, to1D_deriv, ← map_sub]
  have hsub : fderiv ℝ φ.toHomeomorph.toFun (e1.symm t) (e1.symm 1) -
      fderiv ℝ ψ.toHomeomorph.toFun (e1.symm t) (e1.symm 1) =
      (fderiv ℝ φ.toHomeomorph.toFun (e1.symm t) -
       fderiv ℝ ψ.toHomeomorph.toFun (e1.symm t)) (e1.symm 1) := rfl
  rw [hsub, ← clm_rn1_opNorm]

private lemma to1D_eq_self_of_supp (φ : DiffCompact 1 1) {R : ℝ}
    (hsupp : ∀ x : Rn 1, R ≤ ‖x‖ → φ.toHomeomorph x = x) {t : ℝ} (ht : R ≤ |t|) :
    to1D φ t = t := by
  have hnorm : R ≤ ‖e1.symm t‖ := by rw [e1.symm.norm_map, Real.norm_eq_abs]; exact ht
  change e1 (φ.toHomeomorph (e1.symm t)) = t
  rw [hsupp (e1.symm t) hnorm, e1.apply_symm_apply]

-- Build DiffBall 1 1 R from a 1D C¹ function with positive derivative and support in [-R, R]
private noncomputable def of1D {f : ℝ → ℝ} (hf_cd : ContDiff ℝ (1 : WithTop ℕ∞) f)
    (hf_pos : ∀ t : ℝ, 0 < deriv f t) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ t : ℝ, R ≤ |t| → f t = t) : DiffBall 1 1 R := by
  have hf_sm : StrictMono f := strictMono_of_deriv_pos hf_pos
  have hf_surj : Function.Surjective f := fun y => by
    let M : ℝ := max R (|y| + 1)
    have hRM : R ≤ M := le_max_left _ _
    have hMpos : 0 ≤ M := le_trans hR.le hRM
    have hfM : f M = M := hsupp M (by rw [abs_of_nonneg hMpos]; exact hRM)
    have hfmM : f (-M) = -M := hsupp (-M) (by rw [abs_neg, abs_of_nonneg hMpos]; exact hRM)
    have hyle : -M ≤ y := by linarith [neg_abs_le y, le_max_right R (|y| + 1)]
    have hyge : y ≤ M := by linarith [le_abs_self y, le_max_right R (|y| + 1)]
    obtain ⟨x, _, hfx⟩ := intermediate_value_Icc (by linarith : -M ≤ M)
      hf_cd.continuous.continuousOn (by rw [hfmM, hfM]; exact ⟨hyle, hyge⟩)
    exact ⟨x, hfx⟩
  let fh : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective f hf_sm hf_surj).toHomeomorph
  have hfh_to : ∀ t, fh t = f t := fun _ => rfl
  have hinv_d : ∀ y : ℝ, HasDerivAt fh.invFun (deriv f (fh.invFun y))⁻¹ y := fun y =>
    HasDerivAt.of_local_left_inverse fh.continuous_invFun.continuousAt
      ((hf_cd.differentiable (by simp) (fh.invFun y)).hasDerivAt)
      (hf_pos (fh.invFun y)).ne' (Eventually.of_forall fh.right_inv)
  have hinv_cd : ContDiff ℝ (1 : WithTop ℕ∞) fh.invFun := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun y => (hinv_d y).differentiableAt, ?_⟩
    have heq : deriv fh.invFun = fun y => (deriv f (fh.invFun y))⁻¹ :=
      funext fun y => (hinv_d y).deriv
    rw [heq]
    exact ((hf_cd.continuous_deriv (by simp)).comp fh.continuous_invFun).inv₀
      fun y => (hf_pos _).ne'
  let H : Rn 1 ≃ₜ Rn 1 := e1.toHomeomorph.trans (fh.trans e1.symm.toHomeomorph)
  have hH_cd : ContDiff ℝ (1 : WithTop ℕ∞) H.toFun :=
    e1.symm.toContinuousLinearEquiv.contDiff.comp
      (hf_cd.comp e1.toContinuousLinearEquiv.contDiff)
  have hH_inv_cd : ContDiff ℝ (1 : WithTop ℕ∞) H.invFun :=
    e1.symm.toContinuousLinearEquiv.contDiff.comp
      (hinv_cd.comp e1.toContinuousLinearEquiv.contDiff)
  have hH_orient : ∀ x : Rn 1, 0 < LinearMap.det (fderiv ℝ H.toFun x).toLinearMap := fun x => by
    rw [clm_rn1_det]
    have hd1 : HasDerivAt (fun s : ℝ => e1 (H.toFun (e1.symm s))) (deriv f (e1 x)) (e1 x) := by
      have : (fun s : ℝ => e1 (H.toFun (e1.symm s))) = f := funext fun s => by simp [H, hfh_to]
      rw [this]; exact (hf_cd.differentiable (by simp) (e1 x)).hasDerivAt
    have hd2 : HasDerivAt (fun s : ℝ => e1 (H.toFun (e1.symm s)))
        (e1 (fderiv ℝ H.toFun x (e1.symm 1))) (e1 x) := by
      have h0 : HasDerivAt (fun s : ℝ => e1.symm s) (e1.symm 1) (e1 x) := by
        simpa using e1.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (e1 x)
          (hasDerivAt_id (e1 x))
      have hf' := (hH_cd.differentiable (by simp) x).hasFDerivAt
      rw [← e1.symm_apply_apply x] at hf'
      have h2 := hasDerivAt_e1_comp (hf'.comp_hasDerivAt (e1 x) h0)
      simpa [e1.symm_apply_apply] using h2
    rw [hd2.unique hd1]
    exact hf_pos (e1 x)
  have hH_supp : ∀ x : Rn 1, R ≤ ‖x‖ → H x = x := fun x hx => by
    have ht : R ≤ |e1 x| := by rw [← Real.norm_eq_abs, e1.norm_map]; exact hx
    change e1.symm (f (e1 x)) = x
    rw [hsupp (e1 x) ht, e1.symm_apply_apply]
  exact ⟨⟨H, hH_cd, hH_inv_cd, hH_orient, R, hR, hH_supp⟩, hH_supp⟩

private lemma to1D_of1D {f : ℝ → ℝ} (hf_cd : ContDiff ℝ (1 : WithTop ℕ∞) f)
    (hf_pos : ∀ t : ℝ, 0 < deriv f t) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ t : ℝ, R ≤ |t| → f t = t) (t : ℝ) :
    to1D (of1D hf_cd hf_pos hR hsupp).1 t = f t := by
  change e1 (e1.symm (f (e1 (e1.symm t)))) = f t
  simp

-- Neighborhood characterization for DiffCompact 1 1 in 1D terms
private lemma norm_sub_eq_it0 {d : ℕ} (f g : Rn d → Rn d) (x : Rn d) :
    ‖f x - g x‖ = ‖iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 g x‖ := by
  have hcur : (continuousMultilinearCurryFin0 ℝ (Rn d) (Rn d)).symm (f x - g x) =
      iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 g x := by
    ext m; simp [iteratedFDeriv_zero_apply]
  rw [← hcur, LinearIsometryEquiv.norm_map]

private lemma norm_fderiv_sub_eq_it1 {d : ℕ} (f g : Rn d → Rn d) (x : Rn d) :
    ‖fderiv ℝ f x - fderiv ℝ g x‖ = ‖iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 g x‖ := by
  have hcur : (continuousMultilinearCurryFin1 ℝ (Rn d) (Rn d)).symm (fderiv ℝ f x - fderiv ℝ g x) =
      iteratedFDeriv ℝ 1 f x - iteratedFDeriv ℝ 1 g x := by
    ext m; simp [iteratedFDeriv_one_apply]
  rw [← hcur, LinearIsometryEquiv.norm_map]

private lemma mem_nhds_uniformFun_iff' {α β : Type*} [PseudoMetricSpace β]
    {f : α → β} {s : Set (UniformFun α β)} :
    s ∈ 𝓝 (UniformFun.ofFun f) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ g : α → β, (∀ x : α, dist (g x) (f x) < ε) →
        UniformFun.ofFun g ∈ s := by
  rw [(UniformFun.hasBasis_nhds (f := UniformFun.ofFun f)).mem_iff]
  constructor
  · rintro ⟨U, hU, hsub⟩
    rw [Metric.mem_uniformity_dist] at hU
    obtain ⟨ε, hε, hεU⟩ := hU
    exact ⟨ε, hε, fun g hg => hsub fun x => hεU (by rw [dist_comm]; exact hg x)⟩
  · rintro ⟨ε, hε, hsub⟩
    refine ⟨{p : β × β | dist p.1 p.2 < ε}, Metric.dist_mem_uniformity hε, fun g hg => ?_⟩
    exact hsub (UniformFun.toFun g) fun x => by rw [dist_comm]; exact hg x

private lemma mem_nhds_diffCompact_1d_iff {φ : DiffCompact 1 1} {U : Set (DiffCompact 1 1)} :
    U ∈ 𝓝 φ ↔ ∃ ε : ℝ, 0 < ε ∧
      ∀ ψ : DiffCompact 1 1,
        (∀ t : ℝ, |to1D ψ t - to1D φ t| < ε) →
        (∀ t : ℝ, |deriv (to1D ψ) t - deriv (to1D φ) t| < ε) →
        ψ ∈ U := by
  change U ∈ @nhds _ (TopologicalSpace.induced _ inferInstance) φ ↔ _
  rw [nhds_induced, Filter.mem_comap, nhds_pi]
  constructor
  · rintro ⟨W, hW, hWU⟩
    rw [Filter.mem_pi] at hW
    obtain ⟨_, _, t, ht, htW⟩ := hW
    obtain ⟨ε₀, hε₀, h0⟩ := mem_nhds_uniformFun_iff'.mp (ht 0)
    obtain ⟨ε₁, hε₁, h1⟩ := mem_nhds_uniformFun_iff'.mp (ht 1)
    refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun ψ hc0 hc1 => hWU (htW fun j _ => ?_)⟩
    fin_cases j
    · refine h0 _ fun x => ?_
      change dist (iteratedFDeriv ℝ 0 ψ.toHomeomorph.toFun x)
        (iteratedFDeriv ℝ 0 φ.toHomeomorph.toFun x) < ε₀
      rw [dist_eq_norm, ← norm_sub_eq_it0, ← e1.symm_apply_apply x, ← to1D_dist_eq]
      exact lt_of_lt_of_le (hc0 (e1 x)) (min_le_left _ _)
    · refine h1 _ fun x => ?_
      change dist (iteratedFDeriv ℝ 1 ψ.toHomeomorph.toFun x)
        (iteratedFDeriv ℝ 1 φ.toHomeomorph.toFun x) < ε₁
      rw [dist_eq_norm, ← norm_fderiv_sub_eq_it1, ← e1.symm_apply_apply x, ← to1D_deriv_dist_eq]
      exact lt_of_lt_of_le (hc1 (e1 x)) (min_le_right _ _)
  · rintro ⟨ε, hε, hU⟩
    let B : ∀ j : Fin 2, Set (UniformFun (Rn 1) (Rn 1 [×j.val]→L[ℝ] Rn 1)) :=
      fun j => {u | ∀ x : Rn 1,
        dist (UniformFun.toFun u x) (iteratedFDeriv ℝ j.val φ.toHomeomorph.toFun x) < ε}
    refine ⟨Set.univ.pi B, Filter.mem_pi.mpr ⟨Set.univ, Set.finite_univ, B, fun j =>
        mem_nhds_uniformFun_iff'.mpr ⟨ε, hε, fun g hg => hg⟩, fun _ h => h⟩,
      fun ψ hψ => hU ψ (fun t => ?_) (fun t => ?_)⟩
    · have h0 : dist (iteratedFDeriv ℝ 0 ψ.toHomeomorph.toFun (e1.symm t))
          (iteratedFDeriv ℝ 0 φ.toHomeomorph.toFun (e1.symm t)) < ε :=
        hψ 0 (Set.mem_univ _) (e1.symm t)
      rw [dist_eq_norm, ← norm_sub_eq_it0] at h0
      rwa [to1D_dist_eq]
    · have h1 : dist (iteratedFDeriv ℝ 1 ψ.toHomeomorph.toFun (e1.symm t))
          (iteratedFDeriv ℝ 1 φ.toHomeomorph.toFun (e1.symm t)) < ε :=
        hψ 1 (Set.mem_univ _) (e1.symm t)
      rw [dist_eq_norm, ← norm_fderiv_sub_eq_it1] at h1
      rwa [to1D_deriv_dist_eq]

-- Quadruple τ = (p, q, r, s) of rationals
abbrev Quad : Type := ℚ × ℚ × ℚ × ℚ

private def validQuad (τ : Quad) : Prop :=
  τ.1 < τ.2.2.1 ∧ τ.2.2.1 < τ.2.2.2 ∧ τ.2.2.2 < τ.2.1

private def inV (τ : Quad) (φ : DiffCompact 1 1) : Prop :=
  let p : ℝ := τ.1; let q : ℝ := τ.2.1; let r : ℝ := τ.2.2.1; let s : ℝ := τ.2.2.2
  validQuad τ ∧
  to1D φ p < p ∧
  r < to1D φ r ∧
  (∀ x ∈ Icc p r, 1 < deriv (to1D φ) x) ∧
  (∀ x ∈ Icc r s, x < to1D φ x) ∧
  s < to1D φ s ∧
  to1D φ q < q ∧
  (∀ x ∈ Icc s q, deriv (to1D φ) x < 1)

private def Vset (τ : Quad) : Set (DiffCompact 1 1) := {φ | inV τ φ}

private lemma isOpen_Vset (τ : Quad) : IsOpen (Vset τ) := by
  rw [isOpen_iff_mem_nhds]
  intro φ hφ
  rcases hφ with ⟨hval, hp, hr, hdl, hmid, hs, hq, hdr⟩
  let p : ℝ := τ.1; let q : ℝ := τ.2.1; let r : ℝ := τ.2.2.1; let s : ℝ := τ.2.2.2
  have hpr : p ≤ r := by dsimp [p, r]; exact_mod_cast hval.1.le
  have hrs : r ≤ s := by dsimp [r, s]; exact_mod_cast hval.2.1.le
  have hsq : s ≤ q := by dsimp [s, q]; exact_mod_cast hval.2.2.le
  have hd_cont : Continuous (deriv (to1D φ)) := (to1D_contDiff φ).continuous_deriv (by simp)
  have hf_cont : Continuous (to1D φ) := (to1D φ).continuous
  obtain ⟨xl, hxl, hxl_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hpr)
    (hd_cont.sub continuous_const).continuousOn
  obtain ⟨xm, hxm, hxm_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hrs)
    (hf_cont.sub continuous_id).continuousOn
  obtain ⟨xr, hxr, hxr_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hsq)
    (continuous_const.sub hd_cont).continuousOn
  have hm1 : 0 < deriv (to1D φ) xl - 1 := sub_pos.mpr (hdl xl hxl)
  have hm2 : 0 < to1D φ xm - xm := sub_pos.mpr (hmid xm hxm)
  have hm3 : 0 < 1 - deriv (to1D φ) xr := sub_pos.mpr (hdr xr hxr)
  let d1 : ℝ := deriv (to1D φ) xl - 1
  let d2 : ℝ := to1D φ xm - xm
  let d3 : ℝ := 1 - deriv (to1D φ) xr
  let δ : ℝ := min (min (p - to1D φ p) (to1D φ r - r))
    (min (min (to1D φ s - s) (q - to1D φ q)) (min d1 (min d2 d3)))
  have hδ : 0 < δ := by
    dsimp [δ, d1, d2, d3]
    exact lt_min (lt_min (sub_pos.mpr hp) (sub_pos.mpr hr))
      (lt_min (lt_min (sub_pos.mpr hs) (sub_pos.mpr hq))
        (lt_min hm1 (lt_min hm2 hm3)))
  rw [mem_nhds_diffCompact_1d_iff]
  refine ⟨δ, hδ, fun ψ hc0 hc1 => ?_⟩
  have hc0' : ∀ t, |to1D ψ t - to1D φ t| < δ := hc0
  have hc1' : ∀ t, |deriv (to1D ψ) t - deriv (to1D φ) t| < δ := hc1
  have hd_le_p : δ ≤ p - to1D φ p := le_trans (min_le_left _ _) (min_le_left _ _)
  have hd_le_r : δ ≤ to1D φ r - r := le_trans (min_le_left _ _) (min_le_right _ _)
  have hd_le_s : δ ≤ to1D φ s - s :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hd_le_q : δ ≤ q - to1D φ q :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hd_le_1 : δ ≤ d1 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hd_le_2 : δ ≤ d2 :=
    le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hd_le_3 : δ ≤ d3 :=
    le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  refine ⟨hval, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [(abs_lt.mp (hc0' p)).2]
  · linarith [(abs_lt.mp (hc0' r)).1]
  · intro x hx; have := hxl_min hx; dsimp at this d1; linarith [(abs_lt.mp (hc1' x)).1]
  · intro x hx; have := hxm_min hx; dsimp at this d2; linarith [(abs_lt.mp (hc0' x)).1]
  · linarith [(abs_lt.mp (hc0' s)).1]
  · linarith [(abs_lt.mp (hc0' q)).2]
  · intro x hx; have := hxr_min hx; dsimp at this d3; linarith [(abs_lt.mp (hc1' x)).2]

private lemma disp_strictMonoOn {f : ℝ → ℝ} (hf : ContDiff ℝ (1 : WithTop ℕ∞) f)
    {u v : ℝ} (hpos : ∀ x ∈ Icc u v, 1 < deriv f x) :
    StrictMonoOn (fun x => f x - x) (Icc u v) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc u v)
    (hf.continuous.sub continuous_id).continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  have hd : HasDerivAt (fun t => f t - t) (deriv f x - 1) x :=
    (hf.differentiable (by simp) x).hasDerivAt.sub (hasDerivAt_id x)
  rw [hd.deriv]; exact sub_pos.mpr (hpos x ⟨hx.1.le, hx.2.le⟩)

private lemma disp_strictAntiOn {f : ℝ → ℝ} (hf : ContDiff ℝ (1 : WithTop ℕ∞) f)
    {u v : ℝ} (hneg : ∀ x ∈ Icc u v, deriv f x < 1) :
    StrictAntiOn (fun x => f x - x) (Icc u v) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc u v)
    (hf.continuous.sub continuous_id).continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  have hd : HasDerivAt (fun t => f t - t) (deriv f x - 1) x :=
    (hf.differentiable (by simp) x).hasDerivAt.sub (hasDerivAt_id x)
  rw [hd.deriv]; exact sub_neg.mpr (hneg x ⟨hx.1.le, hx.2.le⟩)

private lemma exists_unique_fix_left {τ : Quad} {φ : DiffCompact 1 1} (hφ : φ ∈ Vset τ) :
    ∃! a : ℝ, a ∈ Icc (τ.1 : ℝ) (τ.2.2.1 : ℝ) ∧ to1D φ a = a := by
  rcases hφ with ⟨hval, hp, hr, hdl, _, _, _, _⟩
  let p : ℝ := τ.1; let r : ℝ := τ.2.2.1
  have hpr : p ≤ r := by dsimp [p, r]; exact_mod_cast hval.1.le
  have hcont : ContinuousOn (fun x => to1D φ x - x) (Icc p r) :=
    ((to1D φ).continuous.sub continuous_id).continuousOn
  have h0mem : (0 : ℝ) ∈ Icc (to1D φ p - p) (to1D φ r - r) :=
    ⟨by dsimp [p]; linarith [hp], by dsimp [r]; linarith [hr]⟩
  obtain ⟨a, ha, hfa⟩ := intermediate_value_Icc hpr hcont h0mem
  refine ⟨a, ⟨ha, sub_eq_zero.mp hfa⟩, fun x ⟨hx, hfx⟩ => ?_⟩
  have hsm := disp_strictMonoOn (to1D_contDiff φ) hdl
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hsm hx ha hlt; dsimp only at this hfa; linarith
  · have := hsm ha hx hgt; dsimp only at this hfa; linarith

private lemma exists_unique_fix_right {τ : Quad} {φ : DiffCompact 1 1} (hφ : φ ∈ Vset τ) :
    ∃! b : ℝ, b ∈ Icc (τ.2.2.2 : ℝ) (τ.2.1 : ℝ) ∧ to1D φ b = b := by
  rcases hφ with ⟨hval, _, _, _, _, hs, hq, hdr⟩
  let s : ℝ := τ.2.2.2; let q : ℝ := τ.2.1
  have hsq : s ≤ q := by dsimp [s, q]; exact_mod_cast hval.2.2.le
  have hcont : ContinuousOn (fun x => to1D φ x - x) (Icc s q) :=
    ((to1D φ).continuous.sub continuous_id).continuousOn
  have h0mem : (0 : ℝ) ∈ Icc (to1D φ q - q) (to1D φ s - s) :=
    ⟨by dsimp [q]; linarith [hq], by dsimp [s]; linarith [hs]⟩
  obtain ⟨b, hb, hfb⟩ := intermediate_value_Icc' hsq hcont h0mem
  refine ⟨b, ⟨hb, sub_eq_zero.mp hfb⟩, fun x ⟨hx, hfx⟩ => ?_⟩
  have hsa := disp_strictAntiOn (to1D_contDiff φ) hdr
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hsa hx hb hlt; dsimp only at this hfb; linarith
  · have := hsa hb hx hgt; dsimp only at this hfb; linarith

private noncomputable def fixL (τ : Quad) (φ : DiffCompact 1 1) : ℝ :=
  @dite _ (φ ∈ Vset τ) (Classical.propDecidable _)
    (fun h => (exists_unique_fix_left h).choose) (fun _ => 0)

private noncomputable def fixR (τ : Quad) (φ : DiffCompact 1 1) : ℝ :=
  @dite _ (φ ∈ Vset τ) (Classical.propDecidable _)
    (fun h => (exists_unique_fix_right h).choose) (fun _ => 0)

private lemma fixL_spec {τ : Quad} {φ : DiffCompact 1 1} (hφ : φ ∈ Vset τ) :
    fixL τ φ ∈ Ioo (τ.1 : ℝ) (τ.2.2.1 : ℝ) ∧ to1D φ (fixL τ φ) = fixL τ φ := by
  have hs := (exists_unique_fix_left hφ).choose_spec.1
  simp only [fixL, dif_pos hφ]
  refine ⟨⟨lt_of_le_of_ne hs.1.1 fun heq => ?_, lt_of_le_of_ne hs.1.2 fun heq => ?_⟩, hs.2⟩
  · have h1 := hs.2; rw [← heq] at h1; linarith [hφ.2.1]
  · have h1 := hs.2; rw [heq] at h1; linarith [hφ.2.2.1]

private lemma fixL_unique {τ : Quad} {φ : DiffCompact 1 1} (hφ : φ ∈ Vset τ)
    {x : ℝ} (hx : x ∈ Icc (τ.1 : ℝ) (τ.2.2.1 : ℝ)) (hfx : to1D φ x = x) :
    x = fixL τ φ := by
  simp only [fixL, dif_pos hφ]
  exact (exists_unique_fix_left hφ).choose_spec.2 x ⟨hx, hfx⟩

private lemma fixR_spec {τ : Quad} {φ : DiffCompact 1 1} (hφ : φ ∈ Vset τ) :
    fixR τ φ ∈ Ioo (τ.2.2.2 : ℝ) (τ.2.1 : ℝ) ∧ to1D φ (fixR τ φ) = fixR τ φ := by
  have hs := (exists_unique_fix_right hφ).choose_spec.1
  simp only [fixR, dif_pos hφ]
  refine ⟨⟨lt_of_le_of_ne hs.1.1 fun heq => ?_, lt_of_le_of_ne hs.1.2 fun heq => ?_⟩, hs.2⟩
  · have h1 := hs.2; rw [← heq] at h1; linarith [hφ.2.2.2.2.2.1]
  · have h1 := hs.2; rw [heq] at h1; linarith [hφ.2.2.2.2.2.2.1]

private lemma fixR_unique {τ : Quad} {φ : DiffCompact 1 1} (hφ : φ ∈ Vset τ)
    {x : ℝ} (hx : x ∈ Icc (τ.2.2.2 : ℝ) (τ.2.1 : ℝ)) (hfx : to1D φ x = x) :
    x = fixR τ φ := by
  simp only [fixR, dif_pos hφ]
  exact (exists_unique_fix_right hφ).choose_spec.2 x ⟨hx, hfx⟩

private lemma to1D_gt_id_on_Ioo {τ : Quad} {φ : DiffCompact 1 1} (hφ : φ ∈ Vset τ)
    {x : ℝ} (hx : x ∈ Ioo (fixL τ φ) (fixR τ φ)) : x < to1D φ x := by
  have ⟨ha, hfa⟩ := fixL_spec hφ
  have ⟨hb, hfb⟩ := fixR_spec hφ
  by_cases hxr : x ≤ (τ.2.2.1 : ℝ)
  · have hsm := disp_strictMonoOn (to1D_contDiff φ) hφ.2.2.2.1
    have := hsm ⟨ha.1.le, ha.2.le⟩ ⟨(ha.1.trans hx.1).le, hxr⟩ hx.1
    linarith
  · push Not at hxr
    by_cases hxs : x ≤ (τ.2.2.2 : ℝ)
    · exact hφ.2.2.2.2.1 x ⟨hxr.le, hxs⟩
    · push Not at hxs
      have hsa := disp_strictAntiOn (to1D_contDiff φ) hφ.2.2.2.2.2.2.2
      have := hsa ⟨hxs.le, (hx.2.trans hb.2).le⟩ ⟨hb.1.le, hb.2.le⟩ hx.2
      linarith

private lemma continuousAt_fixL {τ : Quad} {φ₀ : DiffCompact 1 1} (hφ₀ : φ₀ ∈ Vset τ) :
    ContinuousAt (fixL τ) φ₀ := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have ⟨ha, hfa⟩ := fixL_spec hφ₀
  set a₀ := fixL τ φ₀
  let η : ℝ := min (ε / 2) (min (a₀ - τ.1) (τ.2.2.1 - a₀)) / 2
  have hη : 0 < η := by
    dsimp [η]; exact half_pos (lt_min (half_pos hε) (lt_min (sub_pos.mpr ha.1) (sub_pos.mpr ha.2)))
  have hη_lt_l : (τ.1 : ℝ) ≤ a₀ - η := by
    have : η ≤ (a₀ - τ.1) / 2 := by
      dsimp [η]; gcongr; exact le_trans (min_le_right _ _) (min_le_left _ _)
    linarith [ha.1]
  have hη_lt_r : a₀ + η ≤ (τ.2.2.1 : ℝ) := by
    have : η ≤ (τ.2.2.1 - a₀) / 2 := by
      dsimp [η]; gcongr; exact le_trans (min_le_right _ _) (min_le_right _ _)
    linarith [ha.2]
  have hsm := disp_strictMonoOn (to1D_contDiff φ₀) hφ₀.2.2.2.1
  have hlo : to1D φ₀ (a₀ - η) < a₀ - η := by
    have := hsm ⟨hη_lt_l, by linarith [ha.2]⟩ ⟨ha.1.le, ha.2.le⟩ (by linarith)
    linarith
  have hhi : a₀ + η < to1D φ₀ (a₀ + η) := by
    have := hsm ⟨ha.1.le, ha.2.le⟩ ⟨by linarith [ha.1], hη_lt_r⟩ (by linarith)
    linarith
  let δ : ℝ := min ((a₀ - η) - to1D φ₀ (a₀ - η)) (to1D φ₀ (a₀ + η) - (a₀ + η))
  have hδ : 0 < δ := lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi)
  have hmem_v : Vset τ ∈ 𝓝 φ₀ := (isOpen_Vset τ).mem_nhds hφ₀
  have hmem_c : {ψ : DiffCompact 1 1 | ∀ t, |to1D ψ t - to1D φ₀ t| < δ} ∈ 𝓝 φ₀ :=
    mem_nhds_diffCompact_1d_iff.mpr ⟨δ, hδ, fun ψ hc0 _ => hc0⟩
  filter_upwards [hmem_v, hmem_c] with ψ hψ hc0
  have hlo' : to1D ψ (a₀ - η) < a₀ - η := by
    linarith [(abs_lt.mp (hc0 (a₀ - η))).2, min_le_left ((a₀ - η) - to1D φ₀ (a₀ - η))
      (to1D φ₀ (a₀ + η) - (a₀ + η))]
  have hhi' : a₀ + η < to1D ψ (a₀ + η) := by
    linarith [(abs_lt.mp (hc0 (a₀ + η))).1, min_le_right ((a₀ - η) - to1D φ₀ (a₀ - η))
      (to1D φ₀ (a₀ + η) - (a₀ + η))]
  have h0m : (0 : ℝ) ∈ Icc (to1D ψ (a₀ - η) - (a₀ - η)) (to1D ψ (a₀ + η) - (a₀ + η)) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨a, ha_in, hfa'⟩ := intermediate_value_Icc (by linarith : a₀ - η ≤ a₀ + η)
    (show ContinuousOn (fun x => to1D ψ x - x) (Icc (a₀ - η) (a₀ + η)) from
      ((to1D ψ).continuous.sub continuous_id).continuousOn) h0m
  have heq : a = fixL τ ψ := fixL_unique hψ
    ⟨le_trans hη_lt_l ha_in.1, le_trans ha_in.2 hη_lt_r⟩ (sub_eq_zero.mp hfa')
  rw [← heq, Real.dist_eq, abs_lt]
  have hηε : η < ε := by
    have : η ≤ ε / 4 := by
      calc η ≤ (ε / 2) / 2 := by dsimp [η]; gcongr; exact min_le_left _ _
        _ = ε / 4 := by ring
    linarith
  constructor <;> linarith [ha_in.1, ha_in.2]

private lemma continuousAt_fixR {τ : Quad} {φ₀ : DiffCompact 1 1} (hφ₀ : φ₀ ∈ Vset τ) :
    ContinuousAt (fixR τ) φ₀ := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have ⟨hb, hfb⟩ := fixR_spec hφ₀
  set b₀ := fixR τ φ₀
  let η : ℝ := min (ε / 2) (min (b₀ - τ.2.2.2) (τ.2.1 - b₀)) / 2
  have hη : 0 < η := by
    dsimp [η]; exact half_pos (lt_min (half_pos hε) (lt_min (sub_pos.mpr hb.1) (sub_pos.mpr hb.2)))
  have hη_lt_l : (τ.2.2.2 : ℝ) ≤ b₀ - η := by
    have : η ≤ (b₀ - τ.2.2.2) / 2 := by
      dsimp [η]; gcongr; exact le_trans (min_le_right _ _) (min_le_left _ _)
    linarith [hb.1]
  have hη_lt_r : b₀ + η ≤ (τ.2.1 : ℝ) := by
    have : η ≤ (τ.2.1 - b₀) / 2 := by
      dsimp [η]; gcongr; exact le_trans (min_le_right _ _) (min_le_right _ _)
    linarith [hb.2]
  have hsa := disp_strictAntiOn (to1D_contDiff φ₀) hφ₀.2.2.2.2.2.2.2
  have hlo : b₀ - η < to1D φ₀ (b₀ - η) := by
    have := hsa ⟨hη_lt_l, by linarith [hb.2]⟩ ⟨hb.1.le, hb.2.le⟩ (by linarith)
    linarith
  have hhi : to1D φ₀ (b₀ + η) < b₀ + η := by
    have := hsa ⟨hb.1.le, hb.2.le⟩ ⟨by linarith [hb.1], hη_lt_r⟩ (by linarith)
    linarith
  let δ : ℝ := min (to1D φ₀ (b₀ - η) - (b₀ - η)) ((b₀ + η) - to1D φ₀ (b₀ + η))
  have hδ : 0 < δ := lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi)
  have hmem_v : Vset τ ∈ 𝓝 φ₀ := (isOpen_Vset τ).mem_nhds hφ₀
  have hmem_c : {ψ : DiffCompact 1 1 | ∀ t, |to1D ψ t - to1D φ₀ t| < δ} ∈ 𝓝 φ₀ :=
    mem_nhds_diffCompact_1d_iff.mpr ⟨δ, hδ, fun ψ hc0 _ => hc0⟩
  filter_upwards [hmem_v, hmem_c] with ψ hψ hc0
  have hlo' : b₀ - η < to1D ψ (b₀ - η) := by
    linarith [(abs_lt.mp (hc0 (b₀ - η))).1, min_le_left (to1D φ₀ (b₀ - η) - (b₀ - η))
      ((b₀ + η) - to1D φ₀ (b₀ + η))]
  have hhi' : to1D ψ (b₀ + η) < b₀ + η := by
    linarith [(abs_lt.mp (hc0 (b₀ + η))).2, min_le_right (to1D φ₀ (b₀ - η) - (b₀ - η))
      ((b₀ + η) - to1D φ₀ (b₀ + η))]
  have h0m : (0 : ℝ) ∈ Icc (to1D ψ (b₀ + η) - (b₀ + η)) (to1D ψ (b₀ - η) - (b₀ - η)) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨b, hb_in, hfb'⟩ := intermediate_value_Icc' (by linarith : b₀ - η ≤ b₀ + η)
    (show ContinuousOn (fun x => to1D ψ x - x) (Icc (b₀ - η) (b₀ + η)) from
      ((to1D ψ).continuous.sub continuous_id).continuousOn) h0m
  have heq : b = fixR τ ψ := fixR_unique hψ
    ⟨le_trans hη_lt_l hb_in.1, le_trans hb_in.2 hη_lt_r⟩ (sub_eq_zero.mp hfb')
  rw [← heq, Real.dist_eq, abs_lt]
  have hηε : η < ε := by
    have : η ≤ ε / 4 := by
      calc η ≤ (ε / 2) / 2 := by dsimp [η]; gcongr; exact min_le_left _ _
        _ = ε / 4 := by ring
    linarith
  constructor <;> linarith [hb_in.1, hb_in.2]

-- Joint continuity of to1D, to1D.symm, and deriv (to1D) composed with a continuous point
private lemma continuousAt_to1D_comp {z : DiffCompact 1 1 → ℝ} {φ₀ : DiffCompact 1 1}
    (hz : ContinuousAt z φ₀) : ContinuousAt (fun φ => to1D φ (z φ)) φ₀ := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hz' := (Metric.tendsto_nhds.mp ((to1D φ₀).continuous.continuousAt.comp hz)) (ε / 2)
    (half_pos hε)
  have hc : {ψ : DiffCompact 1 1 | ∀ t, |to1D ψ t - to1D φ₀ t| < ε / 2} ∈ 𝓝 φ₀ :=
    mem_nhds_diffCompact_1d_iff.mpr ⟨ε / 2, half_pos hε, fun ψ hc0 _ => hc0⟩
  filter_upwards [hz', hc] with ψ h1 h2
  rw [Real.dist_eq] at h1 ⊢
  calc |to1D ψ (z ψ) - to1D φ₀ (z φ₀)|
      = |(to1D ψ (z ψ) - to1D φ₀ (z ψ)) + (to1D φ₀ (z ψ) - to1D φ₀ (z φ₀))| := by ring_nf
    _ ≤ |to1D ψ (z ψ) - to1D φ₀ (z ψ)| + |to1D φ₀ (z ψ) - to1D φ₀ (z φ₀)| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (h2 (z ψ)) h1
    _ = ε := add_halves ε

private lemma continuousAt_to1D_symm_comp {z : DiffCompact 1 1 → ℝ} {φ₀ : DiffCompact 1 1}
    (hz : ContinuousAt z φ₀) : ContinuousAt (fun φ => (to1D φ).symm (z φ)) φ₀ := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  set y₀ := z φ₀
  set x₀ := (to1D φ₀).symm y₀
  have hsm0 := to1D_strictMono φ₀
  have hlo : to1D φ₀ (x₀ - ε / 2) < y₀ := by
    have := hsm0 (show x₀ - ε / 2 < x₀ by linarith)
    simpa [x₀] using this
  have hhi : y₀ < to1D φ₀ (x₀ + ε / 2) := by
    have := hsm0 (show x₀ < x₀ + ε / 2 by linarith)
    simpa [x₀] using this
  let μ : ℝ := min (y₀ - to1D φ₀ (x₀ - ε / 2)) (to1D φ₀ (x₀ + ε / 2) - y₀) / 2
  have hμ : 0 < μ := half_pos (lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi))
  have hz' := (Metric.tendsto_nhds.mp hz) μ hμ
  have hc : {ψ : DiffCompact 1 1 | ∀ t, |to1D ψ t - to1D φ₀ t| < μ} ∈ 𝓝 φ₀ :=
    mem_nhds_diffCompact_1d_iff.mpr ⟨μ, hμ, fun ψ hc0 _ => hc0⟩
  filter_upwards [hz', hc] with ψ h1 h2
  rw [Real.dist_eq] at h1 ⊢
  have hμ1 : 2 * μ ≤ y₀ - to1D φ₀ (x₀ - ε / 2) := by
    dsimp [μ]; linarith [min_le_left (y₀ - to1D φ₀ (x₀ - ε / 2)) (to1D φ₀ (x₀ + ε / 2) - y₀)]
  have hμ2 : 2 * μ ≤ to1D φ₀ (x₀ + ε / 2) - y₀ := by
    dsimp [μ]; linarith [min_le_right (y₀ - to1D φ₀ (x₀ - ε / 2)) (to1D φ₀ (x₀ + ε / 2) - y₀)]
  have hlt1 : to1D ψ (x₀ - ε / 2) < z ψ := by
    linarith [(abs_lt.mp (h2 (x₀ - ε / 2))).2, (abs_lt.mp h1).1]
  have hlt2 : z ψ < to1D ψ (x₀ + ε / 2) := by
    linarith [(abs_lt.mp (h2 (x₀ + ε / 2))).1, (abs_lt.mp h1).2]
  have hsm := to1D_strictMono ψ
  have hl : x₀ - ε / 2 < (to1D ψ).symm (z ψ) := by
    by_contra h; push Not at h
    have := hsm.monotone h; simp at this; linarith
  have hr : (to1D ψ).symm (z ψ) < x₀ + ε / 2 := by
    by_contra h; push Not at h
    have := hsm.monotone h; simp at this; linarith
  rw [abs_lt]; constructor <;> linarith

private lemma continuousAt_deriv_to1D_comp {z : DiffCompact 1 1 → ℝ} {φ₀ : DiffCompact 1 1}
    (hz : ContinuousAt z φ₀) : ContinuousAt (fun φ => deriv (to1D φ) (z φ)) φ₀ := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hd0 : Continuous (deriv (to1D φ₀)) := (to1D_contDiff φ₀).continuous_deriv (by simp)
  have hz' := (Metric.tendsto_nhds.mp (hd0.continuousAt.comp hz)) (ε / 2) (half_pos hε)
  have hc : {ψ : DiffCompact 1 1 | ∀ t, |deriv (to1D ψ) t - deriv (to1D φ₀) t| < ε / 2} ∈ 𝓝 φ₀ :=
    mem_nhds_diffCompact_1d_iff.mpr ⟨ε / 2, half_pos hε, fun ψ _ hc1 => hc1⟩
  filter_upwards [hz', hc] with ψ h1 h2
  rw [Real.dist_eq] at h1 ⊢
  calc |deriv (to1D ψ) (z ψ) - deriv (to1D φ₀) (z φ₀)|
      = |(deriv (to1D ψ) (z ψ) - deriv (to1D φ₀) (z ψ)) +
         (deriv (to1D φ₀) (z ψ) - deriv (to1D φ₀) (z φ₀))| := by ring_nf
    _ ≤ |deriv (to1D ψ) (z ψ) - deriv (to1D φ₀) (z ψ)| +
        |deriv (to1D φ₀) (z ψ) - deriv (to1D φ₀) (z φ₀)| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (h2 (z ψ)) h1
    _ = ε := add_halves ε

private lemma continuousAt_iter_comp (n : ℕ) {z : DiffCompact 1 1 → ℝ} {φ₀ : DiffCompact 1 1}
    (hz : ContinuousAt z φ₀) : ContinuousAt (fun φ => (to1D φ)^[n] (z φ)) φ₀ := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    have heq : (fun φ => (to1D φ)^[n + 1] (z φ)) = fun φ => to1D φ ((to1D φ)^[n] (z φ)) :=
      funext fun φ => Function.iterate_succ_apply' _ n _
    rw [heq]; exact continuousAt_to1D_comp ih

private lemma continuousAt_iter_symm_comp (n : ℕ) {z : DiffCompact 1 1 → ℝ} {φ₀ : DiffCompact 1 1}
    (hz : ContinuousAt z φ₀) : ContinuousAt (fun φ => (to1D φ).symm^[n] (z φ)) φ₀ := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    have heq : (fun φ => (to1D φ).symm^[n + 1] (z φ)) =
        fun φ => (to1D φ).symm ((to1D φ).symm^[n] (z φ)) :=
      funext fun φ => Function.iterate_succ_apply' _ n _
    rw [heq]; exact continuousAt_to1D_symm_comp ih

private lemma differentiable_iter_1d {f : ℝ → ℝ} (hf : Differentiable ℝ f) (n : ℕ) :
    Differentiable ℝ (f^[n]) := by
  induction n with
  | zero => exact differentiable_id
  | succ n ih => rw [Function.iterate_succ']; exact hf.comp ih

private lemma deriv_iter_succ_1d {f : ℝ → ℝ} (hf : Differentiable ℝ f) (n : ℕ) (x : ℝ) :
    deriv (f^[n + 1]) x = deriv f (f^[n] x) * deriv (f^[n]) x := by
  have hd : HasDerivAt (f^[n + 1]) (deriv f (f^[n] x) * deriv (f^[n]) x) x := by
    rw [Function.iterate_succ']
    exact (hf (f^[n] x)).hasDerivAt.comp x (differentiable_iter_1d hf n x).hasDerivAt
  exact hd.deriv

private lemma deriv_iter_pos_1d {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hpos : ∀ x, 0 < deriv f x) (n : ℕ) (x : ℝ) : 0 < deriv (f^[n]) x := by
  induction n with
  | zero => simp
  | succ n ih => rw [deriv_iter_succ_1d hf n x]; exact mul_pos (hpos _) ih

private lemma continuousAt_deriv_iter_comp (n : ℕ) {z : DiffCompact 1 1 → ℝ} {φ₀ : DiffCompact 1 1}
    (hz : ContinuousAt z φ₀) : ContinuousAt (fun φ => deriv ((to1D φ)^[n]) (z φ)) φ₀ := by
  induction n with
  | zero => simp [Function.iterate_zero]; exact continuousAt_const
  | succ n ih =>
    have heq : (fun φ => deriv ((to1D φ)^[n + 1]) (z φ)) =
        fun φ => deriv (to1D φ) ((to1D φ)^[n] (z φ)) * deriv ((to1D φ)^[n]) (z φ) :=
      funext fun φ => deriv_iter_succ_1d ((to1D_contDiff φ).differentiable (by simp)) n (z φ)
    rw [heq]
    exact (continuousAt_deriv_to1D_comp (continuousAt_iter_comp n hz)).mul ih

-- Ratio functional h_n(φ) = A_n(φ) / B_n(φ)
private noncomputable def ratioA (τ : Quad) (n : ℕ) (φ : DiffCompact 1 1) : ℝ :=
  let a := fixL τ φ
  let xn := (to1D φ).symm^[n] (τ.2.2.1 : ℝ)
  Real.log (deriv (to1D φ) a) * (xn - a) * deriv ((to1D φ)^[n]) xn

private noncomputable def ratioB (τ : Quad) (n : ℕ) (φ : DiffCompact 1 1) : ℝ :=
  let b := fixR τ φ
  let yn := (to1D φ)^[n] (τ.2.2.1 : ℝ)
  (-Real.log (deriv (to1D φ) b)) * (b - yn) / deriv ((to1D φ)^[n]) (τ.2.2.1 : ℝ)

private noncomputable def ratioH (τ : Quad) (n : ℕ) (φ : DiffCompact 1 1) : ℝ :=
  ratioA τ n φ / ratioB τ n φ

private lemma orbit_left_mem_Ioo {τ : Quad} {φ : DiffCompact 1 1} (hφ : φ ∈ Vset τ) (n : ℕ) :
    (to1D φ).symm^[n] (τ.2.2.1 : ℝ) ∈ Ioo (fixL τ φ) (fixR τ φ) ∧
    (to1D φ).symm^[n] (τ.2.2.1 : ℝ) ≤ (τ.2.2.1 : ℝ) := by
  have ⟨ha, hfa⟩ := fixL_spec hφ
  have ⟨hb, hfb⟩ := fixR_spec hφ
  have hsm := to1D_strictMono φ
  have hsym_sm : StrictMono (to1D φ).symm := fun u v huv => by
    by_contra h; push Not at h
    have := hsm.monotone h; simp at this; linarith
  have hfa' : (to1D φ).symm (fixL τ φ) = fixL τ φ := by
    have := congrArg (to1D φ).symm hfa; simpa using this.symm
  have hfb' : (to1D φ).symm (fixR τ φ) = fixR τ φ := by
    have := congrArg (to1D φ).symm hfb; simpa using this.symm
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    have hrs : (τ.2.2.1 : ℝ) < (τ.2.2.2 : ℝ) := by exact_mod_cast hφ.1.2.1
    exact ⟨⟨ha.2, hrs.trans hb.1⟩, le_rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hlt_l : fixL τ φ < (to1D φ).symm ((to1D φ).symm^[n] (τ.2.2.1 : ℝ)) := by
      rw [← hfa']; exact hsym_sm ih.1.1
    have hlt_r : (to1D φ).symm ((to1D φ).symm^[n] (τ.2.2.1 : ℝ)) < fixR τ φ := by
      rw [← hfb']; exact hsym_sm ih.1.2
    have hdec :
        (to1D φ).symm ((to1D φ).symm^[n] (τ.2.2.1 : ℝ)) < (to1D φ).symm^[n] (τ.2.2.1 : ℝ) := by
      have hgt := to1D_gt_id_on_Ioo hφ ⟨hlt_l, hlt_r⟩
      simpa using hgt
    exact ⟨⟨hlt_l, hlt_r⟩, hdec.le.trans ih.2⟩

private lemma orbit_left_strictAnti {τ : Quad} {φ : DiffCompact 1 1} (hφ : φ ∈ Vset τ) :
    StrictAnti (fun n : ℕ => (to1D φ).symm^[n] (τ.2.2.1 : ℝ)) :=
  strictAnti_nat_of_succ_lt fun n => by
    rw [Function.iterate_succ_apply']
    have hmem := (orbit_left_mem_Ioo hφ (n + 1)).1
    rw [Function.iterate_succ_apply'] at hmem
    simpa using to1D_gt_id_on_Ioo hφ hmem

private lemma orbit_right_mem_Ioo {τ : Quad} {φ : DiffCompact 1 1} (hφ : φ ∈ Vset τ) (n : ℕ) :
    (to1D φ)^[n] (τ.2.2.1 : ℝ) ∈ Ioo (fixL τ φ) (fixR τ φ) ∧
    (τ.2.2.1 : ℝ) ≤ (to1D φ)^[n] (τ.2.2.1 : ℝ) := by
  have ⟨ha, hfa⟩ := fixL_spec hφ
  have ⟨hb, hfb⟩ := fixR_spec hφ
  have hsm := to1D_strictMono φ
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    have hrs : (τ.2.2.1 : ℝ) < (τ.2.2.2 : ℝ) := by exact_mod_cast hφ.1.2.1
    exact ⟨⟨ha.2, hrs.trans hb.1⟩, le_rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hlt_l : fixL τ φ < to1D φ ((to1D φ)^[n] (τ.2.2.1 : ℝ)) := by
      rw [← hfa]; exact hsm ih.1.1
    have hlt_r : to1D φ ((to1D φ)^[n] (τ.2.2.1 : ℝ)) < fixR τ φ := by
      rw [← hfb]; exact hsm ih.1.2
    have hinc := to1D_gt_id_on_Ioo hφ ih.1
    exact ⟨⟨hlt_l, hlt_r⟩, ih.2.trans hinc.le⟩

private lemma orbit_right_strictMono {τ : Quad} {φ : DiffCompact 1 1} (hφ : φ ∈ Vset τ) :
    StrictMono (fun n : ℕ => (to1D φ)^[n] (τ.2.2.1 : ℝ)) :=
  strictMono_nat_of_lt_succ fun n => by
    rw [Function.iterate_succ_apply']
    exact to1D_gt_id_on_Ioo hφ (orbit_right_mem_Ioo hφ n).1

private lemma ratioB_pos {τ : Quad} {φ : DiffCompact 1 1} (hφ : φ ∈ Vset τ) (n : ℕ) :
    0 < ratioB τ n φ := by
  dsimp [ratioB]
  have ⟨hb, _⟩ := fixR_spec hφ
  have hdb_pos : 0 < deriv (to1D φ) (fixR τ φ) := to1D_deriv_pos φ _
  have hdb_lt1 : deriv (to1D φ) (fixR τ φ) < 1 := hφ.2.2.2.2.2.2.2 _ ⟨hb.1.le, hb.2.le⟩
  have hlog : 0 < -Real.log (deriv (to1D φ) (fixR τ φ)) :=
    neg_pos.mpr (Real.log_neg hdb_pos hdb_lt1)
  have hgap : 0 < fixR τ φ - (to1D φ)^[n] (τ.2.2.1 : ℝ) :=
    sub_pos.mpr (orbit_right_mem_Ioo hφ n).1.2
  have hd_pos : 0 < deriv ((to1D φ)^[n]) (τ.2.2.1 : ℝ) :=
    deriv_iter_pos_1d ((to1D_contDiff φ).differentiable (by simp)) (to1D_deriv_pos φ) n _
  exact div_pos (mul_pos hlog hgap) hd_pos

private lemma continuousAt_ratioH {τ : Quad} {n : ℕ} {φ₀ : DiffCompact 1 1} (hφ₀ : φ₀ ∈ Vset τ) :
    ContinuousAt (ratioH τ n) φ₀ := by
  have hA : ContinuousAt (ratioA τ n) φ₀ := by
    unfold ratioA
    have hda : ContinuousAt (fun φ => deriv (to1D φ) (fixL τ φ)) φ₀ :=
      continuousAt_deriv_to1D_comp (continuousAt_fixL hφ₀)
    have hlog : ContinuousAt (fun φ => Real.log (deriv (to1D φ) (fixL τ φ))) φ₀ :=
      ContinuousAt.comp (g := Real.log) (f := fun φ => deriv (to1D φ) (fixL τ φ))
        (Real.continuousAt_log (to1D_deriv_pos φ₀ (fixL τ φ₀)).ne') hda
    have hxn : ContinuousAt (fun φ => (to1D φ).symm^[n] (τ.2.2.1 : ℝ)) φ₀ :=
      continuousAt_iter_symm_comp n continuousAt_const
    have hdn : ContinuousAt (fun φ => deriv ((to1D φ)^[n]) ((to1D φ).symm^[n] (τ.2.2.1 : ℝ))) φ₀ :=
      continuousAt_deriv_iter_comp n hxn
    exact (hlog.mul (hxn.sub (continuousAt_fixL hφ₀))).mul hdn
  have hB : ContinuousAt (ratioB τ n) φ₀ := by
    unfold ratioB
    have hdb : ContinuousAt (fun φ => deriv (to1D φ) (fixR τ φ)) φ₀ :=
      continuousAt_deriv_to1D_comp (continuousAt_fixR hφ₀)
    have hlog : ContinuousAt (fun φ => -Real.log (deriv (to1D φ) (fixR τ φ))) φ₀ :=
      (ContinuousAt.comp (g := Real.log) (f := fun φ => deriv (to1D φ) (fixR τ φ))
        (Real.continuousAt_log (to1D_deriv_pos φ₀ (fixR τ φ₀)).ne') hdb).neg
    have hyn : ContinuousAt (fun φ => (to1D φ)^[n] (τ.2.2.1 : ℝ)) φ₀ :=
      continuousAt_iter_comp n continuousAt_const
    have hdn : ContinuousAt (fun φ => deriv ((to1D φ)^[n]) (τ.2.2.1 : ℝ)) φ₀ :=
      continuousAt_deriv_iter_comp n continuousAt_const
    have hdn_ne : deriv ((to1D φ₀)^[n]) (τ.2.2.1 : ℝ) ≠ 0 :=
      (deriv_iter_pos_1d ((to1D_contDiff φ₀).differentiable (by simp)) (to1D_deriv_pos φ₀) n _).ne'
    exact (hlog.mul ((continuousAt_fixR hφ₀).sub hyn)).div hdn hdn_ne
  exact hA.div hB (ratioB_pos hφ₀ n).ne'

private lemma orbit_left_tendsto {τ : Quad} {φ : DiffCompact 1 1} (hφ : φ ∈ Vset τ) :
    Tendsto (fun n : ℕ => (to1D φ).symm^[n] (τ.2.2.1 : ℝ)) atTop (𝓝 (fixL τ φ)) := by
  let x : ℕ → ℝ := fun n => (to1D φ).symm^[n] (τ.2.2.1 : ℝ)
  have hanti : Antitone x := (orbit_left_strictAnti hφ).antitone
  have hbdd : BddBelow (range x) :=
    ⟨fixL τ φ, by rintro _ ⟨n, rfl⟩; exact (orbit_left_mem_Ioo hφ n).1.1.le⟩
  have htend : Tendsto x atTop (𝓝 (⨅ n, x n)) := tendsto_atTop_ciInf hanti hbdd
  set L := ⨅ n, x n
  have hL_ge : fixL τ φ ≤ L := le_ciInf fun n => (orbit_left_mem_Ioo hφ n).1.1.le
  have hL_le : L ≤ (τ.2.2.1 : ℝ) := ciInf_le hbdd 0
  have hfix : to1D φ L = L := by
    have h1 : Tendsto (fun n => to1D φ (x (n + 1))) atTop (𝓝 (to1D φ L)) :=
      ((to1D φ).continuous.tendsto L).comp (htend.comp (tendsto_add_atTop_nat 1))
    have h2 : (fun n => to1D φ (x (n + 1))) = x := funext fun n => by
      change to1D φ ((to1D φ).symm^[n + 1] (τ.2.2.1 : ℝ)) = (to1D φ).symm^[n] (τ.2.2.1 : ℝ)
      rw [Function.iterate_succ_apply', (to1D φ).apply_symm_apply]
    change Tendsto (fun n => to1D φ (x (n + 1))) atTop (𝓝 (to1D φ L)) at h1
    rw [h2] at h1
    exact tendsto_nhds_unique h1 htend
  have hLeq : L = fixL τ φ :=
    fixL_unique hφ ⟨(fixL_spec hφ).1.1.le.trans hL_ge, hL_le⟩ hfix
  rwa [hLeq] at htend

private lemma orbit_right_tendsto {τ : Quad} {φ : DiffCompact 1 1} (hφ : φ ∈ Vset τ) :
    Tendsto (fun n : ℕ => (to1D φ)^[n] (τ.2.2.1 : ℝ)) atTop (𝓝 (fixR τ φ)) := by
  let y : ℕ → ℝ := fun n => (to1D φ)^[n] (τ.2.2.1 : ℝ)
  have hmono : Monotone y := (orbit_right_strictMono hφ).monotone
  have hbdd : BddAbove (range y) :=
    ⟨fixR τ φ, by rintro _ ⟨n, rfl⟩; exact (orbit_right_mem_Ioo hφ n).1.2.le⟩
  have htend : Tendsto y atTop (𝓝 (⨆ n, y n)) := tendsto_atTop_ciSup hmono hbdd
  set M := ⨆ n, y n
  have hM_ge : (τ.2.2.1 : ℝ) ≤ M := le_ciSup hbdd 0
  have hM_le : M ≤ fixR τ φ := ciSup_le fun n => (orbit_right_mem_Ioo hφ n).1.2.le
  have hfix : to1D φ M = M := by
    have h1 : Tendsto (fun n => to1D φ (y n)) atTop (𝓝 (to1D φ M)) :=
      ((to1D φ).continuous.tendsto M).comp htend
    have h2 : (fun n => to1D φ (y n)) = fun n => y (n + 1) := funext fun n => by
      change to1D φ ((to1D φ)^[n] (τ.2.2.1 : ℝ)) = (to1D φ)^[n + 1] (τ.2.2.1 : ℝ)
      rw [Function.iterate_succ_apply']
    change Tendsto (fun n => to1D φ (y n)) atTop (𝓝 (to1D φ M)) at h1
    rw [h2] at h1
    exact tendsto_nhds_unique h1 (htend.comp (tendsto_add_atTop_nat 1))
  have hMs : (τ.2.2.2 : ℝ) ≤ M := by
    by_contra hlt; push Not at hlt
    linarith [hφ.2.2.2.2.1 M ⟨hM_ge, hlt.le⟩]
  have hMeq : M = fixR τ φ :=
    fixR_unique hφ ⟨hMs, hM_le.trans (fixR_spec hφ).1.2.le⟩ hfix
  rwa [hMeq] at htend

private def Fset (τ : Quad) (N : ℕ) : Set (DiffCompact 1 1) :=
  {φ ∈ Vset τ | ∀ n : ℕ, N ≤ n → (1 / 2 : ℝ) ≤ ratioH τ n φ ∧ ratioH τ n φ ≤ 2}

private lemma Fset_closed_in_V {τ : Quad} {N : ℕ} :
    ∀ φ ∈ Vset τ, φ ∈ closure (Fset τ N) → φ ∈ Fset τ N := by
  intro φ hφ hcl
  refine ⟨hφ, fun n hn => ?_⟩
  have hcont : ContinuousAt (ratioH τ n) φ := continuousAt_ratioH hφ
  have hsub : Fset τ N ⊆ {ψ | (1 / 2 : ℝ) ≤ ratioH τ n ψ ∧ ratioH τ n ψ ≤ 2} :=
    fun ψ hψ => hψ.2 n hn
  have h1 : (1 / 2 : ℝ) ≤ ratioH τ n φ := by
    by_contra hlt; push Not at hlt
    have hopen : {ψ | ratioH τ n ψ < 1 / 2} ∈ 𝓝 φ :=
      hcont.preimage_mem_nhds ((isOpen_lt continuous_id continuous_const).mem_nhds hlt)
    rw [mem_closure_iff_nhds] at hcl
    obtain ⟨ψ, hψ1, hψ2⟩ := hcl _ hopen
    linarith [show ratioH τ n ψ < 1 / 2 from hψ1, (hsub hψ2).1]
  have h2 : ratioH τ n φ ≤ 2 := by
    by_contra hgt; push Not at hgt
    have hopen : {ψ | 2 < ratioH τ n ψ} ∈ 𝓝 φ :=
      hcont.preimage_mem_nhds ((isOpen_lt continuous_const continuous_id).mem_nhds hgt)
    rw [mem_closure_iff_nhds] at hcl
    obtain ⟨ψ, hψ1, hψ2⟩ := hcl _ hopen
    linarith [show 2 < ratioH τ n ψ from hψ1, (hsub hψ2).2]
  exact ⟨h1, h2⟩

-- Bump function for wiggle perturbation
private noncomputable def wiggleBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1, by norm_num, by norm_num⟩

private noncomputable def wiggleG (t : ℝ) : ℝ := t * wiggleBump t

private lemma wiggleG_contDiff : ContDiff ℝ (1 : WithTop ℕ∞) wiggleG :=
  contDiff_id.mul ((wiggleBump.contDiff (n := (⊤ : ℕ∞))).of_le
    (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)))

private lemma wiggleG_zero_of_abs_ge {t : ℝ} (ht : 1 ≤ |t|) : wiggleG t = 0 := by
  dsimp [wiggleG]
  have : wiggleBump t = 0 := wiggleBump.zero_of_le_dist
    (by simpa [wiggleBump, Real.dist_eq] using ht)
  rw [this, mul_zero]

private lemma wiggleG_eq_id_of_abs_le {t : ℝ} (ht : |t| ≤ 1 / 4) : wiggleG t = t := by
  dsimp [wiggleG]
  have : wiggleBump t = 1 := wiggleBump.one_of_mem_closedBall
    (by simpa [wiggleBump, mem_closedBall, Real.dist_eq] using ht)
  rw [this, mul_one]

private lemma wiggleG_abs_le_one (t : ℝ) : |wiggleG t| ≤ 1 := by
  by_cases ht : |t| ≤ 1
  · dsimp [wiggleG]
    rw [abs_mul, abs_of_nonneg wiggleBump.nonneg]
    calc |t| * wiggleBump t ≤ 1 * 1 :=
          mul_le_mul ht wiggleBump.le_one wiggleBump.nonneg (by norm_num)
      _ = 1 := one_mul 1
  · push Not at ht; rw [wiggleG_zero_of_abs_ge ht.le, abs_zero]; norm_num

private lemma deriv_wiggleG_zero : deriv wiggleG 0 = 1 := by
  have hev : wiggleG =ᶠ[𝓝 (0 : ℝ)] id := by
    filter_upwards [closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
    exact wiggleG_eq_id_of_abs_le (by simpa [mem_closedBall, Real.dist_eq] using ht)
  rw [hev.deriv_eq]; simp

private lemma deriv_wiggleG_zero_of_abs_ge {t : ℝ} (ht : 1 ≤ |t|) : deriv wiggleG t = 0 := by
  have hcont : Continuous (deriv wiggleG) := wiggleG_contDiff.continuous_deriv (by simp)
  rcases eq_or_lt_of_le ht with heq | hgt
  · -- boundary ±1: approach from outside (|s| > 1)
    by_cases hpos : 0 ≤ t
    · have ht1 : t = 1 := by rw [abs_of_nonneg hpos] at heq; exact heq.symm
      rw [ht1]
      have htend : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h0 : ∀ n : ℕ, deriv wiggleG ((1 : ℝ) + 1 / ((n : ℝ) + 1)) = 0 := fun n => by
        have hgt' : 1 < |(1 : ℝ) + 1 / ((n : ℝ) + 1)| := by
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          rw [abs_of_pos (by linarith)]; linarith
        have hev : wiggleG =ᶠ[𝓝 ((1 : ℝ) + 1 / ((n : ℝ) + 1))] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt'] with s hs
          exact wiggleG_zero_of_abs_ge hs.le
        rw [hev.deriv_eq]; simp
      have h1 : Tendsto (fun n : ℕ => deriv wiggleG ((1 : ℝ) + 1 / ((n : ℝ) + 1))) atTop
          (𝓝 (deriv wiggleG 1)) := (hcont.tendsto 1).comp htend
      simp_rw [h0] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    · push Not at hpos
      have ht1 : t = -1 := by rw [abs_of_neg hpos] at heq; linarith
      rw [ht1]
      have htend : Tendsto (fun n : ℕ => (-1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (-1)) := by
        simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h0 : ∀ n : ℕ, deriv wiggleG ((-1 : ℝ) - 1 / ((n : ℝ) + 1)) = 0 := fun n => by
        have hgt' : 1 < |(-1 : ℝ) - 1 / ((n : ℝ) + 1)| := by
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          rw [abs_of_neg (by linarith)]; linarith
        have hev : wiggleG =ᶠ[𝓝 ((-1 : ℝ) - 1 / ((n : ℝ) + 1))] fun _ => 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt'] with s hs
          exact wiggleG_zero_of_abs_ge hs.le
        rw [hev.deriv_eq]; simp
      have h1 : Tendsto (fun n : ℕ => deriv wiggleG ((-1 : ℝ) - 1 / ((n : ℝ) + 1))) atTop
          (𝓝 (deriv wiggleG (-1))) := (hcont.tendsto (-1)).comp htend
      simp_rw [h0] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
  · have hev : wiggleG =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
      exact wiggleG_zero_of_abs_ge hs.le
    rw [hev.deriv_eq]; simp

private lemma exists_deriv_wiggleG_bound :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t : ℝ, |deriv wiggleG t| ≤ M := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (wiggleG_contDiff.continuous_deriv (by simp)).norm.continuousOn
  refine ⟨max 1 K, le_max_left _ _, fun t => ?_⟩
  by_cases ht : |t| ≤ 1
  · have hmem : t ∈ Icc (-1 : ℝ) 1 := abs_le.mp ht
    have := hK t hmem
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs] at this
    exact this.trans (le_max_right _ _)
  · push Not at ht
    rw [deriv_wiggleG_zero_of_abs_ge ht.le, abs_zero]
    exact le_trans (by norm_num) (le_max_left 1 K)

-- Wiggle escape lemma: preserves support radius R!
private lemma exists_wiggle_escape {τ : Quad} {N : ℕ} {R : ℝ} (hR : 0 < R)
    (φ : DiffBall 1 1 R) (hφ : φ.1 ∈ Fset τ N) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : DiffBall 1 1 R,
      (∀ t : ℝ, |to1D ψ.1 t - to1D φ.1 t| < ε) ∧
      (∀ t : ℝ, |deriv (to1D ψ.1) t - deriv (to1D φ.1) t| < ε) ∧
      ψ.1 ∈ Vset τ ∧ ψ.1 ∉ Fset τ N := by
  have hV : φ.1 ∈ Vset τ := hφ.1
  let p : ℝ := τ.1; let q : ℝ := τ.2.1; let r : ℝ := τ.2.2.1; let s : ℝ := τ.2.2.2
  have hpr : p ≤ r := by dsimp [p, r]; exact_mod_cast hV.1.1.le
  set a := fixL τ φ.1
  set b := fixR τ φ.1
  have ⟨ha, hfa⟩ := fixL_spec hV
  have ⟨hb, hfb⟩ := fixR_spec hV
  -- Automatically -R < p and q < R because φ.1 is supported in [-R, R]!
  have hp_gt : -R < p := by
    by_contra h; push Not at h
    have := to1D_eq_self_of_supp φ.1 φ.2 (t := p) (by rw [abs_of_neg (by linarith)]; linarith)
    linarith [hV.2.1]
  have hq_lt : q < R := by
    by_contra h; push Not at h
    have := to1D_eq_self_of_supp φ.1 φ.2 (t := q) (by rw [abs_of_nonneg (by linarith)]; linarith)
    linarith [hV.2.2.2.2.2.2.1]
  have hd_cont : Continuous (deriv (to1D φ.1)) := (to1D_contDiff φ.1).continuous_deriv (by simp)
  obtain ⟨xmin, hxmin, hmin_le⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hpr)
    (hd_cont.sub continuous_const).continuousOn
  obtain ⟨xmax, hxmax, hmax_ge⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hpr)
    hd_cont.continuousOn
  let m : ℝ := deriv (to1D φ.1) xmin - 1
  have hm_pos : 0 < m := sub_pos.mpr (hV.2.2.2.1 xmin hxmin)
  let Λ : ℝ := deriv (to1D φ.1) xmax
  have hΛ_gt1 : 1 < Λ := hV.2.2.2.1 xmax hxmax
  have hΛ_pos : 0 < Λ := by linarith
  obtain ⟨M, hM1, hM⟩ := exists_deriv_wiggleG_bound
  have hM_pos : 0 < M := by linarith
  let c : ℝ := min (ε / (2 * M)) (m / (2 * M))
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  have hcM_eps : c * M < ε := by
    have : c ≤ ε / (2 * M) := min_le_left _ _
    calc c * M ≤ (ε / (2 * M)) * M := mul_le_mul_of_nonneg_right this hM_pos.le
      _ = ε / 2 := by field_simp [hM_pos.ne']
      _ < ε := by linarith
  have hcM_m : c * M ≤ m / 2 := by
    have : c ≤ m / (2 * M) := min_le_right _ _
    calc c * M ≤ (m / (2 * M)) * M := mul_le_mul_of_nonneg_right this hM_pos.le
      _ = m / 2 := by field_simp [hM_pos.ne']
  have hratio_gt1 : 1 < 1 + c / Λ := by linarith [div_pos hc_pos hΛ_pos]
  obtain ⟨L₀, hL₀⟩ := pow_unbounded_of_one_lt (4 : ℝ) hratio_gt1
  let L : ℕ := max (max N 1) L₀
  have hLN : N ≤ L := le_trans (le_max_left _ _) (le_max_left _ _)
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) (le_max_left _ _)
  have hLL₀ : L₀ ≤ L := le_max_right _ _
  have hpow4 : (4 : ℝ) < (1 + c / Λ) ^ L :=
    lt_of_lt_of_le hL₀ (pow_le_pow_right₀ hratio_gt1.le hLL₀)
  let x : ℕ → ℝ := fun j => (to1D φ.1).symm^[j] r
  have hx_anti : StrictAnti x := orbit_left_strictAnti hV
  let J : Finset ℕ := Finset.Icc 1 L
  have hJne : J.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL1⟩⟩
  let gap : ℝ := J.inf' hJne fun j => min (x (j - 1) - x j) (x j - a)
  have hgap_pos : 0 < gap := (Finset.lt_inf'_iff hJne).mpr fun j hj => by
    have ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
    have h1 : x j < x (j - 1) := hx_anti (by omega)
    have h2 : a < x j := (orbit_left_mem_Ioo hV j).1.1
    exact lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)
  let δ : ℝ := min (gap / 3) (ε / (2 * c))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_gap : ∀ j ∈ J, 3 * δ ≤ x (j - 1) - x j ∧ 3 * δ ≤ x j - a := fun j hj => by
    have hle : gap ≤ min (x (j - 1) - x j) (x j - a) := Finset.inf'_le _ hj
    have hδl : δ ≤ gap / 3 := min_le_left _ _
    exact ⟨by linarith [min_le_left (x (j - 1) - x j) (x j - a)],
           by linarith [min_le_right (x (j - 1) - x j) (x j - a)]⟩
  have hdisj : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → 3 * δ ≤ |x j - x j'| := by
    intro j hj j' hj' hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : x j' ≤ x j := (hx_anti hlt).le
      have h2 : x j' ≤ x (j' - 1) := (hx_anti (by have := (Finset.mem_Icc.mp hj').1; omega)).le
      have h3 : x (j' - 1) ≤ x j := hx_anti.antitone (by omega)
      rw [abs_of_nonneg (by linarith)]
      linarith [(hδ_gap j' hj').1]
    · have h3 : x (j - 1) ≤ x j' := hx_anti.antitone (by omega)
      rw [abs_of_neg (by linarith [hx_anti hgt])]
      linarith [(hδ_gap j hj).1]
  have hterm_cd : ∀ j : ℕ, ContDiff ℝ (1 : WithTop ℕ∞)
      (fun t : ℝ => c * δ * wiggleG ((t - x j) / δ)) := fun j =>
    contDiff_const.mul (wiggleG_contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ))
  have hterm_hd : ∀ (j : ℕ) (t : ℝ),
      HasDerivAt (fun u : ℝ => c * δ * wiggleG ((u - x j) / δ))
        (c * deriv wiggleG ((t - x j) / δ)) t := fun j t => by
    have hlin : HasDerivAt (fun u : ℝ => (u - x j) / δ) (1 / δ) t :=
      ((hasDerivAt_id t).sub_const (x j)).div_const δ
    have hg : HasDerivAt (fun u : ℝ => wiggleG ((u - x j) / δ))
        (deriv wiggleG ((t - x j) / δ) * (1 / δ)) t :=
      (wiggleG_contDiff.differentiable (by simp) _).hasDerivAt.comp t hlin
    have hm := hg.const_mul (c * δ)
    have hval : c * δ * (deriv wiggleG ((t - x j) / δ) * (1 / δ)) =
        c * deriv wiggleG ((t - x j) / δ) := by field_simp [hδ_pos.ne']
    rwa [hval] at hm
  let gfun : ℝ → ℝ := fun t =>
    to1D φ.1 t + ∑ j ∈ J, c * δ * wiggleG ((t - x j) / δ)
  have hg_cd : ContDiff ℝ (1 : WithTop ℕ∞) gfun :=
    (to1D_contDiff φ.1).add (ContDiff.sum fun j _ => hterm_cd j)
  have hg_hd : ∀ t : ℝ, HasDerivAt gfun
      (deriv (to1D φ.1) t + ∑ j ∈ J, c * deriv wiggleG ((t - x j) / δ)) t := fun t =>
    ((to1D_contDiff φ.1).differentiable (by simp) t).hasDerivAt.add
      (HasDerivAt.fun_sum fun j _ => hterm_hd j t)
  have hg_deriv : ∀ t : ℝ, deriv gfun t =
      deriv (to1D φ.1) t + ∑ j ∈ J, c * deriv wiggleG ((t - x j) / δ) := fun t => (hg_hd t).deriv
  have hat_most_one : ∀ t : ℝ, ∀ j ∈ J, ∀ j' ∈ J, |t - x j| < δ → |t - x j'| < δ → j = j' := by
    intro t j hj j' hj' h1 h2
    by_contra hne
    have hsep := hdisj j hj j' hj' hne
    have htri : |x j - x j'| ≤ |t - x j| + |t - x j'| := by
      calc |x j - x j'| = |(t - x j') - (t - x j)| := by ring_nf
        _ ≤ |t - x j'| + |t - x j| := abs_sub _ _
        _ = |t - x j| + |t - x j'| := add_comm _ _
    linarith
  have hsum_val_le : ∀ t : ℝ, |∑ j ∈ J, c * δ * wiggleG ((t - x j) / δ)| ≤ c * δ := fun t => by
    by_cases hex : ∃ j ∈ J, |t - x j| < δ
    · obtain ⟨j₀, hj₀, hlt⟩ := hex
      have heq : ∑ j ∈ J, c * δ * wiggleG ((t - x j) / δ) = c * δ * wiggleG ((t - x j₀) / δ) := by
        refine Finset.sum_eq_single j₀ (fun j hj hne => ?_) (fun h => (h hj₀).elim)
        have hge : δ ≤ |t - x j| := by
          by_contra h; push Not at h; exact hne (hat_most_one t j hj j₀ hj₀ h hlt)
        have hge1 : 1 ≤ |(t - x j) / δ| := by
          rw [abs_div, abs_of_pos hδ_pos, one_le_div hδ_pos]; exact hge
        rw [wiggleG_zero_of_abs_ge hge1, mul_zero]
      rw [heq, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (wiggleG_abs_le_one _)
    · push Not at hex
      have heq : ∑ j ∈ J, c * δ * wiggleG ((t - x j) / δ) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hge1 : 1 ≤ |(t - x j) / δ| := by
            rw [abs_div, abs_of_pos hδ_pos, one_le_div hδ_pos]; exact hex j hj
          rw [wiggleG_zero_of_abs_ge hge1, mul_zero]
      rw [heq, abs_zero]; positivity
  have hsum_der_le : ∀ t : ℝ, |∑ j ∈ J, c * deriv wiggleG ((t - x j) / δ)| ≤ c * M := fun t => by
    by_cases hex : ∃ j ∈ J, |t - x j| < δ
    · obtain ⟨j₀, hj₀, hlt⟩ := hex
      have heq : ∑ j ∈ J, c * deriv wiggleG ((t - x j) / δ) =
          c * deriv wiggleG ((t - x j₀) / δ) := by
        refine Finset.sum_eq_single j₀ (fun j hj hne => ?_) (fun h => (h hj₀).elim)
        have hge : δ ≤ |t - x j| := by
          by_contra h; push Not at h; exact hne (hat_most_one t j hj j₀ hj₀ h hlt)
        have hge1 : 1 ≤ |(t - x j) / δ| := by
          rw [abs_div, abs_of_pos hδ_pos, one_le_div hδ_pos]; exact hge
        rw [deriv_wiggleG_zero_of_abs_ge hge1, mul_zero]
      rw [heq, abs_mul, abs_of_pos hc_pos]
      exact mul_le_mul_of_nonneg_left (hM _) hc_pos.le
    · push Not at hex
      have heq : ∑ j ∈ J, c * deriv wiggleG ((t - x j) / δ) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hge1 : 1 ≤ |(t - x j) / δ| := by
            rw [abs_div, abs_of_pos hδ_pos, one_le_div hδ_pos]; exact hex j hj
          rw [deriv_wiggleG_zero_of_abs_ge hge1, mul_zero]
      rw [heq, abs_zero]; positivity
  have hsupp_in : ∀ t : ℝ, (t ≤ a + δ ∨ r - δ ≤ t) →
      gfun t = to1D φ.1 t ∧ deriv gfun t = deriv (to1D φ.1) t := by
    intro t ht
    have hall : ∀ j ∈ J, δ ≤ |t - x j| := fun j hj => by
      have ⟨hg1, hg2⟩ := hδ_gap j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hxj_le : x j + 3 * δ ≤ r := by
        have h1 : x (j - 1) ≤ x 0 := hx_anti.antitone (Nat.zero_le _)
        have hx0 : x 0 = r := rfl
        linarith
      rcases ht with hl | hr'
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    have hs1 : ∑ j ∈ J, c * δ * wiggleG ((t - x j) / δ) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [wiggleG_zero_of_abs_ge
            (by rw [abs_div, abs_of_pos hδ_pos, one_le_div hδ_pos]; exact hall j hj),
          mul_zero]
    have hs2 : ∑ j ∈ J, c * deriv wiggleG ((t - x j) / δ) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [deriv_wiggleG_zero_of_abs_ge
            (by rw [abs_div, abs_of_pos hδ_pos, one_le_div hδ_pos]; exact hall j hj),
          mul_zero]
    exact ⟨by dsimp [gfun]; rw [hs1, add_zero], by rw [hg_deriv, hs2, add_zero]⟩
  have hg_deriv_pr : ∀ t ∈ Icc p r, 1 < deriv gfun t := fun t ht => by
    rw [hg_deriv]
    have h1 := hmin_le ht; dsimp at h1
    have h2 := (abs_le.mp (hsum_der_le t)).1
    dsimp [m] at hcM_m; linarith
  have hg_pos : ∀ t : ℝ, 0 < deriv gfun t := fun t => by
    by_cases ht : t ∈ Icc p r
    · linarith [hg_deriv_pr t ht]
    · have hout : t ≤ a + δ ∨ r - δ ≤ t := by
        by_contra h; push Not at h
        exact ht ⟨by linarith [ha.1], by linarith⟩
      rw [(hsupp_in t hout).2]
      exact to1D_deriv_pos φ.1 t
  have hg_supp : ∀ t : ℝ, R ≤ |t| → gfun t = t := fun t ht => by
    have hout : t ≤ a + δ ∨ r - δ ≤ t := by
      rcases le_or_gt 0 t with h0 | h0
      · rw [abs_of_nonneg h0] at ht
        right
        have hrs : r < s := by dsimp [r, s]; exact_mod_cast hV.1.2.1
        have hsq : s < q := by dsimp [s, q]; exact_mod_cast hV.1.2.2
        linarith
      · rw [abs_of_neg h0] at ht
        left; linarith [ha.1]
    rw [(hsupp_in t hout).1]
    exact to1D_eq_self_of_supp φ.1 φ.2 ht
  let ψ : DiffBall 1 1 R := of1D hg_cd hg_pos hR hg_supp
  have hψ_eq : to1D ψ.1 = gfun := funext (to1D_of1D hg_cd hg_pos hR hg_supp)
  have hψ_V : ψ.1 ∈ Vset τ := by
    refine ⟨hV.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hψ_eq, (hsupp_in p (Or.inl (by linarith [ha.1]))).1]; exact hV.2.1
    · rw [hψ_eq, (hsupp_in r (Or.inr (by linarith))).1]; exact hV.2.2.1
    · intro t ht; rw [hψ_eq]; exact hg_deriv_pr t ht
    · intro t ht; rw [hψ_eq, (hsupp_in t (Or.inr (by linarith [ht.1]))).1]; exact hV.2.2.2.2.1 t ht
    · have hrs : r < s := by dsimp [r, s]; exact_mod_cast hV.1.2.1
      rw [hψ_eq, (hsupp_in s (Or.inr (by linarith))).1]; exact hV.2.2.2.2.2.1
    · have hrs : r < s := by dsimp [r, s]; exact_mod_cast hV.1.2.1
      have hsq : s < q := by dsimp [s, q]; exact_mod_cast hV.1.2.2
      rw [hψ_eq, (hsupp_in q (Or.inr (by linarith))).1]; exact hV.2.2.2.2.2.2.1
    · intro t ht
      have hrs : r < s := by dsimp [r, s]; exact_mod_cast hV.1.2.1
      rw [hψ_eq, (hsupp_in t (Or.inr (by linarith [ht.1]))).2]; exact hV.2.2.2.2.2.2.2 t ht
  have ha_eq : fixL τ ψ.1 = a :=
    (fixL_unique hψ_V ⟨ha.1.le, ha.2.le⟩
      (by rw [hψ_eq, (hsupp_in a (Or.inl (by linarith))).1, hfa])).symm
  have hb_eq : fixR τ ψ.1 = b := by
    have hrs : r < s := by dsimp [r, s]; exact_mod_cast hV.1.2.1
    exact (fixR_unique hψ_V ⟨hb.1.le, hb.2.le⟩
      (by rw [hψ_eq, (hsupp_in b (Or.inr (by linarith [hb.1]))).1, hfb])).symm
  have hda_eq : deriv (to1D ψ.1) a = deriv (to1D φ.1) a := by
    rw [hψ_eq, (hsupp_in a (Or.inl (by linarith))).2]
  have hdb_eq : deriv (to1D ψ.1) b = deriv (to1D φ.1) b := by
    have hrs : r < s := by dsimp [r, s]; exact_mod_cast hV.1.2.1
    rw [hψ_eq, (hsupp_in b (Or.inr (by linarith [hb.1]))).2]
  have hy_eq : ∀ n : ℕ, (to1D ψ.1)^[n] r = (to1D φ.1)^[n] r ∧
      deriv ((to1D ψ.1)^[n]) r = deriv ((to1D φ.1)^[n]) r := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have hge : r ≤ (to1D φ.1)^[n] r := (orbit_right_mem_Ioo hV n).2
      have hsame := hsupp_in ((to1D φ.1)^[n] r) (Or.inr (by linarith))
      constructor
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1, hψ_eq, hsame.1]
      · rw [deriv_iter_succ_1d ((to1D_contDiff ψ.1).differentiable (by simp)),
            deriv_iter_succ_1d ((to1D_contDiff φ.1).differentiable (by simp)),
            ih.1, ih.2, hψ_eq, hsame.2]
  have hB_eq : ratioB τ L ψ.1 = ratioB τ L φ.1 := by
    dsimp [ratioB]; rw [hb_eq, hdb_eq, (hy_eq L).1, (hy_eq L).2]
  have hψ_at_xj : ∀ j ∈ J, to1D ψ.1 (x j) = x (j - 1) ∧
      deriv (to1D ψ.1) (x j) = deriv (to1D φ.1) (x j) + c := fun j hj => by
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hfxj : to1D φ.1 (x j) = x (j - 1) := by
      dsimp [x]
      have : j = (j - 1) + 1 := by omega
      conv_lhs => rw [this, Function.iterate_succ_apply']
      simp
    have hs1 : ∑ j' ∈ J, c * δ * wiggleG ((x j - x j') / δ) = 0 :=
      Finset.sum_eq_zero fun j' hj' => by
        by_cases heq : j' = j
        · subst heq; simp [wiggleG_eq_id_of_abs_le (by norm_num : |(0 : ℝ)| ≤ 1 / 4)]
        · have hge1 : 1 ≤ |(x j - x j') / δ| := by
            rw [abs_div, abs_of_pos hδ_pos, one_le_div hδ_pos]
            linarith [hdisj j hj j' hj' (Ne.symm heq)]
          rw [wiggleG_zero_of_abs_ge hge1, mul_zero]
    have hs2 : ∑ j' ∈ J, c * deriv wiggleG ((x j - x j') / δ) = c := by
      rw [Finset.sum_eq_single j]
      · simp [deriv_wiggleG_zero]
      · intro j' hj' hne
        have hge1 : 1 ≤ |(x j - x j') / δ| := by
          rw [abs_div, abs_of_pos hδ_pos, one_le_div hδ_pos]
          linarith [hdisj j hj j' hj' (Ne.symm hne)]
        rw [deriv_wiggleG_zero_of_abs_ge hge1, mul_zero]
      · intro h; exact (h hj).elim
    exact ⟨by rw [hψ_eq]; dsimp [gfun]; rw [hs1, add_zero, hfxj],
           by rw [hψ_eq, hg_deriv, hs2]⟩
  have hsym_eq : ∀ j : ℕ, j ≤ L → (to1D ψ.1).symm^[j] r = x j := fun j => by
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hjL
      rw [Function.iterate_succ_apply', ih (by omega)]
      have h := (hψ_at_xj (j + 1) (Finset.mem_Icc.mpr ⟨by omega, hjL⟩)).1
      simpa using (congrArg (to1D ψ.1).symm h).symm
  have hder_ind : ∀ k : ℕ, k ≤ L →
      (to1D ψ.1)^[k] (x L) = x (L - k) ∧
      (to1D φ.1)^[k] (x L) = x (L - k) ∧
      (1 + c / Λ) ^ k * deriv ((to1D φ.1)^[k]) (x L) ≤ deriv ((to1D ψ.1)^[k]) (x L) := fun k => by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hkL
      obtain ⟨hψk, hφk, hdk⟩ := ih (by omega)
      have hmemJ : L - k ∈ J := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hstepψ := hψ_at_xj (L - k) hmemJ
      have hstepφ : to1D φ.1 (x (L - k)) = x (L - k - 1) := by
        dsimp [x]
        have : L - k = (L - k - 1) + 1 := by omega
        conv_lhs => rw [this, Function.iterate_succ_apply']
        simp
      have hsub_eq : L - (k + 1) = L - k - 1 := by omega
      refine ⟨?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hψk, hstepψ.1, hsub_eq]
      · rw [Function.iterate_succ_apply', hφk, hstepφ, hsub_eq]
      · rw [deriv_iter_succ_1d ((to1D_contDiff ψ.1).differentiable (by simp)),
            deriv_iter_succ_1d ((to1D_contDiff φ.1).differentiable (by simp)),
            hψk, hφk, hstepψ.2]
        have hxj_mem : x (L - k) ∈ Icc p r :=
          ⟨ha.1.le.trans (orbit_left_mem_Ioo hV (L - k)).1.1.le, (orbit_left_mem_Ioo hV (L - k)).2⟩
        have hleΛ : deriv (to1D φ.1) (x (L - k)) ≤ Λ := hmax_ge hxj_mem
        have hfac : (1 + c / Λ) * deriv (to1D φ.1) (x (L - k)) ≤
            deriv (to1D φ.1) (x (L - k)) + c := by
          have : (c / Λ) * deriv (to1D φ.1) (x (L - k)) ≤ c := by
            calc (c / Λ) * deriv (to1D φ.1) (x (L - k))
                ≤ (c / Λ) * Λ := mul_le_mul_of_nonneg_left hleΛ (by positivity)
              _ = c := by field_simp [hΛ_pos.ne']
          linarith
        have hdk_pos : 0 ≤ deriv ((to1D φ.1)^[k]) (x L) :=
          (deriv_iter_pos_1d ((to1D_contDiff φ.1).differentiable (by simp))
            (to1D_deriv_pos φ.1) k _).le
        have hd_pos : 0 ≤ deriv (to1D φ.1) (x (L - k)) := (to1D_deriv_pos φ.1 _).le
        calc (1 + c / Λ) ^ (k + 1) * (deriv (to1D φ.1) (x (L - k)) * deriv ((to1D φ.1)^[k]) (x L))
            = ((1 + c / Λ) * deriv (to1D φ.1) (x (L - k))) *
              ((1 + c / Λ) ^ k * deriv ((to1D φ.1)^[k]) (x L)) := by ring
          _ ≤ (deriv (to1D φ.1) (x (L - k)) + c) * deriv ((to1D ψ.1)^[k]) (x L) :=
              mul_le_mul hfac hdk (mul_nonneg (pow_nonneg (by linarith) k) hdk_pos)
                (by linarith)
  have hA_ge : (1 + c / Λ) ^ L * ratioA τ L φ.1 ≤ ratioA τ L ψ.1 := by
    dsimp [ratioA]
    rw [ha_eq, hda_eq, hsym_eq L le_rfl]
    have hlog_pos : 0 < Real.log (deriv (to1D φ.1) a) :=
      Real.log_pos (hV.2.2.2.1 a ⟨ha.1.le, ha.2.le⟩)
    have hgap_pos' : 0 < x L - a := sub_pos.mpr (orbit_left_mem_Ioo hV L).1.1
    have hmul := mul_le_mul_of_nonneg_left (hder_ind L le_rfl).2.2
      (mul_pos hlog_pos hgap_pos').le
    linarith [show (1 + c / Λ) ^ L * (Real.log (deriv (to1D φ.1) a) * (x L - a) *
        deriv ((to1D φ.1)^[L]) (x L)) =
        Real.log (deriv (to1D φ.1) a) * (x L - a) *
        ((1 + c / Λ) ^ L * deriv ((to1D φ.1)^[L]) (x L)) by ring]
  have hH_gt2 : 2 < ratioH τ L ψ.1 := by
    dsimp [ratioH]
    rw [hB_eq]
    have hBp := ratioB_pos hV L
    have hHφ : (1 / 2 : ℝ) ≤ ratioA τ L φ.1 / ratioB τ L φ.1 := (hφ.2 L hLN).1
    have hA_pos : 0 < ratioA τ L φ.1 := by
      have := (le_div_iff₀ hBp).mp hHφ; linarith
    calc (2 : ℝ) = 4 * (1 / 2) := by norm_num
      _ < (1 + c / Λ) ^ L * (ratioA τ L φ.1 / ratioB τ L φ.1) := by
          calc (4 : ℝ) * (1 / 2) < (1 + c / Λ) ^ L * (1 / 2) := by nlinarith
            _ ≤ (1 + c / Λ) ^ L * (ratioA τ L φ.1 / ratioB τ L φ.1) :=
                mul_le_mul_of_nonneg_left hHφ (pow_nonneg (by linarith) L)
      _ = ((1 + c / Λ) ^ L * ratioA τ L φ.1) / ratioB τ L φ.1 := by ring
      _ ≤ ratioA τ L ψ.1 / ratioB τ L φ.1 := div_le_div_of_nonneg_right hA_ge hBp.le
  refine ⟨ψ, ?_, ?_, hψ_V, fun hmem => by linarith [(hmem.2 L hLN).2]⟩
  · intro t
    rw [hψ_eq]; dsimp [gfun]; rw [add_sub_cancel_left]
    have hcδ : c * δ < ε := by
      have : δ ≤ ε / (2 * c) := min_le_right _ _
      calc c * δ ≤ c * (ε / (2 * c)) := mul_le_mul_of_nonneg_left this hc_pos.le
        _ = ε / 2 := by field_simp [hc_pos.ne']
        _ < ε := by linarith
    exact lt_of_le_of_lt (hsum_val_le t) hcδ
  · intro t
    rw [hψ_eq, hg_deriv, add_sub_cancel_left]
    exact lt_of_le_of_lt (hsum_der_le t) hcM_eps

-- Bump function for density of ⋃_τ V_τ
private noncomputable def quadBump : ContDiffBump (0 : ℝ) :=
  ⟨3 / 4, 1, by norm_num, by norm_num⟩

private noncomputable def qFun (u : ℝ) : ℝ := quadBump u * (1 / 4 - u ^ 2)

private lemma qFun_contDiff : ContDiff ℝ (1 : WithTop ℕ∞) qFun :=
  ((quadBump.contDiff (n := (⊤ : ℕ∞))).of_le
    (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).mul (contDiff_const.sub (contDiff_id.pow 2))

private lemma qFun_zero_of_abs_ge {u : ℝ} (hu : 1 ≤ |u|) : qFun u = 0 := by
  dsimp [qFun]
  rw [quadBump.zero_of_le_dist (by simpa [quadBump, Real.dist_eq] using hu), zero_mul]

private lemma qFun_eq_of_abs_le {u : ℝ} (hu : |u| ≤ 3 / 4) : qFun u = 1 / 4 - u ^ 2 := by
  dsimp [qFun]
  rw [quadBump.one_of_mem_closedBall (by simpa [quadBump, mem_closedBall, Real.dist_eq] using hu),
    one_mul]

private lemma deriv_qFun_eq_of_abs_lt {u : ℝ} (hu : |u| < 3 / 4) : deriv qFun u = -2 * u := by
  have hev : qFun =ᶠ[𝓝 u] fun t => 1 / 4 - t ^ 2 := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hu] with t ht
    exact qFun_eq_of_abs_le ht.le
  rw [hev.deriv_eq]
  have hd : HasDerivAt (fun t : ℝ => 1 / 4 - t ^ 2) (-2 * u) u := by
    have h1 := (hasDerivAt_const u (1 / 4 : ℝ)).sub ((hasDerivAt_id u).mul (hasDerivAt_id u))
    have hfun' : ((fun _ : ℝ => (1 / 4 : ℝ)) - (id * id)) = fun t => 1 / 4 - t ^ 2 :=
      funext fun t => by simp [sq]
    have hval : (0 : ℝ) - (1 * id u + id u * 1) = -2 * u := by simp; ring
    rw [hfun', hval] at h1; exact h1
  exact hd.deriv

private lemma exists_qFun_bounds :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ u : ℝ, |qFun u| ≤ M ∧ |deriv qFun u| ≤ M := by
  have hcont_d : Continuous (deriv qFun) := qFun_contDiff.continuous_deriv (by simp)
  obtain ⟨K1, hK1⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    qFun_contDiff.continuous.norm.continuousOn
  obtain ⟨K2, hK2⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont_d.norm.continuousOn
  refine ⟨max 1 (max K1 K2), le_max_left _ _, fun u => ?_⟩
  by_cases hu : |u| ≤ 1
  · have hmem : u ∈ Icc (-1 : ℝ) 1 := abs_le.mp hu
    have h1 := hK1 u hmem; rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs] at h1
    have h2 := hK2 u hmem; rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs] at h2
    exact ⟨h1.trans (le_trans (le_max_left _ _) (le_max_right _ _)),
           h2.trans (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  · push Not at hu
    have hq0 : qFun u = 0 := qFun_zero_of_abs_ge hu.le
    have hd0 : deriv qFun u = 0 := by
      have hev : qFun =ᶠ[𝓝 u] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hu] with s hs
        exact qFun_zero_of_abs_ge hs.le
      rw [hev.deriv_eq]; simp
    rw [hq0, hd0, abs_zero]
    exact ⟨by linarith [le_max_left 1 (max K1 K2)], by linarith [le_max_left 1 (max K1 K2)]⟩

-- Simple 1D uniform C¹ scaling lemma: r * f(t / r) → f(t) as r → 1⁻
private lemma scale_close_c1_1d {f : ℝ → ℝ} (hf : ContDiff ℝ (1 : WithTop ℕ∞) f)
    {R : ℝ} (hR : 0 < R) (hsupp : ∀ t : ℝ, R ≤ |t| → f t = t) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      (∀ t : ℝ, |r * f (t / r) - f t| < ε) ∧
      (∀ t : ℝ, |deriv (fun u => r * f (u / r)) t - deriv f t| < ε) := by
  have hd_cont : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hf_uc : UniformContinuousOn f (Icc (-(2 * R)) (2 * R)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuous.continuousOn
  have hd_uc : UniformContinuousOn (deriv f) (Icc (-(2 * R)) (2 * R)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hd_cont.continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun t => ‖f t‖) hf.continuous.norm.continuousOn (s := Icc (-(2 * R)) (2 * R))
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := by positivity
  rw [Metric.uniformContinuousOn_iff] at hf_uc hd_uc
  obtain ⟨δ1, hδ1, hf_d⟩ := hf_uc (ε / 2) (half_pos hε)
  obtain ⟨δ2, hδ2, hd_d⟩ := hd_uc ε hε
  let η : ℝ := min (1 / 2) (min (ε / (2 * M')) (min (δ1 / (2 * R)) (δ2 / (2 * R))))
  have hη_pos : 0 < η :=
    lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  let r : ℝ := 1 - η / 2
  have hr_gt_half : 1 / 2 < r := by
    have : η ≤ 1 / 2 := min_le_left _ _; dsimp [r]; linarith
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have h1mr_M : (1 - r) * M' < ε / 2 := by
    have : η ≤ ε / (2 * M') := le_trans (min_le_right _ _) (min_le_left _ _)
    calc (1 - r) * M' = (η / 2) * M' := by dsimp [r]; ring
      _ < η * M' := by nlinarith
      _ ≤ (ε / (2 * M')) * M' := mul_le_mul_of_nonneg_right this hM'_pos.le
      _ = ε / 2 := by field_simp [hM'_pos.ne']
  have h1mr_d1 : (1 - r) * (2 * R) < δ1 := by
    have : η ≤ δ1 / (2 * R) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have h2R : 0 < 2 * R := by linarith
    calc (1 - r) * (2 * R) = (η / 2) * (2 * R) := by dsimp [r]; ring
      _ < η * (2 * R) := by nlinarith
      _ ≤ (δ1 / (2 * R)) * (2 * R) := mul_le_mul_of_nonneg_right this h2R.le
      _ = δ1 := by field_simp [h2R.ne']
  have h1mr_d2 : (1 - r) * (2 * R) < δ2 := by
    have : η ≤ δ2 / (2 * R) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have h2R : 0 < 2 * R := by linarith
    calc (1 - r) * (2 * R) = (η / 2) * (2 * R) := by dsimp [r]; ring
      _ < η * (2 * R) := by nlinarith
      _ ≤ (δ2 / (2 * R)) * (2 * R) := mul_le_mul_of_nonneg_right this h2R.le
      _ = δ2 := by field_simp [h2R.ne']
  have hderiv_eq : ∀ t : ℝ, deriv (fun u => r * f (u / r)) t = deriv f (t / r) := fun t => by
    have h1 : HasDerivAt (fun u => f (u / r)) (deriv f (t / r) * (1 / r)) t :=
      (hf.differentiable (by simp) _).hasDerivAt.comp t ((hasDerivAt_id t).div_const r)
    have h2 := h1.const_mul r
    have hv : r * (deriv f (t / r) * (1 / r)) = deriv f (t / r) := by field_simp [hr0.ne']
    rw [hv] at h2; exact h2.deriv
  have hderiv_one : ∀ t : ℝ, R ≤ |t| → deriv f t = 1 := fun t ht => by
    rcases eq_or_lt_of_le ht with heq | hgt
    · by_cases hpos : 0 ≤ t
      · have htR : t = R := by rw [abs_of_nonneg hpos] at heq; exact heq.symm
        rw [htR]
        have htend : Tendsto (fun n : ℕ => R + 1 / ((n : ℝ) + 1)) atTop (𝓝 R) := by
          simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have h0 : ∀ n : ℕ, deriv f (R + 1 / ((n : ℝ) + 1)) = 1 := fun n => by
          have : R < |R + 1 / ((n : ℝ) + 1)| := by
            have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            rw [abs_of_pos (by linarith)]; linarith
          have hev : f =ᶠ[𝓝 (R + 1 / ((n : ℝ) + 1))] id := by
            filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds this] with s hs
            exact hsupp s hs.le
          rw [hev.deriv_eq]; simp
        have h1 : Tendsto (fun n : ℕ => deriv f (R + 1 / ((n : ℝ) + 1))) atTop (𝓝 (deriv f R)) :=
          (hd_cont.tendsto R).comp htend
        simp_rw [h0] at h1
        exact tendsto_nhds_unique h1 tendsto_const_nhds
      · push Not at hpos
        have htR : t = -R := by rw [abs_of_neg hpos] at heq; linarith
        rw [htR]
        have htend : Tendsto (fun n : ℕ => -R - 1 / ((n : ℝ) + 1)) atTop (𝓝 (-R)) := by
          simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have h0 : ∀ n : ℕ, deriv f (-R - 1 / ((n : ℝ) + 1)) = 1 := fun n => by
          have : R < |-R - 1 / ((n : ℝ) + 1)| := by
            have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            rw [abs_of_neg (by linarith)]; linarith
          have hev : f =ᶠ[𝓝 (-R - 1 / ((n : ℝ) + 1))] id := by
            filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds this] with s hs
            exact hsupp s hs.le
          rw [hev.deriv_eq]; simp
        have h1 : Tendsto (fun n : ℕ => deriv f (-R - 1 / ((n : ℝ) + 1))) atTop
            (𝓝 (deriv f (-R))) := (hd_cont.tendsto (-R)).comp htend
        simp_rw [h0] at h1
        exact tendsto_nhds_unique h1 tendsto_const_nhds
    · have hev : f =ᶠ[𝓝 t] id := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
        exact hsupp s hs.le
      rw [hev.deriv_eq]; simp
  refine ⟨r, hr0, hr1, fun t => ?_, fun t => ?_⟩
  · by_cases ht : |t| ≤ R
    · have htr : |t / r| ≤ 2 * R := by
        rw [abs_div, abs_of_pos hr0, div_le_iff₀ hr0]; nlinarith
      have hdist : |t / r - t| < δ1 := by
        have : |t / r - t| = (1 - r) * |t / r| := by
          rw [show t / r - t = (1 - r) * (t / r) by field_simp [hr0.ne'], abs_mul,
              abs_of_pos (by linarith)]
        rw [this]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left htr (by linarith)) h1mr_d1
      have h1 : |f (t / r) - f t| < ε / 2 := by
        have := hf_d (t / r) (abs_le.mp (by linarith)) t (abs_le.mp (by linarith))
          (by simpa [Real.dist_eq] using hdist)
        simpa [Real.dist_eq] using this
      have hft_le : |f (t / r)| ≤ M' := by
        have := hM (t / r) (abs_le.mp (by linarith))
        rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _)
      calc |r * f (t / r) - f t|
          = |(r - 1) * f (t / r) + (f (t / r) - f t)| := by ring_nf
        _ ≤ |(r - 1) * f (t / r)| + |f (t / r) - f t| := abs_add_le _ _
        _ = (1 - r) * |f (t / r)| + |f (t / r) - f t| := by
            rw [abs_mul, abs_of_neg (by linarith)]; ring
        _ ≤ (1 - r) * M' + |f (t / r) - f t| := by gcongr
        _ < ε / 2 + ε / 2 := add_lt_add h1mr_M h1
        _ = ε := add_halves ε
    · push Not at ht
      have htr : R ≤ |t / r| := by
        rw [abs_div, abs_of_pos hr0, le_div_iff₀ hr0]; nlinarith
      rw [hsupp (t / r) htr, hsupp t ht.le, mul_div_cancel₀ _ hr0.ne', sub_self, abs_zero]
      exact hε
  · rw [hderiv_eq]
    by_cases ht : |t| ≤ R
    · have htr : |t / r| ≤ 2 * R := by
        rw [abs_div, abs_of_pos hr0, div_le_iff₀ hr0]; nlinarith
      have hdist : |t / r - t| < δ2 := by
        have : |t / r - t| = (1 - r) * |t / r| := by
          rw [show t / r - t = (1 - r) * (t / r) by field_simp [hr0.ne'], abs_mul,
              abs_of_pos (by linarith)]
        rw [this]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left htr (by linarith)) h1mr_d2
      have := hd_d (t / r) (abs_le.mp (by linarith)) t (abs_le.mp (by linarith))
        (by simpa [Real.dist_eq] using hdist)
      simpa [Real.dist_eq] using this
    · push Not at ht
      have htr : R ≤ |t / r| := by
        rw [abs_div, abs_of_pos hr0, le_div_iff₀ hr0]; nlinarith
      rw [hderiv_one (t / r) htr, hderiv_one t ht.le, sub_self, abs_zero]
      exact hε

-- Density of ⋃_τ V_τ in DiffBall 1 1 R (and hence DiffCompact 1 1)!
private lemma exists_bump_in_V {R : ℝ} (hR : 0 < R) (φ : DiffBall 1 1 R) {ε : ℝ} (hε : 0 < ε) :
    ∃ (τ : Quad) (ψ : DiffBall 1 1 R),
      (∀ t : ℝ, |to1D ψ.1 t - to1D φ.1 t| < ε) ∧
      (∀ t : ℝ, |deriv (to1D ψ.1) t - deriv (to1D φ.1) t| < ε) ∧
      ψ.1 ∈ Vset τ := by
  obtain ⟨r, hr0, hr1, hr_c0, hr_c1⟩ := scale_close_c1_1d (to1D_contDiff φ.1) hR
    (fun t ht => to1D_eq_self_of_supp φ.1 φ.2 ht) (half_pos hε)
  let fr : ℝ → ℝ := fun t => r * to1D φ.1 (t / r)
  have hfr_cd : ContDiff ℝ (1 : WithTop ℕ∞) fr :=
    contDiff_const.mul ((to1D_contDiff φ.1).comp (contDiff_id.div_const r))
  have hfr_deriv : ∀ t : ℝ, deriv fr t = deriv (to1D φ.1) (t / r) := fun t => by
    have h1 : HasDerivAt (fun u => to1D φ.1 (u / r)) (deriv (to1D φ.1) (t / r) * (1 / r)) t :=
      ((to1D_contDiff φ.1).differentiable (by simp) _).hasDerivAt.comp t
        ((hasDerivAt_id t).div_const r)
    have h2 := h1.const_mul r
    have hv : r * (deriv (to1D φ.1) (t / r) * (1 / r)) = deriv (to1D φ.1) (t / r) := by
      field_simp [hr0.ne']
    rw [hv] at h2; exact h2.deriv
  have hfr_id : ∀ t : ℝ, r * R ≤ |t| → fr t = t := fun t ht => by
    dsimp [fr]
    have htr : R ≤ |t / r| := by
      rw [abs_div, abs_of_pos hr0, le_div_iff₀ hr0]; linarith
    rw [to1D_eq_self_of_supp φ.1 φ.2 htr, mul_div_cancel₀ _ hr0.ne']
  let c : ℝ := (1 + r) / 2 * R
  let w : ℝ := (1 - r) / 4 * R
  have hw_pos : 0 < w := by dsimp [w]; nlinarith
  have hwin : r * R < c - w ∧ c + w < R := by dsimp [c, w]; constructor <;> nlinarith
  obtain ⟨Mq, hMq1, hMq⟩ := exists_qFun_bounds
  have hMq_pos : 0 < Mq := by linarith
  let α : ℝ := min (w / (2 * Mq)) (min (ε / (4 * Mq)) (ε * w / (4 * Mq)))
  have hα_pos : 0 < α := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hαM_eps : α * Mq < ε / 2 := by
    have : α ≤ ε / (4 * Mq) := le_trans (min_le_right _ _) (min_le_left _ _)
    calc α * Mq ≤ (ε / (4 * Mq)) * Mq := mul_le_mul_of_nonneg_right this hMq_pos.le
      _ = ε / 4 := by field_simp [hMq_pos.ne']
      _ < ε / 2 := by linarith
  have hαwM_half : (α / w) * Mq ≤ 1 / 2 := by
    have : α ≤ w / (2 * Mq) := min_le_left _ _
    calc (α / w) * Mq ≤ ((w / (2 * Mq)) / w) * Mq := by gcongr
      _ = 1 / 2 := by field_simp [hw_pos.ne', hMq_pos.ne']
  have hαwM_eps : (α / w) * Mq < ε / 2 := by
    have : α ≤ ε * w / (4 * Mq) := le_trans (min_le_right _ _) (min_le_right _ _)
    calc (α / w) * Mq ≤ ((ε * w / (4 * Mq)) / w) * Mq := by gcongr
      _ = ε / 4 := by field_simp [hw_pos.ne', hMq_pos.ne']
      _ < ε / 2 := by linarith
  let g : ℝ → ℝ := fun t => fr t + α * qFun ((t - c) / w)
  have hg_cd : ContDiff ℝ (1 : WithTop ℕ∞) g :=
    hfr_cd.add (contDiff_const.mul
      (qFun_contDiff.comp ((contDiff_id.sub contDiff_const).div_const w)))
  have hg_deriv : ∀ t : ℝ,
      deriv g t = deriv fr t + (α / w) * deriv qFun ((t - c) / w) := fun t => by
    have hlin : HasDerivAt (fun u : ℝ => (u - c) / w) (1 / w) t :=
      ((hasDerivAt_id t).sub_const c).div_const w
    have hq := ((qFun_contDiff.differentiable (by simp) _).hasDerivAt.comp t hlin).const_mul α
    have hv : α * (deriv qFun ((t - c) / w) * (1 / w)) = (α / w) * deriv qFun ((t - c) / w) := by
      ring
    rw [hv] at hq
    exact ((hfr_cd.differentiable (by simp) t).hasDerivAt.add hq).deriv
  have hfr_on_win : ∀ t : ℝ, |t - c| < w → fr t = t ∧ deriv fr t = 1 := fun t ht => by
    have hgt : r * R < t := by linarith [(abs_lt.mp ht).1, hwin.1]
    have hev : fr =ᶠ[𝓝 t] id := by
      filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hgt] with s hs
      have hs' : r * R < s := hs
      have hs0 : 0 < s := by linarith [mul_pos hr0 hR]
      exact hfr_id s (by rw [abs_of_pos hs0]; exact hs'.le)
    exact ⟨hev.self_of_nhds, by rw [hev.deriv_eq]; simp⟩
  have hg_pos : ∀ t : ℝ, 0 < deriv g t := fun t => by
    rw [hg_deriv]
    by_cases ht : |t - c| < w
    · rw [(hfr_on_win t ht).2]
      have h1 : |(α / w) * deriv qFun ((t - c) / w)| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos (div_pos hα_pos hw_pos)]
        exact (mul_le_mul_of_nonneg_left (hMq _).2 (by positivity)).trans hαwM_half
      linarith [(abs_le.mp h1).1]
    · push Not at ht
      have hu : 1 ≤ |(t - c) / w| := by rw [abs_div, abs_of_pos hw_pos, one_le_div hw_pos]; exact ht
      have hqd : deriv qFun ((t - c) / w) = 0 := by
        -- if |t-c| = w, derivative is 0 by continuity from outside
        have heq_b : ∀ s : ℝ, 1 < |s| → deriv qFun s = 0 := fun s hs => by
          have hev : qFun =ᶠ[𝓝 s] fun _ => 0 := by
            filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hs] with z hz
            exact qFun_zero_of_abs_ge hz.le
          rw [hev.deriv_eq]; simp
        rcases eq_or_lt_of_le hu with he | hlt
        · have hcont_d : Continuous (deriv qFun) := qFun_contDiff.continuous_deriv (by simp)
          set u := (t - c) / w
          by_cases hp : 0 ≤ u
          · have hu1 : u = 1 := by rw [abs_of_nonneg hp] at he; exact he.symm
            rw [hu1]
            have htend : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
              simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
            have h1 : Tendsto (fun n : ℕ => deriv qFun ((1 : ℝ) + 1 / ((n : ℝ) + 1))) atTop
                (𝓝 (deriv qFun 1)) := (hcont_d.tendsto 1).comp htend
            have h0 : ∀ n : ℕ, deriv qFun ((1 : ℝ) + 1 / ((n : ℝ) + 1)) = 0 := fun n =>
              heq_b _ (by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                          rw [abs_of_pos (by linarith)]; linarith)
            simp_rw [h0] at h1
            exact tendsto_nhds_unique h1 tendsto_const_nhds
          · push Not at hp
            have hu1 : u = -1 := by rw [abs_of_neg hp] at he; linarith
            rw [hu1]
            have htend : Tendsto (fun n : ℕ => (-1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (-1)) := by
              simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
            have h1 : Tendsto (fun n : ℕ => deriv qFun ((-1 : ℝ) - 1 / ((n : ℝ) + 1))) atTop
                (𝓝 (deriv qFun (-1))) := (hcont_d.tendsto (-1)).comp htend
            have h0 : ∀ n : ℕ, deriv qFun ((-1 : ℝ) - 1 / ((n : ℝ) + 1)) = 0 := fun n =>
              heq_b _ (by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                          rw [abs_of_neg (by linarith)]; linarith)
            simp_rw [h0] at h1
            exact tendsto_nhds_unique h1 tendsto_const_nhds
        · exact heq_b _ hlt
      rw [hqd, mul_zero, add_zero, hfr_deriv]; exact to1D_deriv_pos φ.1 _
  have hg_supp : ∀ t : ℝ, R ≤ |t| → g t = t := fun t ht => by
    have hout : w ≤ |t - c| := by
      rcases le_or_gt 0 t with h0 | h0
      · rw [abs_of_nonneg h0] at ht; rw [abs_of_nonneg (by linarith [hwin.2])]; linarith [hwin.2]
      · rw [abs_of_neg h0] at ht
        have hc_pos : 0 < c := by dsimp [c]; positivity
        rw [abs_of_neg (by linarith)]; linarith [hwin.1, mul_pos hr0 hR]
    have hu : 1 ≤ |(t - c) / w| := by rw [abs_div, abs_of_pos hw_pos, one_le_div hw_pos]; exact hout
    dsimp [g]; rw [qFun_zero_of_abs_ge hu, mul_zero, add_zero]
    exact hfr_id t (by nlinarith)
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show c - 11 / 16 * w < c - 9 / 16 * w by linarith)
  obtain ⟨r', hr'1, hr'2⟩ := exists_rat_btwn (show c - 7 / 16 * w < c - 5 / 16 * w by linarith)
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show c + 5 / 16 * w < c + 7 / 16 * w by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show c + 9 / 16 * w < c + 11 / 16 * w by linarith)
  let τ : Quad := (p, q, r', s)
  let ψ : DiffBall 1 1 R := of1D hg_cd hg_pos hR hg_supp
  have hψ_eq : to1D ψ.1 = g := funext (to1D_of1D hg_cd hg_pos hR hg_supp)
  have hval : validQuad τ := ⟨by exact_mod_cast (show (p : ℝ) < r' by linarith),
    by exact_mod_cast (show (r' : ℝ) < s by linarith),
    by exact_mod_cast (show (s : ℝ) < q by linarith)⟩
  have hq_val_at : ∀ t : ℝ, |t - c| ≤ 11 / 16 * w →
      g t - t = α * (1 / 4 - ((t - c) / w) ^ 2) := fun t ht => by
    have hlt : |t - c| < w := by linarith
    have hu : |(t - c) / w| ≤ 3 / 4 := by
      rw [abs_div, abs_of_pos hw_pos, div_le_iff₀ hw_pos]; linarith
    dsimp [g]; rw [(hfr_on_win t hlt).1, qFun_eq_of_abs_le hu]; ring
  have hq_der_at : ∀ t : ℝ, |t - c| ≤ 11 / 16 * w →
      deriv g t - 1 = (α / w) * (-2 * ((t - c) / w)) := fun t ht => by
    have hlt : |t - c| < w := by linarith
    have hu : |(t - c) / w| < 3 / 4 := by
      rw [abs_div, abs_of_pos hw_pos, div_lt_iff₀ hw_pos]; linarith
    rw [hg_deriv, (hfr_on_win t hlt).2, deriv_qFun_eq_of_abs_lt hu]; ring
  refine ⟨τ, ψ, ?_, ?_, ?_⟩
  · intro t
    rw [hψ_eq]
    have h1 : |g t - fr t| < ε / 2 := by
      dsimp [g]; rw [add_sub_cancel_left, abs_mul, abs_of_pos hα_pos]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hMq _).1 hα_pos.le) hαM_eps
    calc |g t - to1D φ.1 t| = |(g t - fr t) + (fr t - to1D φ.1 t)| := by ring_nf
      _ ≤ |g t - fr t| + |fr t - to1D φ.1 t| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 (hr_c0 t)
      _ = ε := add_halves ε
  · intro t
    rw [hψ_eq]
    have h1 : |deriv g t - deriv fr t| < ε / 2 := by
      rw [hg_deriv, add_sub_cancel_left, abs_mul, abs_of_pos (div_pos hα_pos hw_pos)]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hMq _).2 (by positivity)) hαwM_eps
    calc |deriv g t - deriv (to1D φ.1) t|
        = |(deriv g t - deriv fr t) + (deriv fr t - deriv (to1D φ.1) t)| := by ring_nf
      _ ≤ |deriv g t - deriv fr t| + |deriv fr t - deriv (to1D φ.1) t| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 (hr_c1 t)
      _ = ε := add_halves ε
  · refine ⟨hval, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change to1D ψ.1 (p : ℝ) < p; rw [hψ_eq]
      have h := hq_val_at p
        (abs_le.mpr ⟨by linarith only [hp1, hw_pos], by linarith only [hp2, hw_pos]⟩)
      have hu : ((p : ℝ) - c) / w < -9 / 16 := by rw [div_lt_iff₀ hw_pos]; linarith only [hp2]
      have hneg : 1 / 4 - (((p : ℝ) - c) / w) ^ 2 < 0 := by nlinarith only [hu]
      nlinarith only [h, hneg, hα_pos]
    · change (r' : ℝ) < to1D ψ.1 r'; rw [hψ_eq]
      have h := hq_val_at r'
        (abs_le.mpr ⟨by linarith only [hr'1, hw_pos], by linarith only [hr'2, hw_pos]⟩)
      have hu1 : -7 / 16 < ((r' : ℝ) - c) / w := by rw [lt_div_iff₀ hw_pos]; linarith only [hr'1]
      have hu2 : ((r' : ℝ) - c) / w < -5 / 16 := by rw [div_lt_iff₀ hw_pos]; linarith only [hr'2]
      have hpos : 0 < 1 / 4 - (((r' : ℝ) - c) / w) ^ 2 := by nlinarith only [hu1, hu2]
      nlinarith only [h, hpos, hα_pos]
    · intro t ht
      have ht1 : (p : ℝ) ≤ t := ht.1
      have ht2 : t ≤ (r' : ℝ) := ht.2
      rw [hψ_eq]
      have h := hq_der_at t
        (abs_le.mpr ⟨by linarith only [ht1, hp1, hw_pos], by linarith only [ht2, hr'2, hw_pos]⟩)
      have hu : (t - c) / w < -5 / 16 := by rw [div_lt_iff₀ hw_pos]; linarith only [ht2, hr'2]
      have hαw : 0 < α / w := div_pos hα_pos hw_pos
      nlinarith only [h, hu, hαw]
    · intro t ht
      have ht1 : (r' : ℝ) ≤ t := ht.1
      have ht2 : t ≤ (s : ℝ) := ht.2
      rw [hψ_eq]
      have h := hq_val_at t
        (abs_le.mpr ⟨by linarith only [ht1, hr'1, hw_pos], by linarith only [ht2, hs2, hw_pos]⟩)
      have hu1 : -7 / 16 < (t - c) / w := by rw [lt_div_iff₀ hw_pos]; linarith only [ht1, hr'1]
      have hu2 : (t - c) / w < 7 / 16 := by rw [div_lt_iff₀ hw_pos]; linarith only [ht2, hs2]
      have hpos : 0 < 1 / 4 - ((t - c) / w) ^ 2 := by nlinarith only [hu1, hu2]
      nlinarith only [h, hpos, hα_pos]
    · change (s : ℝ) < to1D ψ.1 s; rw [hψ_eq]
      have h := hq_val_at s
        (abs_le.mpr ⟨by linarith only [hs1, hw_pos], by linarith only [hs2, hw_pos]⟩)
      have hu1 : 5 / 16 < ((s : ℝ) - c) / w := by rw [lt_div_iff₀ hw_pos]; linarith only [hs1]
      have hu2 : ((s : ℝ) - c) / w < 7 / 16 := by rw [div_lt_iff₀ hw_pos]; linarith only [hs2]
      have hpos : 0 < 1 / 4 - (((s : ℝ) - c) / w) ^ 2 := by nlinarith only [hu1, hu2]
      nlinarith only [h, hpos, hα_pos]
    · change to1D ψ.1 (q : ℝ) < q; rw [hψ_eq]
      have h := hq_val_at q
        (abs_le.mpr ⟨by linarith only [hq1, hw_pos], by linarith only [hq2, hw_pos]⟩)
      have hu : 9 / 16 < ((q : ℝ) - c) / w := by rw [lt_div_iff₀ hw_pos]; linarith only [hq1]
      have hneg : 1 / 4 - (((q : ℝ) - c) / w) ^ 2 < 0 := by nlinarith only [hu]
      nlinarith only [h, hneg, hα_pos]
    · intro t ht
      have ht1 : (s : ℝ) ≤ t := ht.1
      have ht2 : t ≤ (q : ℝ) := ht.2
      rw [hψ_eq]
      have h := hq_der_at t
        (abs_le.mpr ⟨by linarith only [ht1, hs1, hw_pos], by linarith only [ht2, hq2, hw_pos]⟩)
      have hu : 5 / 16 < (t - c) / w := by rw [lt_div_iff₀ hw_pos]; linarith only [ht1, hs1]
      have hαw : 0 < α / w := div_pos hα_pos hw_pos
      nlinarith only [h, hu, hαw]

-- Flow invariance: for φ ∈ V_τ arising from a C¹ flow, h_n(φ) → 1
private lemma iter_apply_symm_iter {α : Type*} [TopologicalSpace α] (e : α ≃ₜ α) (n : ℕ) (t : α) :
    e^[n] (e.symm^[n] t) = t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', e.apply_symm_apply, ih]

private lemma exists_mem_Fset_of_isC1Flow {τ : Quad} {φ : DiffCompact 1 1}
    (hφ : φ ∈ Vset τ) (hflow : IsC1FlowTimeOne φ.toHomeomorph.toFun) :
    ∃ N : ℕ, φ ∈ Fset τ N := by
  rcases hflow with ⟨X, Φ, hX, _, h0, hadd, hderiv, h1⟩
  let X1 : ℝ → ℝ := fun t => e1 (X (e1.symm t))
  let Φ1 : ℝ → ℝ → ℝ := fun s t => e1 (Φ s (e1.symm t))
  have hX1 : ContDiff ℝ (1 : WithTop ℕ∞) X1 :=
    e1.toContinuousLinearEquiv.contDiff.comp (hX.comp e1.symm.toContinuousLinearEquiv.contDiff)
  have hΦ1_0 : ∀ t, Φ1 0 t = t := fun t => by simp [Φ1, h0]
  have hΦ1_add : ∀ s r t, Φ1 (s + r) t = Φ1 s (Φ1 r t) := fun s r t => by simp [Φ1, hadd]
  have hΦ1_1 : ∀ t, Φ1 1 t = to1D φ t := fun t => by simp [Φ1, to1D, h1]
  have hΦ1_d : ∀ r t, HasDerivAt (fun s => Φ1 s t) (X1 (Φ1 r t)) r := fun r t => by
    have hd := hasDerivAt_e1_comp (hderiv r (e1.symm t))
    have hv : e1 (X (Φ r (e1.symm t))) = X1 (Φ1 r t) := by
      dsimp [X1, Φ1]; rw [e1.symm_apply_apply]
    rwa [hv] at hd
  have hcomm : ∀ s t, to1D φ (Φ1 s t) = Φ1 s (to1D φ t) := fun s t => by
    rw [← hΦ1_1, ← hΦ1_1, ← hΦ1_add, ← hΦ1_add, add_comm]
  set a := fixL τ φ
  set b := fixR τ φ
  set r : ℝ := (τ.2.2.1 : ℝ)
  have ⟨ha, hfa⟩ := fixL_spec hφ
  have ⟨hb, hfb⟩ := fixR_spec hφ
  have hXa : X1 a = 0 := by
    have hcont0 : ContinuousAt (fun s => Φ1 s a) 0 := (hΦ1_d 0 a).continuousAt
    have hmem : {s | Φ1 s a ∈ Ioo (τ.1 : ℝ) (τ.2.2.1 : ℝ)} ∈ 𝓝 (0 : ℝ) :=
      hcont0.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by rwa [hΦ1_0]))
    have hev : (fun s => Φ1 s a) =ᶠ[𝓝 0] fun _ => a := by
      filter_upwards [hmem] with s hs
      exact fixL_unique hφ ⟨hs.1.le, hs.2.le⟩ (by rw [hcomm, hfa])
    have hd := (hΦ1_d 0 a).deriv
    rw [hev.deriv_eq, hΦ1_0] at hd
    simpa using hd.symm
  have hXb : X1 b = 0 := by
    have hcont0 : ContinuousAt (fun s => Φ1 s b) 0 := (hΦ1_d 0 b).continuousAt
    have hmem : {s | Φ1 s b ∈ Ioo (τ.2.2.2 : ℝ) (τ.2.1 : ℝ)} ∈ 𝓝 (0 : ℝ) :=
      hcont0.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by rwa [hΦ1_0]))
    have hev : (fun s => Φ1 s b) =ᶠ[𝓝 0] fun _ => b := by
      filter_upwards [hmem] with s hs
      exact fixR_unique hφ ⟨hs.1.le, hs.2.le⟩ (by rw [hcomm, hfb])
    have hd := (hΦ1_d 0 b).deriv
    rw [hev.deriv_eq, hΦ1_0] at hd
    simpa using hd.symm
  have hfixL : ∀ s, Φ1 s a = a := flow_eq_const_of_zero hX1 hΦ1_0 hΦ1_d hXa
  have hfixR : ∀ s, Φ1 s b = b := flow_eq_const_of_zero hX1 hΦ1_0 hΦ1_d hXb
  have hdXa : deriv X1 a = Real.log (deriv (to1D φ) a) := by
    rw [← exp_deriv_eq_deriv_timeOne hX1 ((to1D_contDiff φ).differentiable (by simp))
      hΦ1_0 hΦ1_add hΦ1_d hΦ1_1 hfixL, Real.log_exp]
  have hdXb : deriv X1 b = Real.log (deriv (to1D φ) b) := by
    rw [← exp_deriv_eq_deriv_timeOne hX1 ((to1D_contDiff φ).differentiable (by simp))
      hΦ1_0 hΦ1_add hΦ1_d hΦ1_1 hfixR, Real.log_exp]
  have hdXa_pos : 0 < deriv X1 a := by
    rw [hdXa]; exact Real.log_pos (hφ.2.2.2.1 a ⟨ha.1.le, ha.2.le⟩)
  have hdXb_neg : deriv X1 b < 0 := by
    rw [hdXb]
    exact Real.log_neg (to1D_deriv_pos φ b) (hφ.2.2.2.2.2.2.2 b ⟨hb.1.le, hb.2.le⟩)
  have hconj : ∀ t, X1 (to1D φ t) = deriv (to1D φ) t * X1 t := fun t => by
    have hdL : HasDerivAt (fun s => to1D φ (Φ1 s t)) (deriv (to1D φ) t * X1 t) 0 := by
      have hf : HasDerivAt (to1D φ) (deriv (to1D φ) (Φ1 0 t)) (Φ1 0 t) :=
        ((to1D_contDiff φ).differentiable (by simp) (Φ1 0 t)).hasDerivAt
      have hc : HasDerivAt (fun s => to1D φ (Φ1 s t))
          (deriv (to1D φ) (Φ1 0 t) * X1 (Φ1 0 t)) 0 :=
        HasDerivAt.comp 0 hf (hΦ1_d 0 t)
      rwa [hΦ1_0 t] at hc
    have hdR : HasDerivAt (fun s => Φ1 s (to1D φ t)) (X1 (to1D φ t)) 0 := by
      simpa [hΦ1_0] using hΦ1_d 0 (to1D φ t)
    have heq : (fun s => to1D φ (Φ1 s t)) = fun s => Φ1 s (to1D φ t) :=
      funext fun s => hcomm s t
    rw [heq] at hdL
    exact hdR.unique hdL
  have hconj_iter : ∀ n t, X1 ((to1D φ)^[n] t) = deriv ((to1D φ)^[n]) t * X1 t := by
    intro n; induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [Function.iterate_succ_apply', hconj, ih,
          deriv_iter_succ_1d ((to1D_contDiff φ).differentiable (by simp))]
      ring
  let x : ℕ → ℝ := fun n => (to1D φ).symm^[n] r
  let y : ℕ → ℝ := fun n => (to1D φ)^[n] r
  have hXr_pos : 0 < X1 r :=
    flow_strictMono_of_pos hX1 hΦ1_0 hΦ1_add hΦ1_d (by rw [hΦ1_1]; exact hφ.2.2.1)
  have hXxn_pos : ∀ n, 0 < X1 (x n) := fun n =>
    flow_strictMono_of_pos hX1 hΦ1_0 hΦ1_add hΦ1_d
      (by rw [hΦ1_1]; exact to1D_gt_id_on_Ioo hφ (orbit_left_mem_Ioo hφ n).1)
  have hXyn_pos : ∀ n, 0 < X1 (y n) := fun n =>
    flow_strictMono_of_pos hX1 hΦ1_0 hΦ1_add hΦ1_d
      (by rw [hΦ1_1]; exact to1D_gt_id_on_Ioo hφ (orbit_right_mem_Ioo hφ n).1)
  have hsl_a : Tendsto (fun n => X1 (x n) / (x n - a)) atTop (𝓝 (deriv X1 a)) := by
    have h0' : Tendsto (slope X1 a) (𝓝[≠] a) (𝓝 (deriv X1 a)) :=
      hasDerivAt_iff_tendsto_slope.mp (hX1.differentiable (by simp) a).hasDerivAt
    have hxt : Tendsto x atTop (𝓝[≠] a) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within x (orbit_left_tendsto hφ)
        (Eventually.of_forall fun n => ne_of_gt (orbit_left_mem_Ioo hφ n).1.1)
    have hcomp : Tendsto (fun n => slope X1 a (x n)) atTop (𝓝 (deriv X1 a)) := h0'.comp hxt
    have heq : (fun n => slope X1 a (x n)) = fun n => X1 (x n) / (x n - a) := funext fun n => by
      rw [slope_def_field, hXa, sub_zero]
    rwa [heq] at hcomp
  have hsl_b : Tendsto (fun n => X1 (y n) / (b - y n)) atTop (𝓝 (-deriv X1 b)) := by
    have h0' : Tendsto (slope X1 b) (𝓝[≠] b) (𝓝 (deriv X1 b)) :=
      hasDerivAt_iff_tendsto_slope.mp (hX1.differentiable (by simp) b).hasDerivAt
    have hyt : Tendsto y atTop (𝓝[≠] b) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within y (orbit_right_tendsto hφ)
        (Eventually.of_forall fun n => ne_of_lt (orbit_right_mem_Ioo hφ n).1.2)
    have hcomp : Tendsto (fun n => -slope X1 b (y n)) atTop (𝓝 (-deriv X1 b)) :=
      (h0'.comp hyt).neg
    have heq : (fun n => -slope X1 b (y n)) = fun n => X1 (y n) / (b - y n) := funext fun n => by
      rw [slope_def_field, hXb, sub_zero, ← div_neg, neg_sub]
    rwa [heq] at hcomp
  have hA_tend : Tendsto (fun n => ratioA τ n φ) atTop (𝓝 (X1 r)) := by
    have ht : Tendsto (fun n => deriv X1 a / (X1 (x n) / (x n - a)) * X1 r) atTop
        (𝓝 (deriv X1 a / deriv X1 a * X1 r)) :=
      (tendsto_const_nhds.div hsl_a hdXa_pos.ne').mul tendsto_const_nhds
    rw [div_self hdXa_pos.ne', one_mul] at ht
    have heq : (fun n => deriv X1 a / (X1 (x n) / (x n - a)) * X1 r) =
        fun n => ratioA τ n φ := funext fun n => by
      dsimp [ratioA]
      rw [← hdXa]
      have hc : deriv ((to1D φ)^[n]) (x n) * X1 (x n) = X1 r := by
        rw [← hconj_iter, iter_apply_symm_iter]
      have hxa_ne : x n - a ≠ 0 := ne_of_gt (sub_pos.mpr (orbit_left_mem_Ioo hφ n).1.1)
      have hXne : X1 (x n) ≠ 0 := (hXxn_pos n).ne'
      change deriv X1 a / (X1 (x n) / (x n - a)) * X1 r =
        deriv X1 a * (x n - a) * deriv ((to1D φ)^[n]) (x n)
      rw [← hc]
      field_simp [hxa_ne, hXne]
    rwa [heq] at ht
  have hB_tend : Tendsto (fun n => ratioB τ n φ) atTop (𝓝 (X1 r)) := by
    have hnb_ne : -deriv X1 b ≠ 0 := (neg_pos.mpr hdXb_neg).ne'
    have ht : Tendsto (fun n => (-deriv X1 b) / (X1 (y n) / (b - y n)) * X1 r) atTop
        (𝓝 ((-deriv X1 b) / (-deriv X1 b) * X1 r)) :=
      (tendsto_const_nhds.div hsl_b hnb_ne).mul tendsto_const_nhds
    rw [div_self hnb_ne, one_mul] at ht
    have heq : (fun n => (-deriv X1 b) / (X1 (y n) / (b - y n)) * X1 r) =
        fun n => ratioB τ n φ := funext fun n => by
      dsimp [ratioB]
      rw [← hdXb]
      have hc : deriv ((to1D φ)^[n]) r * X1 r = X1 (y n) := (hconj_iter n r).symm
      have hby_ne : b - y n ≠ 0 := ne_of_gt (sub_pos.mpr (orbit_right_mem_Ioo hφ n).1.2)
      have hXyne : X1 (y n) ≠ 0 := (hXyn_pos n).ne'
      have hd_ne : deriv ((to1D φ)^[n]) r ≠ 0 :=
        (deriv_iter_pos_1d ((to1D_contDiff φ).differentiable (by simp))
          (to1D_deriv_pos φ) n r).ne'
      change (-deriv X1 b) / (X1 (y n) / (b - y n)) * X1 r =
        (-deriv X1 b) * (b - y n) / deriv ((to1D φ)^[n]) r
      rw [← hc]
      field_simp [hby_ne, hd_ne, hXr_pos.ne']
    rwa [heq] at ht
  have hH_tend : Tendsto (fun n => ratioH τ n φ) atTop (𝓝 1) := by
    have ht := hA_tend.div hB_tend hXr_pos.ne'
    rwa [div_self hXr_pos.ne'] at ht
  rw [Metric.tendsto_atTop] at hH_tend
  obtain ⟨N, hN⟩ := hH_tend (1 / 2) (by norm_num)
  refine ⟨N, hφ, fun n hn => ?_⟩
  have hd := hN n hn
  rw [Real.dist_eq, abs_lt] at hd
  exact ⟨by linarith, by linarith⟩

private lemma mem_nhds_diffBall_1d_iff {R : ℝ} {φ : DiffBall 1 1 R} {U : Set (DiffBall 1 1 R)} :
    U ∈ 𝓝 φ ↔ ∃ ε : ℝ, 0 < ε ∧
      ∀ ψ : DiffBall 1 1 R,
        (∀ t : ℝ, |to1D ψ.1 t - to1D φ.1 t| < ε) →
        (∀ t : ℝ, |deriv (to1D ψ.1) t - deriv (to1D φ.1) t| < ε) →
        ψ ∈ U := by
  rw [nhds_subtype_eq_comap, mem_comap]
  constructor
  · rintro ⟨W, hW, hWU⟩
    rw [mem_nhds_diffCompact_1d_iff] at hW
    obtain ⟨ε, hε, hεW⟩ := hW
    exact ⟨ε, hε, fun ψ hc0 hc1 => hWU (hεW ψ.1 hc0 hc1)⟩
  · rintro ⟨ε, hε, hU⟩
    refine ⟨{ψ : DiffCompact 1 1 |
        (∀ t, |to1D ψ t - to1D φ.1 t| < ε) ∧
        (∀ t, |deriv (to1D ψ) t - deriv (to1D φ.1) t| < ε)},
      mem_nhds_diffCompact_1d_iff.mpr ⟨ε, hε, fun ψ hc0 hc1 => ⟨hc0, hc1⟩⟩,
      fun ψ hψ => hU ψ hψ.1 hψ.2⟩

private lemma meagre_c1_ball_one (R : ℝ) (hR : 0 < R) :
    IsMeagre {φ : DiffBall 1 1 R | IsC1FlowTimeOne φ.1.toHomeomorph.toFun} := by
  let VB : Quad → Set (DiffBall 1 1 R) := fun τ => Subtype.val ⁻¹' Vset τ
  let FB : Quad × ℕ → Set (DiffBall 1 1 R) := fun p => Subtype.val ⁻¹' Fset p.1 p.2
  let U : Set (DiffBall 1 1 R) := ⋃ τ : Quad, VB τ
  have hU_open : IsOpen U := isOpen_iUnion fun τ => (isOpen_Vset τ).preimage continuous_subtype_val
  have hU_dense : Dense U := by
    rw [dense_iff_inter_open]
    intro W hW ⟨φ, hφW⟩
    have hnhds : W ∈ 𝓝 φ := hW.mem_nhds hφW
    rw [mem_nhds_diffBall_1d_iff] at hnhds
    obtain ⟨ε, hε, hεW⟩ := hnhds
    obtain ⟨τ, ψ, hc0, hc1, hψV⟩ := exists_bump_in_V hR φ hε
    exact ⟨ψ, hεW ψ hc0 hc1, mem_iUnion.mpr ⟨τ, hψV⟩⟩
  have hUc_nd : IsNowhereDense Uᶜ := by
    rw [IsNowhereDense, hU_open.isClosed_compl.closure_eq, interior_compl, hU_dense.closure_eq,
        compl_univ]
  have hFB_nd : ∀ p : Quad × ℕ, IsNowhereDense (FB p) := fun ⟨τ, N⟩ => by
    refine isNowhereDense_of_closed_in_open
      ((isOpen_Vset τ).preimage continuous_subtype_val)
      (fun φ hφ => hφ.1)
      (fun φ hφ hcl => Fset_closed_in_V φ.1 hφ
        ((continuous_subtype_val.closure_preimage_subset (Fset τ N)) hcl))
      (fun φ hφ W hW => ?_)
    rw [mem_nhds_diffBall_1d_iff] at hW
    obtain ⟨ε, hε, hεW⟩ := hW
    obtain ⟨ψ, hc0, hc1, hψV, hψnF⟩ := exists_wiggle_escape hR φ hφ hε
    exact ⟨ψ, hεW ψ hc0 hc1, hψV, hψnF⟩
  have hsub : {φ : DiffBall 1 1 R | IsC1FlowTimeOne φ.1.toHomeomorph.toFun} ⊆
      Uᶜ ∪ ⋃ p : Quad × ℕ, FB p := by
    intro φ hflow
    by_cases hφU : φ ∈ U
    · right
      obtain ⟨τ, hτ⟩ := mem_iUnion.mp hφU
      obtain ⟨N, hN⟩ := exists_mem_Fset_of_isC1Flow hτ hflow
      exact mem_iUnion.mpr ⟨(τ, N), hN⟩
    · exact Or.inl hφU
  exact (hUc_nd.isMeagre.union (isMeagre_iUnion fun p => (hFB_nd p).isMeagre)).mono hsub

private lemma meagre_c1_compact_one :
    IsMeagre {φ : DiffCompact 1 1 | IsC1FlowTimeOne φ.toHomeomorph.toFun} := by
  let U : Set (DiffCompact 1 1) := ⋃ τ : Quad, Vset τ
  have hU_open : IsOpen U := isOpen_iUnion isOpen_Vset
  have hU_dense : Dense U := by
    rw [dense_iff_inter_open]
    intro W hW ⟨φ, hφW⟩
    have hnhds : W ∈ 𝓝 φ := hW.mem_nhds hφW
    rw [mem_nhds_diffCompact_1d_iff] at hnhds
    obtain ⟨ε, hε, hεW⟩ := hnhds
    obtain ⟨R, hR, hsupp⟩ := φ.exists_support
    obtain ⟨τ, ψ, hc0, hc1, hψV⟩ := exists_bump_in_V hR ⟨φ, hsupp⟩ hε
    exact ⟨ψ.1, hεW ψ.1 hc0 hc1, mem_iUnion.mpr ⟨τ, hψV⟩⟩
  have hUc_nd : IsNowhereDense Uᶜ := by
    rw [IsNowhereDense, hU_open.isClosed_compl.closure_eq, interior_compl, hU_dense.closure_eq,
        compl_univ]
  have hF_nd : ∀ p : Quad × ℕ, IsNowhereDense (Fset p.1 p.2) := fun ⟨τ, N⟩ => by
    refine isNowhereDense_of_closed_in_open (isOpen_Vset τ)
      (fun φ hφ => hφ.1) Fset_closed_in_V (fun φ hφ W hW => ?_)
    rw [mem_nhds_diffCompact_1d_iff] at hW
    obtain ⟨ε, hε, hεW⟩ := hW
    obtain ⟨R, hR, hsupp⟩ := φ.exists_support
    obtain ⟨ψ, hc0, hc1, hψV, hψnF⟩ := exists_wiggle_escape hR ⟨φ, hsupp⟩ hφ hε
    exact ⟨ψ.1, hεW ψ.1 hc0 hc1, hψV, hψnF⟩
  have hsub : {φ : DiffCompact 1 1 | IsC1FlowTimeOne φ.toHomeomorph.toFun} ⊆
      Uᶜ ∪ ⋃ p : Quad × ℕ, Fset p.1 p.2 := by
    intro φ hflow
    by_cases hφU : φ ∈ U
    · right
      obtain ⟨τ, hτ⟩ := mem_iUnion.mp hφU
      obtain ⟨N, hN⟩ := exists_mem_Fset_of_isC1Flow hτ hflow
      exact mem_iUnion.mpr ⟨(τ, N), hN⟩
    · exact Or.inl hφU
  exact (hUc_nd.isMeagre.union (isMeagre_iUnion fun p => (hF_nd p).isMeagre)).mono hsub

end Mo489123Part3

theorem OMA.solution : type_of% @OMA.S_mo_489123.main :=
  ⟨Mo489123Proof.meagre_lipschitz_ball,
   Mo489123Proof.meagre_lipschitz_compact,
   Mo489123Part3.meagre_c1_ball_one,
   Mo489123Part3.meagre_c1_compact_one,
   Mo489123Part2.nowhereDense_diffBall,
   Mo489123Part2.nowhereDense_diffCompact,
   Mo489123Part2.nowhereDense_diffBallSmooth,
   Mo489123Part2.nowhereDense_diffCompactSmooth⟩
