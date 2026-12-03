import OMAStatements.S_mo_341772
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.S_mo_341772

open Set Filter InnerProductSpace
open scoped Topology Laplacian Gradient RealInnerProductSpace

private theorem ray_derivative {n : ℕ} (x v : Space n) (s : ℝ) :
    HasDerivAt (fun r : ℝ => x + r • v) v s := by
  simpa using ((hasDerivAt_id s).smul_const v).const_add x

private theorem derivative_nonpos_of_max_right {f : ℝ → ℝ} {a : ℝ}
    (hd : HasDerivWithinAt f a (Ici 0) 0)
    (hm : ∀ᶠ s in 𝓝[>] (0 : ℝ), f s ≤ f 0) : a ≤ 0 := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi : (0 : ℝ) ∉ Ioi 0)).1
    hd.Ioi_of_Ici
  apply le_of_tendsto ht
  filter_upwards [hm, self_mem_nhdsWithin] with s hs (hspos : 0 < s)
  exact (slope_nonpos_iff_of_le hspos.le).2 hs

private theorem time_derivative_nonneg {f : ℝ → ℝ} {t τ : ℝ} (ht : 0 < t) (htt : t ≤ τ)
    (hd : DifferentiableAt ℝ f t) (hm : ∀ s ∈ Icc 0 τ, f s ≤ f t) :
    0 ≤ deriv f t := by
  apply ge_of_tendsto ((hasDerivAt_iff_tendsto_slope_left_right.1 hd.hasDerivAt).1)
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht), self_mem_nhdsWithin]
    with s (hs₀ : 0 < s) (hst : s < t)
  rw [slope_comm]
  exact (slope_nonneg_iff_of_le hst.le).2 (hm s ⟨hs₀.le, hst.le.trans htt⟩)

private theorem second_derivative_nonpos {f : ℝ → ℝ}
    (h : ContDiffAt ℝ 2 f 0) (hm : IsLocalMax f 0) :
    deriv (deriv f) 0 ≤ 0 := by
  by_contra! hpos
  have hright := deriv_pos_right_of_sign_deriv (f := f)
    (nhdsWithin_le_nhds (eventually_nhdsWithin_sign_eq_of_deriv_pos hpos hm.deriv_eq_zero))
  obtain ⟨r, hr, hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hright
  change 0 < r at hr
  have hd : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), DifferentiableAt ℝ f s :=
    (h.eventually (by simp)).mono fun _ hs =>
      hs.differentiableAt (by decide)
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (hd.and hm)
  let b : ℝ := min r R / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hbr : b < r := by dsimp [b]; nlinarith [min_le_left r R]
  have hbR : b < R := by dsimp [b]; nlinarith [min_le_right r R]
  have hinterval : Icc 0 b ⊆ Metric.ball 0 R := by
    intro s hs
    exact Metric.mem_ball.2 (by simpa [Real.dist_eq, abs_of_nonneg hs.1] using hs.2.trans_lt hbR)
  have hc : ContinuousOn f (Icc 0 b) :=
    fun s hs => (hball (hinterval hs)).1.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Ioo 0 b) :=
    fun s hs => (hball (hinterval (Ioo_subset_Icc_self hs))).1.differentiableWithinAt
  obtain ⟨s, hs, hslope⟩ := exists_deriv_eq_slope' f hb hc hdiff
  have hsd : 0 < deriv f s := hr' ⟨hs.1, hs.2.trans hbr⟩
  have hmax := (hball (hinterval (right_mem_Icc.2 hb.le))).2
  exact (not_lt_of_ge ((slope_nonpos_iff_of_le hb.le).2 hmax)) (hslope ▸ hsd)

private theorem line_second {n : ℕ} {f : Space n → ℝ} {x v : Space n}
    (hf : ContDiffAt ℝ 2 f x) :
    deriv (deriv (fun s : ℝ => f (x + s • v))) 0 = fderiv ℝ (fderiv ℝ f) x v v := by
  have hline : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
    simpa using (ray_derivative x v 0).continuousAt.tendsto
  have hEq : deriv (fun s : ℝ => f (x + s • v)) =ᶠ[𝓝 0]
      (fun s : ℝ => fderiv ℝ f (x + s • v) v) := by
    filter_upwards [hline.eventually (hf.eventually (by simp))]
      with s hs
    exact ((hs.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt s
      (ray_derivative x v s)).deriv
  rw [hEq.deriv_eq]
  have hh : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hd : HasFDerivAt (fun y => fderiv ℝ f y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hh.hasFDerivAt
  have hd' : HasFDerivAt (fun y => fderiv ℝ f y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) x))
      (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hd
  exact (hd'.comp_hasDerivAt 0 (ray_derivative x v 0)).deriv

private theorem laplacian_nonpos_of_localMax {n : ℕ} {f : Space n → ℝ} {x : Space n}
    (hf : ContDiffAt ℝ 2 f x) (hm : IsLocalMax f x) : (Δ f) x ≤ 0 := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply Finset.sum_nonpos
  intro i _
  let v : Space n := stdOrthonormalBasis ℝ (Space n) i
  change iteratedFDeriv ℝ 2 f x ![v, v] ≤ 0
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hline : ContDiffAt ℝ 2 (fun s : ℝ => x + s • v) 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hcomp : ContDiffAt ℝ 2 (fun s : ℝ => f (x + s • v)) 0 :=
    (show ContDiffAt ℝ 2 f (x + (0 : ℝ) • v) by simpa using hf).comp 0 hline
  have hmax : IsLocalMax (fun s : ℝ => f (x + s • v)) 0 := by
    have hcont : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
      simpa using hline.continuousAt.tendsto
    change ∀ᶠ s : ℝ in 𝓝 0, f (x + s • v) ≤ f (x + (0 : ℝ) • v)
    simpa only [zero_smul, add_zero] using hcont.eventually hm
  rw [← line_second hf]
  exact second_derivative_nonpos hcomp hmax

private theorem inward_ray_mem {n : ℕ} {Ω : Set (Space n)} {x : Space n}
    {g : Space n → ℝ} (hx : x ∈ frontier Ω) (hg : LocalDefiningFunction Ω x g) :
    ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), x + s • (-(∇ g x)) ∈ Ω := by
  obtain ⟨⟨U, hU, hxU, hC, hside, hzero⟩, hne⟩ := hg
  let v := -(∇ g x)
  change ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), x + s • v ∈ Ω
  have hdg : DifferentiableAt ℝ g x :=
    ((hC x hxU).contDiffAt (hU.mem_nhds hxU)).differentiableAt (by decide)
  have H : HasFDerivAt g (toDual ℝ (Space n) (∇ g x)) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hdg.hasGradientAt.hasFDerivAt
  have hneg : toDual ℝ (Space n) (∇ g x) v < 0 := by
    have hh : 0 < ‖∇ g x‖ := norm_pos_iff.2 hne
    rw [toDual_apply_apply]
    simp only [v, inner_neg_right, real_inner_self_eq_norm_sq, neg_lt_zero]
    positivity
  have hder := (H.comp_hasDerivAt 0 (ray_derivative x v 0)).hasDerivWithinAt (s := Ioi 0)
  have hsmall := hder.limsup_slope_le' (self_notMem_Ioi : (0 : ℝ) ∉ Ioi 0) hneg
  have ht : Tendsto (fun s : ℝ => x + s • v) (𝓝[>] 0) (𝓝 x) := by
    exact ((show Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) from by
      simpa using (ray_derivative x v 0).continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
  filter_upwards [hsmall, ht.eventually (hU.mem_nhds hxU), self_mem_nhdsWithin]
    with s hs hsu (hspos : 0 < s)
  apply (hside _ hsu).1
  simpa [Function.comp_apply, hzero x hxU hx] using (slope_neg_iff_of_le hspos.le).1 hs

private noncomputable def penalty {n : ℕ} (x₀ tilt x : Space n) : ℝ :=
  ‖x - x₀‖ ^ 2 + ⟪tilt, x - x₀⟫_ℝ

private theorem penalty_smooth {n : ℕ} (x₀ tilt : Space n) :
    ContDiff ℝ ⊤ (penalty x₀ tilt) := by
  have h : ContDiff ℝ ⊤ (fun x : Space n => x - x₀) := contDiff_id.sub contDiff_const
  exact (h.norm_sq ℝ).add ((innerSL ℝ tilt).contDiff.comp h)

private theorem penalty_derivative {n : ℕ} (x₀ tilt x v : Space n) :
    HasDerivAt (fun s : ℝ => penalty x₀ tilt (x + s • v))
      (2 * ⟪x - x₀, v⟫_ℝ + ⟪tilt, v⟫_ℝ) 0 := by
  have hd : HasDerivAt (fun s : ℝ => x + s • v - x₀) v 0 :=
    (ray_derivative x v 0).sub_const x₀
  have hi : HasDerivAt (fun s : ℝ => ⟪tilt, x + s • v - x₀⟫_ℝ)
      ⟪tilt, v⟫_ℝ 0 := (innerSL ℝ tilt).hasFDerivAt.comp_hasDerivAt 0 hd
  have hn : HasDerivAt (fun s : ℝ => ‖x + s • v - x₀‖ ^ 2)
      (2 * ⟪x - x₀, v⟫_ℝ) 0 := by
    simpa only [zero_smul, add_zero] using hd.norm_sq
  exact hn.add hi

private theorem laplacian_continuous {n : ℕ} {f : Space n → ℝ} (hf : ContDiff ℝ ⊤ f) :
    Continuous (Δ f) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply continuous_finsetSum
  intro i _
  let v : Space n := stdOrthonormalBasis ℝ (Space n) i
  change Continuous (fun x => iteratedFDeriv ℝ 2 f x ![v, v])
  let eval := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Space n) ℝ ![v, v]
  exact eval.continuous.comp (hf.continuous_iteratedFDeriv (m := 2) (by simp))

private theorem laplacian_sub_fn {n : ℕ} {f g : Space n → ℝ} {x : Space n}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    (Δ (fun y => f y - g y)) x = (Δ f) x - (Δ g) x :=
  hf.laplacian_sub hg

private theorem laplacian_const_mul_fn {n : ℕ} {f : Space n → ℝ} {x : Space n}
    (a : ℝ) (hf : ContDiffAt ℝ 2 f x) :
    (Δ (fun y => a * f y)) x = a * (Δ f) x :=
  laplacian_smul a hf

/-- A small linear tilt makes the penalty increase outward, wherever its value is nonpositive. -/
private theorem penalty_at_maximum {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    (hC : HasC1Boundary Ω) {x₀ : Space n} (hx₀ : x₀ ∈ closure Ω) :
    ∃ tilt : Space n, ∀ x ∈ frontier Ω, penalty x₀ tilt x ≤ 0 →
      ∃ g : Space n → ℝ, LocalDefiningFunction Ω x g ∧
        2 * ⟪x - x₀, -(∇ g x)⟫_ℝ + ⟪tilt, -(∇ g x)⟫_ℝ < 0 := by
  by_cases hxin : x₀ ∈ Ω
  · refine ⟨0, fun x hx hp => False.elim ?_⟩
    have hnorm : ‖x - x₀‖ = 0 := by
      simp only [penalty, inner_zero_left, add_zero] at hp
      nlinarith [norm_nonneg (x - x₀)]
    have heq : x = x₀ := sub_eq_zero.mp (norm_eq_zero.mp hnorm)
    exact ((hΩ.frontier_eq ▸ hx).2) (heq ▸ hxin)
  have hx₀b : x₀ ∈ frontier Ω := hΩ.frontier_eq.symm ▸ ⟨hx₀, hxin⟩
  obtain ⟨g, ⟨U, hU, hxU, hCg, hside, hzero⟩, hne⟩ := hC x₀ hx₀b
  let ν := ∇ g x₀
  have hν : 0 < ‖ν‖ := norm_pos_iff.2 hne
  have hgrad : HasGradientAt g ν x₀ :=
    (((hCg x₀ hxU).contDiffAt (hU.mem_nhds hxU)).differentiableAt (by decide)).hasGradientAt
  have hcont : ContinuousAt (∇ g) x₀ := by
    exact ((toDual ℝ (Space n)).symm.continuous.comp_continuousOn
      (hCg.continuousOn_fderiv_of_isOpen hU (by decide))).continuousAt (hU.mem_nhds hxU)
  have herror := (hasGradientAt_iff_isLittleO.1 hgrad).bound (show 0 < ‖ν‖ / 8 by positivity)
  have hclose : ∀ᶠ x in 𝓝 x₀, ‖∇ g x - ν‖ < ‖ν‖ / 8 :=
    hcont.tendsto.eventually (Metric.ball_mem_nhds ν (by positivity))
  have hnear : ∀ᶠ x in 𝓝 x₀, x ∈ U ∧
      ‖g x - g x₀ - ⟪ν, x - x₀⟫_ℝ‖ ≤ ‖ν‖ / 8 * ‖x - x₀‖ ∧
      ‖∇ g x - ν‖ < ‖ν‖ / 8 :=
    (show ∀ᶠ x in 𝓝 x₀, x ∈ U from hU.mem_nhds hxU).and (herror.and hclose)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let a := r / (‖ν‖ + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have har : a * ‖ν‖ < r := by
    dsimp [a]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < ‖ν‖ + 1)]
    nlinarith
  refine ⟨a • ν, fun x hx hp => ?_⟩
  have hdist : ‖x - x₀‖ ≤ a * ‖ν‖ := by
    have hi := neg_abs_le ⟪ν, x - x₀⟫_ℝ
    have hj := abs_real_inner_le_norm ν (x - x₀)
    have hk : -(‖ν‖ * ‖x - x₀‖) ≤ ⟪ν, x - x₀⟫_ℝ := by linarith
    simp only [penalty, real_inner_smul_left] at hp
    have hm := mul_le_mul_of_nonneg_left hk ha.le
    by_contra! hbad
    have hstrict := mul_lt_mul_of_pos_right hbad (lt_of_le_of_lt (by positivity) hbad)
    nlinarith
  obtain ⟨hxU', herr, hnorm⟩ := hball (Metric.mem_ball.2 (by
    rw [dist_eq_norm]
    exact hdist.trans_lt har))
  have habs : |⟪ν, x - x₀⟫_ℝ| ≤ ‖ν‖ / 8 * ‖x - x₀‖ := by
    simpa [hzero x hxU' hx, hzero x₀ hxU hx₀b, Real.norm_eq_abs] using herr
  have hne' : ∇ g x ≠ 0 := by
    intro heq
    rw [heq, zero_sub, norm_neg] at hnorm
    linarith
  have htan : |⟪∇ g x, x - x₀⟫_ℝ| ≤ ‖ν‖ / 4 * ‖x - x₀‖ := by
    have heq : ∇ g x = (∇ g x - ν) + ν := by abel
    conv_lhs => rw [heq, inner_add_left]
    calc
      |⟪∇ g x - ν, x - x₀⟫_ℝ + ⟪ν, x - x₀⟫_ℝ| ≤
          |⟪∇ g x - ν, x - x₀⟫_ℝ| + |⟪ν, x - x₀⟫_ℝ| := abs_add_le _ _
      _ ≤ ‖ν‖ / 4 * ‖x - x₀‖ := by
        have hi := (abs_real_inner_le_norm (∇ g x - ν) (x - x₀)).trans
          (mul_le_mul_of_nonneg_right hnorm.le (norm_nonneg _))
        linarith
  have halign : (7 / 8 : ℝ) * ‖ν‖ ^ 2 ≤ ⟪ν, ∇ g x⟫_ℝ := by
    have heq : ∇ g x = (∇ g x - ν) + ν := by abel
    have hi := (abs_real_inner_le_norm ν (∇ g x - ν)).trans
      (mul_le_mul_of_nonneg_left hnorm.le hν.le)
    have hj := (abs_le.1 hi).1
    conv_rhs => rw [heq, inner_add_right, real_inner_self_eq_norm_sq]
    nlinarith
  refine ⟨g, ⟨⟨U, hU, hxU', hCg, hside, hzero⟩, hne'⟩, ?_⟩
  simp only [inner_neg_right, real_inner_smul_left]
  rw [real_inner_comm (∇ g x) (x - x₀)]
  have hi := (abs_le.1 htan).1
  have hj := mul_le_mul_of_nonneg_left hdist (show 0 ≤ ‖ν‖ / 4 by positivity)
  have hk := mul_le_mul_of_nonneg_left halign ha.le
  have hl : 0 < a * ‖ν‖ ^ 2 := by positivity
  nlinarith

private theorem initial_slice_continuous {n : ℕ} {T : ℝ} {Ω : Set (Space n)}
    {u : ℝ → Space n → ℝ} (hT : 0 < T) (hu : ClassicalOn T Ω u) :
    ContinuousOn (u 0) (closure Ω) :=
  hu.1.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hx => ⟨⟨le_rfl, hT⟩, hx⟩)

private theorem initial_le_on_closure {n : ℕ} {T : ℝ} {Ω : Set (Space n)}
    {u : ℝ → Space n → ℝ} {M : ℝ} (hT : 0 < T) (hu : ClassicalOn T Ω u)
    (h : ∀ x ∈ Ω, u 0 x ≤ M) : ∀ x ∈ closure Ω, u 0 x ≤ M := by
  intro x hx
  exact ContinuousWithinAt.closure_le hx ((initial_slice_continuous hT hu x hx).mono subset_closure)
    continuousWithinAt_const h

/-- Comparison with zero for an operator whose reaction coefficient is at most minus one. -/
private theorem nonpos_of_strict_reaction {n : ℕ} {Ω Γ : Set (Space n)}
    {T D : ℝ} {c u : ℝ → Space n → ℝ}
    (hΩ : IsOpen Ω) (hbounded : Bornology.IsBounded Ω) (hC : HasC1Boundary Ω)
    (hT : 0 < T) (hD : 0 ≤ D) (hu : ClassicalOn T Ω u)
    (hc : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, c t x ≤ -1)
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, parabolicOperator D c u t x ≤ 0)
    (hN : ∀ t ∈ Ioo 0 T, ∀ x ∈ frontier Ω \ Γ, ∀ g, LocalDefiningFunction Ω x g →
      ∃ a : ℝ, 0 ≤ a ∧ InwardDerivative (u t) x g a)
    (hΓ : ∀ t ∈ Ioo 0 T, ∀ x ∈ Γ, u t x ≤ 0)
    (h₀ : ∀ x ∈ Ω, u 0 x ≤ 0) :
    ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x ≤ 0 := by
  intro τ hτ z hz
  have hinit := initial_le_on_closure hT hu h₀
  by_contra! hpositive
  let K : Set (ℝ × Space n) := Icc 0 τ ×ˢ closure Ω
  have hKsubset : K ⊆ Ico 0 T ×ˢ closure Ω :=
    fun p hp => ⟨⟨hp.1.1, hp.1.2.trans_lt hτ.2⟩, hp.2⟩
  have hmem : (τ, z) ∈ K := ⟨⟨hτ.1, le_rfl⟩, hz⟩
  have hK : IsCompact K := isCompact_Icc.prod (hbounded.isCompact_closure)
  have hvcont := hu.1.mono hKsubset
  obtain ⟨⟨t₀, x₀⟩, hp₀, hmax₀⟩ := hK.exists_isMaxOn ⟨(τ, z), hmem⟩ hvcont
  let M := u t₀ x₀
  have hM : 0 < M := hpositive.trans_le (hmax₀ hmem)
  obtain ⟨tilt, htilt⟩ := penalty_at_maximum hΩ hC hp₀.2
  let P := penalty x₀ tilt
  have hP : ContDiff ℝ ⊤ P := penalty_smooth x₀ tilt
  have hPx₀ : P x₀ = 0 := by simp [P, penalty]
  let bound : Space n → ℝ := fun x => |P x| + D * |(Δ P) x|
  have hbound : Continuous bound :=
    hP.continuous.abs.add (continuous_const.mul (laplacian_continuous hP).abs)
  obtain ⟨y, _, hymax⟩ := hbounded.isCompact_closure.exists_isMaxOn
    ⟨x₀, hp₀.2⟩ hbound.continuousOn
  have hy₀ : 0 ≤ bound y := add_nonneg (abs_nonneg _) (mul_nonneg hD (abs_nonneg _))
  let ε := M / (4 * (bound y + 1))
  have hε : 0 < ε := by
    dsimp [ε]
    exact div_pos hM (by positivity)
  have hεsmall : ε * bound y ≤ M / 4 := by
    dsimp [ε]
    have hy₁ : 0 < 4 * (bound y + 1) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hy₁]
    nlinarith
  let w : ℝ × Space n → ℝ := fun p => u p.1 p.2 - ε * P p.2
  have hwcont : ContinuousOn w K :=
    hvcont.sub (continuous_const.mul (hP.continuous.comp continuous_snd)).continuousOn
  obtain ⟨⟨t, x⟩, hp, hwmax⟩ := hK.exists_isMaxOn ⟨(τ, z), hmem⟩ hwcont
  have hwlarge : M ≤ w (t, x) := by simpa [w, M, hPx₀] using hwmax hp₀
  have hux : u t x ≤ M := hmax₀ hp
  have hpnonpos : P x ≤ 0 := by
    change M ≤ u t x - ε * P x at hwlarge
    by_contra! hpos
    linarith [mul_pos hε hpos]
  have hbP : |P x| ≤ bound y := by
    have hb := hymax hp.2
    change |P x| + D * |(Δ P) x| ≤ bound y at hb
    linarith [mul_nonneg hD (abs_nonneg ((Δ P) x))]
  have hbΔ : D * (Δ P) x ≤ bound y := by
    have hb := hymax hp.2
    change |P x| + D * |(Δ P) x| ≤ bound y at hb
    linarith [mul_le_mul_of_nonneg_left (le_abs_self ((Δ P) x)) hD, abs_nonneg (P x)]
  have hulower : M / 2 ≤ u t x := by
    change M ≤ u t x - ε * P x at hwlarge
    have h := mul_le_mul_of_nonneg_left ((neg_le_abs (P x)).trans hbP) hε.le
    nlinarith
  have hupos : 0 < u t x := (half_pos hM).trans_le hulower
  have ht : t ∈ Ioo 0 T := by
    refine ⟨lt_of_le_of_ne hp.1.1 ?_, hp.1.2.trans_lt hτ.2⟩
    rintro rfl
    exact (not_lt_of_ge (hinit x hp.2)) hupos
  have hx : x ∈ Ω := by
    by_contra hx
    have hxb : x ∈ frontier Ω := hΩ.frontier_eq.symm ▸ ⟨hp.2, hx⟩
    have hnotΓ : x ∉ Γ := fun hxΓ => (not_lt_of_ge (hΓ t ht x hxΓ)) hupos
    obtain ⟨g, hg, hderP⟩ := htilt x hxb hpnonpos
    obtain ⟨a, ha, hderu⟩ := hN t ht x ⟨hxb, hnotΓ⟩ g hg
    let ν := -(∇ g x)
    have hder : InwardDerivative (fun y => w (t, y)) x g
        (a - ε * (2 * ⟪x - x₀, ν⟫_ℝ + ⟪tilt, ν⟫_ℝ)) :=
      hderu.sub ((penalty_derivative x₀ tilt x ν).const_mul ε).hasDerivWithinAt
    have hnear : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), w (t, x + s • ν) ≤ w (t, x + (0 : ℝ) • ν) := by
      filter_upwards [inward_ray_mem hxb hg] with s hs
      simpa using hwmax (show (t, x + s • ν) ∈ K from ⟨hp.1, subset_closure hs⟩)
    have hcontra := derivative_nonpos_of_max_right hder hnear
    exact (not_lt_of_ge hcontra) (sub_pos.2 ((mul_neg_of_pos_of_neg hε hderP).trans_le ha))
  have hdtime := (hu.2 t ht x hx).1
  have htime : 0 ≤ deriv (fun s => u s x) t := by
    apply time_derivative_nonneg ht.1 hp.1.2 hdtime
    intro s hs
    have h : u s x - ε * P x ≤ u t x - ε * P x :=
      hwmax (show (s, x) ∈ K from ⟨hs, hp.2⟩)
    linarith
  have hspace := (hu.2 t ht x hx).2
  have hloc : IsLocalMax (fun y => u t y - ε * P y) x := by
    refine (show IsMaxOn (fun y => u t y - ε * P y) Ω x from
      fun y hy' => hwmax (show (t, y) ∈ K from ⟨hp.1, subset_closure hy'⟩)).isLocalMax
        (hΩ.mem_nhds hx)
  have hPs : ContDiffAt ℝ 2 P x := (hP.of_le (by simp)).contDiffAt
  have hlap_eq : (Δ (fun y => u t y - ε * P y)) x = (Δ (u t)) x - ε * (Δ P) x := by
    have hQ : ContDiffAt ℝ 2 (fun y => ε * P y) x := contDiffAt_const.mul hPs
    rw [laplacian_sub_fn hspace hQ, laplacian_const_mul_fn ε hPs]
  have hlap := laplacian_nonpos_of_localMax (hspace.sub (contDiffAt_const.mul hPs)) hloc
  rw [hlap_eq, sub_nonpos] at hlap
  have hdiffu : D * (Δ (u t)) x ≤ M / 4 := calc
    D * (Δ (u t)) x ≤ D * (ε * (Δ P) x) := mul_le_mul_of_nonneg_left hlap hD
    _ = ε * (D * (Δ P) x) := by ring
    _ ≤ ε * bound y := mul_le_mul_of_nonneg_left hbΔ hε.le
    _ ≤ M / 4 := hεsmall
  have hreaction : c t x * u t x ≤ -(u t x) := by
    simpa using mul_le_mul_of_nonneg_right (hc t ht x hx) hupos.le
  have hineq := hpde t ht x hx
  unfold parabolicOperator at hineq
  linarith

private theorem compare {n : ℕ} {Ω Γ : Set (Space n)} {T D C : ℝ}
    {c u v : ℝ → Space n → ℝ}
    (hΩ : IsOpen Ω) (hbounded : Bornology.IsBounded Ω) (hC : HasC1Boundary Ω)
    (hT : 0 < T) (hD : 0 ≤ D) (hc : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, c t x ≤ C)
    (hu : ClassicalOn T Ω u) (hv : ClassicalOn T Ω v)
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      parabolicOperator D c u t x ≤ parabolicOperator D c v t x)
    (hN : ∀ t ∈ Ioo 0 T, ∀ x ∈ frontier Ω \ Γ, ∀ g, LocalDefiningFunction Ω x g →
      ∃ a b : ℝ, b ≤ a ∧ InwardDerivative (u t) x g a ∧
        InwardDerivative (v t) x g b)
    (hΓ : ∀ t ∈ Ioo 0 T, ∀ x ∈ Γ, u t x ≤ v t x)
    (h₀ : ∀ x ∈ Ω, u 0 x ≤ v 0 x) :
    ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x ≤ v t x := by
  let A := C + 1
  let k := fun t : ℝ => Real.exp (-A * t)
  let w := fun t x => k t * (u t x - v t x)
  have hk (t : ℝ) : HasDerivAt k (-A * k t) t := by
    have h := (Real.hasDerivAt_exp (-A * t)).comp t ((hasDerivAt_id t).const_mul (-A))
    simpa [k, Function.comp_def, mul_comm] using h
  have hkpos (t : ℝ) : 0 < k t := Real.exp_pos _
  have hw : ClassicalOn T Ω w := by
    refine ⟨?_, fun t ht x hx => ?_⟩
    · have hcont : Continuous k := continuous_iff_continuousAt.2 fun t => (hk t).continuousAt
      exact (hcont.comp continuous_fst).continuousOn.mul (hu.1.sub hv.1)
    · exact ⟨(hk t).differentiableAt.mul ((hu.2 t ht x hx).1.sub (hv.2 t ht x hx).1),
        contDiffAt_const.mul ((hu.2 t ht x hx).2.sub (hv.2 t ht x hx).2)⟩
  have hcompare := nonpos_of_strict_reaction (Γ := Γ) (u := w)
    (c := fun t x => c t x - A) hΩ hbounded hC hT hD hw
    (fun t ht x hx => by dsimp [A]; linarith [hc t ht x hx]) ?_ ?_ ?_ ?_
  · intro t ht x hx
    have h := hcompare t ht x hx
    change k t * (u t x - v t x) ≤ 0 at h
    by_contra! hlt
    exact (not_lt_of_ge h) (mul_pos (hkpos t) (sub_pos.2 hlt))
  · intro t ht x hx
    have ⟨hut, hux⟩ := hu.2 t ht x hx
    have ⟨hvt, hvx⟩ := hv.2 t ht x hx
    have hder : deriv (fun s => w s x) t =
        (-A * k t) * (u t x - v t x) +
          k t * (deriv (fun s => u s x) t - deriv (fun s => v s x) t) :=
      ((hk t).mul (hut.hasDerivAt.sub hvt.hasDerivAt)).deriv
    have hlap : (Δ (w t)) x = k t * ((Δ (u t)) x - (Δ (v t)) x) := by
      change (Δ (fun y => k t * (u t y - v t y))) x = _
      rw [laplacian_const_mul_fn (k t) (hux.sub hvx), laplacian_sub_fn hux hvx]
    have hop : parabolicOperator D (fun s y => c s y - A) w t x =
        k t * (parabolicOperator D c u t x - parabolicOperator D c v t x) := by
      unfold parabolicOperator
      rw [hder, hlap]
      dsimp [w]
      ring
    rw [hop]
    exact mul_nonpos_of_nonneg_of_nonpos (hkpos t).le (sub_nonpos.2 (hpde t ht x hx))
  · intro t ht x hx g hg
    obtain ⟨a, b, hab, ha, hb⟩ := hN t ht x hx g hg
    exact ⟨k t * (a - b), mul_nonneg (hkpos t).le (sub_nonneg.2 hab),
      (ha.sub hb).const_mul (k t)⟩
  · intro t ht x hx
    exact mul_nonpos_of_nonneg_of_nonpos (hkpos t).le (sub_nonpos.2 (hΓ t ht x hx))
  · intro x hx
    exact mul_nonpos_of_nonneg_of_nonpos (hkpos 0).le (sub_nonpos.2 (h₀ x hx))

private theorem constant_in_space {n : ℕ} {f : ℝ → ℝ} {T : ℝ} {Ω : Set (Space n)}
    (hf : Differentiable ℝ f) : ClassicalOn T Ω (fun t _ => f t) :=
  ⟨(hf.continuous.comp continuous_fst).continuousOn, fun t _ _ _ => ⟨hf t, contDiffAt_const⟩⟩

private theorem constant_inward_derivative {n : ℕ} (a : ℝ) (x : Space n)
    (g : Space n → ℝ) : InwardDerivative (fun _ => a) x g 0 :=
  hasDerivWithinAt_const 0 (Ici 0) a

private theorem constant_parabolic_operator {n : ℕ} (D : ℝ) (c : ℝ → Space n → ℝ)
    (f : ℝ → ℝ) (t : ℝ) (x : Space n) :
    parabolicOperator D c (fun s _ => f s) t x = deriv f t - c t x * f t := by
  simp [parabolicOperator]

private theorem exp_bound_derivative (M C t : ℝ) :
    HasDerivAt (fun s : ℝ => M * Real.exp (C * s)) (C * (M * Real.exp (C * t))) t := by
  have hlin : HasDerivAt (fun s : ℝ => C * s) C t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul C
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (C * s)) (Real.exp (C * t) * C) t :=
    (Real.hasDerivAt_exp (C * t)).comp t hlin
  have heq : M * (Real.exp (C * t) * C) = C * (M * Real.exp (C * t)) := by ring
  exact heq ▸ hexp.const_mul M

end OMA.S_mo_341772

open OMA.S_mo_341772 Set
open scoped Laplacian

theorem OMA.solution : type_of% @OMA.S_mo_341772.main := by
  intro n Ω T D C c hΩ hbounded hC hT hD hC₀ hc
  have hcle : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, c t x ≤ C :=
    fun t ht x hx => (le_abs_self _).trans (hc t ht x hx)
  have hNeumann (u v : ℝ → Space n → ℝ) (hu : ClassicalOn T Ω u) (hv : ClassicalOn T Ω v)
      (hpde : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
        parabolicOperator D c u t x ≤ parabolicOperator D c v t x)
      (hNu : ∀ t ∈ Ioo 0 T, ∀ x ∈ frontier Ω, ∀ g, LocalDefiningFunction Ω x g →
        InwardDerivative (u t) x g 0)
      (hNv : ∀ t ∈ Ioo 0 T, ∀ x ∈ frontier Ω, ∀ g, LocalDefiningFunction Ω x g →
        InwardDerivative (v t) x g 0)
      (hinitial : ∀ x ∈ Ω, u 0 x ≤ v 0 x) :
      ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, u t x ≤ v t x :=
    compare (Γ := ∅) hΩ hbounded hC hT hD.le hcle hu hv hpde
      (fun t ht x hx g hg => ⟨0, 0, le_rfl, hNu t ht x hx.1 g hg, hNv t ht x hx.1 g hg⟩)
      (by simp) hinitial
  constructor
  · intro Γ u v _ hu hv
    exact compare (Γ := Γ) hΩ hbounded hC hT hD.le hcle hu hv
  · intro ρ hρ
    constructor
    · intro u v hu hv t ht x hx
      rcases hu with ⟨hu, hpu, hNu, hiu⟩
      rcases hv with ⟨hv, hpv, hNv, hiv⟩
      apply le_antisymm
      · exact hNeumann u v hu hv (fun s hs y hy => (hpu s hs y hy).trans (hpv s hs y hy).symm |>.le)
          hNu hNv (fun y hy => (hiu y hy).trans (hiv y hy).symm |>.le) t ht x hx
      · exact hNeumann v u hv hu (fun s hs y hy => (hpv s hs y hy).trans (hpu s hs y hy).symm |>.le)
          hNv hNu (fun y hy => (hiv y hy).trans (hiu y hy).symm |>.le) t ht x hx
    · intro u hu
      rcases hu with ⟨hu, hp, hN, hi⟩
      have hEstimate (M : ℝ) (hM : 0 ≤ M) (hρM : ∀ x ∈ Ω, ρ x ≤ M) :
          ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω, 0 ≤ u t x ∧ u t x ≤ M * Real.exp (C * t) := by
        intro t ht x hx
        let zero : ℝ → Space n → ℝ := fun _ _ => 0
        let upper : ℝ → Space n → ℝ := fun s _ => M * Real.exp (C * s)
        have hz : ClassicalOn T Ω zero := constant_in_space (differentiable_const _)
        have hup : ClassicalOn T Ω upper :=
          constant_in_space fun s => (exp_bound_derivative M C s).differentiableAt
        have hUpPDE : ∀ s ∈ Ioo 0 T, ∀ y ∈ Ω, 0 ≤ parabolicOperator D c upper s y := by
          intro s hs y hy
          have hmul : c s y * (M * Real.exp (C * s)) ≤ C * (M * Real.exp (C * s)) :=
            mul_le_mul_of_nonneg_right (hcle s hs y hy) (mul_nonneg hM (Real.exp_pos _).le)
          unfold upper
          rw [constant_parabolic_operator, (exp_bound_derivative M C s).deriv]
          exact sub_nonneg.2 hmul
        constructor
        · exact hNeumann zero u hz hu
            (fun s hs y hy => by simp [zero, constant_parabolic_operator, hp s hs y hy])
            (fun _ _ y _ g _ => constant_inward_derivative 0 y g) hN
            (fun y hy => by simpa [zero, hi y hy] using (hρ y hy).le) t ht x hx
        · exact hNeumann u upper hu hup
            (fun s hs y hy => (hp s hs y hy).symm ▸ hUpPDE s hs y hy)
            hN (fun s _ y _ g _ => constant_inward_derivative (M * Real.exp (C * s)) y g)
            (fun y hy => by simpa [upper, hi y hy] using hρM y hy) t ht x hx
      refine ⟨hEstimate, ?_⟩
      obtain ⟨m, hm⟩ := hbounded.isCompact_closure.bddAbove_image (initial_slice_continuous hT hu)
      let M := max m 0
      have hM : 0 ≤ M := le_max_right _ _
      have hρM : ∀ x ∈ Ω, ρ x ≤ M := by
        intro x hx
        rw [← hi x hx]
        exact (hm ⟨x, subset_closure hx, rfl⟩).trans (le_max_left _ _)
      refine ⟨M * Real.exp (C * T), mul_nonneg hM (Real.exp_pos _).le, ?_⟩
      intro t ht x hx
      obtain ⟨hNonneg, hUpper⟩ := hEstimate M hM hρM t ht x hx
      rw [abs_of_nonneg hNonneg]
      exact hUpper.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le hC₀)) hM)
