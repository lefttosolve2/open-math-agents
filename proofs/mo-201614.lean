import OMAStatements.S_mo_201614
import Mathlib

/-!
## Disproof on the smooth unit disk Omega = B(0, 1) subset R^2

Take d = 2, Omega = B(0, 1) subset R^2, and let mu in (3, 4) be a zero of J_1 = -J_0',
so that phi(x) = J_0(mu ||x||) is a smooth nonconstant radial Neumann eigenfunction on Omega
with -Delta phi = mu^2 phi, partial_nu phi = 0 on partial Omega, mean 0, and |phi| <= 1.
Set u(x) = 1 - (1/2) phi(x). Then u in H^{1/2}(Omega), bar u = 1 != 0, u >= 1/2 everywhere,
and v(x, y) = -(1/2) exp(-mu y) phi(x) is the harmonic extension E(u - bar u).

Using the radial streamline integral h(r) = int_r^{1/5} J_0(mu rho) / J_1(mu rho) d rho,
we construct for every T >= 0 a compactly supported smooth flux tube vector field
W_T(x, y) = zeta_T(y) chi(T + 2 - y - h(||x||)) grad v(x, y) inside B(0, 1/5) x [0, T + 1].
Since div(grad v) = 0 and grad v . grad(T + 2 - y - h(||x||)) = 0, div(W_T) = -m_T is
supported in B(0, 1/5) x [T, T + 1] and satisfies the exact shift-scaling law
m_T(x, T + tau) = exp(-mu T) m_0(x, tau) for a fixed nonzero nonnegative smooth weight m_0.
Testing any U in H^1(Omega x (0, infty)) with trace u and grad v . grad U >= 0 a.e. against
W_T and comparing with the constant function 1 forces int_T^{T+1} int_Omega U^2 >= c_0 > 0
uniformly for all T >= 0, contradicting U in L^2(Omega x (0, infty)).
-/

namespace MO201614Proof

open MeasureTheory Filter Set Real
open scoped Topology ENNReal

open OMA.S_mo_201614

abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma setIntegral_eq_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t)
    {f : α → ℝ} (hz : ∀ x, x ∈ t → x ∉ s → f x = 0) :
    ∫ x in t, f x ∂μ = ∫ x in s, f x ∂μ := by
  rw [← integral_indicator ht, ← integral_indicator hs]
  congr 1; ext x
  by_cases hxs : x ∈ s
  · rw [Set.indicator_of_mem (hst hxs), Set.indicator_of_mem hxs]
  · rw [Set.indicator_of_notMem hxs]
    by_cases hxt : x ∈ t
    · rw [Set.indicator_of_mem hxt, hz x hxt hxs]
    · rw [Set.indicator_of_notMem hxt]

private lemma infty_ne_zero : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
private lemma one_le_infty : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by norm_cast

private noncomputable def mkE2 (a b : ℝ) : E2 :=
  WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![a, b]

@[local simp] private lemma mkE2_apply_zero (a b : ℝ) : mkE2 a b 0 = a := rfl
@[local simp] private lemma mkE2_apply_one (a b : ℝ) : mkE2 a b 1 = b := rfl
@[local simp] private lemma mkE2_ofLp_zero (a b : ℝ) : (mkE2 a b).ofLp 0 = a := rfl
@[local simp] private lemma mkE2_ofLp_one (a b : ℝ) : (mkE2 a b).ofLp 1 = b := rfl

private lemma contDiff_mkE2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞} {f g : E → ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun x => mkE2 (f x) (g x)) := by
  have hpi : ContDiff ℝ n (fun x => (![f x, g x] : Fin 2 → ℝ)) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · simpa using hf
    · simpa using hg
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi

private lemma contDiffOn_mkE2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞} {f g : E → ℝ} {s : Set E} (hf : ContDiffOn ℝ n f s) (hg : ContDiffOn ℝ n g s) :
    ContDiffOn ℝ n (fun x => mkE2 (f x) (g x)) s := by
  have hpi : ContDiffOn ℝ n (fun x => (![f x, g x] : Fin 2 → ℝ)) s := by
    rw [contDiffOn_pi]
    intro i
    fin_cases i
    · simpa using hf
    · simpa using hg
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn hpi

private lemma contDiff_coord (i : Fin 2) {n : ℕ∞} : ContDiff ℝ n (fun x : E2 => x i) :=
  (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).contDiff

private lemma norm_sq_e2 (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_e2 (x y : E2) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma contDiff_norm_sq {n : ℕ∞} : ContDiff ℝ n (fun x : E2 => ‖x‖ ^ 2) := by
  have h : (fun x : E2 => ‖x‖ ^ 2) = fun x : E2 => x 0 ^ 2 + x 1 ^ 2 :=
    funext norm_sq_e2
  rw [h]
  exact ((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)

private lemma hasDerivAt_coord_add (x : E2) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ => (x + t • (EuclideanSpace.single i (1 : ℝ) : E2)) j)
      (if j = i then 1 else 0) 0 := by
  have hfun : (fun t : ℝ => (x + t • (EuclideanSpace.single i (1 : ℝ) : E2)) j) =
      fun t : ℝ => x j + t * (if j = i then 1 else 0) := by
    ext t
    simp [PiLp.single_apply]
  rw [hfun]
  simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (if j = i then (1 : ℝ) else 0) |>.const_add (x j)

private lemma fderiv_single_eq_deriv {f : E2 → ℝ} {x : E2} (hf : DifferentiableAt ℝ f x)
    (i : Fin 2) :
    fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) =
      deriv (fun t : ℝ => f (x + t • (EuclideanSpace.single i (1 : ℝ) : E2))) 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • (EuclideanSpace.single i (1 : ℝ) : E2))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const
      (EuclideanSpace.single i (1 : ℝ) : E2)).const_add x
  have hfx : HasFDerivAt f (fderiv ℝ f x)
      (x + (0 : ℝ) • (EuclideanSpace.single i (1 : ℝ) : E2)) := by
    simpa using hf.hasFDerivAt
  exact (hfx.comp_hasDerivAt (0 : ℝ) hline).deriv.symm

private lemma hasDerivAt_norm_sq_dir (x : E2) (i : Fin 2) :
    HasDerivAt (fun t : ℝ => ‖x + t • (EuclideanSpace.single i (1 : ℝ) : E2)‖ ^ 2) (2 * x i) 0 := by
  have hfun : (fun t : ℝ => ‖x + t • (EuclideanSpace.single i (1 : ℝ) : E2)‖ ^ 2) =
      fun t : ℝ => (x + t • (EuclideanSpace.single i (1 : ℝ) : E2)) 0 ^ 2 +
        (x + t • (EuclideanSpace.single i (1 : ℝ) : E2)) 1 ^ 2 :=
    funext fun t => norm_sq_e2 _
  rw [hfun]
  have h0 := (hasDerivAt_coord_add x i 0).pow 2
  have h1 := (hasDerivAt_coord_add x i 1).pow 2
  refine (h0.add h1).congr_deriv ?_
  fin_cases i <;> simp

private noncomputable def e2MeasEquiv : E2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma measurePreserving_e2MeasEquiv :
    MeasurePreserving e2MeasEquiv volume volume := by
  change MeasurePreserving (MeasurableEquiv.finTwoArrow ∘ WithLp.ofLp) volume volume
  exact (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private lemma e2MeasEquiv_symm_apply (p : ℝ × ℝ) :
    e2MeasEquiv.symm p = mkE2 p.1 p.2 := by
  ext i
  fin_cases i <;> rfl

private lemma integral_radial_ball (g : ℝ → ℝ) :
    ∫ x in Metric.ball (0 : E2) 1, g (‖x‖) = 2 * Real.pi * ∫ r in (0 : ℝ)..1, r * g r := by
  let F : E2 → ℝ := Set.indicator (Metric.ball (0 : E2) 1) (fun x => g (‖x‖))
  have h1 : ∫ x in Metric.ball (0 : E2) 1, g (‖x‖) = ∫ x : E2, F x :=
    (integral_indicator Metric.isOpen_ball.measurableSet).symm
  let G : ℝ × ℝ → ℝ := fun p => F (e2MeasEquiv.symm p)
  have h2 : ∫ x : E2, F x = ∫ p : ℝ × ℝ, G p := by
    have hmp := measurePreserving_e2MeasEquiv.symm
    exact (hmp.integral_comp e2MeasEquiv.symm.measurableEmbedding F).symm
  have h3 : ∫ p : ℝ × ℝ, G p = ∫ p in polarCoord.target, p.1 * G (polarCoord.symm p) := by
    simpa [smul_eq_mul] using (integral_comp_polarCoord_symm G).symm
  rw [h1, h2, h3]
  have hnorm_polar : ∀ r θ : ℝ, 0 < r →
      ‖e2MeasEquiv.symm (polarCoord.symm (r, θ))‖ = r := by
    intro r θ hr
    have hsq : ‖e2MeasEquiv.symm (polarCoord.symm (r, θ))‖ ^ 2 = r ^ 2 := by
      rw [e2MeasEquiv_symm_apply, norm_sq_e2]
      simp [polarCoord_symm_apply]
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
    nlinarith [norm_nonneg (e2MeasEquiv.symm (polarCoord.symm (r, θ)))]
  have htarget : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi :=
    polarCoord_target
  have hcongr : ∫ p in polarCoord.target, p.1 * G (polarCoord.symm p) =
      ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi, p.1 * g p.1 := by
    rw [htarget]
    have hsub : Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆
        Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi :=
      Set.prod_mono Set.Ioo_subset_Ioi_self Subset.rfl
    have heq : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        p.1 * G (polarCoord.symm p) =
          Set.indicator (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi)
            (fun q : ℝ × ℝ => q.1 * g q.1) p := by
      intro p hp
      have hr : 0 < p.1 := hp.1
      have hθ : p.2 ∈ Set.Ioo (-Real.pi) Real.pi := hp.2
      have hn : ‖e2MeasEquiv.symm (polarCoord.symm p)‖ = p.1 := hnorm_polar p.1 p.2 hr
      by_cases hr1 : p.1 < 1
      · have hmem : e2MeasEquiv.symm (polarCoord.symm p) ∈ Metric.ball (0 : E2) 1 := by
          rw [Metric.mem_ball, dist_zero_right]; exact hn.trans_lt hr1
        have hp' : p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hr, hr1⟩, hθ⟩
        rw [Set.indicator_of_mem hp']
        dsimp only [G, F]
        rw [Set.indicator_of_mem hmem, hn]
      · have hmem : e2MeasEquiv.symm (polarCoord.symm p) ∉ Metric.ball (0 : E2) 1 := by
          rw [Metric.mem_ball, dist_zero_right]; exact fun h => hr1 (hn.symm.trans_lt h)
        have hp' : p ∉ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi :=
          fun h => hr1 h.1.2
        rw [Set.indicator_of_notMem hp']
        dsimp only [G, F]
        rw [Set.indicator_of_notMem hmem, mul_zero]
    rw [setIntegral_congr_fun (isOpen_Ioi.prod isOpen_Ioo).measurableSet heq,
      setIntegral_indicator (isOpen_Ioo.prod isOpen_Ioo).measurableSet,
      Set.inter_eq_right.mpr hsub]
  rw [hcongr, show (fun p : ℝ × ℝ => p.1 * g p.1) = fun p : ℝ × ℝ => (p.1 * g p.1) * (1 : ℝ) by
      ext p; ring, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun r : ℝ => r * g r) (fun _ : ℝ => (1 : ℝ))]
  have hpi : ∫ _θ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo,
      max_eq_left (by linarith [Real.pi_pos])]
    ring
  rw [hpi, mul_comm _ (2 * Real.pi),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo]

/-! ### Section 1: Smoothness of the unit disk B(0, 1) subset R^2 -/

private def unitDisk : Set E2 := Metric.ball (0 : E2) 1

private lemma unitDisk_smooth : HasSmoothBoundary (Nat.zero_lt_succ 1) unitDisk := by
  intro p hp
  have hp_norm : ‖p‖ = 1 := by
    simpa [unitDisk, frontier_ball (0 : E2) (by norm_num : (1 : ℝ) ≠ 0),
      Metric.mem_sphere, dist_zero_right] using hp
  have hp_sq : p 0 ^ 2 + p 1 ^ 2 = 1 := by
    simpa [hp_norm] using (norm_sq_e2 p).symm
  let rot : E2 → E2 := fun x => mkE2 (p 0 * x 0 + p 1 * x 1) (-p 1 * x 0 + p 0 * x 1)
  let rotInv : E2 → E2 := fun y => mkE2 (p 0 * y 0 - p 1 * y 1) (p 1 * y 0 + p 0 * y 1)
  have hrot_inv : ∀ x, rotInv (rot x) = x := by
    intro x; ext i; fin_cases i
    · change p 0 * (p 0 * x 0 + p 1 * x 1) - p 1 * (-p 1 * x 0 + p 0 * x 1) = x 0
      linear_combination x 0 * hp_sq
    · change p 1 * (p 0 * x 0 + p 1 * x 1) + p 0 * (-p 1 * x 0 + p 0 * x 1) = x 1
      linear_combination x 1 * hp_sq
  have hinv_rot : ∀ y, rot (rotInv y) = y := by
    intro y; ext i; fin_cases i
    · change p 0 * (p 0 * y 0 - p 1 * y 1) + p 1 * (p 1 * y 0 + p 0 * y 1) = y 0
      linear_combination y 0 * hp_sq
    · change -p 1 * (p 0 * y 0 - p 1 * y 1) + p 0 * (p 1 * y 0 + p 0 * y 1) = y 1
      linear_combination y 1 * hp_sq
  have hrot_norm : ∀ x, ‖rot x‖ ^ 2 = ‖x‖ ^ 2 := by
    intro x
    rw [norm_sq_e2, norm_sq_e2]
    simp only [rot, mkE2_apply_zero, mkE2_apply_one]
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * hp_sq
  have hrot_smooth : ContDiff ℝ (⊤ : ℕ∞) rot :=
    contDiff_mkE2
      ((contDiff_const.mul (contDiff_coord 0)).add (contDiff_const.mul (contDiff_coord 1)))
      ((contDiff_const.mul (contDiff_coord 0)).add (contDiff_const.mul (contDiff_coord 1)))
  have hinv_smooth : ContDiff ℝ (⊤ : ℕ∞) rotInv :=
    contDiff_mkE2
      ((contDiff_const.mul (contDiff_coord 0)).sub (contDiff_const.mul (contDiff_coord 1)))
      ((contDiff_const.mul (contDiff_coord 0)).add (contDiff_const.mul (contDiff_coord 1)))
  let Φ₀ : E2 → E2 := fun y => mkE2 (1 - y 0 ^ 2 - y 1 ^ 2) (y 1)
  let Ψ₀ : E2 → E2 := fun z => mkE2 (Real.sqrt (1 - z 0 - z 1 ^ 2)) (z 1)
  let Φ : E2 → E2 := fun x => Φ₀ (rot x)
  let Ψ : E2 → E2 := fun z => rotInv (Ψ₀ z)
  have hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ := by
    have hΦ₀ : ContDiff ℝ (⊤ : ℕ∞) Φ₀ :=
      contDiff_mkE2
        ((contDiff_const.sub ((contDiff_coord 0).pow 2)).sub ((contDiff_coord 1).pow 2))
        (contDiff_coord 1)
    exact hΦ₀.comp hrot_smooth
  let r : ℝ := 1 / 2
  let W : Set E2 := {x : E2 | 0 < (rot x) 0} ∩ Φ ⁻¹' Metric.ball (0 : E2) r
  refine ⟨W, r, Φ, Ψ, ?_, ?_, by norm_num, hΦ_smooth.contDiffOn, ?_, ?_, ?_, ?_, ?_⟩
  · exact (isOpen_lt continuous_const ((contDiff_coord 0 (n := 0)).continuous.comp hrot_smooth.continuous)).inter
      (Metric.isOpen_ball.preimage hΦ_smooth.continuous)
  · refine ⟨?_, ?_⟩
    · change 0 < p 0 * p 0 + p 1 * p 1
      linarith [hp_sq]
    · have hΦp : Φ p = 0 := by
        ext i; fin_cases i
        · change 1 - (p 0 * p 0 + p 1 * p 1) ^ 2 - (-p 1 * p 0 + p 0 * p 1) ^ 2 = 0
          nlinarith [hp_sq]
        · change -p 1 * p 0 + p 0 * p 1 = 0
          ring
      simp [hΦp, r]
  · have hΨ₀ : ContDiffOn ℝ (⊤ : ℕ∞) Ψ₀ (Metric.ball (0 : E2) r) := by
      have harg : ContDiff ℝ (⊤ : ℕ∞) (fun z : E2 => 1 - z 0 - z 1 ^ 2) :=
        (contDiff_const.sub (contDiff_coord 0)).sub ((contDiff_coord 1).pow 2)
      have hpos : ∀ z ∈ Metric.ball (0 : E2) r, 1 - z 0 - z 1 ^ 2 ≠ 0 := by
        intro z hz
        rw [Metric.mem_ball, dist_zero_right] at hz
        have hsq := norm_sq_e2 z
        have hz2 : z 0 ^ 2 + z 1 ^ 2 < 1 / 4 := by dsimp [r] at hz; nlinarith [norm_nonneg z]
        have hz0 : |z 0| < 1 / 2 := by
          have : z 0 ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_nonneg (z 1)]
          exact abs_lt_of_sq_lt_sq this (by norm_num)
        rw [abs_lt] at hz0
        nlinarith [sq_nonneg (z 1)]
      have hsqrt : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : E2 => Real.sqrt (1 - z 0 - z 1 ^ 2))
          (Metric.ball (0 : E2) r) := fun z hz =>
        ((harg.contDiffAt.sqrt (hpos z hz)).contDiffWithinAt)
      exact contDiffOn_mkE2 hsqrt (contDiff_coord 1).contDiffOn
    exact hinv_smooth.comp_contDiffOn hΨ₀
  · intro x hx
    refine ⟨hx.2, ?_⟩
    have hy0 : 0 < (rot x) 0 := hx.1
    have hΨΦ : Ψ₀ (Φ₀ (rot x)) = rot x := by
      ext i; fin_cases i
      · change Real.sqrt (1 - (1 - (rot x) 0 ^ 2 - (rot x) 1 ^ 2) - (rot x) 1 ^ 2) = (rot x) 0
        have : 1 - (1 - (rot x) 0 ^ 2 - (rot x) 1 ^ 2) - (rot x) 1 ^ 2 = (rot x) 0 ^ 2 := by ring
        rw [this, Real.sqrt_sq hy0.le]
      · simp [Ψ₀, Φ₀, mkE2_apply_one]
    simp only [Ψ, Φ, hΨΦ, hrot_inv]
  · intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hsq := norm_sq_e2 z
    have hz2 : z 0 ^ 2 + z 1 ^ 2 < 1 / 4 := by dsimp [r] at hz; nlinarith [norm_nonneg z]
    have hz0 : z 0 < 1 / 2 := by
      have : z 0 ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_nonneg (z 1)]
      exact (abs_lt.mp (abs_lt_of_sq_lt_sq this (by norm_num))).2
    have harg : 0 < 1 - z 0 - z 1 ^ 2 := by nlinarith [sq_nonneg (z 1)]
    have hΦΨ : Φ (Ψ z) = z := by
      simp only [Φ, Ψ, hinv_rot]
      ext i; fin_cases i
      · change 1 - Real.sqrt (1 - z 0 - z 1 ^ 2) ^ 2 - z 1 ^ 2 = z 0
        rw [Real.sq_sqrt harg.le]; ring
      · simp [Φ₀, Ψ₀, mkE2_apply_one]
    refine ⟨⟨?_, ?_⟩, hΦΨ⟩
    · change 0 < (rot (Ψ z)) 0
      simp only [Ψ, hinv_rot, Ψ₀, mkE2_apply_zero]
      exact Real.sqrt_pos.mpr harg
    · rw [Set.mem_preimage, hΦΨ, Metric.mem_ball, dist_zero_right]
      exact hz
  · intro x _hx
    rw [unitDisk, Metric.mem_ball, dist_zero_right]
    change ‖x‖ < 1 ↔ 0 < 1 - (rot x) 0 ^ 2 - (rot x) 1 ^ 2
    have h1 : 1 - (rot x) 0 ^ 2 - (rot x) 1 ^ 2 = 1 - ‖x‖ ^ 2 := by
      linarith [norm_sq_e2 (rot x), hrot_norm x]
    rw [h1]
    exact ⟨fun hlt => by nlinarith [norm_nonneg x], fun hpos => by nlinarith [norm_nonneg x]⟩
  · intro x _hx
    rw [unitDisk, frontier_ball (0 : E2) (by norm_num : (1 : ℝ) ≠ 0),
      Metric.mem_sphere, dist_zero_right]
    change ‖x‖ = 1 ↔ 1 - (rot x) 0 ^ 2 - (rot x) 1 ^ 2 = 0
    have h1 : 1 - (rot x) 0 ^ 2 - (rot x) 1 ^ 2 = 1 - ‖x‖ ^ 2 := by
      linarith [norm_sq_e2 (rot x), hrot_norm x]
    rw [h1]
    exact ⟨fun heq => by nlinarith, fun heq => by nlinarith [norm_nonneg x]⟩

/-! ### Section 2: Entire even Bessel kernels J_0, J_1 and the first zero mu in (3, 4) -/

private noncomputable def c0 (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k / (4 ^ k * ((k.factorial : ℝ) ^ 2))

private noncomputable def c1 (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k / (4 ^ k * ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)))

private noncomputable def c1d (k : ℕ) : ℝ :=
  ((k + 1 : ℕ) : ℝ) * c1 (k + 1)

private lemma abs_c0_le (k : ℕ) : |c0 k| ≤ 1 / (k.factorial : ℝ) := by
  simp only [c0, abs_div, abs_pow, abs_neg, abs_one, one_pow]
  have hf : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  rw [abs_of_pos (by positivity)]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hsq : (k.factorial : ℝ) ≤ (k.factorial : ℝ) ^ 2 := by nlinarith
  nlinarith

private lemma abs_c1_le (k : ℕ) : |c1 k| ≤ 1 / (k.factorial : ℝ) := by
  simp only [c1, abs_div, abs_pow, abs_neg, abs_one, one_pow]
  have hf : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
  have hf0 : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  rw [abs_of_pos (by positivity)]
  refine one_div_le_one_div_of_le hf0 ?_
  calc (k.factorial : ℝ) = 1 * ((k.factorial : ℝ) * 1) := by ring
    _ ≤ 4 ^ k * ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) :=
        mul_le_mul h4 (mul_le_mul_of_nonneg_left hf hf0.le) (by positivity) (by positivity)

private lemma abs_c1d_le (k : ℕ) : |c1d k| ≤ 1 / (k.factorial : ℝ) := by
  simp only [c1d, abs_mul, Nat.abs_cast]
  have h := abs_c1_le (k + 1)
  have hpos : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc ((k + 1 : ℕ) : ℝ) * |c1 (k + 1)|
      ≤ ((k + 1 : ℕ) : ℝ) * (1 / ((k + 1).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left h hpos
    _ = 1 / (k.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp

private lemma entire_of_coeff_bound (a : ℕ → ℝ)
    (ha : ∀ k, |a k| ≤ 1 / (k.factorial : ℝ)) :
    Differentiable ℂ (fun z : ℂ => ∑' k : ℕ, (a k : ℂ) * z ^ k) ∧
    (∀ q : ℝ, Summable (fun k : ℕ => a k * q ^ k)) ∧
    (∀ q : ℝ, HasDerivAt (fun x : ℝ => ∑' k : ℕ, a k * x ^ k)
      (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * a (k + 1) * q ^ k) q) := by
  have hmaj : ∀ R : ℝ, 0 ≤ R → Summable (fun k : ℕ => R ^ k / (k.factorial : ℝ)) :=
    fun R _ => Real.summable_pow_div_factorial R
  have hmaj' : ∀ R : ℝ, 0 ≤ R →
      Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * |a (k + 1)| * R ^ k) := by
    intro R hR
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hmaj R hR)
    have h1 := ha (k + 1)
    have h2 : ((k + 1 : ℕ) : ℝ) * |a (k + 1)| ≤ 1 / (k.factorial : ℝ) := by
      calc ((k + 1 : ℕ) : ℝ) * |a (k + 1)|
          ≤ ((k + 1 : ℕ) : ℝ) * (1 / ((k + 1).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ = 1 / (k.factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
            have : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp
    calc ((k + 1 : ℕ) : ℝ) * |a (k + 1)| * R ^ k
        ≤ (1 / (k.factorial : ℝ)) * R ^ k :=
          mul_le_mul_of_nonneg_right h2 (pow_nonneg hR k)
      _ = R ^ k / (k.factorial : ℝ) := by ring
  have hsumC : ∀ z : ℂ, Summable (fun k : ℕ => (a k : ℂ) * z ^ k) := by
    intro z
    refine Summable.of_norm_bounded (hmaj ‖z‖ (norm_nonneg z)) fun k => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc |a k| * ‖z‖ ^ k ≤ (1 / (k.factorial : ℝ)) * ‖z‖ ^ k :=
          mul_le_mul_of_nonneg_right (ha k) (pow_nonneg (norm_nonneg z) k)
      _ = ‖z‖ ^ k / (k.factorial : ℝ) := by ring
  have hhasC : ∀ z : ℂ, HasDerivAt (fun w : ℂ => ∑' k : ℕ, (a k : ℂ) * w ^ k)
      (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * (a (k + 1) : ℂ) * z ^ k) z := by
    intro z
    let R : ℝ := ‖z‖ + 1
    have hR : 0 ≤ R := by positivity
    let fn : ℕ → ℂ → ℂ := fun k w => (a k : ℂ) * w ^ k
    let fn' : ℕ → ℂ → ℂ := fun k w =>
      Nat.rec 0 (fun m _ => ((m + 1 : ℕ) : ℂ) * (a (m + 1) : ℂ) * w ^ m) k
    let u : ℕ → ℝ := fun k =>
      Nat.rec 0 (fun m _ => ((m + 1 : ℕ) : ℝ) * |a (m + 1)| * R ^ m) k
    have hu : Summable u := by
      rw [← summable_nat_add_iff 1]
      exact hmaj' R hR
    have hfn_deriv : ∀ k (w : ℂ), w ∈ Metric.ball (0 : ℂ) R → HasDerivAt (fn k) (fn' k w) w := by
      intro k w _
      cases k with
      | zero =>
        change HasDerivAt (fun w : ℂ => (a 0 : ℂ) * w ^ 0) (0 : ℂ) w
        have h0 : (fun w : ℂ => (a 0 : ℂ) * w ^ 0) = fun _ => (a 0 : ℂ) := by ext; simp
        rw [h0]; exact hasDerivAt_const w (a 0 : ℂ)
      | succ m =>
        dsimp only [fn, fn']
        exact ((hasDerivAt_pow (m + 1) w).const_mul (a (m + 1) : ℂ)).congr_deriv
          (by push_cast; ring)
    have hfn_bound : ∀ k (w : ℂ), w ∈ Metric.ball (0 : ℂ) R → ‖fn' k w‖ ≤ u k := by
      intro k w hw
      cases k with
      | zero => simp [fn', u]
      | succ m =>
        dsimp only [fn', u]
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
        have hwR : ‖w‖ ≤ R := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hwR m) (by positivity)
    have hz_mem : z ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right]; dsimp [R]; linarith
    have hloc : TendstoUniformlyOn (fun N w => ∑ k ∈ Finset.range N, fn' k w)
        (fun w => ∑' k : ℕ, fn' k w) atTop (Metric.ball (0 : ℂ) R) :=
      tendstoUniformlyOn_tsum_nat hu hfn_bound
    have hd : HasDerivAt (fun w : ℂ => ∑' k : ℕ, fn k w) (∑' k : ℕ, fn' k z) z :=
      hasDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hloc
        (Eventually.of_forall fun N w hw => HasDerivAt.fun_sum fun k _ => hfn_deriv k w hw)
        (fun w _ => (hsumC w).hasSum.tendsto_sum_nat) hz_mem
    refine hd.congr_deriv ?_
    have hs' : Summable (fun k : ℕ => fn' k z) :=
      Summable.of_norm_bounded hu fun k => hfn_bound k z hz_mem
    rw [hs'.tsum_eq_zero_add]
    simp [fn']
  refine ⟨fun z => (hhasC z).differentiableAt, ?_, ?_⟩
  · intro q
    refine Summable.of_norm_bounded (hmaj |q| (abs_nonneg q)) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |a k| * |q| ^ k ≤ (1 / (k.factorial : ℝ)) * |q| ^ k :=
          mul_le_mul_of_nonneg_right (ha k) (pow_nonneg (abs_nonneg q) k)
      _ = |q| ^ k / (k.factorial : ℝ) := by ring
  · intro q
    have hcomp : HasDerivAt (fun x : ℝ => ∑' k : ℕ, (a k : ℂ) * (x : ℂ) ^ k)
        (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * (a (k + 1) : ℂ) * (q : ℂ) ^ k) q := by
      simpa using (hhasC (q : ℂ)).comp_ofReal
    have hre0 := (Complex.reCLM.hasFDerivAt.comp q hcomp.hasFDerivAt).hasDerivAt
    have hre : HasDerivAt (fun x : ℝ => (∑' k : ℕ, (a k : ℂ) * (x : ℂ) ^ k).re)
        (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * (a (k + 1) : ℂ) * (q : ℂ) ^ k).re q :=
      hre0.congr_deriv (by simp)
    have hfun : (fun x : ℝ => (∑' k : ℕ, (a k : ℂ) * (x : ℂ) ^ k).re) =
        fun x : ℝ => ∑' k : ℕ, a k * x ^ k := by
      ext x
      have : (∑' k : ℕ, (a k : ℂ) * (x : ℂ) ^ k) = ((∑' k : ℕ, a k * x ^ k : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]; congr 1; ext k; push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [hfun] at hre
    refine hre.congr_deriv ?_
    have hshift : (∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * (a (k + 1) : ℂ) * (q : ℂ) ^ k) =
        ((∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * a (k + 1) * q ^ k : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]; congr 1; ext k; push_cast; ring
    rw [hshift, Complex.ofReal_re]

private lemma contDiff_of_coeff_bound (a : ℕ → ℝ)
    (ha : ∀ k, |a k| ≤ 1 / (k.factorial : ℝ)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => ∑' k : ℕ, a k * x ^ k) := by
  have hC := (entire_of_coeff_bound a ha).1
  have hsmoothC : ContDiff ℂ (⊤ : ℕ∞) (fun z : ℂ => ∑' k : ℕ, (a k : ℂ) * z ^ k) :=
    hC.contDiff
  have hfun : (fun x : ℝ => ∑' k : ℕ, a k * x ^ k) =
      fun x : ℝ => (∑' k : ℕ, (a k : ℂ) * (x : ℂ) ^ k).re := by
    ext x
    have : (∑' k : ℕ, (a k : ℂ) * (x : ℂ) ^ k) = ((∑' k : ℕ, a k * x ^ k : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]; congr 1; ext k; push_cast; ring
    rw [this, Complex.ofReal_re]
  rw [hfun]
  exact Complex.reCLM.contDiff.comp
    (hsmoothC.restrict_scalars ℝ |>.comp Complex.ofRealCLM.contDiff)

private noncomputable def j0Even (q : ℝ) : ℝ := ∑' k : ℕ, c0 k * q ^ k
private noncomputable def j1Even (q : ℝ) : ℝ := ∑' k : ℕ, c1 k * q ^ k
private noncomputable def j1EvenD (q : ℝ) : ℝ := ∑' k : ℕ, c1d k * q ^ k

private lemma contDiff_j0Even : ContDiff ℝ (⊤ : ℕ∞) j0Even :=
  contDiff_of_coeff_bound c0 abs_c0_le

private lemma contDiff_j1Even : ContDiff ℝ (⊤ : ℕ∞) j1Even :=
  contDiff_of_coeff_bound c1 abs_c1_le

private lemma hasDerivAt_j0Even (q : ℝ) : HasDerivAt j0Even (-(1 / 4) * j1Even q) q := by
  have hd := (entire_of_coeff_bound c0 abs_c0_le).2.2 q
  refine hd.congr_deriv ?_
  have hterm : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * c0 (k + 1) * q ^ k = -(1 / 4) * (c1 k * q ^ k) := by
    intro k
    simp only [c0, c1, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
  simp_rw [hterm, tsum_mul_left, j1Even]

private lemma hasDerivAt_j1Even (q : ℝ) : HasDerivAt j1Even (j1EvenD q) q :=
  (entire_of_coeff_bound c1 abs_c1_le).2.2 q

private lemma j1Even_ode (q : ℝ) : j1Even q + q * j1EvenD q = j0Even q := by
  have hs1 : Summable (fun k : ℕ => c1 k * q ^ k) :=
    (entire_of_coeff_bound c1 abs_c1_le).2.1 q
  have hsd : Summable (fun k : ℕ => c1d k * q ^ k) :=
    (entire_of_coeff_bound c1d abs_c1d_le).2.1 q
  let b : ℕ → ℝ := fun k => ((k : ℕ) : ℝ) * c1 k * q ^ k
  have hsb : Summable b := by
    rw [← summable_nat_add_iff 1]
    have : (fun k : ℕ => b (k + 1)) = fun k : ℕ => q * (c1d k * q ^ k) := by
      ext k; simp only [b, c1d, pow_succ]; ring
    rw [this]
    exact hsd.mul_left q
  have hqd : q * j1EvenD q = ∑' k : ℕ, b k := by
    rw [hsb.tsum_eq_zero_add]
    simp only [b, CharP.cast_eq_zero, zero_mul, zero_add, j1EvenD, ← tsum_mul_left]
    congr 1; ext k; simp only [c1d, pow_succ]; ring
  rw [hqd, j1Even, ← hs1.tsum_add hsb, j0Even]
  congr 1; ext k
  simp only [b, c1, c0, Nat.factorial_succ, Nat.cast_mul]
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
  field_simp; push_cast; ring

private noncomputable def j0 (s : ℝ) : ℝ := j0Even (s ^ 2)
private noncomputable def j1 (s : ℝ) : ℝ := (s / 2) * j1Even (s ^ 2)

private lemma j0_zero : j0 0 = 1 := by
  simp only [j0, j0Even, sq, mul_zero]
  rw [tsum_eq_single 0]
  · simp [c0]
  · intro k hk; simp [zero_pow hk]

private lemma j1_zero : j1 0 = 0 := by simp [j1]

private lemma contDiff_j0 : ContDiff ℝ (⊤ : ℕ∞) j0 :=
  contDiff_j0Even.comp (contDiff_id.pow 2)

private lemma contDiff_j1 : ContDiff ℝ (⊤ : ℕ∞) j1 :=
  (contDiff_id.div_const 2).mul (contDiff_j1Even.comp (contDiff_id.pow 2))

private lemma hasDerivAt_j0 (s : ℝ) : HasDerivAt j0 (-j1 s) s := by
  have h := (hasDerivAt_j0Even (s ^ 2)).comp s ((hasDerivAt_id' s).pow 2)
  refine h.congr_deriv ?_
  simp only [j1]; ring

private lemma hasDerivAt_mul_j1 (s : ℝ) : HasDerivAt (fun t => t * j1 t) (s * j0 s) s := by
  have hfun : (fun t : ℝ => t * j1 t) = fun t : ℝ => (t ^ 2 / 2) * j1Even (t ^ 2) := by
    ext t; simp only [j1]; ring
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) s s := by
    refine (((hasDerivAt_id' s).pow 2).div_const 2).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => j1Even (t ^ 2)) (j1EvenD (s ^ 2) * (2 * s)) s := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := ((hasDerivAt_id' s).pow 2).congr_deriv (by simp)
    exact (hasDerivAt_j1Even (s ^ 2)).comp s hsq
  refine (h1.mul h2).congr_deriv ?_
  simp only [j0]
  linear_combination s * j1Even_ode (s ^ 2)

private lemma hasDerivAt_j1 (s : ℝ) :
    HasDerivAt j1 ((1 / 2) * j1Even (s ^ 2) + s ^ 2 * j1EvenD (s ^ 2)) s := by
  have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) s := by
    simpa using (hasDerivAt_id' s).div_const 2
  have h2 : HasDerivAt (fun t : ℝ => j1Even (t ^ 2)) (j1EvenD (s ^ 2) * (2 * s)) s := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := ((hasDerivAt_id' s).pow 2).congr_deriv (by simp)
    exact (hasDerivAt_j1Even (s ^ 2)).comp s hsq
  exact (h1.mul h2).congr_deriv (by ring)

private lemma abs_j0_le_one (s : ℝ) : |j0 s| ≤ 1 := by
  let E : ℝ → ℝ := fun t => j0 t ^ 2 + j1 t ^ 2
  have hE0 : E 0 = 1 := by simp [E, j0_zero, j1_zero]
  have hE_even : ∀ t, E (-t) = E t := by intro t; simp only [E, j0, j1]; ring
  suffices h : ∀ t : ℝ, 0 ≤ t → E t ≤ 1 by
    have hEt : E s ≤ 1 := by
      rcases le_or_gt 0 s with hs | hs
      · exact h s hs
      · rw [← hE_even s]; exact h (-s) (by linarith)
    have : j0 s ^ 2 ≤ 1 ^ 2 := by dsimp [E] at hEt; nlinarith [sq_nonneg (j1 s)]
    exact abs_le_of_sq_le_sq this (by norm_num)
  intro t ht
  have hanti : AntitoneOn E (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact ((contDiff_j0.continuous.pow 2).add (contDiff_j1.continuous.pow 2)).continuousOn
    · exact ((contDiff_j0.differentiable (by simp)).pow 2 |>.add
        ((contDiff_j1.differentiable (by simp)).pow 2)).differentiableOn
    · intro x hx
      rw [interior_Ici, Set.mem_Ioi] at hx
      have hd1 := (hasDerivAt_j0 x).pow 2
      have hd2 := (hasDerivAt_j1 x).pow 2
      have hd : HasDerivAt E (-2 * j1 x ^ 2 / x) x := by
        refine (hd1.add hd2).congr_deriv ?_
        have hode := j1Even_ode (x ^ 2)
        have hxne : x ≠ 0 := hx.ne'
        have hj1' : (1 / 2) * j1Even (x ^ 2) + x ^ 2 * j1EvenD (x ^ 2) = j0 x - j1 x / x := by
          simp only [j0, j1]; field_simp; linarith
        rw [hj1']; field_simp; ring
      rw [hd.deriv]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (j1 x)]) hx.le
  simpa [hE0] using hanti (Set.mem_Ici.mpr le_rfl) ht ht

private lemma alt_tsum_nonneg (b : ℕ → ℝ) (hb : Antitone b)
    (hs : Summable (fun k : ℕ => (-1 : ℝ) ^ k * b k)) :
    0 ≤ ∑' k : ℕ, (-1 : ℝ) ^ k * b k := by
  refine ge_of_tendsto hs.hasSum.tendsto_sum_nat ?_
  rw [eventually_atTop]
  refine ⟨0, fun n _ => ?_⟩
  have hpair : ∀ m : ℕ, 0 ≤ ∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * b k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : (-1 : ℝ) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, by ring⟩
      have h2 : (-1 : ℝ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
      rw [h1, h2]
      have hle : b (2 * m + 1) ≤ b (2 * m) := hb (Nat.le_succ _)
      linarith
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact hpair m
  · rw [Finset.sum_range_succ]
    have h1 : (-1 : ℝ) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, by ring⟩
    have hbpos : 0 ≤ b (2 * m) := by
      by_contra hneg
      push Not at hneg
      have htend := hs.tendsto_atTop_zero
      rw [Metric.tendsto_atTop] at htend
      obtain ⟨N, hN⟩ := htend (-b (2 * m) / 2) (by linarith)
      let K := max N (2 * m)
      specialize hN K (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_mul, abs_pow, abs_neg, abs_one, one_pow] at hN
      have hle : b K ≤ b (2 * m) := hb (le_max_right _ _)
      rw [abs_of_neg (by linarith)] at hN
      linarith
    rw [h1, one_mul]; linarith [hpair m]

private lemma exists_mu : ∃ μ : ℝ, 3 < μ ∧ μ < 4 ∧ j1 μ = 0 := by
  have hsum : ∀ q : ℝ, Summable (fun k : ℕ => c1 k * q ^ k) :=
    (entire_of_coeff_bound c1 abs_c1_le).2.1
  let term : ℝ → ℕ → ℝ := fun q k => (q / 4) ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))
  have hc1 : ∀ q k, c1 k * q ^ k = (-1 : ℝ) ^ k * term q k := by
    intro q k; simp only [c1, term, div_pow]; ring
  have hanti : ∀ q : ℝ, 0 ≤ q → q ≤ 16 → ∀ N : ℕ, 1 ≤ N → Antitone (fun k => term q (N + k)) := by
    intro q hq0 hq16 N hN
    refine antitone_nat_of_succ_le fun k => ?_
    have hm : 1 ≤ N + k := by omega
    have hstep : term q (N + k + 1) =
        term q (N + k) * ((q / 4) / (((N + k + 1 : ℕ) : ℝ) * ((N + k + 2 : ℕ) : ℝ))) := by
      simp only [term, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      have hf1 : ((N + k).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hf2 : (((N + k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      have hf3 : (((N + k + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
      field_simp
    rw [show N + (k + 1) = N + k + 1 by omega, hstep]
    have hden : (6 : ℝ) ≤ ((N + k + 1 : ℕ) : ℝ) * ((N + k + 2 : ℕ) : ℝ) := by
      have h1 : (2 : ℝ) ≤ ((N + k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ N + k + 1 by omega)
      have h2 : (3 : ℝ) ≤ ((N + k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ N + k + 2 by omega)
      nlinarith
    have hratio : (q / 4) / (((N + k + 1 : ℕ) : ℝ) * ((N + k + 2 : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have ht0 : 0 ≤ term q (N + k) := by simp only [term]; positivity
    exact mul_le_of_le_one_right ht0 hratio
  have hj1_3 : 0 < j1 3 := by
    have hsplit := (hsum 9).sum_add_tsum_nat_add 4
    have htail : 0 ≤ ∑' k : ℕ, c1 (k + 4) * (9 : ℝ) ^ (k + 4) := by
      have hst : Summable (fun k : ℕ => (-1 : ℝ) ^ k * term 9 (4 + k)) := by
        have := (summable_nat_add_iff 4).mpr (hsum 9)
        refine this.congr fun k => ?_
        rw [hc1, show k + 4 = 4 + k by omega, pow_add]; norm_num
      have hnn := alt_tsum_nonneg _ (hanti 9 (by norm_num) (by norm_num) 4 (by omega)) hst
      convert hnn using 1; congr 1; ext k
      rw [hc1, show k + 4 = 4 + k by omega, pow_add]; norm_num
    have hhead : (0 : ℝ) < ∑ k ∈ Finset.range 4, c1 k * (9 : ℝ) ^ k := by
      simp [Finset.sum_range_succ, c1, Nat.factorial]; norm_num
    have hj9 : 0 < j1Even 9 := by rw [j1Even, ← hsplit]; linarith
    simp only [j1]; norm_num; exact hj9
  have hj1_4 : j1 4 < 0 := by
    have hsplit := (hsum 16).sum_add_tsum_nat_add 5
    have htail : ∑' k : ℕ, c1 (k + 5) * (16 : ℝ) ^ (k + 5) ≤ 0 := by
      have hst' := (summable_nat_add_iff 5).mpr (hsum 16)
      have heq : (∑' k : ℕ, c1 (k + 5) * (16 : ℝ) ^ (k + 5)) =
          -(∑' k : ℕ, (-1 : ℝ) ^ k * term 16 (5 + k)) := by
        rw [← tsum_neg]; congr 1; ext k
        rw [hc1, show k + 5 = 5 + k by omega, pow_add]; norm_num
      have hst2 : Summable (fun k : ℕ => (-1 : ℝ) ^ k * term 16 (5 + k)) := by
        refine hst'.neg.congr fun k => ?_
        rw [hc1, show k + 5 = 5 + k by omega, pow_add]; norm_num
      rw [heq]
      linarith [alt_tsum_nonneg _ (hanti 16 (by norm_num) (by norm_num) 5 (by omega)) hst2]
    have hhead : ∑ k ∈ Finset.range 5, c1 k * (16 : ℝ) ^ k < 0 := by
      simp [Finset.sum_range_succ, c1, Nat.factorial]; norm_num
    have hj16 : j1Even 16 < 0 := by rw [j1Even, ← hsplit]; linarith
    simp only [j1]; linarith
  obtain ⟨μ, hμ_mem, hμ0⟩ := intermediate_value_Ioo' (by norm_num : (3 : ℝ) ≤ 4)
    contDiff_j1.continuous.continuousOn ⟨hj1_4, hj1_3⟩
  exact ⟨μ, hμ_mem.1, hμ_mem.2, hμ0⟩

private lemma j0_ge_on_unit {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 3 / 4 ≤ j0 s := by
  have hq0 : 0 ≤ s ^ 2 := sq_nonneg s
  have hq1 : s ^ 2 ≤ 1 := by nlinarith
  let q := s ^ 2
  have hsum := (entire_of_coeff_bound c0 abs_c0_le).2.1 q
  let term : ℕ → ℝ := fun k => (q / 4) ^ k / ((k.factorial : ℝ) ^ 2)
  have hanti : Antitone (fun k => term (2 + k)) := by
    refine antitone_nat_of_succ_le fun k => ?_
    rw [show 2 + (k + 1) = 2 + k + 1 by omega]
    have hstep : term (2 + k + 1) = term (2 + k) * ((q / 4) / (((2 + k + 1 : ℕ) : ℝ) ^ 2)) := by
      simp only [term, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      have hf : ((2 + k).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hk : (((2 + k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      field_simp
    rw [hstep]
    have hden : (1 : ℝ) ≤ ((2 + k + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((2 + k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 + k + 1 by omega)
      nlinarith
    have hrat : (q / 4) / (((2 + k + 1 : ℕ) : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    exact mul_le_of_le_one_right (by simp only [term]; positivity) hrat
  have hsplit := hsum.sum_add_tsum_nat_add 2
  have hst : Summable (fun k : ℕ => (-1 : ℝ) ^ k * term (2 + k)) := by
    refine ((summable_nat_add_iff 2).mpr hsum).congr fun k => ?_
    simp only [c0, term, div_pow, show k + 2 = 2 + k by omega, pow_add]; ring
  have htail : 0 ≤ ∑' k : ℕ, c0 (k + 2) * q ^ (k + 2) := by
    convert alt_tsum_nonneg _ hanti hst using 1
    congr 1; ext k
    simp only [c0, term, div_pow, show k + 2 = 2 + k by omega, pow_add]; ring
  have hhead : ∑ k ∈ Finset.range 2, c0 k * q ^ k = 1 - q / 4 := by
    simp [Finset.sum_range_succ, c0, Nat.factorial]; ring
  change 3 / 4 ≤ j0Even q
  rw [j0Even, ← hsplit, hhead]
  linarith

private lemma j1_bounds_on_unit {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (7 / 16) * s ≤ j1 s ∧ j1 s ≤ s / 2 := by
  let q := s ^ 2
  have hq0 : 0 ≤ q := sq_nonneg s
  have hq1 : q ≤ 1 := by dsimp [q]; nlinarith
  have hsum := (entire_of_coeff_bound c1 abs_c1_le).2.1 q
  let term : ℕ → ℝ := fun k => (q / 4) ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))
  have hanti : ∀ N : ℕ, Antitone (fun k => term (N + k)) := by
    intro N
    refine antitone_nat_of_succ_le fun k => ?_
    rw [show N + (k + 1) = N + k + 1 by omega]
    have hstep : term (N + k + 1) =
        term (N + k) * ((q / 4) / (((N + k + 1 : ℕ) : ℝ) * ((N + k + 2 : ℕ) : ℝ))) := by
      simp only [term, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      have hf : ((N + k).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have h1 : (((N + k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      have h2 : (((N + k + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
      field_simp
    rw [hstep]
    have hden : (1 : ℝ) ≤ ((N + k + 1 : ℕ) : ℝ) * ((N + k + 2 : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((N + k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + k + 1 by omega)
      have h2 : (1 : ℝ) ≤ ((N + k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + k + 2 by omega)
      nlinarith
    have hrat : (q / 4) / (((N + k + 1 : ℕ) : ℝ) * ((N + k + 2 : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    exact mul_le_of_le_one_right (by simp only [term]; positivity) hrat
  have hlow : 7 / 8 ≤ j1Even q := by
    have hsplit := hsum.sum_add_tsum_nat_add 2
    have hst : Summable (fun k : ℕ => (-1 : ℝ) ^ k * term (2 + k)) := by
      refine ((summable_nat_add_iff 2).mpr hsum).congr fun k => ?_
      simp only [c1, term, div_pow, show k + 2 = 2 + k by omega, pow_add]; ring
    have htail : 0 ≤ ∑' k : ℕ, c1 (k + 2) * q ^ (k + 2) := by
      convert alt_tsum_nonneg _ (hanti 2) hst using 1
      congr 1; ext k
      simp only [c1, term, div_pow, show k + 2 = 2 + k by omega, pow_add]; ring
    have hhead : ∑ k ∈ Finset.range 2, c1 k * q ^ k = 1 - q / 8 := by
      simp [Finset.sum_range_succ, c1, Nat.factorial]; ring
    rw [j1Even, ← hsplit, hhead]; linarith
  have hhigh : j1Even q ≤ 1 := by
    have hsplit := hsum.sum_add_tsum_nat_add 1
    have hst : Summable (fun k : ℕ => (-1 : ℝ) ^ k * term (1 + k)) := by
      refine ((summable_nat_add_iff 1).mpr hsum).neg.congr fun k => ?_
      simp only [c1, term, div_pow, show k + 1 = 1 + k by omega, pow_add]; ring
    have htail : ∑' k : ℕ, c1 (k + 1) * q ^ (k + 1) ≤ 0 := by
      have heq : (∑' k : ℕ, c1 (k + 1) * q ^ (k + 1)) =
          -(∑' k : ℕ, (-1 : ℝ) ^ k * term (1 + k)) := by
        rw [← tsum_neg]; congr 1; ext k
        simp only [c1, term, div_pow, show k + 1 = 1 + k by omega, pow_add]; ring
      rw [heq]; linarith [alt_tsum_nonneg _ (hanti 1) hst]
    have hhead : ∑ k ∈ Finset.range 1, c1 k * q ^ k = 1 := by
      simp [c1, Nat.factorial]
    rw [j1Even, ← hsplit, hhead]; linarith
  change (7 / 16) * s ≤ (s / 2) * j1Even q ∧ (s / 2) * j1Even q ≤ s / 2
  constructor <;> nlinarith

/-! ### Section 3: The counterexample datum u and its harmonic extension v -/

private noncomputable def muVal : ℝ := exists_mu.choose

private lemma muVal_gt_three : 3 < muVal := exists_mu.choose_spec.1
private lemma muVal_lt_four : muVal < 4 := exists_mu.choose_spec.2.1
private lemma muVal_pos : 0 < muVal := by linarith [muVal_gt_three]
private lemma j1_muVal : j1 muVal = 0 := exists_mu.choose_spec.2.2

private noncomputable def phiFun (x : E2) : ℝ := j0Even (muVal ^ 2 * ‖x‖ ^ 2)

private lemma phiFun_eq_j0 (x : E2) : phiFun x = j0 (muVal * ‖x‖) := by
  simp only [phiFun, j0, mul_pow]

private lemma contDiff_phiFun : ContDiff ℝ (⊤ : ℕ∞) phiFun :=
  contDiff_j0Even.comp (contDiff_const.mul contDiff_norm_sq)

private noncomputable def dphiFun (i : Fin 2) (x : E2) : ℝ :=
  -(muVal ^ 2 / 2) * x i * j1Even (muVal ^ 2 * ‖x‖ ^ 2)

private lemma contDiff_dphiFun (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (dphiFun i) :=
  (contDiff_const.mul (contDiff_coord i)).mul
    (contDiff_j1Even.comp (contDiff_const.mul contDiff_norm_sq))

private lemma dphiFun_eq_j1 (i : Fin 2) {x : E2} (hx : x ≠ 0) :
    dphiFun i x = -muVal * j1 (muVal * ‖x‖) * (x i / ‖x‖) := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp only [dphiFun, j1, mul_pow]
  field_simp

private lemma fderiv_phiFun_single (x : E2) (i : Fin 2) :
    fderiv ℝ phiFun x (EuclideanSpace.single i (1 : ℝ)) = dphiFun i x := by
  rw [fderiv_single_eq_deriv (contDiff_phiFun.differentiable (by simp) x) i]
  have hd : HasDerivAt (fun t : ℝ => phiFun (x + t • (EuclideanSpace.single i (1 : ℝ) : E2)))
      (dphiFun i x) 0 := by
    have hq := (hasDerivAt_norm_sq_dir x i).const_mul (muVal ^ 2)
    have hc := (hasDerivAt_j0Even (muVal ^ 2 * ‖x + (0 : ℝ) • (EuclideanSpace.single i (1 : ℝ) : E2)‖ ^ 2)).comp 0 hq
    refine hc.congr_deriv ?_
    simp only [zero_smul, add_zero, dphiFun]; ring
  exact hd.deriv

private lemma laplacian_phiFun (x : E2) :
    fderiv ℝ (dphiFun 0) x (EuclideanSpace.single 0 (1 : ℝ)) +
      fderiv ℝ (dphiFun 1) x (EuclideanSpace.single 1 (1 : ℝ)) = -muVal ^ 2 * phiFun x := by
  have hdi : ∀ i : Fin 2,
      fderiv ℝ (dphiFun i) x (EuclideanSpace.single i (1 : ℝ)) =
        -(muVal ^ 2 / 2) * j1Even (muVal ^ 2 * ‖x‖ ^ 2) -
          muVal ^ 4 * x i ^ 2 * j1EvenD (muVal ^ 2 * ‖x‖ ^ 2) := by
    intro i
    rw [fderiv_single_eq_deriv ((contDiff_dphiFun i).differentiable (by simp) x) i]
    have h1 : HasDerivAt
        (fun t : ℝ => -(muVal ^ 2 / 2) * (x + t • (EuclideanSpace.single i (1 : ℝ) : E2)) i)
        (-(muVal ^ 2 / 2)) 0 := by
      simpa using (hasDerivAt_coord_add x i i).const_mul (-(muVal ^ 2 / 2))
    have h2 : HasDerivAt
        (fun t : ℝ => j1Even (muVal ^ 2 * ‖x + t • (EuclideanSpace.single i (1 : ℝ) : E2)‖ ^ 2))
        (j1EvenD (muVal ^ 2 * ‖x‖ ^ 2) * (muVal ^ 2 * (2 * x i))) 0 := by
      have hq := (hasDerivAt_norm_sq_dir x i).const_mul (muVal ^ 2)
      have hj : HasDerivAt j1Even (j1EvenD (muVal ^ 2 * ‖x‖ ^ 2))
          (muVal ^ 2 * ‖x + (0 : ℝ) • (EuclideanSpace.single i (1 : ℝ) : E2)‖ ^ 2) := by
        simpa using hasDerivAt_j1Even (muVal ^ 2 * ‖x‖ ^ 2)
      exact hj.comp 0 hq
    have hmul := h1.mul h2
    have hprod : HasDerivAt
        (fun t : ℝ => dphiFun i (x + t • (EuclideanSpace.single i (1 : ℝ) : E2)))
        (-(muVal ^ 2 / 2) * j1Even (muVal ^ 2 * ‖x‖ ^ 2) -
          muVal ^ 4 * x i ^ 2 * j1EvenD (muVal ^ 2 * ‖x‖ ^ 2)) 0 := by
      have hfun : (fun t : ℝ => dphiFun i (x + t • (EuclideanSpace.single i (1 : ℝ) : E2))) =
          fun t : ℝ => (-(muVal ^ 2 / 2) * (x + t • (EuclideanSpace.single i (1 : ℝ) : E2)) i) *
            j1Even (muVal ^ 2 * ‖x + t • (EuclideanSpace.single i (1 : ℝ) : E2)‖ ^ 2) := rfl
      rw [hfun]
      exact hmul.congr_deriv (by simp only [zero_smul, add_zero]; ring)
    exact hprod.deriv
  rw [hdi 0, hdi 1]
  have hnsq := norm_sq_e2 x
  have hode := j1Even_ode (muVal ^ 2 * ‖x‖ ^ 2)
  simp only [phiFun]
  linear_combination -muVal ^ 2 * hode + muVal ^ 4 * j1EvenD (muVal ^ 2 * ‖x‖ ^ 2) * hnsq

private lemma integral_phiFun_zero : ∫ x in unitDisk, phiFun x = 0 := by
  have h1 : ∫ x in unitDisk, phiFun x = ∫ x in Metric.ball (0 : E2) 1, j0 (muVal * ‖x‖) := by
    simp only [unitDisk, phiFun_eq_j0]
  rw [h1, integral_radial_ball (fun r => j0 (muVal * r))]
  let F : ℝ → ℝ := fun r => (r * j1 (muVal * r)) / muVal
  have hF : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (r * j0 (muVal * r)) r := by
    intro r _
    have hscale : F = fun t => ((muVal * t) * j1 (muVal * t)) / muVal ^ 2 := by
      ext t; simp only [F]
      have hm : muVal ≠ 0 := muVal_pos.ne'
      field_simp
    rw [hscale]
    have hc := (hasDerivAt_mul_j1 (muVal * r)).comp r ((hasDerivAt_id' r).const_mul muVal)
    refine (hc.div_const (muVal ^ 2)).congr_deriv ?_
    have hm : muVal ≠ 0 := muVal_pos.ne'
    field_simp
  have hint : IntervalIntegrable (fun r => r * j0 (muVal * r)) volume 0 1 :=
    (continuous_id.mul (contDiff_j0.continuous.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp [F, j1_muVal]

private noncomputable def uFun (x : E2) : ℝ := 1 - (1 / 2) * phiFun x

private lemma uFun_ge_half (x : E2) : 1 / 2 ≤ uFun x := by
  have h : |phiFun x| ≤ 1 := by rw [phiFun_eq_j0]; exact abs_j0_le_one _
  have hle : phiFun x ≤ 1 := (abs_le.mp h).2
  simp only [uFun]; linarith

private lemma uFun_le (x : E2) : |uFun x| ≤ 3 / 2 := by
  have h : |phiFun x| ≤ 1 := by rw [phiFun_eq_j0]; exact abs_j0_le_one _
  rw [abs_le] at h ⊢
  simp only [uFun]; constructor <;> linarith

private lemma volume_unitDisk_pos : 0 < volume.real unitDisk ∧ volume unitDisk < ⊤ := by
  have hfin : volume unitDisk < ⊤ := Metric.isBounded_ball.measure_lt_top
  have hpos : 0 < volume unitDisk :=
    Metric.measure_ball_pos volume (0 : E2) (by norm_num : (0 : ℝ) < 1)
  exact ⟨ENNReal.toReal_pos hpos.ne' hfin.ne, hfin⟩

private lemma meanValue_uFun : meanValue unitDisk uFun = 1 := by
  have hvol := volume_unitDisk_pos
  have : IsFiniteMeasure (volume.restrict unitDisk) := ⟨by simp [hvol.2]⟩
  have hint_phi : IntegrableOn phiFun unitDisk volume := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      contDiff_phiFun.continuous.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, phiFun_eq_j0]; exact abs_j0_le_one _
  simp only [meanValue, uFun]
  rw [integral_sub (integrable_const (1 : ℝ)) (hint_phi.const_mul (1 / 2)),
    setIntegral_const, smul_eq_mul, mul_one, integral_const_mul, integral_phiFun_zero,
    mul_zero, sub_zero, inv_mul_cancel₀ hvol.1.ne']

private lemma lintegral_inv_norm_ball_two :
    ∫⁻ z in Metric.ball (0 : E2) 2, ENNReal.ofReal (‖z‖⁻¹) < ⊤ := by
  let F : E2 → ℝ≥0∞ := Set.indicator (Metric.ball (0 : E2) 2)
    (fun z => ENNReal.ofReal (‖z‖⁻¹))
  have h1 : ∫⁻ z in Metric.ball (0 : E2) 2, ENNReal.ofReal (‖z‖⁻¹) = ∫⁻ z : E2, F z :=
    (lintegral_indicator Metric.isOpen_ball.measurableSet _).symm
  have h2 : ∫⁻ z : E2, F z = ∫⁻ p : ℝ × ℝ, F (e2MeasEquiv.symm p) :=
    (measurePreserving_e2MeasEquiv.symm.lintegral_comp_emb
      e2MeasEquiv.symm.measurableEmbedding F).symm
  have h3 := (lintegral_comp_polarCoord_symm (fun p => F (e2MeasEquiv.symm p))).symm
  rw [h1, h2, h3]
  have hle : ∫⁻ p in polarCoord.target,
      ENNReal.ofReal p.1 • F (e2MeasEquiv.symm (polarCoord.symm p)) ≤
      ∫⁻ _p in Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (-Real.pi) Real.pi, (1 : ℝ≥0∞) := by
    rw [← lintegral_indicator polarCoord.open_target.measurableSet,
      ← lintegral_indicator (isOpen_Ioo.prod isOpen_Ioo).measurableSet]
    refine lintegral_mono fun p => ?_
    by_cases hp : p ∈ polarCoord.target
    · rw [Set.indicator_of_mem hp]
      have hr : 0 < p.1 := hp.1
      have hθ : p.2 ∈ Set.Ioo (-Real.pi) Real.pi := hp.2
      have hn : ‖e2MeasEquiv.symm (polarCoord.symm p)‖ = p.1 := by
        have hsq : ‖e2MeasEquiv.symm (polarCoord.symm p)‖ ^ 2 = p.1 ^ 2 := by
          rw [e2MeasEquiv_symm_apply, norm_sq_e2]
          simp [polarCoord_symm_apply]
          linear_combination p.1 ^ 2 * Real.cos_sq_add_sin_sq p.2
        nlinarith [norm_nonneg (e2MeasEquiv.symm (polarCoord.symm p))]
      by_cases hr2 : p.1 < 2
      · have hmem : e2MeasEquiv.symm (polarCoord.symm p) ∈ Metric.ball (0 : E2) 2 := by
          rw [Metric.mem_ball, dist_zero_right]; exact hn.trans_lt hr2
        have hp2 : p ∈ Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hr, hr2⟩, hθ⟩
        rw [Set.indicator_of_mem hp2]
        dsimp only [F]
        rw [Set.indicator_of_mem hmem, hn, smul_eq_mul,
          ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one]
      · have hmem : e2MeasEquiv.symm (polarCoord.symm p) ∉ Metric.ball (0 : E2) 2 := by
          rw [Metric.mem_ball, dist_zero_right]; exact fun h => hr2 (hn.symm.trans_lt h)
        dsimp only [F]
        rw [Set.indicator_of_notMem hmem, smul_zero]; exact bot_le
    · rw [Set.indicator_of_notMem hp]; exact bot_le
  refine lt_of_le_of_lt hle ?_
  rw [setLIntegral_one]
  exact ((Metric.isBounded_Ioo 0 2).prod (Metric.isBounded_Ioo (-Real.pi) Real.pi)).measure_lt_top

private lemma uFun_memHSpaceHalf : MemHSpaceHalf unitDisk uFun := by
  have hvol := volume_unitDisk_pos
  have : IsFiniteMeasure (volume.restrict unitDisk) := ⟨by simp [hvol.2]⟩
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) uFun :=
    contDiff_const.sub (contDiff_const.mul contDiff_phiFun)
  have hcont : Continuous uFun := hsmooth.continuous
  refine ⟨?_, ?_⟩
  · exact memLp_top_of_bound hcont.aestronglyMeasurable (3 / 2)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact uFun_le x) |>.mono_exponent le_top
  · obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E2) 1).exists_bound_of_continuousOn
      (hsmooth.continuous_fderiv infty_ne_zero).continuousOn
    let L : ℝ := max M 0
    have hlip : ∀ x ∈ unitDisk, ∀ y ∈ unitDisk, |uFun x - uFun y| ≤ L * ‖x - y‖ := by
      intro x hx y hy
      have hsub := Metric.ball_subset_closedBall (x := (0 : E2)) (ε := 1)
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
        (s := Metric.closedBall (0 : E2) 1)
        (fun z _ => hsmooth.differentiable infty_ne_zero z)
        (fun z hz => (hM z hz).trans (le_max_left M 0))
        (convex_closedBall (0 : E2) 1) (hsub hy) (hsub hx)
      simpa [Real.norm_eq_abs] using hmv
    have hmeas : AEStronglyMeasurable
        (fun p : E2 × E2 => (uFun p.1 - uFun p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3)
        (volume.restrict (unitDisk ×ˢ unitDisk)) :=
      ((((hcont.comp continuous_fst).sub (hcont.comp continuous_snd)).pow 2).measurable.div
        (((continuous_fst.sub continuous_snd).norm.pow 3).measurable)).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    let K0 : ℝ≥0∞ := ∫⁻ z in Metric.ball (0 : E2) 2, ENNReal.ofReal (‖z‖⁻¹)
    have hpw : ∀ p ∈ unitDisk ×ˢ unitDisk,
        ENNReal.ofReal ‖(uFun p.1 - uFun p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3‖ ≤
          ENNReal.ofReal (L ^ 2) * ENNReal.ofReal (‖p.1 - p.2‖⁻¹) := by
      intro p hp
      have hnn : 0 ≤ (uFun p.1 - uFun p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3 := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn, ← ENNReal.ofReal_mul (sq_nonneg L)]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hxy : ‖p.1 - p.2‖ = 0
      · simp [hxy]
      · have hpos : 0 < ‖p.1 - p.2‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
        have hl := hlip p.1 hp.1 p.2 hp.2
        have hsq : (uFun p.1 - uFun p.2) ^ 2 ≤ L ^ 2 * ‖p.1 - p.2‖ ^ 2 := by
          have : |uFun p.1 - uFun p.2| ^ 2 ≤ (L * ‖p.1 - p.2‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hl 2
          rw [sq_abs] at this; linarith
        calc (uFun p.1 - uFun p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3
            ≤ (L ^ 2 * ‖p.1 - p.2‖ ^ 2) / ‖p.1 - p.2‖ ^ 3 := by gcongr
          _ = L ^ 2 * ‖p.1 - p.2‖⁻¹ := by field_simp
    have hle1 : ∫⁻ p in unitDisk ×ˢ unitDisk,
        ENNReal.ofReal ‖(uFun p.1 - uFun p.2) ^ 2 / ‖p.1 - p.2‖ ^ 3‖ ≤
        ∫⁻ p in unitDisk ×ˢ unitDisk,
          ENNReal.ofReal (L ^ 2) * ENNReal.ofReal (‖p.1 - p.2‖⁻¹) :=
      setLIntegral_mono' (Metric.isOpen_ball.prod Metric.isOpen_ball).measurableSet hpw
    refine lt_of_le_of_lt hle1 ?_
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod (fun p : E2 × E2 => ENNReal.ofReal (L ^ 2) * ENNReal.ofReal (‖p.1 - p.2‖⁻¹)) (measurable_const.mul
        ((continuous_fst.sub continuous_snd).norm.measurable.inv.ennreal_ofReal)).aemeasurable]
    have hslice : ∀ x ∈ unitDisk,
        ∫⁻ y in unitDisk, ENNReal.ofReal (L ^ 2) * ENNReal.ofReal (‖x - y‖⁻¹) ≤
          ENNReal.ofReal (L ^ 2) * K0 := by
      intro x hx
      have hm_y : Measurable (fun y : E2 => ENNReal.ofReal (‖x - y‖⁻¹)) :=
        ((continuous_const.sub continuous_id : Continuous fun y : E2 => x - y).norm.measurable.inv).ennreal_ofReal
      rw [lintegral_const_mul _ hm_y]
      gcongr
      have hsub : unitDisk ⊆ Metric.ball x 2 := by
        intro y hy
        simp only [unitDisk, Metric.mem_ball, dist_zero_right] at hx hy
        rw [Metric.mem_ball, dist_eq_norm]
        calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
          _ < 1 + 1 := add_lt_add hy hx
          _ = 2 := by norm_num
      calc ∫⁻ y in unitDisk, ENNReal.ofReal (‖x - y‖⁻¹)
          ≤ ∫⁻ y in Metric.ball x 2, ENNReal.ofReal (‖y - x‖⁻¹) := by
            have heq : ∫⁻ y in unitDisk, ENNReal.ofReal (‖x - y‖⁻¹) =
                ∫⁻ y in unitDisk, ENNReal.ofReal (‖y - x‖⁻¹) :=
              setLIntegral_congr_fun Metric.isOpen_ball.measurableSet
                fun y _ => by rw [norm_sub_rev]
            rw [heq]; exact lintegral_mono_set hsub
        _ = K0 := by
            have hmp := measurePreserving_sub_right volume x
            have himg : (fun y : E2 => y - x) ⁻¹' Metric.ball (0 : E2) 2 = Metric.ball x 2 := by
              ext y; simp [Metric.mem_ball, dist_eq_norm]
            rw [← himg]
            exact hmp.setLIntegral_comp_preimage_emb (Homeomorph.subRight x).measurableEmbedding
              (fun z : E2 => ENNReal.ofReal (‖z‖⁻¹)) (Metric.ball (0 : E2) 2)
    calc ∫⁻ x in unitDisk, ∫⁻ y in unitDisk,
          ENNReal.ofReal (L ^ 2) * ENNReal.ofReal (‖x - y‖⁻¹)
        ≤ ∫⁻ _x in unitDisk, ENNReal.ofReal (L ^ 2) * K0 :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet hslice
      _ = (ENNReal.ofReal (L ^ 2) * K0) * volume unitDisk := by rw [setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top lintegral_inv_norm_ball_two) hvol.2

/-! ### Section 4: Verification of IsHarmonicExtension for v(x, y) = -(1/2) exp(-mu y) phi(x) -/

private noncomputable def vFun (p : E2 × ℝ) : ℝ :=
  -(1 / 2) * Real.exp (-muVal * p.2) * phiFun p.1

private noncomputable def dvxFun (i : Fin 2) (p : E2 × ℝ) : ℝ :=
  -(1 / 2) * Real.exp (-muVal * p.2) * dphiFun i p.1

private noncomputable def dvyFun (p : E2 × ℝ) : ℝ :=
  (1 / 2) * muVal * Real.exp (-muVal * p.2) * phiFun p.1

private noncomputable def gvFun (p : E2 × ℝ) : E2 × ℝ :=
  (mkE2 (dvxFun 0 p) (dvxFun 1 p), dvyFun p)

private lemma contDiff_vFun : ContDiff ℝ (⊤ : ℕ∞) vFun :=
  (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd))).mul
    (contDiff_phiFun.comp contDiff_fst)

private lemma contDiff_dvxFun (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (dvxFun i) :=
  (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd))).mul
    ((contDiff_dphiFun i).comp contDiff_fst)

private lemma contDiff_dvyFun : ContDiff ℝ (⊤ : ℕ∞) dvyFun :=
  (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd))).mul
    (contDiff_phiFun.comp contDiff_fst)

private lemma fderiv_vFun_x (p : E2 × ℝ) (i : Fin 2) :
    fderiv ℝ (fun x => vFun (x, p.2)) p.1 (EuclideanSpace.single i (1 : ℝ)) = dvxFun i p := by
  have hd : HasFDerivAt (fun x => (-(1 / 2) * Real.exp (-muVal * p.2)) * phiFun x)
      ((-(1 / 2) * Real.exp (-muVal * p.2)) • fderiv ℝ phiFun p.1) p.1 :=
    (contDiff_phiFun.differentiable infty_ne_zero p.1).hasFDerivAt.const_mul _
  change fderiv ℝ (fun x => (-(1 / 2) * Real.exp (-muVal * p.2)) * phiFun x) p.1 _ = _
  rw [hd.fderiv, smul_apply, smul_eq_mul, fderiv_phiFun_single, dvxFun]

private lemma hasDerivAt_vFun_y (x : E2) (y : ℝ) :
    HasDerivAt (fun t => vFun (x, t)) (dvyFun (x, y)) y := by
  have he : HasDerivAt (fun t : ℝ => Real.exp (-muVal * t))
      (Real.exp (-muVal * y) * (-muVal)) y := by
    simpa using ((hasDerivAt_id' y).const_mul (-muVal)).exp
  refine ((he.const_mul (-(1 / 2))).mul_const (phiFun x)).congr_deriv ?_
  simp only [dvyFun]; ring

private lemma laplacian_vFun (p : E2 × ℝ) :
    fderiv ℝ (fun x => dvxFun 0 (x, p.2)) p.1 (EuclideanSpace.single 0 (1 : ℝ)) +
      fderiv ℝ (fun x => dvxFun 1 (x, p.2)) p.1 (EuclideanSpace.single 1 (1 : ℝ)) +
      deriv (fun y => dvyFun (p.1, y)) p.2 = 0 := by
  have hdx : ∀ i : Fin 2,
      fderiv ℝ (fun x => dvxFun i (x, p.2)) p.1 (EuclideanSpace.single i (1 : ℝ)) =
        -(1 / 2) * Real.exp (-muVal * p.2) *
          fderiv ℝ (dphiFun i) p.1 (EuclideanSpace.single i (1 : ℝ)) := by
    intro i
    have hd := ((contDiff_dphiFun i).differentiable infty_ne_zero p.1).hasFDerivAt.const_mul
      (-(1 / 2) * Real.exp (-muVal * p.2))
    change fderiv ℝ (fun x => (-(1 / 2) * Real.exp (-muVal * p.2)) * dphiFun i x) p.1 _ = _
    rw [hd.fderiv, smul_apply, smul_eq_mul]
  have hdy : deriv (fun y => dvyFun (p.1, y)) p.2 =
      -(1 / 2) * muVal ^ 2 * Real.exp (-muVal * p.2) * phiFun p.1 := by
    have he : HasDerivAt (fun t : ℝ => Real.exp (-muVal * t))
        (Real.exp (-muVal * p.2) * (-muVal)) p.2 := by
      simpa using ((hasDerivAt_id' p.2).const_mul (-muVal)).exp
    exact (((he.const_mul ((1 / 2) * muVal)).mul_const (phiFun p.1)).congr_deriv (by ring)).deriv
  rw [hdx 0, hdx 1, hdy]
  linear_combination -(1 / 2) * Real.exp (-muVal * p.2) * laplacian_phiFun p.1

private lemma memLp_exp_cyl :
    MemLp (fun p : E2 × ℝ => Real.exp (-muVal * p.2)) 2
      (volume.restrict (halfCylinder unitDisk)) := by
  have hvol := volume_unitDisk_pos
  have hcont : Continuous (fun p : E2 × ℝ => Real.exp (-muVal * p.2)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_snd)
  rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
  have hsq : (fun p : E2 × ℝ => Real.exp (-muVal * p.2) ^ 2) =
      fun p : E2 × ℝ => (1 : ℝ) * Real.exp (-(2 * muVal) * p.2) := by
    ext p; rw [one_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hsq]
  have hint_x : IntegrableOn (fun _ : E2 => (1 : ℝ)) unitDisk volume := by
    have : IsFiniteMeasure (volume.restrict unitDisk) := ⟨by simp [hvol.2]⟩
    exact integrable_const 1
  have hint_y : IntegrableOn (fun y : ℝ => Real.exp (-(2 * muVal) * y)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by linarith [muVal_pos]) 0
  simpa [halfCylinder, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] using
    hint_x.integrable.mul_prod hint_y.integrable

private lemma memLp_of_exp_bound {f : E2 × ℝ → ℝ} (hf : Continuous f) (C : ℝ)
    (hb : ∀ p ∈ halfCylinder unitDisk, |f p| ≤ C * Real.exp (-muVal * p.2)) :
    MemLp f 2 (volume.restrict (halfCylinder unitDisk)) := by
  refine MemLp.mono' (memLp_exp_cyl.const_mul C) hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (Metric.isOpen_ball.prod isOpen_Ioi).measurableSet] with p hp
  rw [Real.norm_eq_abs]; exact hb p hp

private lemma fderiv_slice_x_eq {ψ : E2 × ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (i : Fin 2) :
    (fun p : E2 × ℝ => fderiv ℝ (fun x => ψ (x, p.2)) p.1 (EuclideanSpace.single i (1 : ℝ))) =
      fun p : E2 × ℝ => fderiv ℝ ψ p (EuclideanSpace.single i (1 : ℝ), 0) := by
  ext ⟨x, y⟩
  have hl : HasFDerivAt (fun z : E2 => (z, y)) (ContinuousLinearMap.inl ℝ E2 ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  have hc : HasFDerivAt (fun z : E2 => ψ (z, y))
      ((fderiv ℝ ψ (x, y)).comp (ContinuousLinearMap.inl ℝ E2 ℝ)) x :=
    (hψ.differentiable infty_ne_zero (x, y)).hasFDerivAt.comp x hl
  dsimp only; rw [hc.fderiv]; rfl

private lemma deriv_slice_y_eq {ψ : E2 × ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    (fun p : E2 × ℝ => deriv (fun y => ψ (p.1, y)) p.2) =
      fun p : E2 × ℝ => fderiv ℝ ψ p (0, 1) := by
  ext ⟨x, y⟩
  have hl : HasFDerivAt (fun t : ℝ => (x, t)) (ContinuousLinearMap.inr ℝ E2 ℝ) y :=
    (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  exact (((hψ.differentiable infty_ne_zero (x, y)).hasFDerivAt.comp y hl).hasDerivAt).deriv

private lemma memLp_fderiv_test {ψ : E2 × ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcs : HasCompactSupport ψ) (v : E2 × ℝ) :
    MemLp (fun p => fderiv ℝ ψ p v) 2 (volume.restrict (halfCylinder unitDisk)) ∧
    IntegrableOn (fun p => fderiv ℝ ψ p v) (halfCylinder unitDisk) volume := by
  have hc : Continuous (fun p => fderiv ℝ ψ p v) :=
    (hψ.continuous_fderiv infty_ne_zero).clm_apply continuous_const
  have hcs' : HasCompactSupport (fun p => fderiv ℝ ψ p v) :=
    (hcs.fderiv ℝ).comp_left (g := fun L : E2 × ℝ →L[ℝ] ℝ => L v) (zero_apply v)
  exact ⟨(hc.memLp_of_hasCompactSupport (p := 2) hcs' (μ := volume)).restrict _,
    (hc.integrable_of_hasCompactSupport hcs').integrableOn⟩

private lemma smoothTest_ibp_y {f df : E2 × ℝ → ℝ} (hf : Continuous f) (hdf : Continuous df)
    (hderiv : ∀ x y, HasDerivAt (fun t => f (x, t)) (df (x, y)) y)
    {φ : E2 × ℝ → ℝ} (hφ : IsSmoothTestOn (unitDisk ×ˢ Set.univ) φ) :
    ∫ p in halfCylinder unitDisk,
      (f p * deriv (fun y => φ (p.1, y)) p.2 + df p * φ p) =
      - ∫ x in unitDisk, f (x, 0) * φ (x, 0) := by
  obtain ⟨R, hR⟩ := hφ.2.1.isBounded.subset_ball (0 : E2 × ℝ)
  let M : ℝ := max R 1
  have hφ_zero : ∀ x y, M ≤ y → φ (x, y) = 0 := by
    intro x y hy
    by_contra hne
    have hmem : (x, y) ∈ Metric.ball (0 : E2 × ℝ) R :=
      hR (subset_tsupport φ (Function.mem_support.mpr hne))
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at hmem
    have hyR : |y| < R := lt_of_le_of_lt (le_max_right _ _) hmem
    have : y < M := (le_abs_self y).trans_lt (hyR.trans_le (le_max_left R 1))
    linarith
  have hdφ_cont : Continuous (fun p : E2 × ℝ => deriv (fun y => φ (p.1, y)) p.2) := by
    rw [deriv_slice_y_eq hφ.1]
    exact (hφ.1.continuous_fderiv infty_ne_zero).clm_apply continuous_const
  have hdφ_cs : HasCompactSupport (fun p : E2 × ℝ => deriv (fun y => φ (p.1, y)) p.2) := by
    rw [deriv_slice_y_eq hφ.1]
    exact (hφ.2.1.fderiv ℝ).comp_left (g := fun L : E2 × ℝ →L[ℝ] ℝ => L _) (zero_apply _)
  have hdφ_zero : ∀ x y, M + 1 ≤ y → deriv (fun t => φ (x, t)) y = 0 := by
    intro x y hy
    have hev : (fun t => φ (x, t)) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [lt_mem_nhds (show M < y by linarith)] with t ht using hφ_zero x t ht.le
    simpa using hev.deriv_eq
  let g : E2 × ℝ → ℝ := fun p => f p * deriv (fun y => φ (p.1, y)) p.2 + df p * φ p
  have hg_cont : Continuous g := (hf.mul hdφ_cont).add (hdf.mul hφ.1.continuous)
  have hg_cs : HasCompactSupport g := (hdφ_cs.mul_left).add (hφ.2.1.mul_left)
  have hg_int : IntegrableOn g (halfCylinder unitDisk) volume :=
    (hg_cont.integrable_of_hasCompactSupport hg_cs).integrableOn
  rw [halfCylinder, Measure.volume_eq_prod, setIntegral_prod _ hg_int]
  have hslice : ∀ x ∈ unitDisk,
      ∫ y in Set.Ioi (0 : ℝ), g (x, y) = -(f (x, 0) * φ (x, 0)) := by
    intro x _
    have heq : ∫ y in Set.Ioi (0 : ℝ), g (x, y) = ∫ y in (0 : ℝ)..(M + 1), g (x, y) := by
      rw [intervalIntegral.integral_of_le (by positivity)]
      refine setIntegral_eq_sub measurableSet_Ioc measurableSet_Ioi Set.Ioc_subset_Ioi_self
        fun y hy hys => ?_
      have hge : M + 1 ≤ y := by
        by_contra hlt; exact hys ⟨hy, (lt_of_not_ge hlt).le⟩
      simp [g, hφ_zero x y (by linarith), hdφ_zero x y hge]
    rw [heq]
    have hftc : ∀ y ∈ Set.uIcc (0 : ℝ) (M + 1),
        HasDerivAt (fun t => f (x, t) * φ (x, t)) (g (x, y)) y := by
      intro y _
      have hd1 := hderiv x y
      have hd2 : HasDerivAt (fun t => φ (x, t)) (deriv (fun t => φ (x, t)) y) y :=
        ((hφ.1.comp ((contDiff_const (c := x)).prodMk contDiff_id)).differentiable infty_ne_zero y).hasDerivAt
      exact (hd1.mul hd2).congr_deriv (by simp only [g]; ring)
    have hint_iv : IntervalIntegrable (fun y => g (x, y)) volume 0 (M + 1) :=
      (hg_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint_iv,
      hφ_zero x (M + 1) (by linarith), mul_zero, zero_sub]
  have hmeas_d : MeasurableSet unitDisk := Metric.isOpen_ball.measurableSet
  rw [setIntegral_congr_fun hmeas_d hslice]
  exact integral_neg (fun x => f (x, 0) * φ (x, 0))

private lemma smoothTest_ibp_x {f df : E2 × ℝ → ℝ} (i : Fin 2)
    (hf : Continuous f) (hdf : Continuous df)
    (hf_diff : ∀ p : E2 × ℝ, DifferentiableAt ℝ (fun x => f (x, p.2)) p.1)
    (hderiv : ∀ p : E2 × ℝ, fderiv ℝ (fun x => f (x, p.2)) p.1 (EuclideanSpace.single i (1 : ℝ)) = df p)
    {φ : E2 × ℝ → ℝ} (hφ : IsSmoothTestOn (unitDisk ×ˢ Set.univ) φ) :
    ∫ p in halfCylinder unitDisk,
      (f p * fderiv ℝ (fun x => φ (x, p.2)) p.1 (EuclideanSpace.single i (1 : ℝ)) + df p * φ p) = 0 := by
  have hdφ_cont : Continuous (fun p : E2 × ℝ =>
      fderiv ℝ (fun x => φ (x, p.2)) p.1 (EuclideanSpace.single i (1 : ℝ))) := by
    rw [fderiv_slice_x_eq hφ.1 i]
    exact (hφ.1.continuous_fderiv infty_ne_zero).clm_apply continuous_const
  have hdφ_cs : HasCompactSupport (fun p : E2 × ℝ =>
      fderiv ℝ (fun x => φ (x, p.2)) p.1 (EuclideanSpace.single i (1 : ℝ))) := by
    rw [fderiv_slice_x_eq hφ.1 i]
    exact (hφ.2.1.fderiv ℝ).comp_left (g := fun L : E2 × ℝ →L[ℝ] ℝ => L _) (zero_apply _)
  let g : E2 × ℝ → ℝ := fun p =>
    f p * fderiv ℝ (fun x => φ (x, p.2)) p.1 (EuclideanSpace.single i (1 : ℝ)) + df p * φ p
  have hg_zero_outside : ∀ p : E2 × ℝ, p ∉ tsupport φ → g p = 0 := by
    intro p hp
    have h0 : φ p = 0 := image_eq_zero_of_notMem_tsupport hp
    have hd0 : fderiv ℝ (fun x => φ (x, p.2)) p.1 (EuclideanSpace.single i (1 : ℝ)) = 0 := by
      have hev : (fun x => φ (x, p.2)) =ᶠ[𝓝 p.1] fun _ => 0 := by
        have hpre : IsOpen ((fun x : E2 => (x, p.2)) ⁻¹' (tsupport φ)ᶜ) :=
          (isClosed_tsupport φ).isOpen_compl.preimage (continuous_id.prodMk continuous_const)
        filter_upwards [hpre.mem_nhds hp] with x hx using image_eq_zero_of_notMem_tsupport hx
      rw [hev.fderiv_eq]; simp
    simp [g, h0, hd0]
  have hg_cont : Continuous g := (hf.mul hdφ_cont).add (hdf.mul hφ.1.continuous)
  have hg_cs : HasCompactSupport g := (hdφ_cs.mul_left).add (hφ.2.1.mul_left)
  have hg_int : IntegrableOn g (halfCylinder unitDisk) volume :=
    (hg_cont.integrable_of_hasCompactSupport hg_cs).integrableOn
  rw [halfCylinder, Measure.volume_eq_prod, ← setIntegral_prod_swap,
    setIntegral_prod (fun z : ℝ × E2 => g z.swap) hg_int.swap]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
  have hg_slice_eq : ∫ x in unitDisk, g (x, y) = ∫ x : E2, g (x, y) := by
    rw [← setIntegral_univ (μ := volume) (f := fun x : E2 => g (x, y))]
    exact (setIntegral_eq_sub Metric.isOpen_ball.measurableSet MeasurableSet.univ
      (Set.subset_univ _) fun x _ hx => hg_zero_outside (x, y) fun hts => hx (hφ.2.2 hts).1).symm
  change ∫ x in unitDisk, g (x, y) = 0
  rw [hg_slice_eq, ← measurePreserving_e2MeasEquiv.symm.integral_comp
    e2MeasEquiv.symm.measurableEmbedding (fun x => g (x, y))]
  have hprod_int : Integrable (fun q : ℝ × ℝ => g (e2MeasEquiv.symm q, y)) volume := by
    have hcont2 : Continuous (fun q : ℝ × ℝ => g (e2MeasEquiv.symm q, y)) :=
      hg_cont.comp ((contDiff_mkE2 (n := 0) contDiff_fst contDiff_snd).continuous.prodMk continuous_const)
    refine hcont2.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        ((isCompact_Icc (a := (-2 : ℝ)) (b := 2)).prod (isCompact_Icc (a := (-2 : ℝ)) (b := 2)))
        fun q hq => ?_)
    rw [Function.mem_support] at hq
    have hts : (e2MeasEquiv.symm q, y) ∈ tsupport φ := by
      by_contra h; exact hq (hg_zero_outside _ h)
    have hdisk : ‖e2MeasEquiv.symm q‖ < 1 := by
      simpa [unitDisk, Metric.mem_ball, dist_zero_right] using (hφ.2.2 hts).1
    have hsq : q.1 ^ 2 + q.2 ^ 2 < 1 := by
      have hns := norm_sq_e2 (e2MeasEquiv.symm q)
      rw [e2MeasEquiv_symm_apply] at hns hdisk
      simp only [mkE2_apply_zero, mkE2_apply_one] at hns
      nlinarith [norm_nonneg (mkE2 q.1 q.2)]
    exact ⟨abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg q.2]) (by norm_num)),
      abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg q.1]) (by norm_num))⟩
  have h1d : ∀ (mkPt : ℝ → E2),
      (∀ t, mkPt t = mkPt 0 + t • (EuclideanSpace.single i (1 : ℝ) : E2)) →
      (∀ t, 2 ≤ |t| → (mkPt t, y) ∉ tsupport φ) →
      ∫ t : ℝ, g (mkPt t, y) = 0 := by
    intro mkPt hmk hout
    have hsupp_line : ∫ t : ℝ, g (mkPt t, y) = ∫ t in (-2 : ℝ)..2, g (mkPt t, y) := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      rw [← setIntegral_univ]
      refine setIntegral_eq_sub measurableSet_Ioc MeasurableSet.univ (Set.subset_univ _)
        fun t _ ht => hg_zero_outside _ (hout t ?_)
      by_contra hlt
      have hlt' : |t| < 2 := lt_of_not_ge hlt
      rw [abs_lt] at hlt'
      exact ht ⟨hlt'.1, hlt'.2.le⟩
    rw [hsupp_line]
    have hmk_cont : Continuous mkPt := by
      rw [funext hmk]; exact continuous_const.add (continuous_id.smul continuous_const)
    have hftc : ∀ t ∈ Set.uIcc (-2 : ℝ) 2,
        HasDerivAt (fun s => f (mkPt s, y) * φ (mkPt s, y)) (g (mkPt t, y)) t := by
      intro t _
      have hln : HasDerivAt mkPt (EuclideanSpace.single i (1 : ℝ) : E2) t := by
        rw [funext hmk]
        simpa using ((hasDerivAt_id' t).smul_const
          (EuclideanSpace.single i (1 : ℝ) : E2)).const_add (mkPt 0)
      have hd1 : HasDerivAt (fun s => f (mkPt s, y)) (df (mkPt t, y)) t :=
        ((hf_diff (mkPt t, y)).hasFDerivAt.comp_hasDerivAt t hln).congr_deriv (hderiv (mkPt t, y))
      have hφx : DifferentiableAt ℝ (fun x => φ (x, y)) (mkPt t) :=
        (hφ.1.comp (contDiff_id.prodMk (contDiff_const (c := y)))).differentiable infty_ne_zero (mkPt t)
      have hd2 : HasDerivAt (fun s => φ (mkPt s, y))
          (fderiv ℝ (fun x => φ (x, y)) (mkPt t) (EuclideanSpace.single i (1 : ℝ))) t :=
        hφx.hasFDerivAt.comp_hasDerivAt t hln
      exact (hd1.mul hd2).congr_deriv (by simp only [g]; ring)
    have hint_l : IntervalIntegrable (fun t => g (mkPt t, y)) volume (-2) 2 :=
      (hg_cont.comp (hmk_cont.prodMk continuous_const)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint_l,
      image_eq_zero_of_notMem_tsupport (hout 2 (by norm_num)),
      image_eq_zero_of_notMem_tsupport (hout (-2) (by norm_num)), mul_zero, mul_zero, sub_self]
  fin_cases i
  · rw [Measure.volume_eq_prod, integral_prod_symm _ hprod_int]
    refine integral_eq_zero_of_ae (ae_of_all _ fun s => ?_)
    refine h1d (fun t => mkE2 t s)
      (fun t => by ext j; fin_cases j <;> simp [mkE2]) fun t ht hts => ?_
    have hdisk : ‖mkE2 t s‖ < 1 := by
      simpa [unitDisk, Metric.mem_ball, dist_zero_right] using (hφ.2.2 hts).1
    have hsq := norm_sq_e2 (mkE2 t s)
    simp only [mkE2_apply_zero, mkE2_apply_one] at hsq
    nlinarith [sq_abs t, abs_nonneg t, sq_nonneg s, norm_nonneg (mkE2 t s)]
  · rw [Measure.volume_eq_prod, integral_prod _ hprod_int]
    refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
    refine h1d (fun s => mkE2 t s)
      (fun s => by ext j; fin_cases j <;> simp [mkE2]) fun s hs hts => ?_
    have hdisk : ‖mkE2 t s‖ < 1 := by
      simpa [unitDisk, Metric.mem_ball, dist_zero_right] using (hφ.2.2 hts).1
    have hsq := norm_sq_e2 (mkE2 t s)
    simp only [mkE2_apply_zero, mkE2_apply_one] at hsq
    nlinarith [sq_abs s, abs_nonneg s, sq_nonneg t, norm_nonneg (mkE2 t s)]

private lemma weakGrad_ibp_x_upto_zero {U : E2 × ℝ → ℝ} {G : E2 × ℝ → E2 × ℝ}
    (hU : IsWeakGradOn unitDisk U G) (i : Fin 2)
    {ψ : E2 × ℝ → ℝ} (hψ : IsSmoothTestOn (unitDisk ×ˢ Set.univ) ψ) :
    ∫ p in halfCylinder unitDisk,
      U p * fderiv ℝ (fun x => ψ (x, p.2)) p.1 (EuclideanSpace.single i (1 : ℝ)) =
      - ∫ p in halfCylinder unitDisk, (G p).1 i * ψ p := by
  let θ : ℕ → ℝ → ℝ := fun k y => Real.smoothTransition (((k + 1 : ℕ) : ℝ) * y - 1)
  have hθ_smooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (θ k) := fun k =>
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hstep : ∀ k : ℕ,
      ∫ p in halfCylinder unitDisk,
        θ k p.2 * (U p * fderiv ℝ (fun x => ψ (x, p.2)) p.1 (EuclideanSpace.single i (1 : ℝ))) =
        - ∫ p in halfCylinder unitDisk, θ k p.2 * ((G p).1 i * ψ p) := by
    intro k
    let φ : E2 × ℝ → ℝ := fun p => θ k p.2 * ψ p
    have hφ_test : IsSmoothTestOn (halfCylinder unitDisk) φ := by
      refine ⟨((hθ_smooth k).comp contDiff_snd).mul hψ.1, hψ.2.1.mul_left, fun p hp => ?_⟩
      have hpψ : p ∈ tsupport ψ := tsupport_mul_subset_right hp
      have hpθ : p ∈ tsupport (fun q : E2 × ℝ => θ k q.2) := tsupport_mul_subset_left hp
      refine ⟨(hψ.2.2 hpψ).1, ?_⟩
      by_contra hy_not
      have hy : p.2 ≤ 0 := le_of_not_gt hy_not
      have hopen : IsOpen {q : E2 × ℝ | q.2 < 1 / ((k + 1 : ℕ) : ℝ)} :=
        isOpen_lt continuous_snd continuous_const
      obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.mp hpθ _ hopen
        (lt_of_le_of_lt hy (by positivity))
      apply Function.mem_support.mp hq2
      apply Real.smoothTransition.zero_of_nonpos
      have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have : ((k + 1 : ℕ) : ℝ) * q.2 < 1 := (lt_div_iff₀' hk).mp hq1
      linarith
    have hibp := (hU.2.2.2 φ hφ_test).1 i
    have hlhs : ∀ p : E2 × ℝ,
        U p * fderiv ℝ (fun x => φ (x, p.2)) p.1 (EuclideanSpace.single i (1 : ℝ)) =
          θ k p.2 * (U p * fderiv ℝ (fun x => ψ (x, p.2)) p.1 (EuclideanSpace.single i (1 : ℝ))) := by
      intro p
      have hψd : DifferentiableAt ℝ (fun x => ψ (x, p.2)) p.1 :=
        (hψ.1.comp (contDiff_id.prodMk (contDiff_const (c := p.2)))).differentiable infty_ne_zero p.1
      have hd : HasFDerivAt (fun x => θ k p.2 * ψ (x, p.2))
          (θ k p.2 • fderiv ℝ (fun x => ψ (x, p.2)) p.1) p.1 :=
        hψd.hasFDerivAt.const_mul (θ k p.2)
      change U p * fderiv ℝ (fun x => θ k p.2 * ψ (x, p.2)) p.1 _ = _
      rw [hd.fderiv, smul_apply, smul_eq_mul]; ring
    have hrhs : ∀ p : E2 × ℝ, (G p).1 i * φ p = θ k p.2 * ((G p).1 i * ψ p) := by
      intro p; simp only [φ]; ring
    simp_rw [hlhs, hrhs] at hibp
    exact hibp
  have hθ_tend : ∀ p ∈ halfCylinder unitDisk, Tendsto (fun k => θ k p.2) atTop (𝓝 1) := by
    intro p hp
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / p.2)
    refine ⟨N, fun k hk => (Real.smoothTransition.one_of_one_le ?_).symm⟩
    have h1 : 2 / p.2 < ((k + 1 : ℕ) : ℝ) :=
      lt_of_lt_of_le hN (by exact_mod_cast (show N ≤ k + 1 by omega))
    have h2 : 2 < ((k + 1 : ℕ) : ℝ) * p.2 := (div_lt_iff₀ hp.2).mp h1
    linarith
  have hdψ_memLp : MemLp (fun p : E2 × ℝ =>
      fderiv ℝ (fun x => ψ (x, p.2)) p.1 (EuclideanSpace.single i (1 : ℝ))) 2
      (volume.restrict (halfCylinder unitDisk)) := by
    rw [fderiv_slice_x_eq hψ.1 i]
    exact (memLp_fderiv_test hψ.1 hψ.2.1 _).1
  have hψ_memLp : MemLp ψ 2 (volume.restrict (halfCylinder unitDisk)) :=
    (hψ.1.continuous.memLp_of_hasCompactSupport (p := 2) hψ.2.1 (μ := volume)).restrict _
  have hintL := hU.1.integrable_mul hdψ_memLp
  have hintR := (hU.2.1 i).integrable_mul hψ_memLp
  have hlimL : Tendsto (fun k => ∫ p in halfCylinder unitDisk,
      θ k p.2 * (U p * fderiv ℝ (fun x => ψ (x, p.2)) p.1 (EuclideanSpace.single i (1 : ℝ)))) atTop
      (𝓝 (∫ p in halfCylinder unitDisk,
        U p * fderiv ℝ (fun x => ψ (x, p.2)) p.1 (EuclideanSpace.single i (1 : ℝ)))) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun k => ((hθ_smooth k).continuous.comp continuous_snd).aestronglyMeasurable.mul
        hintL.aestronglyMeasurable) hintL.norm (fun k => ae_of_all _ fun p => ?_) ?_
    · rw [norm_mul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
    · filter_upwards [ae_restrict_mem (Metric.isOpen_ball.prod isOpen_Ioi).measurableSet] with p hp
      simpa using (hθ_tend p hp).mul tendsto_const_nhds
  have hlimR : Tendsto (fun k => - ∫ p in halfCylinder unitDisk, θ k p.2 * ((G p).1 i * ψ p)) atTop
      (𝓝 (- ∫ p in halfCylinder unitDisk, (G p).1 i * ψ p)) := by
    refine Tendsto.neg <| tendsto_integral_of_dominated_convergence _
      (fun k => ((hθ_smooth k).continuous.comp continuous_snd).aestronglyMeasurable.mul
        hintR.aestronglyMeasurable) hintR.norm (fun k => ae_of_all _ fun p => ?_) ?_
    · rw [norm_mul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
    · filter_upwards [ae_restrict_mem (Metric.isOpen_ball.prod isOpen_Ioi).measurableSet] with p hp
      simpa using (hθ_tend p hp).mul tendsto_const_nhds
  exact tendsto_nhds_unique hlimL (hlimR.congr fun k => (hstep k).symm)

private lemma isHarmonicExtension_vFun :
    IsHarmonicExtension unitDisk (fun x => uFun x - meanValue unitDisk uFun) vFun gvFun := by
  have hμpos : 0 < muVal := muVal_pos
  have hμlt4 : muVal < 4 := muVal_lt_four
  have hv_mem : MemLp vFun 2 (volume.restrict (halfCylinder unitDisk)) := by
    refine memLp_of_exp_bound contDiff_vFun.continuous (1 / 2) fun p _ => ?_
    simp only [vFun, abs_mul, abs_neg]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (Real.exp_pos _), phiFun_eq_j0]
    exact mul_le_of_le_one_right (by positivity) (abs_j0_le_one _)
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 16)).exists_bound_of_continuousOn
    contDiff_j1Even.continuous.continuousOn
  let C1 : ℝ := (muVal ^ 2 / 4) * max M1 1
  have hdvx_mem : ∀ i : Fin 2, MemLp (fun p => (gvFun p).1 i) 2
      (volume.restrict (halfCylinder unitDisk)) := by
    intro i
    have hgi : (fun p => (gvFun p).1 i) = dvxFun i := by ext p; fin_cases i <;> rfl
    rw [hgi]
    refine memLp_of_exp_bound (contDiff_dvxFun i).continuous C1 fun p hp => ?_
    have hx1 : ‖p.1‖ < 1 := by simpa [unitDisk, Metric.mem_ball, dist_zero_right] using hp.1
    have hxi0 : |p.1 i| ≤ ‖p.1‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p.1 i
    have hxi : |p.1 i| ≤ 1 := hxi0.trans hx1.le
    have hq : muVal ^ 2 * ‖p.1‖ ^ 2 ∈ Set.Icc (0 : ℝ) 16 :=
      ⟨by positivity, by
        have hp2 : ‖p.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg p.1]
        have hm2 : muVal ^ 2 ≤ 16 := by nlinarith
        exact (mul_le_of_le_one_right (sq_nonneg muVal) hp2).trans hm2⟩
    have hj0' : |j1Even (muVal ^ 2 * ‖p.1‖ ^ 2)| ≤ M1 := by
      simpa [Real.norm_eq_abs] using hM1 _ hq
    have hj : |j1Even (muVal ^ 2 * ‖p.1‖ ^ 2)| ≤ max M1 1 := hj0'.trans (le_max_left _ _)
    simp only [dvxFun, dphiFun, abs_mul, abs_neg]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (Real.exp_pos _),
      abs_of_pos (show (0 : ℝ) < muVal ^ 2 / 2 by positivity)]
    have h1 : |p.1 i| * |j1Even (muVal ^ 2 * ‖p.1‖ ^ 2)| ≤ max M1 1 := by
      simpa using mul_le_mul hxi hj (abs_nonneg _) (by positivity)
    calc 1 / 2 * Real.exp (-muVal * p.2) * (muVal ^ 2 / 2 * |p.1 i| *
          |j1Even (muVal ^ 2 * ‖p.1‖ ^ 2)|)
        = (muVal ^ 2 / 4) * (|p.1 i| * |j1Even (muVal ^ 2 * ‖p.1‖ ^ 2)|) *
          Real.exp (-muVal * p.2) := by ring
      _ ≤ C1 * Real.exp (-muVal * p.2) := by dsimp [C1]; gcongr
  have hdvy_mem : MemLp (fun p => (gvFun p).2) 2
      (volume.restrict (halfCylinder unitDisk)) := by
    refine memLp_of_exp_bound contDiff_dvyFun.continuous (muVal / 2) fun p _ => ?_
    simp only [gvFun, dvyFun, abs_mul]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos muVal_pos,
      abs_of_pos (Real.exp_pos _), phiFun_eq_j0]
    calc 1 / 2 * muVal * Real.exp (-muVal * p.2) * |j0 (muVal * ‖p.1‖)|
        ≤ 1 / 2 * muVal * Real.exp (-muVal * p.2) * 1 := mul_le_mul_of_nonneg_left (abs_j0_le_one _) (by positivity)
      _ = (muVal / 2) * Real.exp (-muVal * p.2) := by ring
  have htrace : HasBoundaryTrace unitDisk vFun gvFun
      (fun x => uFun x - meanValue unitDisk uFun) := by
    intro φ hφ
    refine (smoothTest_ibp_y contDiff_vFun.continuous contDiff_dvyFun.continuous
      hasDerivAt_vFun_y hφ).trans ?_
    congr 1; refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ => ?_
    rw [meanValue_uFun]; simp only [vFun, uFun, mul_zero, Real.exp_zero]; ring
  have hweak : IsWeakGradOn unitDisk vFun gvFun := by
    refine ⟨hv_mem, hdvx_mem, hdvy_mem, fun φ hφ => ⟨fun i => ?_, ?_⟩⟩
    · have hφ' : IsSmoothTestOn (unitDisk ×ˢ Set.univ) φ :=
        ⟨hφ.1, hφ.2.1, hφ.2.2.trans (Set.prod_mono Subset.rfl (Set.subset_univ _))⟩
      have hgi : ∀ p, (gvFun p).1 i = dvxFun i p := fun p => by fin_cases i <;> rfl
      simp_rw [hgi]
      have hibp := smoothTest_ibp_x i contDiff_vFun.continuous (contDiff_dvxFun i).continuous
        (fun p => (contDiff_vFun.comp (contDiff_id.prodMk (contDiff_const (c := p.2)))).differentiable
          infty_ne_zero p.1)
        (fun p => fderiv_vFun_x p i) hφ'
      have hint1 : IntegrableOn
          (fun p : E2 × ℝ => vFun p * fderiv ℝ (fun x => φ (x, p.2)) p.1 (EuclideanSpace.single i (1 : ℝ)))
          (halfCylinder unitDisk) volume := by
        simp_rw [congr_fun (fderiv_slice_x_eq hφ.1 i)]
        exact hv_mem.integrable_mul (memLp_fderiv_test hφ.1 hφ.2.1 _).1
      have hint2 : IntegrableOn (fun p : E2 × ℝ => dvxFun i p * φ p)
          (halfCylinder unitDisk) volume := by
        simp_rw [← hgi]
        exact (hdvx_mem i).integrable_mul
          ((hφ.1.continuous.memLp_of_hasCompactSupport (p := 2) hφ.2.1 (μ := volume)).restrict _)
      rw [integral_add hint1 hint2] at hibp
      linarith
    · have hφ' : IsSmoothTestOn (unitDisk ×ˢ Set.univ) φ :=
        ⟨hφ.1, hφ.2.1, hφ.2.2.trans (Set.prod_mono Subset.rfl (Set.subset_univ _))⟩
      have hφ0 : ∀ x, φ (x, 0) = 0 := fun x =>
        image_eq_zero_of_notMem_tsupport fun hts => (lt_irrefl (0 : ℝ)) (hφ.2.2 hts).2
      have hibp := htrace φ hφ'
      simp only [hφ0, mul_zero, integral_zero, neg_zero] at hibp
      have hint1 : IntegrableOn
          (fun p : E2 × ℝ => vFun p * deriv (fun y => φ (p.1, y)) p.2)
          (halfCylinder unitDisk) volume := by
        simp_rw [congr_fun (deriv_slice_y_eq hφ.1)]
        exact hv_mem.integrable_mul (memLp_fderiv_test hφ.1 hφ.2.1 _).1
      have hint2 : IntegrableOn (fun p : E2 × ℝ => (gvFun p).2 * φ p)
          (halfCylinder unitDisk) volume :=
        hdvy_mem.integrable_mul
          ((hφ.1.continuous.memLp_of_hasCompactSupport (p := 2) hφ.2.1 (μ := volume)).restrict _)
      rw [integral_add hint1 hint2] at hibp
      linarith
  refine ⟨hweak, htrace, fun φ Gφ hφ hφ0 => ?_⟩
  let N : ℕ → ℝ := fun k => ((k + 4 : ℕ) : ℝ)
  let θ : ℕ → E2 → ℝ := fun k x => 1 - Real.smoothTransition (N k * (‖x‖ ^ 2 - (1 - 2 / N k)))
  let ζ : ℕ → ℝ → ℝ := fun k y =>
    Real.smoothTransition (y + 1) * (1 - Real.smoothTransition (y - N k))
  let ρ : ℕ → E2 × ℝ → ℝ := fun k p => θ k p.1 * ζ k p.2
  have hρ_test : ∀ k : ℕ, IsSmoothTestOn (unitDisk ×ˢ Set.univ) (ρ k) := by
    intro k
    have hN : 4 ≤ N k := by dsimp [N]; exact_mod_cast (show 4 ≤ k + 4 by omega)
    have hNpos : 0 < N k := by linarith
    have h1N : 0 ≤ 1 - 1 / N k := by
      have : 1 / N k ≤ 1 := div_le_one_of_le₀ (by linarith) hNpos.le; linarith
    have hθs : ContDiff ℝ (⊤ : ℕ∞) (θ k) :=
      contDiff_const.sub (Real.smoothTransition.contDiff.comp
        (contDiff_const.mul (contDiff_norm_sq.sub contDiff_const)))
    have hζs : ContDiff ℝ (⊤ : ℕ∞) (ζ k) :=
      (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
        (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))
    let r0 : ℝ := Real.sqrt (1 - 1 / N k)
    have hr0_lt : r0 < 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt h1N (by linarith [div_pos (zero_lt_one' ℝ) hNpos])
    have hsupp_sub : Function.support (ρ k) ⊆
        Metric.closedBall (0 : E2) r0 ×ˢ Set.Icc (-1 : ℝ) (N k + 1) := by
      intro p hp
      rw [Function.mem_support] at hp
      refine ⟨?_, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        by_contra hgt; push Not at hgt
        have hsq : 1 - 1 / N k < ‖p.1‖ ^ 2 := by
          have : r0 ^ 2 < ‖p.1‖ ^ 2 := pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) two_ne_zero
          rwa [Real.sq_sqrt h1N] at this
        have h1 : 1 ≤ N k * (‖p.1‖ ^ 2 - (1 - 2 / N k)) := by
          have hcalc : N k * ((1 - 1 / N k) - (1 - 2 / N k)) = 1 := by field_simp; ring
          nlinarith
        exact hp (by simp [ρ, θ, Real.smoothTransition.one_of_one_le h1])
      · by_contra hlt; push Not at hlt
        exact hp (by simp [ρ, ζ, Real.smoothTransition.zero_of_nonpos (show p.2 + 1 ≤ 0 by linarith)])
      · by_contra hgt; push Not at hgt
        exact hp (by simp [ρ, ζ, Real.smoothTransition.one_of_one_le (show 1 ≤ p.2 - N k by linarith)])
    have hKc : IsCompact (Metric.closedBall (0 : E2) r0 ×ˢ Set.Icc (-1 : ℝ) (N k + 1)) :=
      (isCompact_closedBall _ _).prod isCompact_Icc
    refine ⟨(hθs.comp contDiff_fst).mul (hζs.comp contDiff_snd),
      HasCompactSupport.of_support_subset_isCompact hKc hsupp_sub,
      (closure_minimal hsupp_sub hKc.isClosed).trans fun p hp => ⟨?_, trivial⟩⟩
    rw [unitDisk, Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hp.1) hr0_lt
  obtain ⟨Mst, hMst⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv one_le_infty).continuousOn
  let Kst : ℝ := max Mst 1
  have hderiv_st_le : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ Kst := by
    intro t
    by_cases h0 : t < 0
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [gt_mem_nhds h0] with s hs using Real.smoothTransition.zero_of_nonpos hs.le
      rw [hev.deriv_eq]; simp; exact le_trans zero_le_one (le_max_right _ _)
    · by_cases h1 : 1 < t
      · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
          filter_upwards [lt_mem_nhds h1] with s hs using Real.smoothTransition.one_of_one_le hs.le
        rw [hev.deriv_eq]; simp; exact le_trans zero_le_one (le_max_right _ _)
      · push Not at h0 h1
        have ht : |deriv Real.smoothTransition t| ≤ Mst := by simpa [Real.norm_eq_abs] using hMst t ⟨h0, h1⟩
        exact ht.trans (le_max_left _ _)
  obtain ⟨Mj1p, hMj1p⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 4)).exists_bound_of_continuousOn
    (contDiff_j1.continuous_deriv one_le_infty).continuousOn
  let Kj1p : ℝ := max Mj1p 1
  have hj1_near_one : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → |j1 (muVal * r)| ≤ Kj1p * muVal * (1 - r) := by
    intro r hr0 hr1
    rw [show j1 (muVal * r) = j1 (muVal * r) - j1 muVal by rw [j1_muVal, sub_zero]]
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (C := Kj1p) (s := Set.Icc (muVal * r) muVal)
      (fun s _ => contDiff_j1.differentiable infty_ne_zero s)
      (fun s hs => (hMj1p s ⟨le_trans (mul_nonneg hμpos.le hr0) hs.1, hs.2.trans hμlt4.le⟩).trans
        (le_max_left _ _))
      (convex_Icc _ _) ⟨by nlinarith [muVal_pos], le_rfl⟩ ⟨le_rfl, by nlinarith [muVal_pos]⟩
    have h1 : |j1 (muVal * r) - j1 muVal| ≤ Kj1p * |muVal * r - muVal| := by
      simpa [Real.norm_eq_abs] using hmv
    have h2 : |muVal * r - muVal| = muVal * (1 - r) := by
      rw [show muVal * r - muVal = -(muVal * (1 - r)) by ring, abs_neg,
        abs_of_nonneg (by nlinarith [muVal_pos])]
    rw [h2] at h1; linarith
  have hdθ_formula : ∀ k (x : E2) (i : Fin 2),
      fderiv ℝ (θ k) x (EuclideanSpace.single i (1 : ℝ)) =
        -deriv Real.smoothTransition (N k * (‖x‖ ^ 2 - (1 - 2 / N k))) * (2 * N k * x i) := by
    intro k x i
    have hθs : ContDiff ℝ (⊤ : ℕ∞) (θ k) :=
      contDiff_const.sub (Real.smoothTransition.contDiff.comp
        (contDiff_const.mul (contDiff_norm_sq.sub contDiff_const)))
    rw [fderiv_single_eq_deriv (hθs.differentiable infty_ne_zero x) i]
    have harg : HasDerivAt
        (fun t : ℝ => N k * (‖x + t • (EuclideanSpace.single i (1 : ℝ) : E2)‖ ^ 2 - (1 - 2 / N k)))
        (N k * (2 * x i)) 0 :=
      ((hasDerivAt_norm_sq_dir x i).sub_const _).const_mul (N k)
    have hst : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition (N k * (‖x‖ ^ 2 - (1 - 2 / N k))))
        (N k * (‖x + (0 : ℝ) • (EuclideanSpace.single i (1 : ℝ) : E2)‖ ^ 2 - (1 - 2 / N k))) := by
      simpa using ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable
        infty_ne_zero _).hasDerivAt
    have hcomp0 : HasDerivAt
        (fun t : ℝ => Real.smoothTransition
          (N k * (‖x + t • (EuclideanSpace.single i (1 : ℝ) : E2)‖ ^ 2 - (1 - 2 / N k))))
        (deriv Real.smoothTransition (N k * (‖x‖ ^ 2 - (1 - 2 / N k))) * (N k * (2 * x i))) 0 :=
      HasDerivAt.comp (h₂ := Real.smoothTransition) 0 hst harg
    have hd : HasDerivAt (fun t : ℝ => θ k (x + t • (EuclideanSpace.single i (1 : ℝ) : E2)))
        (-deriv Real.smoothTransition (N k * (‖x‖ ^ 2 - (1 - 2 / N k))) * (2 * N k * x i)) 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hcomp0).congr_deriv (by ring)
    exact hd.deriv
  have hdθ_dvx_bound : ∀ k (p : E2 × ℝ) (i : Fin 2), p ∈ halfCylinder unitDisk →
      |fderiv ℝ (θ k) p.1 (EuclideanSpace.single i (1 : ℝ)) * dvxFun i p| ≤
        (2 * Kst * Kj1p * muVal ^ 2) * Real.exp (-muVal * p.2) ∧
      (‖p.1‖ ^ 2 < 1 - 2 / N k → fderiv ℝ (θ k) p.1 (EuclideanSpace.single i (1 : ℝ)) = 0) := by
    intro k p i hp
    have hN : 4 ≤ N k := by dsimp [N]; exact_mod_cast (show 4 ≤ k + 4 by omega)
    have hNpos : 0 < N k := by linarith
    have hst0 : 0 ≤ Kst := le_trans zero_le_one (le_max_right _ _)
    have hj1p0 : 0 ≤ Kj1p := le_trans zero_le_one (le_max_right _ _)
    have hvan : ‖p.1‖ ^ 2 < 1 - 2 / N k → fderiv ℝ (θ k) p.1 (EuclideanSpace.single i (1 : ℝ)) = 0 := by
      intro hlt
      rw [hdθ_formula]
      have hneg : N k * (‖p.1‖ ^ 2 - (1 - 2 / N k)) < 0 := by
        have : N k * (1 - 2 / N k - ‖p.1‖ ^ 2) > 0 := mul_pos hNpos (by linarith)
        linarith
      have hev : Real.smoothTransition =ᶠ[𝓝 (N k * (‖p.1‖ ^ 2 - (1 - 2 / N k)))] fun _ => 0 := by
        filter_upwards [gt_mem_nhds hneg] with s hs using Real.smoothTransition.zero_of_nonpos hs.le
      rw [hev.deriv_eq]; simp
    refine ⟨?_, hvan⟩
    by_cases hlt : ‖p.1‖ ^ 2 < 1 - 2 / N k
    · rw [hvan hlt, zero_mul, abs_zero]; positivity
    · push Not at hlt
      have hpos_sq : 1 / 2 ≤ ‖p.1‖ ^ 2 := by
        have : 2 / N k ≤ 1 / 2 := by rw [div_le_div_iff₀ hNpos (by norm_num)]; linarith
        linarith
      have hpx_ne : p.1 ≠ 0 := by intro h0; simp [h0] at hpos_sq; linarith
      have hr_lt : ‖p.1‖ < 1 := by simpa [unitDisk, Metric.mem_ball, dist_zero_right] using hp.1
      have h1mr : 1 - ‖p.1‖ ≤ 2 / N k := by
        have : 1 - ‖p.1‖ ≤ (1 - ‖p.1‖) * (1 + ‖p.1‖) :=
          le_mul_of_one_le_right (by linarith) (by linarith [norm_nonneg p.1])
        linarith [show (1 - ‖p.1‖) * (1 + ‖p.1‖) = 1 - ‖p.1‖ ^ 2 by ring]
      have hxi_le : |p.1 i| ≤ ‖p.1‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p.1 i
      rw [hdθ_formula, dvxFun, dphiFun_eq_j1 i hpx_ne]
      have hratio : |p.1 i / ‖p.1‖| ≤ 1 := by
        rw [abs_div, abs_of_pos (norm_pos_iff.mpr hpx_ne)]
        exact div_le_one_of_le₀ hxi_le (norm_nonneg p.1)
      have hj1b : |j1 (muVal * ‖p.1‖)| ≤ Kj1p * muVal * (2 / N k) :=
        (hj1_near_one ‖p.1‖ (norm_nonneg _) hr_lt.le).trans
          (mul_le_mul_of_nonneg_left h1mr (by positivity))
      have h1 : |-deriv Real.smoothTransition (N k * (‖p.1‖ ^ 2 - (1 - 2 / N k))) *
          (2 * N k * p.1 i)| ≤ 2 * Kst * N k := by
        rw [abs_mul, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * N k)]
        calc |deriv Real.smoothTransition _| * (2 * N k * |p.1 i|)
            ≤ Kst * (2 * N k * 1) :=
              mul_le_mul (hderiv_st_le _)
                (mul_le_mul_of_nonneg_left (hxi_le.trans hr_lt.le) (by positivity))
                (by positivity) hst0
          _ = 2 * Kst * N k := by ring
      have h2 : |-(1 / 2) * Real.exp (-muVal * p.2) *
          (-muVal * j1 (muVal * ‖p.1‖) * (p.1 i / ‖p.1‖))| ≤
          (Kj1p * muVal ^ 2 / N k) * Real.exp (-muVal * p.2) := by
        simp only [abs_mul, abs_neg]
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (Real.exp_pos _),
          abs_of_pos muVal_pos]
        have hprod : |j1 (muVal * ‖p.1‖)| * |p.1 i / ‖p.1‖| ≤ Kj1p * muVal * (2 / N k) :=
          (mul_le_of_le_one_right (abs_nonneg _) hratio).trans hj1b
        calc 1 / 2 * Real.exp (-muVal * p.2) * (muVal * |j1 (muVal * ‖p.1‖)| * |p.1 i / ‖p.1‖|)
            = (1 / 2 * muVal * Real.exp (-muVal * p.2)) *
              (|j1 (muVal * ‖p.1‖)| * |p.1 i / ‖p.1‖|) := by ring
          _ ≤ (1 / 2 * muVal * Real.exp (-muVal * p.2)) * (Kj1p * muVal * (2 / N k)) :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
          _ = (Kj1p * muVal ^ 2 / N k) * Real.exp (-muVal * p.2) := by ring
      rw [abs_mul]
      calc _ ≤ (2 * Kst * N k) * ((Kj1p * muVal ^ 2 / N k) * Real.exp (-muVal * p.2)) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = (2 * Kst * Kj1p * muVal ^ 2) * Real.exp (-muVal * p.2) := by field_simp
  have hst0 : 0 ≤ Kst := le_trans zero_le_one (le_max_right _ _)
  have hj1p0 : 0 ≤ Kj1p := le_trans zero_le_one (le_max_right _ _)
  have hcont_errx : ∀ k (i : Fin 2), Continuous (fun p : E2 × ℝ =>
      ζ k p.2 * fderiv ℝ (θ k) p.1 (EuclideanSpace.single i (1 : ℝ)) * dvxFun i p) := by
    intro k i
    have hζc : Continuous (fun p : E2 × ℝ => ζ k p.2) :=
      ((Real.smoothTransition.continuous.comp (continuous_id.add continuous_const)).mul
        (continuous_const.sub (Real.smoothTransition.continuous.comp
          (continuous_id.sub continuous_const)))).comp continuous_snd
    have hθc : Continuous (fun p : E2 × ℝ => fderiv ℝ (θ k) p.1 (EuclideanSpace.single i (1 : ℝ))) := by
      simp_rw [hdθ_formula]
      exact (((((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv
        one_le_infty).comp (continuous_const.mul
        ((contDiff_norm_sq (n := 0)).continuous.sub continuous_const))).neg).mul
        (continuous_const.mul (contDiff_coord i (n := 0)).continuous)).comp continuous_fst
    exact (hζc.mul hθc).mul (contDiff_dvxFun i).continuous
  have hcont_erry : ∀ k, Continuous (fun p : E2 × ℝ =>
      θ k p.1 * (-deriv Real.smoothTransition (p.2 - N k)) * dvyFun p) := by
    intro k
    have hθc : Continuous (fun p : E2 × ℝ => θ k p.1) :=
      (continuous_const.sub (Real.smoothTransition.continuous.comp
        (continuous_const.mul ((contDiff_norm_sq (n := 0)).continuous.sub continuous_const)))).comp
        continuous_fst
    have hstc : Continuous (fun p : E2 × ℝ => -deriv Real.smoothTransition (p.2 - N k)) :=
      (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv one_le_infty).comp
        (continuous_snd.sub continuous_const)).neg
    exact (hθc.mul hstc).mul contDiff_dvyFun.continuous
  have herrx_pw : ∀ k (i : Fin 2) p, p ∈ halfCylinder unitDisk →
      ‖φ p * (ζ k p.2 * fderiv ℝ (θ k) p.1 (EuclideanSpace.single i (1 : ℝ)) * dvxFun i p)‖ ≤
        ‖φ p * ((2 * Kst * Kj1p * muVal ^ 2) * Real.exp (-muVal * p.2))‖ := by
    intro k i p hp
    have hnn_c : 0 ≤ (2 * Kst * Kj1p * muVal ^ 2) * Real.exp (-muVal * p.2) := by positivity
    rw [norm_mul (φ p), norm_mul (φ p),
      Real.norm_eq_abs (ζ k p.2 * fderiv ℝ (θ k) p.1 (EuclideanSpace.single i (1 : ℝ)) * dvxFun i p),
      Real.norm_eq_abs ((2 * Kst * Kj1p * muVal ^ 2) * Real.exp (-muVal * p.2)),
      abs_of_nonneg hnn_c]
    have hζ1 : |ζ k p.2| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
        (sub_nonneg.mpr (Real.smoothTransition.le_one _)))]
      exact mul_le_one₀ (Real.smoothTransition.le_one _)
        (sub_nonneg.mpr (Real.smoothTransition.le_one _))
        (sub_le_self _ (Real.smoothTransition.nonneg _))
    rw [mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (abs_nonneg _) hζ1).trans (hdθ_dvx_bound k p i hp).1) (norm_nonneg _)
  have herry_pw : ∀ k p, p ∈ halfCylinder unitDisk →
      ‖φ p * (θ k p.1 * (-deriv Real.smoothTransition (p.2 - N k)) * dvyFun p)‖ ≤
        ‖φ p * ((Kst * muVal) * Real.exp (-muVal * p.2))‖ := by
    intro k p _
    have hnn_c : 0 ≤ (Kst * muVal) * Real.exp (-muVal * p.2) := by positivity
    rw [norm_mul (φ p), norm_mul (φ p),
      Real.norm_eq_abs (θ k p.1 * (-deriv Real.smoothTransition (p.2 - N k)) * dvyFun p),
      Real.norm_eq_abs ((Kst * muVal) * Real.exp (-muVal * p.2)),
      abs_of_nonneg hnn_c]
    have hθ1 : |θ k p.1| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
      exact sub_le_self _ (Real.smoothTransition.nonneg _)
    have hdv1 : |dvyFun p| ≤ muVal * Real.exp (-muVal * p.2) := by
      rw [dvyFun, phiFun_eq_j0, abs_mul, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hμpos,
        abs_of_pos (Real.exp_pos _)]
      have hj := abs_j0_le_one (muVal * ‖p.1‖)
      calc 1 / 2 * muVal * Real.exp (-muVal * p.2) * |j0 (muVal * ‖p.1‖)|
          ≤ 1 / 2 * muVal * Real.exp (-muVal * p.2) * 1 :=
            mul_le_mul_of_nonneg_left hj (by positivity)
        _ ≤ muVal * Real.exp (-muVal * p.2) := by nlinarith [Real.exp_pos (-muVal * p.2)]
    rw [abs_mul, abs_mul, abs_neg]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc |θ k p.1| * |deriv Real.smoothTransition (p.2 - N k)| * |dvyFun p|
        ≤ 1 * Kst * (muVal * Real.exp (-muVal * p.2)) :=
          mul_le_mul (mul_le_mul hθ1 (hderiv_st_le _) (abs_nonneg _) zero_le_one) hdv1
            (abs_nonneg _) (by positivity)
      _ = (Kst * muVal) * Real.exp (-muVal * p.2) := by ring
  have hstep : ∀ k : ℕ,
      ∫ p in halfCylinder unitDisk, ρ k p * gradDot (gvFun p) (Gφ p) =
        -(∫ p in halfCylinder unitDisk,
            φ p * (ζ k p.2 * fderiv ℝ (θ k) p.1 (EuclideanSpace.single 0 (1 : ℝ)) * dvxFun 0 p)) -
         (∫ p in halfCylinder unitDisk,
            φ p * (ζ k p.2 * fderiv ℝ (θ k) p.1 (EuclideanSpace.single 1 (1 : ℝ)) * dvxFun 1 p)) -
         (∫ p in halfCylinder unitDisk,
            φ p * (θ k p.1 * (-deriv Real.smoothTransition (p.2 - N k)) * dvyFun p)) := by
    intro k
    have hrt := hρ_test k
    have hmul_test : ∀ {w : E2 × ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) w →
        IsSmoothTestOn (unitDisk ×ˢ Set.univ) (fun p => ρ k p * w p) := fun hw =>
      ⟨hrt.1.mul hw, hrt.2.1.mul_right, tsupport_mul_subset_left.trans hrt.2.2⟩
    have hix : ∀ i : Fin 2,
        ∫ p in halfCylinder unitDisk, (Gφ p).1 i * (ρ k p * dvxFun i p) =
          - ∫ p in halfCylinder unitDisk, φ p *
            (ρ k p * fderiv ℝ (fun x => dvxFun i (x, p.2)) p.1 (EuclideanSpace.single i (1 : ℝ)) +
              ζ k p.2 * fderiv ℝ (θ k) p.1 (EuclideanSpace.single i (1 : ℝ)) * dvxFun i p) := by
      intro i
      have h := weakGrad_ibp_x_upto_zero hφ i (hmul_test (contDiff_dvxFun i))
      have heq : ∀ p : E2 × ℝ,
          fderiv ℝ (fun x => ρ k (x, p.2) * dvxFun i (x, p.2)) p.1 (EuclideanSpace.single i (1 : ℝ)) =
            ρ k p * fderiv ℝ (fun x => dvxFun i (x, p.2)) p.1 (EuclideanSpace.single i (1 : ℝ)) +
              ζ k p.2 * fderiv ℝ (θ k) p.1 (EuclideanSpace.single i (1 : ℝ)) * dvxFun i p := by
        intro p
        have hθd : DifferentiableAt ℝ (θ k) p.1 :=
          (contDiff_const.sub (Real.smoothTransition.contDiff.comp
            (contDiff_const.mul (contDiff_norm_sq.sub contDiff_const)))).differentiable
            infty_ne_zero p.1
        have h1 : HasFDerivAt (fun x => θ k x * ζ k p.2) (ζ k p.2 • fderiv ℝ (θ k) p.1) p.1 :=
          by simpa [mul_comm] using hθd.hasFDerivAt.const_mul (ζ k p.2)
        have h2d : DifferentiableAt ℝ (fun x => dvxFun i (x, p.2)) p.1 :=
          ((contDiff_dvxFun i).comp (contDiff_id.prodMk (contDiff_const (c := p.2)))).differentiable
            infty_ne_zero p.1
        have hprod := h1.mul h2d.hasFDerivAt
        change fderiv ℝ ((fun x => θ k x * ζ k p.2) * (fun x => dvxFun i (x, p.2))) p.1 _ = _
        rw [hprod.fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul, ρ]; ring
      simp_rw [heq] at h; linarith
    have hiy : ∫ p in halfCylinder unitDisk, (Gφ p).2 * (ρ k p * dvyFun p) =
        - ∫ p in halfCylinder unitDisk, φ p *
          (ρ k p * deriv (fun y => dvyFun (p.1, y)) p.2 +
            θ k p.1 * (-deriv Real.smoothTransition (p.2 - N k)) * dvyFun p) := by
      have h := hφ0 _ (hmul_test contDiff_dvyFun)
      simp only [Pi.zero_apply, zero_mul, integral_zero, neg_zero] at h
      have hderiv_eq : ∀ p ∈ halfCylinder unitDisk,
          deriv (fun y => ρ k (p.1, y) * dvyFun (p.1, y)) p.2 =
            ρ k p * deriv (fun y => dvyFun (p.1, y)) p.2 +
              θ k p.1 * (-deriv Real.smoothTransition (p.2 - N k)) * dvyFun p := by
        intro p hp
        have heqζ : ζ k =ᶠ[𝓝 p.2] fun y => 1 - Real.smoothTransition (y - N k) := by
          filter_upwards [lt_mem_nhds hp.2] with y hy'
          simp [ζ, Real.smoothTransition.one_of_one_le (show 1 ≤ y + 1 by linarith)]
        have h1 := ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable
          infty_ne_zero (p.2 - N k)).hasDerivAt
        have hst1 : HasDerivAt (fun y => 1 - Real.smoothTransition (y - N k))
            (-deriv Real.smoothTransition (p.2 - N k)) p.2 := by
          simpa [sub_eq_add_neg] using
            (h1.comp p.2 ((hasDerivAt_id' p.2).sub_const (N k))).neg.const_add (1 : ℝ)
        have hζd : HasDerivAt (ζ k) (-deriv Real.smoothTransition (p.2 - N k)) p.2 :=
          hst1.congr_of_eventuallyEq heqζ
        have hdv : HasDerivAt (fun y => dvyFun (p.1, y))
            (deriv (fun y => dvyFun (p.1, y)) p.2) p.2 :=
          ((contDiff_dvyFun.comp ((contDiff_const (c := p.1)).prodMk contDiff_id)).differentiable
            infty_ne_zero p.2).hasDerivAt
        have hprod : HasDerivAt (fun y => ρ k (p.1, y) * dvyFun (p.1, y))
            (ρ k p * deriv (fun y => dvyFun (p.1, y)) p.2 +
              θ k p.1 * (-deriv Real.smoothTransition (p.2 - N k)) * dvyFun p) p.2 :=
          ((hζd.const_mul (θ k p.1)).mul hdv).congr_deriv (by dsimp only [ρ]; ring)
        exact hprod.deriv
      have hψ := hmul_test contDiff_dvyFun
      have hint1 : IntegrableOn
          (fun p : E2 × ℝ => φ p * deriv (fun y => ρ k (p.1, y) * dvyFun (p.1, y)) p.2)
          (halfCylinder unitDisk) volume := by
        simp_rw [congr_fun (deriv_slice_y_eq hψ.1)]
        exact hφ.1.integrable_mul (memLp_fderiv_test hψ.1 hψ.2.1 _).1
      have hint2 : IntegrableOn (fun p : E2 × ℝ => (Gφ p).2 * (ρ k p * dvyFun p))
          (halfCylinder unitDisk) volume :=
        hφ.2.2.1.integrable_mul
          ((hψ.1.continuous.memLp_of_hasCompactSupport (p := 2) hψ.2.1 (μ := volume)).restrict _)
      rw [integral_add hint1 hint2] at h
      have hcongr : ∫ p in halfCylinder unitDisk,
          φ p * deriv (fun y => ρ k (p.1, y) * dvyFun (p.1, y)) p.2 =
          ∫ p in halfCylinder unitDisk, φ p *
            (ρ k p * deriv (fun y => dvyFun (p.1, y)) p.2 +
              θ k p.1 * (-deriv Real.smoothTransition (p.2 - N k)) * dvyFun p) :=
        setIntegral_congr_fun (Metric.isOpen_ball.prod isOpen_Ioi).measurableSet
          fun p hp => by rw [hderiv_eq p hp]
      linarith
    have hmp_cs : ∀ {w : E2 × ℝ → ℝ}, Continuous w →
        IntegrableOn (fun p => φ p * (ρ k p * w p)) (halfCylinder unitDisk) volume := fun hw =>
      hφ.1.integrable_mul
        (((hrt.1.continuous.mul hw).memLp_of_hasCompactSupport (p := 2)
          hrt.2.1.mul_right (μ := volume)).restrict _)
    have hint_lap : ∀ i : Fin 2, IntegrableOn
        (fun p : E2 × ℝ => φ p * (ρ k p *
          fderiv ℝ (fun x => dvxFun i (x, p.2)) p.1 (EuclideanSpace.single i (1 : ℝ))))
        (halfCylinder unitDisk) volume := fun i => by
      simp_rw [congr_fun (fderiv_slice_x_eq (contDiff_dvxFun i) i)]
      exact hmp_cs (((contDiff_dvxFun i).continuous_fderiv infty_ne_zero).clm_apply continuous_const)
    have hint_lapy : IntegrableOn
        (fun p : E2 × ℝ => φ p * (ρ k p * deriv (fun y => dvyFun (p.1, y)) p.2))
        (halfCylinder unitDisk) volume := by
      simp_rw [congr_fun (deriv_slice_y_eq contDiff_dvyFun)]
      exact hmp_cs ((contDiff_dvyFun.continuous_fderiv infty_ne_zero).clm_apply continuous_const)
    have hint_errx : ∀ i : Fin 2, IntegrableOn
        (fun p : E2 × ℝ => φ p *
          (ζ k p.2 * fderiv ℝ (θ k) p.1 (EuclideanSpace.single i (1 : ℝ)) * dvxFun i p))
        (halfCylinder unitDisk) volume := fun i =>
      Integrable.mono
        (hφ.1.integrable_mul (memLp_exp_cyl.const_mul (2 * Kst * Kj1p * muVal ^ 2)))
        (hφ.1.1.mul (hcont_errx k i).aestronglyMeasurable)
        (by filter_upwards [ae_restrict_mem (Metric.isOpen_ball.prod isOpen_Ioi).measurableSet]
            with p hp using herrx_pw k i p hp)
    have hint_erry : IntegrableOn
        (fun p : E2 × ℝ => φ p *
          (θ k p.1 * (-deriv Real.smoothTransition (p.2 - N k)) * dvyFun p))
        (halfCylinder unitDisk) volume :=
      Integrable.mono (hφ.1.integrable_mul (memLp_exp_cyl.const_mul (Kst * muVal)))
        (hφ.1.1.mul (hcont_erry k).aestronglyMeasurable)
        (by filter_upwards [ae_restrict_mem (Metric.isOpen_ball.prod isOpen_Ioi).measurableSet]
            with p hp using herry_pw k p hp)
    have hg0 := hix 0
    have hg1 := hix 1
    simp_rw [mul_add] at hg0 hg1 hiy
    rw [integral_add (hint_lap 0) (hint_errx 0)] at hg0
    rw [integral_add (hint_lap 1) (hint_errx 1)] at hg1
    rw [integral_add hint_lapy hint_erry] at hiy
    have hdot_int : ∀ i : Fin 2, IntegrableOn
        (fun p => (Gφ p).1 i * (ρ k p * dvxFun i p)) (halfCylinder unitDisk) volume := fun i =>
      (hφ.2.1 i).integrable_mul
        (((hmul_test (contDiff_dvxFun i)).1.continuous.memLp_of_hasCompactSupport (p := 2)
          (hmul_test (contDiff_dvxFun i)).2.1 (μ := volume)).restrict _)
    have hdot_inty : IntegrableOn
        (fun p => (Gφ p).2 * (ρ k p * dvyFun p)) (halfCylinder unitDisk) volume :=
      hφ.2.2.1.integrable_mul
        (((hmul_test contDiff_dvyFun).1.continuous.memLp_of_hasCompactSupport (p := 2)
          (hmul_test contDiff_dvyFun).2.1 (μ := volume)).restrict _)
    have hlhs : ∫ p in halfCylinder unitDisk, ρ k p * gradDot (gvFun p) (Gφ p) =
        (∫ p in halfCylinder unitDisk, (Gφ p).1 0 * (ρ k p * dvxFun 0 p)) +
        (∫ p in halfCylinder unitDisk, (Gφ p).1 1 * (ρ k p * dvxFun 1 p)) +
        (∫ p in halfCylinder unitDisk, (Gφ p).2 * (ρ k p * dvyFun p)) := by
      rw [← integral_add (hdot_int 0) (hdot_int 1),
        ← integral_add ((hdot_int 0).fun_add (hdot_int 1)) hdot_inty]
      refine setIntegral_congr_fun (Metric.isOpen_ball.prod isOpen_Ioi).measurableSet fun p _ => ?_
      simp only [gradDot, gvFun, inner_e2, mkE2_apply_zero, mkE2_apply_one]; ring
    have hlap_sum :
        (∫ p in halfCylinder unitDisk,
          φ p * (ρ k p * fderiv ℝ (fun x => dvxFun 0 (x, p.2)) p.1 (EuclideanSpace.single 0 (1 : ℝ)))) +
        (∫ p in halfCylinder unitDisk,
          φ p * (ρ k p * fderiv ℝ (fun x => dvxFun 1 (x, p.2)) p.1 (EuclideanSpace.single 1 (1 : ℝ)))) +
        (∫ p in halfCylinder unitDisk,
          φ p * (ρ k p * deriv (fun y => dvyFun (p.1, y)) p.2)) = 0 := by
      rw [← integral_add (hint_lap 0) (hint_lap 1),
        ← integral_add ((hint_lap 0).fun_add (hint_lap 1)) hint_lapy]
      refine setIntegral_eq_zero_of_forall_eq_zero fun p _ => ?_
      linear_combination φ p * ρ k p * laplacian_vFun p
    linarith
  have hdot_int : Integrable (fun p => gradDot (gvFun p) (Gφ p))
      (volume.restrict (halfCylinder unitDisk)) := by
    have heq : (fun p => gradDot (gvFun p) (Gφ p)) = fun p =>
        (gvFun p).1 0 * (Gφ p).1 0 + (gvFun p).1 1 * (Gφ p).1 1 + (gvFun p).2 * (Gφ p).2 := by
      ext p; simp only [gradDot, inner_e2]
    rw [heq]
    exact (((hdvx_mem 0).integrable_mul (hφ.2.1 0)).add
      ((hdvx_mem 1).integrable_mul (hφ.2.1 1))).add (hdvy_mem.integrable_mul hφ.2.2.1)
  have hmeas_cyl : MeasurableSet (halfCylinder unitDisk) :=
    (Metric.isOpen_ball.prod isOpen_Ioi).measurableSet
  have hlim_lhs : Tendsto
      (fun k => ∫ p in halfCylinder unitDisk, ρ k p * gradDot (gvFun p) (Gφ p)) atTop
      (𝓝 (∫ p in halfCylinder unitDisk, gradDot (gvFun p) (Gφ p))) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun k => (hρ_test k).1.continuous.aestronglyMeasurable.mul hdot_int.aestronglyMeasurable)
      hdot_int.norm (fun k => ae_of_all _ fun p => ?_) ?_
    · have h0 : 0 ≤ ρ k p := mul_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))
        (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (Real.smoothTransition.le_one _)))
      have h1 : ρ k p ≤ 1 := mul_le_one₀ (sub_le_self _ (Real.smoothTransition.nonneg _))
        (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (Real.smoothTransition.le_one _)))
        (mul_le_one₀ (Real.smoothTransition.le_one _)
          (sub_nonneg.mpr (Real.smoothTransition.le_one _))
          (sub_le_self _ (Real.smoothTransition.nonneg _)))
      rw [norm_mul, Real.norm_of_nonneg h0]; exact mul_le_of_le_one_left (norm_nonneg _) h1
    · filter_upwards [ae_restrict_mem hmeas_cyl] with p hp
      have hr : ‖p.1‖ < 1 := by simpa [unitDisk, Metric.mem_ball, dist_zero_right] using hp.1
      have h1mr : 0 < 1 - ‖p.1‖ ^ 2 := by nlinarith [norm_nonneg p.1]
      obtain ⟨K1, hK1⟩ := exists_nat_gt (2 / (1 - ‖p.1‖ ^ 2))
      obtain ⟨K2, hK2⟩ := exists_nat_gt p.2
      have hev : (fun k => ρ k p) =ᶠ[atTop] fun _ => 1 := by
        refine eventually_atTop.mpr ⟨max K1 K2, fun k hk => ?_⟩
        have hk1 : K1 ≤ k + 4 := (le_max_left K1 K2).trans (hk.trans (Nat.le_add_right k 4))
        have hk2 : K2 ≤ k + 4 := (le_max_right K1 K2).trans (hk.trans (Nat.le_add_right k 4))
        have hNk1 : 2 / (1 - ‖p.1‖ ^ 2) < N k := lt_of_lt_of_le hK1 (by dsimp [N]; exact_mod_cast hk1)
        have hNk2 : p.2 < N k := lt_of_lt_of_le hK2 (by dsimp [N]; exact_mod_cast hk2)
        have hθ1 : θ k p.1 = 1 := by
          have h2 : 2 < N k * (1 - ‖p.1‖ ^ 2) := (div_lt_iff₀ h1mr).mp hNk1
          have hNpos : 0 < N k := by dsimp [N]; positivity
          have hle0 : N k * (‖p.1‖ ^ 2 - (1 - 2 / N k)) ≤ 0 := by
            have hexp : N k * (‖p.1‖ ^ 2 - (1 - 2 / N k)) = 2 - N k * (1 - ‖p.1‖ ^ 2) := by
              field_simp; ring
            linarith
          simp [θ, Real.smoothTransition.zero_of_nonpos hle0]
        have hζ1 : ζ k p.2 = 1 := by
          have hy : 0 < p.2 := hp.2
          simp [ζ, Real.smoothTransition.one_of_one_le (show 1 ≤ p.2 + 1 by linarith),
            Real.smoothTransition.zero_of_nonpos (show p.2 - N k ≤ 0 by linarith)]
        simp [ρ, hθ1, hζ1]
      simpa using (tendsto_const_nhds.congr' hev.symm).mul tendsto_const_nhds
  have hlim_errx : ∀ i : Fin 2, Tendsto (fun k => ∫ p in halfCylinder unitDisk,
      φ p * (ζ k p.2 * fderiv ℝ (θ k) p.1 (EuclideanSpace.single i (1 : ℝ)) * dvxFun i p)) atTop (𝓝 0) := by
    intro i
    rw [show (0 : ℝ) = ∫ _p in halfCylinder unitDisk, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence _
      (fun k => hφ.1.1.mul (hcont_errx k i).aestronglyMeasurable)
      (hφ.1.integrable_mul (memLp_exp_cyl.const_mul (2 * Kst * Kj1p * muVal ^ 2))).norm
      (fun k => by filter_upwards [ae_restrict_mem hmeas_cyl] with p hp using herrx_pw k i p hp) ?_
    filter_upwards [ae_restrict_mem hmeas_cyl] with p hp
    have hr : ‖p.1‖ < 1 := by simpa [unitDisk, Metric.mem_ball, dist_zero_right] using hp.1
    have h1mr : 0 < 1 - ‖p.1‖ ^ 2 := by nlinarith [norm_nonneg p.1]
    obtain ⟨K1, hK1⟩ := exists_nat_gt (2 / (1 - ‖p.1‖ ^ 2))
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ?_)
    refine ⟨K1, fun k hk => ?_⟩
    have hNk : 2 / (1 - ‖p.1‖ ^ 2) < N k :=
      lt_of_lt_of_le hK1 (by dsimp [N]; exact_mod_cast hk.trans (Nat.le_add_right k 4))
    have hNpos : 0 < N k := by dsimp [N]; positivity
    have hlt : ‖p.1‖ ^ 2 < 1 - 2 / N k := by
      have h1 : 2 < N k * (1 - ‖p.1‖ ^ 2) := (div_lt_iff₀ h1mr).mp hNk
      have h2 : 2 / N k < 1 - ‖p.1‖ ^ 2 := by rw [div_lt_iff₀ hNpos]; linarith
      linarith
    simp [(hdθ_dvx_bound k p i hp).2 hlt]
  have hlim_erry : Tendsto (fun k => ∫ p in halfCylinder unitDisk,
      φ p * (θ k p.1 * (-deriv Real.smoothTransition (p.2 - N k)) * dvyFun p)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _p in halfCylinder unitDisk, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence _
      (fun k => hφ.1.1.mul (hcont_erry k).aestronglyMeasurable)
      (hφ.1.integrable_mul (memLp_exp_cyl.const_mul (Kst * muVal))).norm
      (fun k => by filter_upwards [ae_restrict_mem hmeas_cyl] with p hp using herry_pw k p hp) ?_
    filter_upwards [ae_restrict_mem hmeas_cyl] with p _
    obtain ⟨K2, hK2⟩ := exists_nat_gt p.2
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ?_)
    refine ⟨K2, fun k hk => ?_⟩
    have hNk : p.2 < N k :=
      lt_of_lt_of_le hK2 (by dsimp [N]; exact_mod_cast hk.trans (Nat.le_add_right k 4))
    have hev : Real.smoothTransition =ᶠ[𝓝 (p.2 - N k)] fun _ => 0 := by
      filter_upwards [gt_mem_nhds (show p.2 - N k < 0 by linarith)] with s hs
        using Real.smoothTransition.zero_of_nonpos hs.le
    simp [hev.deriv_eq]
  have hlim_rhs : Tendsto
      (fun k => ∫ p in halfCylinder unitDisk, ρ k p * gradDot (gvFun p) (Gφ p)) atTop (𝓝 0) := by
    have h0 := ((hlim_errx 0).neg.sub (hlim_errx 1)).sub hlim_erry
    simp only [neg_zero, sub_zero] at h0
    exact h0.congr fun k => (hstep k).symm
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-! ### Section 5: Streamline flux tubes W_T and L^2 divergence -/

private noncomputable def streamIntegrand (ρ : ℝ) : ℝ :=
  j0 (muVal * ρ) / j1 (muVal * ρ)

private noncomputable def streamH (r : ℝ) : ℝ :=
  ∫ ρ in r..(1 / 5 : ℝ), streamIntegrand ρ

private lemma streamIntegrand_pos {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1 / 4) :
    0 < j0 (muVal * ρ) ∧ 0 < j1 (muVal * ρ) ∧ 3 / (2 * muVal * ρ) ≤ streamIntegrand ρ := by
  have hs0 : 0 < muVal * ρ := mul_pos muVal_pos h0
  have hs1 : muVal * ρ ≤ 1 := by nlinarith [muVal_lt_four]
  have hj0 : 3 / 4 ≤ j0 (muVal * ρ) := j0_ge_on_unit hs0.le hs1
  have hj1 := j1_bounds_on_unit hs0 hs1
  have hj1pos : 0 < j1 (muVal * ρ) := by linarith
  refine ⟨by linarith, hj1pos, ?_⟩
  simp only [streamIntegrand]
  calc 3 / (2 * muVal * ρ) = (3 / 4) / (muVal * ρ / 2) := by
        have : muVal * ρ ≠ 0 := hs0.ne'; field_simp; ring
    _ ≤ j0 (muVal * ρ) / j1 (muVal * ρ) := div_le_div₀ (by linarith) hj0 hj1pos hj1.2

private lemma contDiffOn_streamIntegrand :
    ContDiffOn ℝ (⊤ : ℕ∞) streamIntegrand (Set.Ioo (0 : ℝ) (1 / 4)) := fun _ hρ =>
  ((contDiff_j0.comp (contDiff_const.mul contDiff_id)).contDiffAt.div
    (contDiff_j1.comp (contDiff_const.mul contDiff_id)).contDiffAt
    (streamIntegrand_pos hρ.1 hρ.2).2.1.ne').contDiffWithinAt

private lemma hasDerivAt_streamH {r : ℝ} (h0 : 0 < r) (h1 : r < 1 / 4) :
    HasDerivAt streamH (-streamIntegrand r) r := by
  have hcont : ContinuousOn streamIntegrand (Set.Ioo (0 : ℝ) (1 / 4)) :=
    contDiffOn_streamIntegrand.continuousOn
  have hsub : Set.uIcc (1 / 5 : ℝ) r ⊆ Set.Ioo (0 : ℝ) (1 / 4) := by
    intro s hs
    rw [Set.mem_uIcc] at hs
    rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> constructor <;> linarith
  have hfun : streamH = fun s => - ∫ ρ in (1 / 5 : ℝ)..s, streamIntegrand ρ := by
    ext s; simp only [streamH]; exact intervalIntegral.integral_symm (1 / 5 : ℝ) s
  rw [hfun]
  have hmeas : StronglyMeasurableAtFilter streamIntegrand (𝓝 r) volume :=
    hcont.stronglyMeasurableAtFilter isOpen_Ioo r ⟨h0, h1⟩
  have hint : IntervalIntegrable streamIntegrand volume (1 / 5 : ℝ) r :=
    (hcont.mono hsub).intervalIntegrable
  have hca : ContinuousAt streamIntegrand r :=
    hcont.continuousAt (isOpen_Ioo.mem_nhds ⟨h0, h1⟩)
  exact (intervalIntegral.integral_hasDerivAt_right hint hmeas hca).neg

private lemma contDiffOn_streamH :
    ContDiffOn ℝ (⊤ : ℕ∞) streamH (Set.Ioo (0 : ℝ) (1 / 4)) := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero =>
    change ContDiffOn ℝ 0 streamH (Set.Ioo (0 : ℝ) (1 / 4))
    rw [contDiffOn_zero]
    exact fun r hr => (hasDerivAt_streamH hr.1 hr.2).continuousAt.continuousWithinAt
  | succ n _ =>
    rw [show (((n + 1 : ℕ) : WithTop ℕ∞)) = (n : ℕ) + 1 from rfl,
      contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
    refine ⟨fun r hr => (hasDerivAt_streamH hr.1 hr.2).differentiableAt.differentiableWithinAt,
      fun h => by simp at h, ?_⟩
    have hcongr : Set.EqOn (derivWithin streamH (Set.Ioo (0 : ℝ) (1 / 4)))
        (fun r => -streamIntegrand r) (Set.Ioo (0 : ℝ) (1 / 4)) := fun r hr => by
      rw [derivWithin_of_isOpen isOpen_Ioo hr, (hasDerivAt_streamH hr.1 hr.2).deriv]
    have hle_top : ((n : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
    exact ((contDiffOn_streamIntegrand.of_le hle_top).neg).congr hcongr

private lemma streamH_nonpos_of_ge {r : ℝ} (hr1 : 1 / 5 ≤ r) (hr2 : r < 1 / 4) :
    streamH r ≤ 0 := by
  rw [streamH, intervalIntegral.integral_symm, neg_nonpos]
  refine intervalIntegral.integral_nonneg hr1 fun ρ hρ => ?_
  have hp := streamIntegrand_pos (ρ := ρ) (by linarith [hρ.1]) (by linarith [hρ.2])
  dsimp only [streamIntegrand]; exact div_nonneg hp.1.le hp.2.1.le

private lemma streamH_lower_bound {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 5) :
    (3 / (2 * muVal)) * Real.log (1 / (5 * r)) ≤ streamH r := by
  have hint1 : IntervalIntegrable (fun ρ => 3 / (2 * muVal * ρ)) volume r (1 / 5 : ℝ) := by
    refine ContinuousOn.intervalIntegrable fun ρ hρ => ?_
    rw [Set.uIcc_of_le hr1] at hρ
    have hρp : 0 < ρ := by linarith [hρ.1]
    have hμp : 0 < muVal := muVal_pos
    exact (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
      (by dsimp; positivity)).continuousWithinAt
  have hint2 : IntervalIntegrable streamIntegrand volume r (1 / 5 : ℝ) :=
    (contDiffOn_streamIntegrand.continuousOn.mono fun ρ hρ => by
      rw [Set.uIcc_of_le hr1] at hρ
      exact ⟨by linarith [hρ.1], by linarith [hρ.2]⟩).intervalIntegrable
  have hle : ∫ ρ in r..(1 / 5 : ℝ), 3 / (2 * muVal * ρ) ≤ streamH r :=
    intervalIntegral.integral_mono_on hr1 hint1 hint2 fun ρ hρ =>
      (streamIntegrand_pos (by linarith [hρ.1]) (by linarith [hρ.2])).2.2
  have hftc : ∀ ρ ∈ Set.uIcc r (1 / 5 : ℝ),
      HasDerivAt (fun t => (3 / (2 * muVal)) * Real.log t) (3 / (2 * muVal * ρ)) ρ := by
    intro ρ hρ
    rw [Set.uIcc_of_le hr1] at hρ
    have hρp : 0 < ρ := by linarith [hρ.1]
    exact ((Real.hasDerivAt_log hρp.ne').const_mul (3 / (2 * muVal))).congr_deriv (by field_simp)
  have heval : ∫ ρ in r..(1 / 5 : ℝ), 3 / (2 * muVal * ρ) =
      (3 / (2 * muVal)) * Real.log (1 / (5 * r)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint1, ← mul_sub,
      ← Real.log_div (by norm_num) hr0.ne']
    congr 2; field_simp
  rwa [heval] at hle

private noncomputable def rMin (B : ℝ) : ℝ :=
  (1 / 5 : ℝ) * Real.exp (-(2 * muVal / 3) * (B + 1))

private lemma rMin_pos (B : ℝ) : 0 < rMin B := by simp only [rMin]; positivity

private lemma rMin_lt (B : ℝ) (hB : 0 ≤ B) : rMin B < 1 / 5 :=
  mul_lt_of_lt_one_right (by norm_num) (Real.exp_lt_one_iff.mpr (by nlinarith [muVal_pos]))

private lemma streamH_gt_of_le_rMin {B r : ℝ} (hB : 0 ≤ B) (hr0 : 0 < r) (hr : r ≤ rMin B) :
    B < streamH r := by
  have hlb := streamH_lower_bound hr0 (hr.trans (rMin_lt B hB).le)
  have hμp : 0 < muVal := muVal_pos
  have h2 : 1 / (5 * rMin B) = Real.exp ((2 * muVal / 3) * (B + 1)) := by
    simp only [rMin]
    rw [show -(2 * muVal / 3) * (B + 1) = -((2 * muVal / 3) * (B + 1)) by ring, Real.exp_neg]
    field_simp
  have hlog : (2 * muVal / 3) * (B + 1) ≤ Real.log (1 / (5 * r)) :=
    calc (2 * muVal / 3) * (B + 1) = Real.log (1 / (5 * rMin B)) := by rw [h2, Real.log_exp]
      _ ≤ Real.log (1 / (5 * r)) := Real.log_le_log (by rw [h2]; positivity)
          (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hprod : B + 1 ≤ (3 / (2 * muVal)) * Real.log (1 / (5 * r)) :=
    calc B + 1 = (3 / (2 * muVal)) * ((2 * muVal / 3) * (B + 1)) := by
          have : muVal ≠ 0 := muVal_pos.ne'; field_simp
      _ ≤ (3 / (2 * muVal)) * Real.log (1 / (5 * r)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
  linarith

private noncomputable def chiBump (t : ℝ) : ℝ :=
  expNegInvGlue t * expNegInvGlue (1 - t)

private lemma contDiff_chiBump : ContDiff ℝ (⊤ : ℕ∞) chiBump :=
  expNegInvGlue.contDiff.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

private lemma chiBump_nonneg (t : ℝ) : 0 ≤ chiBump t :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

private lemma chiBump_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : 0 < chiBump t :=
  mul_pos (expNegInvGlue.pos_of_pos h0) (expNegInvGlue.pos_of_pos (by linarith))

private lemma chiBump_eq_zero_of_notMem {t : ℝ} (ht : t ∉ Set.Ioo (0 : ℝ) 1) : chiBump t = 0 := by
  by_cases h0 : t ≤ 0
  · simp [chiBump, expNegInvGlue.zero_of_nonpos h0]
  · push Not at h0
    have h1 : 1 ≤ t := by by_contra h; exact ht ⟨h0, by linarith⟩
    simp [chiBump, expNegInvGlue.zero_of_nonpos (show 1 - t ≤ 0 by linarith)]

private noncomputable def etaCut (T y : ℝ) : ℝ :=
  Real.smoothTransition (y + 1) * (1 - Real.smoothTransition (y - T))

private noncomputable def bTube (T : ℝ) (p : E2 × ℝ) : ℝ :=
  if 0 < ‖p.1‖ ∧ ‖p.1‖ < 1 / 4 then chiBump (T + 2 - p.2 - streamH ‖p.1‖) else 0

private noncomputable def wTube (T : ℝ) (p : E2 × ℝ) : ℝ :=
  etaCut T p.2 * bTube T p

private lemma wTube_smoothTest {T : ℝ} (hT : 0 ≤ T) :
    IsSmoothTestOn (unitDisk ×ˢ Set.univ) (wTube T) := by
  let r0 : ℝ := rMin (T + 4)
  have hr0_pos : 0 < r0 := rMin_pos (T + 4)
  have hr0_lt : r0 < 1 / 5 := rMin_lt (T + 4) (by linarith)
  have hη_smooth : ContDiff ℝ (⊤ : ℕ∞) (etaCut T) :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))
  have hη_zero : ∀ y : ℝ, (y ≤ -1 ∨ T + 1 ≤ y) → etaCut T y = 0 := by
    intro y hy
    rcases hy with h | h
    · simp [etaCut, Real.smoothTransition.zero_of_nonpos (show y + 1 ≤ 0 by linarith)]
    · simp [etaCut, Real.smoothTransition.one_of_one_le (show 1 ≤ y - T by linarith)]
  have hb_zero_small : ∀ p : E2 × ℝ, ‖p.1‖ ≤ r0 → -2 < p.2 → bTube T p = 0 := by
    intro p hr hy
    by_cases h0 : 0 < ‖p.1‖
    · have hlt : ‖p.1‖ < 1 / 4 := by linarith
      rw [bTube, if_pos ⟨h0, hlt⟩]
      exact chiBump_eq_zero_of_notMem fun hmem => by
        linarith [streamH_gt_of_le_rMin (by linarith : 0 ≤ T + 4) h0 hr, hmem.1]
    · rw [bTube, if_neg (fun h => h0 h.1)]
  have hb_zero_large : ∀ p : E2 × ℝ, 1 / 5 ≤ ‖p.1‖ → p.2 < T + 1 → bTube T p = 0 := by
    intro p hr hy
    by_cases hlt : ‖p.1‖ < 1 / 4
    · have h0 : 0 < ‖p.1‖ := by linarith
      rw [bTube, if_pos ⟨h0, hlt⟩]
      exact chiBump_eq_zero_of_notMem fun hmem => by
        linarith [streamH_nonpos_of_ge hr hlt, hmem.2]
    · rw [bTube, if_neg (fun h => hlt h.2)]
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (wTube T) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hy : T + 1 < p.2
    · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hy] with q hq
      change etaCut T q.2 * bTube T q = 0
      rw [hη_zero q.2 (Or.inr hq.le), zero_mul]
    · push Not at hy
      by_cases hy_lo : p.2 < -1
      · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hy_lo] with q hq
        change etaCut T q.2 * bTube T q = 0
        rw [hη_zero q.2 (Or.inl hq.le), zero_mul]
      · push Not at hy_lo
        by_cases hr_lo : ‖p.1‖ < r0
        · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
          have hopen : IsOpen {q : E2 × ℝ | ‖q.1‖ < r0 ∧ -2 < q.2} :=
            (isOpen_lt continuous_fst.norm continuous_const).inter
              (isOpen_lt continuous_const continuous_snd)
          filter_upwards [hopen.mem_nhds ⟨hr_lo, by linarith⟩] with q hq
          change etaCut T q.2 * bTube T q = 0
          rw [hb_zero_small q hq.1.le hq.2, mul_zero]
        · by_cases hr_hi : 1 / 5 < ‖p.1‖
          · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
            filter_upwards [(isOpen_lt continuous_const continuous_fst.norm).mem_nhds hr_hi] with q hq
            change etaCut T q.2 * bTube T q = 0
            by_cases hqy : q.2 < T + 1
            · rw [hb_zero_large q hq.le hqy, mul_zero]
            · rw [hη_zero q.2 (Or.inr (by linarith)), zero_mul]
          · push Not at hr_lo hr_hi
            have hp_ann : 0 < ‖p.1‖ ∧ ‖p.1‖ < 1 / 4 := ⟨by linarith, by linarith⟩
            have hnorm_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : E2 × ℝ => ‖q.1‖) p := by
              have heq : (fun q : E2 × ℝ => ‖q.1‖) = fun q : E2 × ℝ => Real.sqrt (‖q.1‖ ^ 2) := by
                ext q; exact (Real.sqrt_sq (norm_nonneg q.1)).symm
              rw [heq]
              exact (contDiff_norm_sq.comp contDiff_fst).contDiffAt.sqrt (pow_ne_zero 2 hp_ann.1.ne')
            have hH_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : E2 × ℝ => streamH ‖q.1‖) p :=
              ContDiffAt.comp (g := streamH) (f := fun q : E2 × ℝ => ‖q.1‖) p
                (contDiffOn_streamH.contDiffAt (isOpen_Ioo.mem_nhds hp_ann)) hnorm_cd
            have hcore : ContDiffAt ℝ (⊤ : ℕ∞)
                (fun q : E2 × ℝ => etaCut T q.2 * chiBump (T + 2 - q.2 - streamH ‖q.1‖)) p :=
              (hη_smooth.comp contDiff_snd).contDiffAt.mul
                (contDiff_chiBump.contDiffAt.comp p
                  ((contDiffAt_const.sub contDiff_snd.contDiffAt).sub hH_cd))
            refine hcore.congr_of_eventuallyEq ?_
            have hopen : IsOpen {q : E2 × ℝ | 0 < ‖q.1‖ ∧ ‖q.1‖ < 1 / 4} :=
              (isOpen_lt continuous_const continuous_fst.norm).inter
                (isOpen_lt continuous_fst.norm continuous_const)
            filter_upwards [hopen.mem_nhds hp_ann] with q hq
            rw [wTube, bTube, if_pos hq]
  let K : Set (E2 × ℝ) := Metric.closedBall (0 : E2) (1 / 5) ×ˢ Set.Icc (-1 : ℝ) (T + 1)
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hsupp : Function.support (wTube T) ⊆ K := by
    intro p hp
    rw [Function.mem_support] at hp
    have hy1 : -1 < p.2 := by
      by_contra h; exact hp (by simp [wTube, hη_zero p.2 (Or.inl (by linarith))])
    have hy2 : p.2 < T + 1 := by
      by_contra h; exact hp (by simp [wTube, hη_zero p.2 (Or.inr (by linarith))])
    have hr : ‖p.1‖ ≤ 1 / 5 := by
      by_contra h; push Not at h
      exact hp (by simp [wTube, hb_zero_large p h.le hy2])
    exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hr, ⟨hy1.le, hy2.le⟩⟩
  refine ⟨hsmooth, HasCompactSupport.of_support_subset_isCompact hKc hsupp,
    (closure_minimal hsupp hKc.isClosed).trans fun p hp => ⟨?_, trivial⟩⟩
  rw [unitDisk, Metric.mem_ball, dist_zero_right]
  have : ‖p.1‖ ≤ 1 / 5 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp.1
  linarith

private noncomputable def mWeight (T : ℝ) (p : E2 × ℝ) : ℝ :=
  deriv Real.smoothTransition (p.2 - T) * bTube T p * dvyFun p

private lemma divergence_wTube_gv {T : ℝ} (hT : 0 ≤ T) (p : E2 × ℝ)
    (hp : p ∈ halfCylinder unitDisk) :
    fderiv ℝ (fun x => wTube T (x, p.2) * dvxFun 0 (x, p.2)) p.1 (EuclideanSpace.single 0 (1 : ℝ)) +
      fderiv ℝ (fun x => wTube T (x, p.2) * dvxFun 1 (x, p.2)) p.1 (EuclideanSpace.single 1 (1 : ℝ)) +
      deriv (fun y => wTube T (p.1, y) * dvyFun (p.1, y)) p.2 = -mWeight T p := by
  have hw := (wTube_smoothTest hT).1
  have hdx : ∀ i : Fin 2,
      fderiv ℝ (fun x => wTube T (x, p.2) * dvxFun i (x, p.2)) p.1 (EuclideanSpace.single i (1 : ℝ)) =
        fderiv ℝ (fun x => wTube T (x, p.2)) p.1 (EuclideanSpace.single i (1 : ℝ)) * dvxFun i p +
          wTube T p * fderiv ℝ (fun x => dvxFun i (x, p.2)) p.1 (EuclideanSpace.single i (1 : ℝ)) := by
    intro i
    have h1 : DifferentiableAt ℝ (fun x => wTube T (x, p.2)) p.1 :=
      (hw.comp (contDiff_id.prodMk (contDiff_const (c := p.2)))).differentiable infty_ne_zero p.1
    have h2 : DifferentiableAt ℝ (fun x => dvxFun i (x, p.2)) p.1 :=
      ((contDiff_dvxFun i).comp (contDiff_id.prodMk (contDiff_const (c := p.2)))).differentiable
        infty_ne_zero p.1
    change fderiv ℝ ((fun x => wTube T (x, p.2)) * (fun x => dvxFun i (x, p.2))) p.1 _ = _
    rw [(h1.hasFDerivAt.mul h2.hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hdy : deriv (fun y => wTube T (p.1, y) * dvyFun (p.1, y)) p.2 =
      deriv (fun y => wTube T (p.1, y)) p.2 * dvyFun p +
        wTube T p * deriv (fun y => dvyFun (p.1, y)) p.2 := by
    have h1 := ((hw.comp ((contDiff_const (c := p.1)).prodMk contDiff_id)).differentiable
      infty_ne_zero p.2).hasDerivAt
    have h2 := ((contDiff_dvyFun.comp ((contDiff_const (c := p.1)).prodMk contDiff_id)).differentiable
      infty_ne_zero p.2).hasDerivAt
    exact (h1.mul h2).deriv
  rw [hdx 0, hdx 1, hdy]
  suffices htrans :
      fderiv ℝ (fun x => wTube T (x, p.2)) p.1 (EuclideanSpace.single 0 (1 : ℝ)) * dvxFun 0 p +
        fderiv ℝ (fun x => wTube T (x, p.2)) p.1 (EuclideanSpace.single 1 (1 : ℝ)) * dvxFun 1 p +
        deriv (fun y => wTube T (p.1, y)) p.2 * dvyFun p = -mWeight T p by
    linear_combination htrans + wTube T p * laplacian_vFun p
  have hη_deriv : HasDerivAt (etaCut T) (-deriv Real.smoothTransition (p.2 - T)) p.2 := by
    have hev : etaCut T =ᶠ[𝓝 p.2] fun y => 1 - Real.smoothTransition (y - T) := by
      filter_upwards [lt_mem_nhds hp.2] with y hy
      simp [etaCut, Real.smoothTransition.one_of_one_le (show 1 ≤ y + 1 by linarith)]
    have h1 := ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable
      infty_ne_zero (p.2 - T)).hasDerivAt
    have hst1 : HasDerivAt (fun y => 1 - Real.smoothTransition (y - T))
        (-deriv Real.smoothTransition (p.2 - T)) p.2 := by
      simpa [sub_eq_add_neg] using
        (h1.comp p.2 ((hasDerivAt_id' p.2).sub_const T)).neg.const_add (1 : ℝ)
    exact hst1.congr_of_eventuallyEq hev
  by_cases hann : 0 < ‖p.1‖ ∧ ‖p.1‖ < 1 / 4
  · let α : ℝ := T + 2 - p.2 - streamH ‖p.1‖
    have hpx_ne : p.1 ≠ 0 := norm_pos_iff.mp hann.1
    have hbx : ∀ i : Fin 2,
        fderiv ℝ (fun x => wTube T (x, p.2)) p.1 (EuclideanSpace.single i (1 : ℝ)) =
          etaCut T p.2 * (deriv chiBump α * streamIntegrand ‖p.1‖ * (p.1 i / ‖p.1‖)) := by
      intro i
      have hwx : DifferentiableAt ℝ (fun x => wTube T (x, p.2)) p.1 :=
        (hw.comp (contDiff_id.prodMk (contDiff_const (c := p.2)))).differentiable infty_ne_zero p.1
      rw [fderiv_single_eq_deriv hwx i]
      have hnorm_d : HasDerivAt
          (fun t : ℝ => ‖p.1 + t • (EuclideanSpace.single i (1 : ℝ) : E2)‖) (p.1 i / ‖p.1‖) 0 := by
        have heq : (fun t : ℝ => ‖p.1 + t • (EuclideanSpace.single i (1 : ℝ) : E2)‖) =
            fun t : ℝ => Real.sqrt (‖p.1 + t • (EuclideanSpace.single i (1 : ℝ) : E2)‖ ^ 2) := by
          ext t; exact (Real.sqrt_sq (norm_nonneg _)).symm
        rw [heq]
        refine ((hasDerivAt_norm_sq_dir p.1 i).sqrt (by simp [hann.1.ne'])).congr_deriv ?_
        simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg p.1)]
        have : ‖p.1‖ ≠ 0 := hann.1.ne'; field_simp
      have hHd : HasDerivAt
          (fun t : ℝ => streamH ‖p.1 + t • (EuclideanSpace.single i (1 : ℝ) : E2)‖)
          (-streamIntegrand ‖p.1‖ * (p.1 i / ‖p.1‖)) 0 := by
        have h : HasDerivAt streamH (-streamIntegrand ‖p.1‖)
            ‖p.1 + (0 : ℝ) • (EuclideanSpace.single i (1 : ℝ) : E2)‖ := by
          simpa using hasDerivAt_streamH hann.1 hann.2
        exact h.comp 0 hnorm_d
      have harg : HasDerivAt
          (fun t : ℝ => T + 2 - p.2 - streamH ‖p.1 + t • (EuclideanSpace.single i (1 : ℝ) : E2)‖)
          (streamIntegrand ‖p.1‖ * (p.1 i / ‖p.1‖)) 0 :=
        (hHd.neg.const_add (T + 2 - p.2)).congr_deriv (by simp)
      have hc : HasDerivAt chiBump (deriv chiBump α)
          (T + 2 - p.2 - streamH ‖p.1 + (0 : ℝ) • (EuclideanSpace.single i (1 : ℝ) : E2)‖) := by
        simpa [α] using (contDiff_chiBump.differentiable infty_ne_zero α).hasDerivAt
      have hcd0 : HasDerivAt
          (fun t : ℝ => chiBump (T + 2 - p.2 - streamH ‖p.1 + t • (EuclideanSpace.single i (1 : ℝ) : E2)‖))
          (deriv chiBump α * (streamIntegrand ‖p.1‖ * (p.1 i / ‖p.1‖))) 0 :=
        HasDerivAt.comp (h₂ := chiBump) 0 hc harg
      have hcd : HasDerivAt
          (fun t : ℝ => etaCut T p.2 *
            chiBump (T + 2 - p.2 - streamH ‖p.1 + t • (EuclideanSpace.single i (1 : ℝ) : E2)‖))
          (etaCut T p.2 * (deriv chiBump α * streamIntegrand ‖p.1‖ * (p.1 i / ‖p.1‖))) 0 :=
        (hcd0.const_mul (etaCut T p.2)).congr_deriv (by ring)
      have hev : (fun t : ℝ => wTube T (p.1 + t • (EuclideanSpace.single i (1 : ℝ) : E2), p.2)) =ᶠ[𝓝 0]
          fun t : ℝ => etaCut T p.2 *
            chiBump (T + 2 - p.2 - streamH ‖p.1 + t • (EuclideanSpace.single i (1 : ℝ) : E2)‖) := by
        have hcont : Continuous (fun t : ℝ => ‖p.1 + t • (EuclideanSpace.single i (1 : ℝ) : E2)‖) :=
          (continuous_const.add (continuous_id.smul continuous_const)).norm
        have hopen : IsOpen {t : ℝ | 0 < ‖p.1 + t • (EuclideanSpace.single i (1 : ℝ) : E2)‖ ∧
            ‖p.1 + t • (EuclideanSpace.single i (1 : ℝ) : E2)‖ < 1 / 4} :=
          (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)
        filter_upwards [hopen.mem_nhds (by simpa using hann)] with t ht
        rw [wTube, bTube, if_pos ht]
      exact (hcd.congr_of_eventuallyEq hev).deriv
    have hby : deriv (fun y => wTube T (p.1, y)) p.2 =
        -deriv Real.smoothTransition (p.2 - T) * bTube T p +
          etaCut T p.2 * (-deriv chiBump α) := by
      have heq : (fun y => wTube T (p.1, y)) =
          fun y => etaCut T y * chiBump (T + 2 - y - streamH ‖p.1‖) := by
        ext y; rw [wTube, bTube, if_pos hann]
      rw [heq]
      have ha : HasDerivAt (fun y => T + 2 - y - streamH ‖p.1‖) (-1) p.2 :=
        (((hasDerivAt_id' p.2).neg.const_add (T + 2)).sub_const (streamH ‖p.1‖)).congr_deriv (by simp)
      have hc : HasDerivAt chiBump (deriv chiBump α) (T + 2 - p.2 - streamH ‖p.1‖) :=
        (contDiff_chiBump.differentiable infty_ne_zero α).hasDerivAt
      have hcb0 : HasDerivAt (fun y => chiBump (T + 2 - y - streamH ‖p.1‖))
          (deriv chiBump α * (-1)) p.2 := HasDerivAt.comp (h₂ := chiBump) p.2 hc ha
      have hcb : HasDerivAt (fun y => chiBump (T + 2 - y - streamH ‖p.1‖))
          (-deriv chiBump α) p.2 := hcb0.congr_deriv (by ring)
      have hbval : bTube T p = chiBump α := by rw [bTube, if_pos hann]
      rw [hbval]
      exact (hη_deriv.mul hcb).deriv
    rw [hbx 0, hbx 1, hby]
    simp only [dvxFun, dphiFun_eq_j1 _ hpx_ne, dvyFun, phiFun_eq_j0, streamIntegrand, mWeight]
    have hj1ne : j1 (muVal * ‖p.1‖) ≠ 0 := (streamIntegrand_pos hann.1 hann.2).2.1.ne'
    have hrne : ‖p.1‖ ≠ 0 := hann.1.ne'
    have hnsq := norm_sq_e2 p.1
    have hcancel : (j0 (muVal * ‖p.1‖) / j1 (muVal * ‖p.1‖)) * j1 (muVal * ‖p.1‖) =
        j0 (muVal * ‖p.1‖) := div_mul_cancel₀ _ hj1ne
    have hrad : (p.1 0 / ‖p.1‖) * (p.1 0 / ‖p.1‖) + (p.1 1 / ‖p.1‖) * (p.1 1 / ‖p.1‖) = 1 := by
      field_simp; linarith
    calc etaCut T p.2 * (deriv chiBump α * (j0 (muVal * ‖p.1‖) / j1 (muVal * ‖p.1‖)) *
            (p.1 0 / ‖p.1‖)) * (-(1 / 2) * Real.exp (-muVal * p.2) *
            (-muVal * j1 (muVal * ‖p.1‖) * (p.1 0 / ‖p.1‖))) +
          etaCut T p.2 * (deriv chiBump α * (j0 (muVal * ‖p.1‖) / j1 (muVal * ‖p.1‖)) *
            (p.1 1 / ‖p.1‖)) * (-(1 / 2) * Real.exp (-muVal * p.2) *
            (-muVal * j1 (muVal * ‖p.1‖) * (p.1 1 / ‖p.1‖))) +
          (-deriv Real.smoothTransition (p.2 - T) * bTube T p +
            etaCut T p.2 * -deriv chiBump α) *
            (1 / 2 * muVal * Real.exp (-muVal * p.2) * j0 (muVal * ‖p.1‖))
        = etaCut T p.2 * deriv chiBump α * (1 / 2 * muVal * Real.exp (-muVal * p.2)) *
            (((j0 (muVal * ‖p.1‖) / j1 (muVal * ‖p.1‖)) * j1 (muVal * ‖p.1‖)) *
              ((p.1 0 / ‖p.1‖) * (p.1 0 / ‖p.1‖) + (p.1 1 / ‖p.1‖) * (p.1 1 / ‖p.1‖)) -
              j0 (muVal * ‖p.1‖)) -
          deriv Real.smoothTransition (p.2 - T) * bTube T p *
            (1 / 2 * muVal * Real.exp (-muVal * p.2) * j0 (muVal * ‖p.1‖)) := by ring
      _ = -(deriv Real.smoothTransition (p.2 - T) * bTube T p *
            (1 / 2 * muVal * Real.exp (-muVal * p.2) * j0 (muVal * ‖p.1‖))) := by
          rw [hcancel, hrad, mul_one, sub_self, mul_zero, zero_sub]
  · have hb0 : bTube T p = 0 := by rw [bTube, if_neg hann]
    have hzero_nbhd : wTube T =ᶠ[𝓝 p] fun _ => 0 := by
      by_cases h0 : p.1 = 0
      · have hopen : IsOpen {q : E2 × ℝ | ‖q.1‖ < rMin (T + 4) ∧ 0 < q.2} :=
          (isOpen_lt continuous_fst.norm continuous_const).inter
            (isOpen_lt continuous_const continuous_snd)
        filter_upwards [hopen.mem_nhds ⟨by simp [h0, rMin_pos], hp.2⟩] with q hq
        change etaCut T q.2 * bTube T q = 0
        by_cases hq0 : 0 < ‖q.1‖
        · have hlt : ‖q.1‖ < 1 / 4 :=
            lt_trans hq.1 (lt_trans (rMin_lt _ (by linarith)) (by norm_num))
          have hgt := streamH_gt_of_le_rMin (by linarith : 0 ≤ T + 4) hq0 hq.1.le
          rw [bTube, if_pos ⟨hq0, hlt⟩,
            chiBump_eq_zero_of_notMem (fun hm => by linarith [hm.1, hq.2]), mul_zero]
        · rw [bTube, if_neg (fun h => hq0 h.1), mul_zero]
      · have hpos : 0 < ‖p.1‖ := norm_pos_iff.mpr h0
        have hge : 1 / 4 ≤ ‖p.1‖ := by by_contra h; exact hann ⟨hpos, by linarith⟩
        filter_upwards [(isOpen_lt continuous_const continuous_fst.norm).mem_nhds
          (show (1 / 5 : ℝ) < ‖p.1‖ by linarith)] with q hq
        change etaCut T q.2 * bTube T q = 0
        by_cases hqy : q.2 < T + 1
        · by_cases hql : ‖q.1‖ < 1 / 4
          · have hq0 : 0 < ‖q.1‖ := by linarith
            have hle := streamH_nonpos_of_ge hq.le hql
            rw [bTube, if_pos ⟨hq0, hql⟩,
              chiBump_eq_zero_of_notMem (fun hm => by linarith [hm.2]), mul_zero]
          · rw [bTube, if_neg (fun h => hql h.2), mul_zero]
        · simp [etaCut, Real.smoothTransition.one_of_one_le (show 1 ≤ q.2 - T by linarith)]
    have hfx : ∀ i : Fin 2, fderiv ℝ (fun x => wTube T (x, p.2)) p.1 (EuclideanSpace.single i (1 : ℝ)) = 0 := by
      intro i
      have hev : (fun x => wTube T (x, p.2)) =ᶠ[𝓝 p.1] fun _ => 0 :=
        hzero_nbhd.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
      rw [hev.fderiv_eq]; simp
    have hfy : deriv (fun y => wTube T (p.1, y)) p.2 = 0 := by
      have hev : (fun y => wTube T (p.1, y)) =ᶠ[𝓝 p.2] fun _ => 0 :=
        hzero_nbhd.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
      rw [hev.deriv_eq]; simp
    simp [hfx 0, hfx 1, hfy, mWeight, hb0]

private lemma deriv_smoothTransition_nonneg (t : ℝ) : 0 ≤ deriv Real.smoothTransition t :=
  Real.smoothTransition.monotone.deriv_nonneg

private lemma mWeight_properties {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (mWeight T) (halfCylinder unitDisk) ∧
    (∀ p ∈ halfCylinder unitDisk, 0 ≤ mWeight T p) ∧
    (∀ p ∈ halfCylinder unitDisk, mWeight T p ≠ 0 → T < p.2 ∧ p.2 < T + 1) ∧
    (∀ x ∈ unitDisk, ∀ τ : ℝ, 0 < τ →
      mWeight T (x, T + τ) = Real.exp (-muVal * T) * mWeight 0 (x, τ)) := by
  have hw := (wTube_smoothTest hT).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hfun : Set.EqOn (mWeight T) (fun p => -(
        fderiv ℝ (wTube T * dvxFun 0) p (EuclideanSpace.single 0 (1 : ℝ), 0) +
        fderiv ℝ (wTube T * dvxFun 1) p (EuclideanSpace.single 1 (1 : ℝ), 0) +
        fderiv ℝ (wTube T * dvyFun) p (0, 1))) (halfCylinder unitDisk) := by
      intro p hp
      have h := divergence_wTube_gv hT p hp
      have hx0 := congr_fun (fderiv_slice_x_eq (hw.mul (contDiff_dvxFun 0)) 0) p
      have hx1 := congr_fun (fderiv_slice_x_eq (hw.mul (contDiff_dvxFun 1)) 1) p
      have hy := congr_fun (deriv_slice_y_eq (hw.mul contDiff_dvyFun)) p
      have hsum_eq :
          fderiv ℝ (wTube T * dvxFun 0) p (EuclideanSpace.single 0 (1 : ℝ), 0) +
          fderiv ℝ (wTube T * dvxFun 1) p (EuclideanSpace.single 1 (1 : ℝ), 0) +
          fderiv ℝ (wTube T * dvyFun) p (0, 1) = -mWeight T p := by
        rw [← h, hx0, hx1, hy]; rfl
      dsimp only; linarith
    have hcont : Continuous (fun p => -(
        fderiv ℝ (wTube T * dvxFun 0) p (EuclideanSpace.single 0 (1 : ℝ), 0) +
        fderiv ℝ (wTube T * dvxFun 1) p (EuclideanSpace.single 1 (1 : ℝ), 0) +
        fderiv ℝ (wTube T * dvyFun) p (0, 1))) :=
      (((((hw.mul (contDiff_dvxFun 0)).continuous_fderiv infty_ne_zero).clm_apply
        continuous_const).add
        (((hw.mul (contDiff_dvxFun 1)).continuous_fderiv infty_ne_zero).clm_apply
          continuous_const)).add
        (((hw.mul contDiff_dvyFun).continuous_fderiv infty_ne_zero).clm_apply
          continuous_const)).neg
    exact hcont.continuousOn.congr hfun
  · intro p _
    simp only [mWeight]
    by_cases hann : 0 < ‖p.1‖ ∧ ‖p.1‖ < 1 / 4
    · have hb : 0 ≤ bTube T p := by rw [bTube, if_pos hann]; exact chiBump_nonneg _
      have hdv : 0 ≤ dvyFun p := by
        have hμp := muVal_pos
        simp only [dvyFun, phiFun_eq_j0]
        have := (streamIntegrand_pos hann.1 hann.2).1.le
        positivity
      exact mul_nonneg (mul_nonneg (deriv_smoothTransition_nonneg _) hb) hdv
    · rw [bTube, if_neg hann]; simp
  · intro p _ hne
    have hst_ne : deriv Real.smoothTransition (p.2 - T) ≠ 0 := fun h => hne (by simp [mWeight, h])
    have hcd : Continuous (deriv Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv one_le_infty
    constructor
    · by_contra hle; push Not at hle
      by_cases hlt : p.2 - T < 0
      · have hev : Real.smoothTransition =ᶠ[𝓝 (p.2 - T)] fun _ => 0 := by
          filter_upwards [gt_mem_nhds hlt] with s hs using Real.smoothTransition.zero_of_nonpos hs.le
        exact hst_ne (by simpa using hev.deriv_eq)
      · have heq : p.2 - T = 0 := by linarith
        have h0 : deriv Real.smoothTransition 0 = 0 := by
          refine tendsto_nhds_unique (hcd.continuousAt.tendsto.comp
            (show Tendsto (fun n : ℕ => -(1 / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) by
              simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg))
            (tendsto_const_nhds.congr fun n => ?_)
          have hneg : -(1 / ((n + 1 : ℕ) : ℝ)) < 0 := neg_neg_of_pos (by positivity)
          have hev : Real.smoothTransition =ᶠ[𝓝 (-(1 / ((n + 1 : ℕ) : ℝ)))] fun _ => 0 := by
            filter_upwards [gt_mem_nhds hneg] with s hs using Real.smoothTransition.zero_of_nonpos hs.le
          symm; simpa using hev.deriv_eq
        exact hst_ne (heq ▸ h0)
    · by_contra hge; push Not at hge
      by_cases hgt : 1 < p.2 - T
      · have hev : Real.smoothTransition =ᶠ[𝓝 (p.2 - T)] fun _ => 1 := by
          filter_upwards [lt_mem_nhds hgt] with s hs using Real.smoothTransition.one_of_one_le hs.le
        exact hst_ne (by simpa using hev.deriv_eq)
      · have heq : p.2 - T = 1 := by linarith
        have h1 : deriv Real.smoothTransition 1 = 0 := by
          refine tendsto_nhds_unique (hcd.continuousAt.tendsto.comp
            (show Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) by
              simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
                (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))))
            (tendsto_const_nhds.congr fun n => ?_)
          have hpos : (1 : ℝ) < 1 + 1 / ((n + 1 : ℕ) : ℝ) := lt_add_of_pos_right 1 (by positivity)
          have hev : Real.smoothTransition =ᶠ[𝓝 ((1 : ℝ) + 1 / ((n + 1 : ℕ) : ℝ))] fun _ => 1 := by
            filter_upwards [lt_mem_nhds hpos] with s hs using Real.smoothTransition.one_of_one_le hs.le
          symm; simpa using hev.deriv_eq
        exact hst_ne (heq ▸ h1)
  · intro x _ τ _
    simp only [mWeight, add_sub_cancel_left, sub_zero, bTube, dvyFun]
    have hexp : Real.exp (-muVal * (T + τ)) = Real.exp (-muVal * T) * Real.exp (-muVal * τ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hshift : T + 2 - (T + τ) - streamH ‖x‖ = 0 + 2 - τ - streamH ‖x‖ := by ring
    rw [hexp, hshift]
    by_cases hann : 0 < ‖x‖ ∧ ‖x‖ < 1 / 4
    · rw [if_pos hann]; ring
    · rw [if_neg hann]; ring

private lemma mWeight_memLp {T : ℝ} (hT : 0 ≤ T) :
    MemLp (mWeight T) 2 (volume.restrict (halfCylinder unitDisk)) ∧
    IntegrableOn (mWeight T) (halfCylinder unitDisk) volume := by
  have hw := wTube_smoothTest hT
  let divF : E2 × ℝ → ℝ := fun p => -(
    fderiv ℝ (wTube T * dvxFun 0) p (EuclideanSpace.single 0 (1 : ℝ), 0) +
    fderiv ℝ (wTube T * dvxFun 1) p (EuclideanSpace.single 1 (1 : ℝ), 0) +
    fderiv ℝ (wTube T * dvyFun) p (0, 1))
  have hdiv_eq : Set.EqOn (mWeight T) divF (halfCylinder unitDisk) := by
    intro p hp
    have h := divergence_wTube_gv hT p hp
    have hx0 := congr_fun (fderiv_slice_x_eq (hw.1.mul (contDiff_dvxFun 0)) 0) p
    have hx1 := congr_fun (fderiv_slice_x_eq (hw.1.mul (contDiff_dvxFun 1)) 1) p
    have hy := congr_fun (deriv_slice_y_eq (hw.1.mul contDiff_dvyFun)) p
    have hsum_eq :
        fderiv ℝ (wTube T * dvxFun 0) p (EuclideanSpace.single 0 (1 : ℝ), 0) +
        fderiv ℝ (wTube T * dvxFun 1) p (EuclideanSpace.single 1 (1 : ℝ), 0) +
        fderiv ℝ (wTube T * dvyFun) p (0, 1) = -mWeight T p := by
      rw [← h, hx0, hx1, hy]; rfl
    dsimp only [divF]; linarith
  have h0 := memLp_fderiv_test (hw.1.mul (contDiff_dvxFun 0)) hw.2.1.mul_right
    (EuclideanSpace.single 0 (1 : ℝ), 0)
  have h1 := memLp_fderiv_test (hw.1.mul (contDiff_dvxFun 1)) hw.2.1.mul_right
    (EuclideanSpace.single 1 (1 : ℝ), 0)
  have h2 := memLp_fderiv_test (hw.1.mul contDiff_dvyFun) hw.2.1.mul_right (0, 1)
  have hmeas : MeasurableSet (halfCylinder unitDisk) :=
    (Metric.isOpen_ball.prod isOpen_Ioi).measurableSet
  have hae : divF =ᵐ[volume.restrict (halfCylinder unitDisk)] mWeight T := by
    filter_upwards [ae_restrict_mem hmeas] with p hp using (hdiv_eq hp).symm
  exact ⟨(((h0.1.add h1.1).add h2.1).neg).ae_eq hae,
    (((h0.2.add h1.2).add h2.2).neg).congr_fun (fun p hp => (hdiv_eq hp).symm) hmeas⟩

private lemma flux_identity_U {T : ℝ} (hT : 0 ≤ T)
    {U : E2 × ℝ → ℝ} {GU : E2 × ℝ → E2 × ℝ} {u : E2 → ℝ}
    (hU : IsWeakGradOn unitDisk U GU) (htr : HasBoundaryTrace unitDisk U GU u) :
    ∫ p in halfCylinder unitDisk, U p * mWeight T p =
      (∫ p in halfCylinder unitDisk, wTube T p * gradDot (gvFun p) (GU p)) +
      (∫ x in unitDisk, u x * (wTube T (x, 0) * dvyFun (x, 0))) := by
  have hw := wTube_smoothTest hT
  have htest : ∀ {g : E2 × ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g →
      IsSmoothTestOn (unitDisk ×ˢ Set.univ) (fun p => wTube T p * g p) := fun hg =>
    ⟨hw.1.mul hg, hw.2.1.mul_right, tsupport_mul_subset_left.trans hw.2.2⟩
  have hx0 := weakGrad_ibp_x_upto_zero hU 0 (htest (contDiff_dvxFun 0))
  have hx1 := weakGrad_ibp_x_upto_zero hU 1 (htest (contDiff_dvxFun 1))
  have hy := htr _ (htest contDiff_dvyFun)
  have hint_ux : ∀ i : Fin 2, IntegrableOn
      (fun p : E2 × ℝ => U p *
        fderiv ℝ (fun x => wTube T (x, p.2) * dvxFun i (x, p.2)) p.1 (EuclideanSpace.single i (1 : ℝ)))
      (halfCylinder unitDisk) volume := fun i => by
    have hψ := htest (contDiff_dvxFun i)
    simp_rw [congr_fun (fderiv_slice_x_eq hψ.1 i)]
    exact hU.1.integrable_mul (memLp_fderiv_test hψ.1 hψ.2.1 _).1
  have hint_uy : IntegrableOn
      (fun p : E2 × ℝ => U p * deriv (fun y => wTube T (p.1, y) * dvyFun (p.1, y)) p.2)
      (halfCylinder unitDisk) volume := by
    have hψ := htest contDiff_dvyFun
    simp_rw [congr_fun (deriv_slice_y_eq hψ.1)]
    exact hU.1.integrable_mul (memLp_fderiv_test hψ.1 hψ.2.1 _).1
  have hint_gx : ∀ i : Fin 2, IntegrableOn
      (fun p : E2 × ℝ => (GU p).1 i * (wTube T p * dvxFun i p))
      (halfCylinder unitDisk) volume := fun i =>
    (hU.2.1 i).integrable_mul
      (((htest (contDiff_dvxFun i)).1.continuous.memLp_of_hasCompactSupport (p := 2)
        (htest (contDiff_dvxFun i)).2.1 (μ := volume)).restrict _)
  have hint_gy : IntegrableOn
      (fun p : E2 × ℝ => (GU p).2 * (wTube T p * dvyFun p))
      (halfCylinder unitDisk) volume :=
    hU.2.2.1.integrable_mul
      (((htest contDiff_dvyFun).1.continuous.memLp_of_hasCompactSupport (p := 2)
        (htest contDiff_dvyFun).2.1 (μ := volume)).restrict _)
  rw [integral_add hint_uy hint_gy] at hy
  have hdiv : (∫ p in halfCylinder unitDisk,
        U p * fderiv ℝ (fun x => wTube T (x, p.2) * dvxFun 0 (x, p.2)) p.1 (EuclideanSpace.single 0 (1 : ℝ))) +
      (∫ p in halfCylinder unitDisk,
        U p * fderiv ℝ (fun x => wTube T (x, p.2) * dvxFun 1 (x, p.2)) p.1 (EuclideanSpace.single 1 (1 : ℝ))) +
      (∫ p in halfCylinder unitDisk,
        U p * deriv (fun y => wTube T (p.1, y) * dvyFun (p.1, y)) p.2) =
      - ∫ p in halfCylinder unitDisk, U p * mWeight T p := by
    rw [← integral_add (hint_ux 0) (hint_ux 1),
      ← integral_add ((hint_ux 0).fun_add (hint_ux 1)) hint_uy, ← integral_neg]
    refine setIntegral_congr_fun (Metric.isOpen_ball.prod isOpen_Ioi).measurableSet fun p hp => ?_
    linear_combination U p * divergence_wTube_gv hT p hp
  have hdot : (∫ p in halfCylinder unitDisk, (GU p).1 0 * (wTube T p * dvxFun 0 p)) +
      (∫ p in halfCylinder unitDisk, (GU p).1 1 * (wTube T p * dvxFun 1 p)) +
      (∫ p in halfCylinder unitDisk, (GU p).2 * (wTube T p * dvyFun p)) =
      ∫ p in halfCylinder unitDisk, wTube T p * gradDot (gvFun p) (GU p) := by
    rw [← integral_add (hint_gx 0) (hint_gx 1),
      ← integral_add ((hint_gx 0).fun_add (hint_gx 1)) hint_gy]
    refine setIntegral_congr_fun (Metric.isOpen_ball.prod isOpen_Ioi).measurableSet fun p _ => ?_
    simp only [gradDot, gvFun, inner_e2, mkE2_apply_zero, mkE2_apply_one]; ring
  linarith

private lemma flux_conservation {T : ℝ} (hT : 0 ≤ T) :
    ∫ x in unitDisk, wTube T (x, 0) * dvyFun (x, 0) =
      ∫ p in halfCylinder unitDisk, mWeight T p := by
  have hw := wTube_smoothTest hT
  have htest : ∀ {g : E2 × ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g →
      IsSmoothTestOn (unitDisk ×ˢ Set.univ) (fun p => wTube T p * g p) := fun hg =>
    ⟨hw.1.mul hg, hw.2.1.mul_right, tsupport_mul_subset_left.trans hw.2.2⟩
  have hx0 := smoothTest_ibp_x 0 (f := fun _ => (1 : ℝ)) (df := fun _ => 0)
    continuous_const continuous_const (fun _ => differentiableAt_const _) (fun _ => by simp)
    (htest (contDiff_dvxFun 0))
  have hx1 := smoothTest_ibp_x 1 (f := fun _ => (1 : ℝ)) (df := fun _ => 0)
    continuous_const continuous_const (fun _ => differentiableAt_const _) (fun _ => by simp)
    (htest (contDiff_dvxFun 1))
  have hy := smoothTest_ibp_y (f := fun _ => (1 : ℝ)) (df := fun _ => 0)
    continuous_const continuous_const (fun _ _ => hasDerivAt_const _ _) (htest contDiff_dvyFun)
  simp only [one_mul, zero_mul, add_zero] at hx0 hx1 hy
  have hint_x : ∀ i : Fin 2, IntegrableOn
      (fun p : E2 × ℝ =>
        fderiv ℝ (fun x => wTube T (x, p.2) * dvxFun i (x, p.2)) p.1 (EuclideanSpace.single i (1 : ℝ)))
      (halfCylinder unitDisk) volume := fun i => by
    have hψ := htest (contDiff_dvxFun i)
    simp_rw [congr_fun (fderiv_slice_x_eq hψ.1 i)]
    exact (memLp_fderiv_test hψ.1 hψ.2.1 _).2
  have hint_y : IntegrableOn
      (fun p : E2 × ℝ => deriv (fun y => wTube T (p.1, y) * dvyFun (p.1, y)) p.2)
      (halfCylinder unitDisk) volume := by
    have hψ := htest contDiff_dvyFun
    simp_rw [congr_fun (deriv_slice_y_eq hψ.1)]
    exact (memLp_fderiv_test hψ.1 hψ.2.1 _).2
  have hsum : (∫ p in halfCylinder unitDisk,
        fderiv ℝ (fun x => wTube T (x, p.2) * dvxFun 0 (x, p.2)) p.1 (EuclideanSpace.single 0 (1 : ℝ))) +
      (∫ p in halfCylinder unitDisk,
        fderiv ℝ (fun x => wTube T (x, p.2) * dvxFun 1 (x, p.2)) p.1 (EuclideanSpace.single 1 (1 : ℝ))) +
      (∫ p in halfCylinder unitDisk,
        deriv (fun y => wTube T (p.1, y) * dvyFun (p.1, y)) p.2) =
      - ∫ p in halfCylinder unitDisk, mWeight T p := by
    rw [← integral_add (hint_x 0) (hint_x 1),
      ← integral_add ((hint_x 0).fun_add (hint_x 1)) hint_y, ← integral_neg]
    exact setIntegral_congr_fun (Metric.isOpen_ball.prod isOpen_Ioi).measurableSet
      fun p hp => divergence_wTube_gv hT p hp
  linarith

private lemma integral_mWeight_zero_pos :
    0 < ∫ p in halfCylinder unitDisk, mWeight 0 p ∧
    0 < ∫ p in halfCylinder unitDisk, (mWeight 0 p) ^ 2 := by
  obtain ⟨τ₀, hτ₀_mem, hτ₀_eq⟩ := exists_deriv_eq_slope Real.smoothTransition zero_lt_one
    Real.smoothTransition.continuous.continuousOn
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable infty_ne_zero).differentiableOn
  have hτ₀_pos : 0 < deriv Real.smoothTransition τ₀ := by rw [hτ₀_eq]; simp
  let target : ℝ := 3 / 2 - τ₀
  have ht_pos : 0 < target := by dsimp [target]; linarith [hτ₀_mem.2]
  let ra : ℝ := rMin target
  have hra_pos : 0 < ra := rMin_pos target
  have hra_lt : ra < 1 / 5 := rMin_lt target ht_pos.le
  have hHa : target < streamH ra := streamH_gt_of_le_rMin ht_pos.le hra_pos le_rfl
  have hHb : streamH (1 / 5 : ℝ) = 0 := by simp [streamH]
  have hHcont : ContinuousOn streamH (Set.Icc ra (1 / 5 : ℝ)) :=
    contDiffOn_streamH.continuousOn.mono fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := intermediate_value_Icc' hra_lt.le hHcont
    ⟨by rw [hHb]; exact ht_pos.le, hHa.le⟩
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le hra_pos hr₀_mem.1
  have hr₀_lt : r₀ < 1 / 4 := lt_of_le_of_lt hr₀_mem.2 (by norm_num)
  let p₀ : E2 × ℝ := (mkE2 r₀ 0, τ₀)
  have hp₀_norm : ‖p₀.1‖ = r₀ := by
    have hsq := norm_sq_e2 p₀.1
    simp only [p₀, mkE2_apply_zero, mkE2_apply_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero] at hsq
    nlinarith [norm_nonneg p₀.1]
  have hp₀_mem : p₀ ∈ halfCylinder unitDisk :=
    ⟨by simp [unitDisk, Metric.mem_ball, dist_zero_right, hp₀_norm]; linarith, hτ₀_mem.1⟩
  have hm_p₀ : 0 < mWeight 0 p₀ := by
    have hann : 0 < ‖p₀.1‖ ∧ ‖p₀.1‖ < 1 / 4 := by rw [hp₀_norm]; exact ⟨hr₀_pos, hr₀_lt⟩
    rw [mWeight, sub_zero, bTube, if_pos hann, dvyFun, phiFun_eq_j0, hp₀_norm]
    have hα : 0 + 2 - p₀.2 - streamH r₀ = 1 / 2 := by
      simp only [p₀]; rw [hr₀_eq]; dsimp [target]; ring
    rw [hα]
    have hcb : 0 < chiBump (1 / 2) := chiBump_pos (by norm_num) (by norm_num)
    have hj0 : 0 < j0 (muVal * r₀) := (streamIntegrand_pos hr₀_pos hr₀_lt).1
    have hμp := muVal_pos
    exact mul_pos (mul_pos hτ₀_pos hcb) (by positivity)
  have hprops := mWeight_properties (le_refl (0 : ℝ))
  have hm_mem := mWeight_memLp (le_refl (0 : ℝ))
  have hopen : IsOpen (halfCylinder unitDisk) := Metric.isOpen_ball.prod isOpen_Ioi
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen p₀ hp₀_mem
  obtain ⟨ε, hε_pos, hε⟩ := Metric.continuousAt_iff.mp
    (hprops.1.continuousAt (hopen.mem_nhds hp₀_mem)) (mWeight 0 p₀ / 2) (half_pos hm_p₀)
  let r : ℝ := min δ ε
  have hr_pos : 0 < r := lt_min hδ_pos hε_pos
  have hball_sub : Metric.ball p₀ r ⊆ halfCylinder unitDisk :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hδ_sub
  have hball_lb : ∀ q ∈ Metric.ball p₀ r, mWeight 0 p₀ / 2 ≤ mWeight 0 q := by
    intro q hq
    have hlt := hε (lt_of_lt_of_le hq (min_le_right _ _))
    rw [Real.dist_eq, abs_lt] at hlt; linarith
  have hvol_ball : 0 < volume.real (Metric.ball p₀ r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume p₀ hr_pos).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  refine ⟨?_, ?_⟩
  · calc 0 < volume.real (Metric.ball p₀ r) * (mWeight 0 p₀ / 2) := by positivity
      _ = ∫ _q in Metric.ball p₀ r, mWeight 0 p₀ / 2 := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ q in Metric.ball p₀ r, mWeight 0 q :=
          setIntegral_mono_on (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)
            (hm_mem.2.mono_set hball_sub) Metric.isOpen_ball.measurableSet hball_lb
      _ ≤ ∫ p in halfCylinder unitDisk, mWeight 0 p :=
          setIntegral_mono_set hm_mem.2
            (by filter_upwards [ae_restrict_mem hopen.measurableSet] with p hp using hprops.2.1 p hp)
            (Eventually.of_forall hball_sub)
  · have hsq_int : IntegrableOn (fun p => (mWeight 0 p) ^ 2) (halfCylinder unitDisk) volume :=
      hm_mem.1.integrable_sq
    calc 0 < volume.real (Metric.ball p₀ r) * ((mWeight 0 p₀ / 2) ^ 2) := by positivity
      _ = ∫ _q in Metric.ball p₀ r, (mWeight 0 p₀ / 2) ^ 2 := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ q in Metric.ball p₀ r, (mWeight 0 q) ^ 2 :=
          setIntegral_mono_on (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)
            (hsq_int.mono_set hball_sub) Metric.isOpen_ball.measurableSet
            fun q hq => pow_le_pow_left₀ (by positivity) (hball_lb q hq) 2
      _ ≤ ∫ p in halfCylinder unitDisk, (mWeight 0 p) ^ 2 :=
          setIntegral_mono_set hsq_int (ae_of_all _ fun _ => sq_nonneg _)
            (Eventually.of_forall hball_sub)

private lemma no_admissible_extension
    (U : E2 × ℝ → ℝ) (GU : E2 × ℝ → E2 × ℝ)
    (hU : IsWeakGradOn unitDisk U GU)
    (htr : HasBoundaryTrace unitDisk U GU uFun)
    (hpos : ∀ᵐ p ∂(volume.restrict (halfCylinder unitDisk)), 0 ≤ gradDot (gvFun p) (GU p)) :
    False := by
  let I0 : ℝ := ∫ p in halfCylinder unitDisk, mWeight 0 p
  let M0 : ℝ := ∫ p in halfCylinder unitDisk, (mWeight 0 p) ^ 2
  obtain ⟨hI0, hM0⟩ := integral_mWeight_zero_pos
  change 0 < I0 at hI0
  change 0 < M0 at hM0
  let slice : ℕ → Set (E2 × ℝ) := fun k => unitDisk ×ˢ Set.Ioo (k : ℝ) ((k : ℝ) + 1)
  have hslice_lb : ∀ k : ℕ, 3 * I0 ^ 2 / (16 * M0) ≤ ∫ p in slice k, (U p) ^ 2 := by
    intro k
    let T : ℝ := (k : ℝ)
    have hT : 0 ≤ T := Nat.cast_nonneg k
    have hprops := mWeight_properties hT
    have hmT := mWeight_memLp hT
    have hflux := flux_identity_U hT hU htr
    have hdot_nn : 0 ≤ ∫ p in halfCylinder unitDisk, wTube T p * gradDot (gvFun p) (GU p) := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hpos] with p hp
      have hw_nn : 0 ≤ wTube T p := by
        simp only [wTube, etaCut, bTube]
        have hη : 0 ≤ Real.smoothTransition (p.2 + 1) * (1 - Real.smoothTransition (p.2 - T)) :=
          mul_nonneg (Real.smoothTransition.nonneg _)
            (sub_nonneg.mpr (Real.smoothTransition.le_one _))
        by_cases h : 0 < ‖p.1‖ ∧ ‖p.1‖ < 1 / 4
        · rw [if_pos h]; exact mul_nonneg hη (chiBump_nonneg _)
        · rw [if_neg h, mul_zero]
      exact mul_nonneg hw_nn hp
    have hbdry_lb : (1 / 2) * ∫ p in halfCylinder unitDisk, mWeight T p ≤
        ∫ x in unitDisk, uFun x * (wTube T (x, 0) * dvyFun (x, 0)) := by
      rw [← flux_conservation hT, ← integral_const_mul]
      have hw0 := wTube_smoothTest hT
      have hcont_b : Continuous (fun x : E2 => wTube T (x, 0) * dvyFun (x, 0)) :=
        (hw0.1.mul contDiff_dvyFun).continuous.comp (continuous_id.prodMk continuous_const)
      have hvol := volume_unitDisk_pos
      have : IsFiniteMeasure (volume.restrict unitDisk) := ⟨by simp [hvol.2]⟩
      obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E2) 1).exists_bound_of_continuousOn
        hcont_b.continuousOn
      have hint_b : IntegrableOn (fun x : E2 => wTube T (x, 0) * dvyFun (x, 0)) unitDisk volume :=
        Integrable.mono' (integrable_const (max B 0)) hcont_b.aestronglyMeasurable
          (by filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
              exact (hB x (Metric.ball_subset_closedBall hx)).trans (le_max_left _ _))
      have hint_ub : IntegrableOn
          (fun x : E2 => uFun x * (wTube T (x, 0) * dvyFun (x, 0))) unitDisk volume :=
        Integrable.mono' (hint_b.norm.const_mul (3 / 2))
          ((continuous_const.sub (continuous_const.mul contDiff_phiFun.continuous)).mul
            hcont_b).aestronglyMeasurable
          (ae_of_all _ fun x => by
            rw [norm_mul, Real.norm_eq_abs (uFun x)]
            exact mul_le_mul_of_nonneg_right (uFun_le x) (norm_nonneg _))
      refine setIntegral_mono_on (hint_b.const_mul (1 / 2)) hint_ub
        Metric.isOpen_ball.measurableSet fun x _ => ?_
      have hnn : 0 ≤ wTube T (x, 0) * dvyFun (x, 0) := by
        simp only [wTube, etaCut, bTube, dvyFun, phiFun_eq_j0]
        by_cases h : 0 < ‖x‖ ∧ ‖x‖ < 1 / 4
        · rw [if_pos h]
          have h1 : 0 ≤ Real.smoothTransition (0 + 1) := Real.smoothTransition.nonneg _
          have h2 : 0 ≤ 1 - Real.smoothTransition (0 - T) :=
            sub_nonneg.mpr (Real.smoothTransition.le_one _)
          have h3 : 0 ≤ chiBump (T + 2 - 0 - streamH ‖x‖) := chiBump_nonneg _
          have h4 : 0 ≤ j0 (muVal * ‖x‖) := (streamIntegrand_pos h.1 h.2).1.le
          have hμp := muVal_pos
          positivity
        · rw [if_neg h]; simp
      exact mul_le_mul_of_nonneg_right (uFun_ge_half x) hnn
    have hsub : slice k ⊆ halfCylinder unitDisk :=
      Set.prod_mono Subset.rfl fun y hy => lt_of_le_of_lt hT hy.1
    have hsub0 : slice 0 ⊆ halfCylinder unitDisk :=
      Set.prod_mono Subset.rfl fun y hy => by simp at hy; exact hy.1
    have hmeas_cyl : MeasurableSet (halfCylinder unitDisk) :=
      (Metric.isOpen_ball.prod isOpen_Ioi).measurableSet
    have hshift_mT : ∫ p in halfCylinder unitDisk, mWeight T p = Real.exp (-muVal * T) * I0 := by
      have hms : MeasurableSet (slice k) := (Metric.isOpen_ball.prod isOpen_Ioo).measurableSet
      have hms0 : MeasurableSet (slice 0) := (Metric.isOpen_ball.prod isOpen_Ioo).measurableSet
      have h1 : ∫ p in halfCylinder unitDisk, mWeight T p = ∫ p in slice k, mWeight T p :=
        setIntegral_eq_sub hms hmeas_cyl hsub fun p hp hps => by
          by_contra hne; exact hps ⟨hp.1, hprops.2.2.1 p hp hne⟩
      have h0p := mWeight_properties (le_refl (0 : ℝ))
      have h2 : I0 = ∫ p in slice 0, mWeight 0 p :=
        setIntegral_eq_sub hms0 hmeas_cyl hsub0 fun p hp hps => by
          by_contra hne
          have := h0p.2.2.1 p hp hne
          exact hps ⟨hp.1, by simpa using this⟩
      rw [h1, h2]
      have hi1 : IntegrableOn (mWeight T) (unitDisk ×ˢ Set.Ioo T (T + 1)) volume :=
        hmT.2.mono_set hsub
      have hi0 : IntegrableOn (mWeight 0) (unitDisk ×ˢ Set.Ioo (0 : ℝ) 1) volume := by
        simpa [slice] using (mWeight_memLp (le_refl (0 : ℝ))).2.mono_set hsub0
      simp only [slice, Nat.cast_zero, zero_add]
      rw [Measure.volume_eq_prod, setIntegral_prod _ hi1, setIntegral_prod _ hi0, ← integral_const_mul]
      refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx => ?_
      have hch : ∫ y in Set.Ioo T (T + 1), mWeight T (x, y) =
          ∫ τ in Set.Ioo (0 : ℝ) 1, mWeight T (x, T + τ) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith : T ≤ T + 1),
          ← intervalIntegral.integral_of_le zero_le_one]
        simpa [add_comm T] using
          (intervalIntegral.integral_comp_add_right (fun y => mWeight T (x, y)) T
            (a := 0) (b := 1)).symm
      rw [hch, ← integral_const_mul]
      exact setIntegral_congr_fun isOpen_Ioo.measurableSet fun τ hτ => hprops.2.2.2 x hx τ hτ.1
    have hshift_mT2 : ∫ p in slice k, (mWeight T p) ^ 2 = Real.exp (-muVal * T) ^ 2 * M0 := by
      have h0p := mWeight_properties (le_refl (0 : ℝ))
      have h2 : M0 = ∫ p in slice 0, (mWeight 0 p) ^ 2 :=
        setIntegral_eq_sub (Metric.isOpen_ball.prod isOpen_Ioo).measurableSet hmeas_cyl hsub0
          fun p hp hps => by
            by_contra hne
            have hne' : mWeight 0 p ≠ 0 := fun h => hne (by simp [h])
            have := h0p.2.2.1 p hp hne'
            exact hps ⟨hp.1, by simpa using this⟩
      rw [h2]
      have hi1 : IntegrableOn (fun p => (mWeight T p) ^ 2) (unitDisk ×ˢ Set.Ioo T (T + 1)) volume :=
        IntegrableOn.mono_set hmT.1.integrable_sq hsub
      have hi0 : IntegrableOn (fun p => (mWeight 0 p) ^ 2) (unitDisk ×ˢ Set.Ioo (0 : ℝ) 1) volume := by
        simpa [slice] using IntegrableOn.mono_set (mWeight_memLp (le_refl (0 : ℝ))).1.integrable_sq hsub0
      simp only [slice, Nat.cast_zero, zero_add]
      rw [Measure.volume_eq_prod, setIntegral_prod _ hi1, setIntegral_prod _ hi0, ← integral_const_mul]
      refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx => ?_
      have hch : ∫ y in Set.Ioo T (T + 1), (mWeight T (x, y)) ^ 2 =
          ∫ τ in Set.Ioo (0 : ℝ) 1, (mWeight T (x, T + τ)) ^ 2 := by
        rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith : T ≤ T + 1),
          ← intervalIntegral.integral_of_le zero_le_one]
        simpa [add_comm T] using
          (intervalIntegral.integral_comp_add_right (fun y => (mWeight T (x, y)) ^ 2) T
            (a := 0) (b := 1)).symm
      rw [hch, ← integral_const_mul]
      refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun τ hτ => ?_
      rw [hprops.2.2.2 x hx τ hτ.1]; ring
    have hUm_eq : ∫ p in halfCylinder unitDisk, U p * mWeight T p =
        ∫ p in slice k, U p * mWeight T p :=
      setIntegral_eq_sub (Metric.isOpen_ball.prod isOpen_Ioo).measurableSet hmeas_cyl hsub
        fun p hp hps => by
          by_cases hm : mWeight T p = 0
          · simp [hm]
          · exact False.elim (hps ⟨hp.1, hprops.2.2.1 p hp hm⟩)
    let eT : ℝ := Real.exp (-muVal * T)
    have heT : 0 < eT := Real.exp_pos _
    have hUm_lb : (1 / 2) * (eT * I0) ≤ ∫ p in slice k, U p * mWeight T p := by
      rw [← hUm_eq]; linarith [hflux, hdot_nn, hbdry_lb, hshift_mT]
    let α : ℝ := 2 * eT * M0 / I0
    let β : ℝ := I0 / (8 * eT * M0)
    have hαp : 0 < α := by positivity
    have hint_Um : IntegrableOn (fun p => U p * mWeight T p) (slice k) volume :=
      IntegrableOn.mono_set (hU.1.integrable_mul hmT.1) hsub
    have hint_U2 : IntegrableOn (fun p => (U p) ^ 2) (slice k) volume :=
      IntegrableOn.mono_set hU.1.integrable_sq hsub
    have hint_m2 : IntegrableOn (fun p => (mWeight T p) ^ 2) (slice k) volume :=
      IntegrableOn.mono_set hmT.1.integrable_sq hsub
    have hyoung : ∫ p in slice k, U p * mWeight T p ≤
        α * (∫ p in slice k, (U p) ^ 2) + β * (∫ p in slice k, (mWeight T p) ^ 2) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hint_U2.const_mul α) (hint_m2.const_mul β)]
      refine setIntegral_mono hint_Um ((hint_U2.const_mul α).add (hint_m2.const_mul β)) fun p => ?_
      have hβ : β = 1 / (4 * α) := by
        dsimp [α, β]
        have : eT ≠ 0 := heT.ne'
        have : I0 ≠ 0 := hI0.ne'
        have : M0 ≠ 0 := hM0.ne'
        field_simp; norm_num
      have hsq : 0 ≤ α * (U p - (1 / (2 * α)) * mWeight T p) ^ 2 := by positivity
      have hexp : α * (U p) ^ 2 + β * (mWeight T p) ^ 2 - U p * mWeight T p =
          α * (U p - (1 / (2 * α)) * mWeight T p) ^ 2 := by
        rw [hβ]; have : α ≠ 0 := hαp.ne'; field_simp; ring
      linarith
    have hβm : β * (∫ p in slice k, (mWeight T p) ^ 2) = (1 / 8) * (eT * I0) := by
      rw [hshift_mT2]; change β * (eT ^ 2 * M0) = (1 / 8) * (eT * I0)
      dsimp [β]
      have : eT ≠ 0 := heT.ne'
      have : M0 ≠ 0 := hM0.ne'
      field_simp
    have hres : (3 / 8) * (eT * I0) / α = 3 * I0 ^ 2 / (16 * M0) := by
      dsimp [α]
      have : eT ≠ 0 := heT.ne'
      have : I0 ≠ 0 := hI0.ne'
      have : M0 ≠ 0 := hM0.ne'
      field_simp; ring
    rw [← hres, div_le_iff₀ hαp]; linarith
  let c0 : ℝ := 3 * I0 ^ 2 / (16 * M0)
  have hc0 : 0 < c0 := by positivity
  let total : ℝ := ∫ p in halfCylinder unitDisk, (U p) ^ 2
  have hbound : ∀ K : ℕ, (K : ℝ) * c0 ≤ total := by
    intro K
    have hdisj : ∀ j k : ℕ, j ≠ k → Disjoint (slice j) (slice k) := by
      intro j k hjk
      rw [Set.disjoint_left]
      intro p hpj hpk
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        linarith [hpj.2.2, hpk.2.1]
      · have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
        linarith [hpk.2.2, hpj.2.1]
    have hunion_sub : (⋃ k ∈ Finset.range K, slice k) ⊆ halfCylinder unitDisk := by
      intro p hp
      rw [Set.mem_iUnion₂] at hp
      obtain ⟨k, _, hk⟩ := hp
      exact ⟨hk.1, lt_of_le_of_lt (Nat.cast_nonneg k) hk.2.1⟩
    calc (K : ℝ) * c0 = ∑ _k ∈ Finset.range K, c0 := by simp
      _ ≤ ∑ k ∈ Finset.range K, ∫ p in slice k, (U p) ^ 2 :=
          Finset.sum_le_sum fun k _ => hslice_lb k
      _ = ∫ p in (⋃ k ∈ Finset.range K, slice k), (U p) ^ 2 :=
          (integral_biUnion_finset (Finset.range K)
            (fun _ _ => (Metric.isOpen_ball.prod isOpen_Ioo).measurableSet)
            (fun j _ k _ hjk => hdisj j k hjk)
            (fun k _ => IntegrableOn.mono_set hU.1.integrable_sq
              fun _ hp => ⟨hp.1, lt_of_le_of_lt (Nat.cast_nonneg k) hp.2.1⟩)).symm
      _ ≤ total := setIntegral_mono_set hU.1.integrable_sq
          (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall hunion_sub)
  obtain ⟨K, hK⟩ := exists_nat_gt (total / c0)
  linarith [hbound K, (div_lt_iff₀ hc0).mp hK]

end MO201614Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201614.main) := by
  intro hmain
  have hd : 0 < 2 := Nat.zero_lt_succ 1
  have hopen : IsOpen MO201614Proof.unitDisk := Metric.isOpen_ball
  have hne : MO201614Proof.unitDisk.Nonempty :=
    ⟨0, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1)⟩
  have hconn : IsConnected MO201614Proof.unitDisk :=
    ⟨hne, (convex_ball (0 : MO201614Proof.E2) 1).isPreconnected⟩
  have hbdd : Bornology.IsBounded MO201614Proof.unitDisk := Metric.isBounded_ball
  obtain ⟨_C, _hC, hC_ext⟩ := hmain 2 hd MO201614Proof.unitDisk hopen hne hconn hbdd
    MO201614Proof.unitDisk_smooth
  have hmean : OMA.S_mo_201614.meanValue MO201614Proof.unitDisk MO201614Proof.uFun ≠ 0 := by
    rw [MO201614Proof.meanValue_uFun]; exact one_ne_zero
  obtain ⟨U, GU, hU, htr, hpos, _hnorm⟩ := hC_ext MO201614Proof.uFun
    MO201614Proof.uFun_memHSpaceHalf hmean MO201614Proof.vFun MO201614Proof.gvFun
    MO201614Proof.isHarmonicExtension_vFun
  exact MO201614Proof.no_admissible_extension U GU hU htr hpos
