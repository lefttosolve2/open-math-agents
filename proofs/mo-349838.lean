import OMAStatements.S_mo_349838
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reflection and a periodic primitive for the weighted cosine problem

Source https://mathoverflow.net/questions/349838 by Leonardo.
Proof by @kimihiro64. Pair opposite points to eliminate the odd part of
the phase factor. Integrate the remaining factor by the chain rule.
The final section integrates a convergent real power series locally to
verify analyticity of the primitive.
-/

open Set MeasureTheory
open scoped ContDiff
noncomputable section
namespace OMA.S_mo_349838

section
variable {θ : ℝ → ℝ}

lemma constant_criterion (P : (ℝ → ℝ) → Prop) (hp : P (fun _ => 1)) :
    (∃ f, Function.Periodic f period ∧ P f ∧ f ≠ 0 ∧ Cancels θ f) ↔ Balanced θ := by
  constructor
  · rintro ⟨_, _, _, _, h⟩
    simpa [Balanced] using h 0
  · intro h
    refine ⟨fun _ => 1, fun _ => rfl, hp, ?_, ?_⟩
    · intro he
      have : (1 : ℝ) = 0 := congrFun he 0
      exact one_ne_zero this
    · intro n
      rw [intervalIntegral.integral_mul_const, show (∫ s in (0 : ℝ)..period, phase θ s) = 0
        from h, zero_mul]

lemma primitive_deriv (hc : Continuous θ) (x : ℝ) :
    HasDerivAt (primitive θ) (Real.cos (θ x)) x := by
  have hg : Continuous (fun y => Real.cos (θ y)) := Real.continuous_cos.comp hc
  exact intervalIntegral.integral_hasDerivAt_right
    (hg.intervalIntegrable _ _) (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt

lemma primitive_smooth (hc : ContDiff ℝ ∞ θ) : ContDiff ℝ ∞ (primitive θ) := by
  have hd := primitive_deriv hc.continuous
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, ?_⟩
  rw [show deriv (primitive θ) = fun x => Real.cos (θ x) from funext fun x => (hd x).deriv]
  exact hc.cos

lemma primitive_zero : primitive θ 0 = 0 := by simp [primitive]

lemma phase_cont (hc : Continuous θ) : Continuous (phase θ) :=
  Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hc).mul continuous_const)

lemma primitive_end (hc : Continuous θ) (hb : Balanced θ) : primitive θ period = 0 := by
  have hi := Complex.reCLM.intervalIntegral_comp_comm
    ((phase_cont hc).intervalIntegrable (μ := volume) 0 period)
  rw [show (∫ s in (0 : ℝ)..period, phase θ s) = 0 from hb, map_zero] at hi
  simpa only [primitive, Complex.reCLM_apply, phase, Complex.exp_ofReal_mul_I_re] using hi

lemma primitive_periodic (hc : Continuous θ) (hp : Function.Periodic θ period)
    (hb : Balanced θ) : Function.Periodic (primitive θ) period := by
  intro x
  unfold primitive
  have hg : Continuous (fun y => Real.cos (θ y)) := Real.continuous_cos.comp hc
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 x)
    (hg.intervalIntegrable x (x + period))]
  have hi := (hp.comp Real.cos).intervalIntegral_add_eq x 0
  simp only [Function.comp_def, zero_add] at hi
  rw [hi, show (∫ s in (0 : ℝ)..period, Real.cos (θ s)) = 0 from primitive_end hc hb,
    add_zero]

lemma primitive_odd (ho : ∀ x, θ (-x) = -θ x) (x : ℝ) :
    primitive θ (-x) = -primitive θ x := by
  have hi := intervalIntegral.integral_comp_neg (a := 0) (b := x) (fun s => Real.cos (θ s))
  simp only [ho, Real.cos_neg, neg_zero] at hi
  unfold primitive
  rw [hi, intervalIntegral.integral_symm]

lemma witness_nonconstant (hc : Continuous θ) (ho : ∀ x, θ (-x) = -θ x) :
    ∃ x, witness θ x ≠ witness θ 0 := by
  by_contra h
  have he : primitive θ = fun _ => 0 := by
    funext x
    have hh : witness θ x = witness θ 0 := Classical.byContradiction fun hn => h ⟨x, hn⟩
    simpa [witness, primitive_zero] using hh
  have hd := primitive_deriv hc 0
  have hz : θ 0 = 0 := by
    have h0 := ho 0
    rw [neg_zero] at h0
    linarith
  rw [hz, Real.cos_zero, he] at hd
  exact one_ne_zero (hd.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
end

section
variable {θ : ℝ → ℝ}

lemma witness_smooth (hc : ContDiff ℝ ∞ θ) : ContDiff ℝ ∞ (witness θ) :=
  (primitive_smooth hc).pow 2

lemma witness_periodic (hc : Continuous θ) (hp : Function.Periodic θ period)
    (hb : Balanced θ) : Function.Periodic (witness θ) period :=
  (primitive_periodic hc hp hb).comp (fun x => x ^ 2)

/-- The real projection of the weighted integral is an increment
of a primitive along a path which returns to its initial value. -/
lemma cosine_zero (hc : Continuous θ) (hb : Balanced θ)
    (ψ : ℝ → ℂ) (hψ : Continuous ψ) :
    (∫ s in (0 : ℝ)..period, (Real.cos (θ s) : ℂ) * ψ (witness θ s)) = 0 := by
  let g := fun x : ℝ => ψ (x^2)
  let A := fun x => ∫ y in (0 : ℝ)..x, g y
  have cg : Continuous g := hψ.comp (continuous_id.pow 2)
  have dA (x : ℝ) : HasDerivAt A (g x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (cg.intervalIntegrable _ _) (cg.stronglyMeasurableAtFilter _ _) cg.continuousAt
  have hd (s : ℝ) : HasDerivAt (A ∘ primitive θ)
      ((Real.cos (θ s) : ℂ) * ψ (witness θ s)) s := by
    rw [← Complex.real_smul]
    exact (dA _).scomp s (primitive_deriv hc s)
  have cp : Continuous (primitive θ) := continuous_iff_continuousAt.mpr
    fun s => (primitive_deriv hc s).continuousAt
  have hi : Continuous (fun s => (Real.cos (θ s) : ℂ) * ψ (witness θ s)) :=
    (Complex.continuous_ofReal.comp (Real.continuous_cos.comp hc)).mul (cg.comp cp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hi.intervalIntegrable _ _)]
  simp only [Function.comp_apply, primitive_end hc hb, primitive_zero, sub_self]

lemma all_tests (hc : Continuous θ) (hp : Function.Periodic θ period)
    (hb : Balanced θ) (ho : ∀ x, θ (-x) = -θ x)
    (ψ : ℝ → ℂ) (hψ : Continuous ψ) :
    (∫ s in (0 : ℝ)..period, phase θ s * ψ (witness θ s)) = 0 := by
  let G := fun s => phase θ s * ψ (witness θ s)
  have cp : Continuous (primitive θ) := continuous_iff_continuousAt.mpr
    fun s => (primitive_deriv hc s).continuousAt
  have cg : Continuous G := (phase_cont hc).mul (hψ.comp (cp.pow 2))
  have cg' : Continuous (fun s => G (period - s)) := cg.comp (continuous_const.sub continuous_id)
  have hs (s) : G s + G (period - s) = 2 * ((Real.cos (θ s) : ℂ) * ψ (witness θ s)) := by
    have hf : witness θ (-s) = witness θ s := by
      simp only [witness, primitive_odd ho, neg_sq]
    unfold G phase
    rw [show period - s = -s + period by ring, hp, ho, witness_periodic hc hp hb, hf,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]
    ring
  have hr : (∫ s in (0 : ℝ)..period, G (period - s)) = ∫ s in (0 : ℝ)..period, G s := by
    rw [intervalIntegral.integral_comp_sub_left G, sub_self, sub_zero]
  have hzero : 2 * (∫ s in (0 : ℝ)..period, G s) = 0 := by
    rw [two_mul]
    calc
      _ = ∫ s in (0 : ℝ)..period, G s + G (period - s) := by
        rw [intervalIntegral.integral_add (cg.intervalIntegrable _ _)
          (cg'.intervalIntegrable _ _), hr]
      _ = ∫ s in (0 : ℝ)..period, 2 * ((Real.cos (θ s) : ℂ) * ψ (witness θ s)) :=
        intervalIntegral.integral_congr fun x _ => hs x
      _ = 0 := by
        rw [intervalIntegral.integral_const_mul, cosine_zero hc hb ψ hψ, mul_zero]
  exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)

lemma cancels_witness (hc : Continuous θ) (hp : Function.Periodic θ period)
    (hb : Balanced θ) (ho : ∀ x, θ (-x) = -θ x) : Cancels θ (witness θ) := by
  intro n
  exact all_tests hc hp hb ho (fun y => (Real.cos ((n : ℝ) * y) : ℂ))
    (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id)))

lemma affine (hc : Continuous θ) (hp : Function.Periodic θ period)
    (hb : Balanced θ) (ho : ∀ x, θ (-x) = -θ x) (t : ℝ) :
    Balanced (fun s => θ s + t * witness θ s) := by
  let ψ := fun y : ℝ => Complex.exp (((t * y : ℝ) : ℂ) * Complex.I)
  have hψ : Continuous ψ :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
  unfold Balanced
  rw [← all_tests hc hp hb ho ψ hψ]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [phase, ψ, Complex.ofReal_add, add_mul, Complex.exp_add]
end

section
open scoped Topology NNReal ENNReal
open Filter

/-- An integrated power series, in real dimension one. -/
def antiSeries (p : FormalMultilinearSeries ℝ ℝ ℝ) :=
  FormalMultilinearSeries.ofScalars ℝ (fun n => p.coeff (n - 1) / (n : ℝ))

lemma anti_radius {p : FormalMultilinearSeries ℝ ℝ ℝ} {r : ℝ≥0}
    (hr : (r : ℝ≥0∞) < p.radius) : (r : ℝ≥0∞) ≤ (antiSeries p).radius := by
  apply FormalMultilinearSeries.le_radius_of_summable
  apply (summable_nat_add_iff 1).mp
  apply Summable.of_nonneg_of_le _ _ ((p.summable_norm_mul_pow hr).mul_right (r : ℝ))
  · intro n
    exact mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg _)
  intro n
  have hp : ‖p.coeff n‖ ≤ ‖p n‖ := by
    simpa only [FormalMultilinearSeries.coeff, Pi.one_apply, norm_one, Finset.prod_const_one,
      mul_one] using (p n).le_opNorm 1
  have h1 : 1 ≤ ((n + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hq : ‖antiSeries p (n + 1)‖ ≤ ‖p n‖ := by
    rw [antiSeries, FormalMultilinearSeries.ofScalars_norm, Nat.add_sub_cancel, norm_div,
      Real.norm_eq_abs (((n+1 : ℕ) : ℝ)), abs_of_nonneg (Nat.cast_nonneg _)]
    exact (div_le_self (norm_nonneg _) h1).trans hp
  rw [pow_succ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hq (pow_nonneg r.coe_nonneg _)) r.coe_nonneg

lemma anti_coeff (p : FormalMultilinearSeries ℝ ℝ ℝ) (n : ℕ) (t : ℝ) :
    (((antiSeries p).derivSeries n) (fun _ => t)) 1 = (p n) (fun _ => t) := by
  have h : ((antiSeries p).derivSeries.coeff n) 1 = p.coeff n := by
    change (((antiSeries p).derivSeries n) (fun _ => (1 : ℝ))) 1 = _
    rw [FormalMultilinearSeries.derivSeries_apply_diag]
    change (n + 1) • ((antiSeries p).coeff (n+1)) = _
    rw [antiSeries, FormalMultilinearSeries.coeff_ofScalars, Nat.add_sub_cancel, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]
  rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff,
    FormalMultilinearSeries.apply_eq_prod_smul_coeff (p := p),
    smul_apply, h]

/-- A real primitive of an analytic function is analytic. -/
lemma analytic_primitive {g F : ℝ → ℝ} (hd : ∀ x, HasDerivAt F (g x) x)
    (hg : AnalyticOnNhd ℝ g univ) : AnalyticOnNhd ℝ F univ := by
  intro x _
  obtain ⟨p, R, hp⟩ := hg x (mem_univ x)
  obtain ⟨r, hr, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hq := anti_radius (hrR.trans_le hp.r_le)
  let Q := fun y => (antiSeries p).sum (y - x)
  have hs : HasFPowerSeriesOnBall Q (antiSeries p) x r := by
    refine ⟨hq, hr, ?_⟩
    intro y hy
    unfold Q
    rw [add_sub_cancel_left]
    exact (antiSeries p).hasSum (Metric.eball_subset_eball hq hy)
  have hdQ (y) (hy : y ∈ Metric.eball x (r : ℝ≥0∞)) : HasDerivAt Q (g y) y := by
    have h := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).hasSum
      (hs.fderiv.hasSum_sub hy)
    have he : deriv Q y = g y := by
      apply HasSum.unique _ (hp.hasSum_sub (Metric.eball_subset_eball hrR.le hy))
      exact h.congr_fun fun n => (anti_coeff p n (y - x)).symm
    rw [← he]
    exact (hs.analyticOnNhd y hy).differentiableAt.hasDerivAt
  have hA : AnalyticAt ℝ (fun y => Q y + (F x - Q x)) x :=
    hs.analyticAt.add analyticAt_const
  apply hA.congr
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (Metric.eball_mem_nhds x hr)
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  have hs' : uIcc x y ⊆ Metric.ball x ε :=
    (convex_ball x ε).ordConnected.uIcc_subset (Metric.mem_ball_self hε) hy
  have hd' (z) (hz : z ∈ uIcc x y) : HasDerivAt (fun t => F t - Q t) 0 z := by
    have he := (hd z).sub (hdQ z (hsub (hs' hz)))
    rw [sub_self] at he
    exact he
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => (0 : ℝ))
    hd' (continuous_const.intervalIntegrable _ _)
  rw [intervalIntegral.integral_zero] at h
  linarith

lemma witness_analytic {θ : ℝ → ℝ} (ha : AnalyticOnNhd ℝ θ univ) :
    AnalyticOnNhd ℝ (witness θ) univ := by
  have hc : AnalyticOnNhd ℝ (fun x => Real.cos (θ x)) univ :=
    fun x hx => Real.analyticAt_cos.comp (ha x hx)
  have hs : ContDiff ℝ ∞ θ := ha.contDiff
  exact (analytic_primitive (primitive_deriv hs.continuous) hc).pow 2
end

end OMA.S_mo_349838
end

open OMA.S_mo_349838 in
theorem OMA.solution : type_of% @OMA.S_mo_349838.main := by
  intro θ hp hs
  have hc := hs.continuous
  refine ⟨constant_criterion (fun f => ContDiff ℝ ∞ f) contDiff_const,
    constant_criterion (fun f => AnalyticOnNhd ℝ f univ) analyticOnNhd_const, ?_⟩
  intro hb ho
  exact ⟨witness_periodic hc hp hb, witness_smooth hs, witness_analytic,
    witness_nonconstant hc ho, cancels_witness hc hp hb ho,
    all_tests hc hp hb ho, affine hc hp hb ho⟩
