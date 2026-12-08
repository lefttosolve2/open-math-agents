import OMAStatements.S_mo_443253
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Disproof of MathOverflow 443253

On the smooth open unit ball `Ω = B₁(0) ⊂ ℝ³` (with `L²` Dirichlet Poincare constant `C_P = 2`),
for `c_A = 1/2`, the constant symmetric perturbation `B = diag(2, -1, -1)` (`‖B‖_{C^α(Ω̄)} = 2`),
any sufficiently small `δ ∈ (0, 1/8]`, and any smoothing scale `ε ∈ (0, 1/4]`, consider the
explicit smooth symmetric uniformly positive definite matrix field
`A_{ε, δ}(x) = I₃ + τ_ε(|x|²) x xᵀ - δ B` with `τ_ε(q) = 7(q + 2ε²) / (q² + 2ε² q + 8ε⁴)`.
Then `A_{ε, δ} + δ B = I₃ + τ_ε(|x|²) x xᵀ` admits the exact closed-form `A_{ε, δ} + δ B`-harmonic
quadrupole mode `g_ε(|x|²) (2x₀² - x₁² - x₂²)` with `g_ε(q) = ((3/2)q + 3ε²)(q + ε²)^{-7/4}`.
Pairing a smooth radial unperturbed Dirichlet solution `u` with a boundary-corrected multiple of
this quadrupole mode and normalizing `‖f‖_{L^∞(Ω)} = 1` keeps `‖∇u‖_{L^∞(Ω)} ≤ 24` uniformly in
`ε` while `‖∇v‖_{L^∞(Ω)} ≥ ‖∇v(ε, 0, 0)‖` grows on the order of `δ ε^{-1/2} → +∞` as `ε → 0⁺`.
-/

namespace MO443253Proof

open MeasureTheory Set Filter Topology OMA.S_mo_443253
open scoped ENNReal

/-! ### Basic geometry, smooth domain, and Poincare constant of the unit ball in `ℝ³` -/

private def unitBall : Set E3 := Metric.ball (0 : E3) 1

private lemma closure_unitBall : closure unitBall = Metric.closedBall (0 : E3) 1 :=
  closure_ball (0 : E3) one_ne_zero

private lemma frontier_unitBall : frontier unitBall = Metric.sphere (0 : E3) 1 :=
  frontier_ball (0 : E3) one_ne_zero

private lemma norm_sq_eq (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private noncomputable def coordCLM (i : Fin 3) : E3 →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private lemma hasFDerivAt_coord (i : Fin 3) (x : E3) :
    HasFDerivAt (fun y : E3 => y i) (coordCLM i) x :=
  (coordCLM i).hasFDerivAt

private lemma hasFDerivAt_norm_sq (x : E3) :
    HasFDerivAt (fun y : E3 => ‖y‖ ^ 2)
      ((2 * x 0) • coordCLM 0 +
       (2 * x 1) • coordCLM 1 +
       (2 * x 2) • coordCLM 2) x := by
  have hfn : (fun y : E3 => ‖y‖ ^ 2) = fun y : E3 => y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 :=
    funext norm_sq_eq
  rw [hfn]
  have hcoord : ∀ i : Fin 3,
      HasFDerivAt (fun y : E3 => y i ^ 2)
        ((2 * x i) • coordCLM i) x := by
    intro i
    simpa [pow_one] using (hasFDerivAt_coord i x).pow 2
  exact ((hcoord 0).add (hcoord 1)).add (hcoord 2)

private lemma contDiff_coord (i : Fin 3) : ContDiff ℝ SmoothOrder (fun x : E3 => x i) :=
  (coordCLM i).contDiff

private lemma contDiff_norm_sq : ContDiff ℝ SmoothOrder (fun x : E3 => ‖x‖ ^ 2) := by
  have hfn : (fun y : E3 => ‖y‖ ^ 2) = fun y : E3 => y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 :=
    funext norm_sq_eq
  rw [hfn]
  exact (((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)).add ((contDiff_coord 2).pow 2)

private lemma unitBall_isSmoothDomain : IsSmoothDomain unitBall := by
  refine ⟨Metric.isOpen_ball, ⟨0, by simp [unitBall]⟩, Metric.isBounded_ball,
    (convex_ball (0 : E3) 1).isConnected ⟨0, by simp⟩, ?_⟩
  intro x₀ hx₀
  rw [frontier_unitBall, Metric.mem_sphere, dist_zero_right] at hx₀
  refine ⟨Set.univ, fun x : E3 => ‖x‖ ^ 2 - 1, isOpen_univ, trivial,
    contDiff_norm_sq.sub contDiff_const, ?_, ?_, ?_⟩
  · intro hzero
    have hfd : HasFDerivAt (fun x : E3 => ‖x‖ ^ 2 - 1)
        ((2 * x₀ 0) • coordCLM 0 + (2 * x₀ 1) • coordCLM 1 + (2 * x₀ 2) • coordCLM 2 - 0) x₀ :=
      (hasFDerivAt_norm_sq x₀).sub (hasFDerivAt_const (1 : ℝ) x₀)
    have happ : fderiv ℝ (fun x : E3 => ‖x‖ ^ 2 - 1) x₀ x₀ = 2 * ‖x₀‖ ^ 2 := by
      rw [hfd.fderiv, norm_sq_eq]
      simp [coordCLM]
      ring
    rw [hzero, zero_apply, hx₀] at happ
    norm_num at happ
  · ext x
    change x ∈ unitBall ∧ x ∈ univ ↔ x ∈ univ ∧ ‖x‖ ^ 2 - 1 < 0
    simp only [unitBall, Metric.mem_ball, dist_zero_right, mem_univ, and_true, true_and, sub_neg]
    exact ⟨fun h => by nlinarith [norm_nonneg x], fun h => by nlinarith [norm_nonneg x]⟩
  · ext x
    change x ∈ frontier unitBall ∧ x ∈ univ ↔ x ∈ univ ∧ ‖x‖ ^ 2 - 1 = 0
    rw [frontier_unitBall]
    simp only [Metric.mem_sphere, dist_zero_right, mem_univ, and_true, true_and, sub_eq_zero]
    exact ⟨fun h => by rw [h, one_pow], fun h => by nlinarith [norm_nonneg x]⟩

private lemma unitBall_vol_pos : 0 < domainVol unitBall := by
  have hpos : (0 : ℝ≥0∞) < volume unitBall :=
    Metric.measure_ball_pos volume (0 : E3) one_pos
  have hlt : volume unitBall < ⊤ := measure_ball_lt_top
  exact ENNReal.toReal_pos hpos.ne' hlt.ne

private noncomputable def vec3 (a b c : ℝ) : E3 :=
  WithLp.toLp 2 ![a, b, c]

private lemma vec3_apply_zero (a b c : ℝ) : vec3 a b c 0 = a := rfl
private lemma vec3_apply_one (a b c : ℝ) : vec3 a b c 1 = b := rfl
private lemma vec3_apply_two (a b c : ℝ) : vec3 a b c 2 = c := rfl

private def updE3 (x : E3) (i : Fin 3) (t : ℝ) : E3 :=
  WithLp.toLp 2 (Function.update x.ofLp i t)

private lemma hasDerivAt_line (w : E3 → ℝ) (x : E3) (i : Fin 3)
    (hw : DifferentiableAt ℝ w x) :
    HasDerivAt (fun t : ℝ => w (updE3 x i t)) (partialDeriv w i x) (x i) := by
  have hline : HasDerivAt (fun t : ℝ => updE3 x i t) (stdBasis i) (x i) := by
    have heq : (fun t : ℝ => updE3 x i t) =
        fun t : ℝ => x + (t - x i) • stdBasis i := by
      ext t j
      by_cases hji : j = i
      · subst hji; simp [updE3, stdBasis]
      · simp [updE3, Function.update, hji, stdBasis]
    rw [heq]
    simpa using (((hasDerivAt_id' (x i)).sub_const (x i)).smul_const (stdBasis i)).const_add x
  have hupd : updE3 x i (x i) = x := by ext j; simp [updE3]
  have hw' : HasFDerivAt w (fderiv ℝ w x) (updE3 x i (x i)) := hupd.symm ▸ hw.hasFDerivAt
  exact hw'.comp_hasDerivAt (x i) hline

private noncomputable def e3SplitEquiv (i : Fin 3) : E3 ≃ᵐ (Fin 2 → ℝ) × ℝ :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i)).trans
    MeasurableEquiv.prodComm

private lemma e3Split_symm_cont (i : Fin 3) : Continuous (e3SplitEquiv i).symm := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  by_cases hji : j = i
  · subst hji
    exact continuous_snd.congr fun p =>
      (@Fin.insertNth_apply_same 2 (fun _ => ℝ) j p.2 p.1).symm
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    exact ((continuous_apply k).comp continuous_fst).congr fun p =>
      (@Fin.insertNth_apply_succAbove 2 (fun _ => ℝ) i p.2 p.1 k).symm

private lemma e3Split_measurePreserving (i : Fin 3) :
    MeasurePreserving (e3SplitEquiv i) volume (volume.prod volume) :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i)).trans
    MeasureTheory.Measure.measurePreserving_swap

private lemma e3Split_symm_update (i : Fin 3) (yz : Fin 2 → ℝ) (t s : ℝ) :
    updE3 ((e3SplitEquiv i).symm (yz, t)) i s = (e3SplitEquiv i).symm (yz, s) := by
  ext j
  change Function.update (@Fin.insertNth 2 (fun _ => ℝ) i t yz) i s j =
    @Fin.insertNth 2 (fun _ => ℝ) i s yz j
  rw [Fin.update_insertNth]

private lemma e3Split_symm_coord (i : Fin 3) (yz : Fin 2 → ℝ) (t : ℝ) :
    ((e3SplitEquiv i).symm (yz, t)) i = t :=
  @Fin.insertNth_apply_same 2 (fun _ => ℝ) i t yz

private lemma unitBall_isPoincareConstant : IsPoincareConstant unitBall 2 := by
  refine ⟨by norm_num, ?_⟩
  intro w hw hbdry
  have hdiff : Differentiable ℝ w := hw.differentiable one_ne_zero
  have hcont_w : Continuous w := hw.continuous
  have hcont_g : Continuous (gradVec w) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    exact (hw.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint_w : Integrable (fun x : E3 => unitBall.indicator (fun y => (w y) ^ 2) x) volume := by
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_ball)
    exact ((hcont_w.pow 2).continuousOn.mono subset_closure).integrableOn_compact
      (isCompact_closedBall (0 : E3) 1) |>.mono_set Metric.ball_subset_closedBall
  have hint_g :
      Integrable (fun x : E3 => unitBall.indicator (fun y => ‖gradVec w y‖ ^ 2) x) volume := by
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_ball)
    exact ((hcont_g.norm.pow 2).continuousOn.mono subset_closure).integrableOn_compact
      (isCompact_closedBall (0 : E3) 1) |>.mono_set Metric.ball_subset_closedBall
  let e := e3SplitEquiv 0
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (e3Split_measurePreserving 0).symm
  have hms : MeasurableSet unitBall := Metric.isOpen_ball.measurableSet
  rw [← integral_indicator hms, ← integral_indicator hms]
  have hlhs := (hmp.integral_comp e.symm.measurableEmbedding
    (fun x : E3 => unitBall.indicator (fun y => (w y) ^ 2) x)).symm
  have hrhs := (hmp.integral_comp e.symm.measurableEmbedding
    (fun x : E3 => unitBall.indicator (fun y => ‖gradVec w y‖ ^ 2) x)).symm
  rw [hlhs, hrhs]
  have hint_w' : Integrable (fun p : (Fin 2 → ℝ) × ℝ =>
      unitBall.indicator (fun y => (w y) ^ 2) (e.symm p)) (volume.prod volume) :=
    (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hint_w
  have hint_g' : Integrable (fun p : (Fin 2 → ℝ) × ℝ =>
      unitBall.indicator (fun y => ‖gradVec w y‖ ^ 2) (e.symm p)) (volume.prod volume) :=
    (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hint_g
  rw [integral_prod _ hint_w', integral_prod _ hint_g', ← integral_const_mul]
  refine integral_mono_ae hint_w'.integral_prod_left (hint_g'.integral_prod_left.const_mul _)
    (Eventually.of_forall fun yz => ?_)
  dsimp only
  have hnorm_symm : ∀ t : ℝ, ‖e.symm (yz, t)‖ ^ 2 = t ^ 2 + (yz 0 ^ 2 + yz 1 ^ 2) := by
    intro t
    rw [norm_sq_eq]
    have h0 : (e.symm (yz, t)) 0 = t := rfl
    have h1 : (e.symm (yz, t)) 1 = yz 0 := rfl
    have h2 : (e.symm (yz, t)) 2 = yz 1 := rfl
    rw [h0, h1, h2]; ring
  have hmem_iff : ∀ t : ℝ, e.symm (yz, t) ∈ unitBall ↔ t ^ 2 + (yz 0 ^ 2 + yz 1 ^ 2) < 1 := by
    intro t
    simp only [unitBall, Metric.mem_ball, dist_zero_right]
    constructor
    · intro h; rw [← hnorm_symm t]; nlinarith [norm_nonneg (e.symm (yz, t))]
    · intro h
      have h2 : ‖e.symm (yz, t)‖ ^ 2 < 1 := by rwa [hnorm_symm t]
      nlinarith [norm_nonneg (e.symm (yz, t))]
  by_cases hyz : yz 0 ^ 2 + yz 1 ^ 2 < 1
  · let s : ℝ := Real.sqrt (1 - (yz 0 ^ 2 + yz 1 ^ 2))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs_le : s ≤ 1 := by
      rw [Real.sqrt_le_one]
      linarith [sq_nonneg (yz 0), sq_nonneg (yz 1)]
    have hs_sq : s ^ 2 = 1 - (yz 0 ^ 2 + yz 1 ^ 2) :=
      Real.sq_sqrt (by linarith)
    have hslice : { t : ℝ | e.symm (yz, t) ∈ unitBall } = Ioo (-s) s := by
      ext t
      simp only [mem_ofPred_eq, hmem_iff, mem_Ioo]
      constructor
      · intro h; exact ⟨by nlinarith [hs_sq], by nlinarith [hs_sq]⟩
      · intro ⟨h1, h2⟩; nlinarith [hs_sq]
    let g : ℝ → ℝ := fun t => w (e.symm (yz, t))
    let dg : ℝ → ℝ := fun t => partialDeriv w 0 (e.symm (yz, t))
    let ng : ℝ → ℝ := fun t => ‖gradVec w (e.symm (yz, t))‖ ^ 2
    have hg_cont : Continuous g :=
      hcont_w.comp ((e3Split_symm_cont 0).comp (Continuous.prodMk_right yz))
    have hdg_cont : Continuous dg :=
      ((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
        (Continuous.prodMk_right yz |> fun h => (e3Split_symm_cont _).comp h)
    have hng_cont : Continuous ng :=
      (hcont_g.norm.pow 2).comp ((e3Split_symm_cont _).comp (Continuous.prodMk_right yz))
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (dg t) t := by
      intro t
      have hd := hasDerivAt_line w (e.symm (yz, t)) 0 (hdiff (e.symm (yz, t)))
      rw [e3Split_symm_coord 0 yz t] at hd
      exact hd.congr_of_eventuallyEq (Eventually.of_forall fun r => by
        change w (e.symm (yz, r)) = w (updE3 (e.symm (yz, t)) 0 r)
        rw [e3Split_symm_update])
    have hgs : g s = 0 := by
      apply hbdry
      rw [frontier_unitBall, Metric.mem_sphere, dist_zero_right]
      have hsq : ‖e.symm (yz, s)‖ ^ 2 = 1 := by rw [hnorm_symm, hs_sq]; ring
      nlinarith [norm_nonneg (e.symm (yz, s))]
    have hdg_le_ng : ∀ t : ℝ, (dg t) ^ 2 ≤ ng t := by
      intro t
      change (gradVec w (e.symm (yz, t)) 0) ^ 2 ≤ ‖gradVec w (e.symm (yz, t))‖ ^ 2
      rw [norm_sq_eq]
      linarith [sq_nonneg (gradVec w (e.symm (yz, t)) 1),
        sq_nonneg (gradVec w (e.symm (yz, t)) 2)]
    let J : ℝ := ∫ r in Ioo (-s) s, ng r
    have hJ_nn : 0 ≤ J := setIntegral_nonneg measurableSet_Ioo fun r _ => sq_nonneg _
    have hpt : ∀ t ∈ Ioo (-s) s, (g t) ^ 2 ≤ 2 * J := by
      intro t ht
      have hftc : ∫ r in t..s, dg r = g s - g t :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hg_deriv r)
          (hdg_cont.intervalIntegrable t s)
      rw [hgs, zero_sub] at hftc
      have hgt : g t = -(∫ r in t..s, dg r) := by linarith
      have hlen : 0 < s - t := by linarith [ht.2]
      have hlen2 : s - t ≤ 2 := by linarith [ht.1, hs_le]
      have habs_int : |∫ r in t..s, dg r| ≤ ∫ r in Ioc t s, |dg r| := by
        rw [intervalIntegral.integral_of_le ht.2.le]
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm dg
      have hcs : (∫ r in Ioc t s, |dg r|) ^ 2 ≤ (s - t) * ∫ r in Ioc t s, (dg r) ^ 2 := by
        set A : ℝ := ∫ r in Ioc t s, |dg r|
        have hquad : 0 ≤ ∫ r in Ioc t s, ((s - t) * |dg r| - A) ^ 2 :=
          setIntegral_nonneg measurableSet_Ioc fun r _ => sq_nonneg _
        have hexp : (fun r : ℝ => ((s - t) * |dg r| - A) ^ 2) =
            fun r : ℝ => (s - t) ^ 2 * (dg r) ^ 2 + ((-2 * (s - t) * A) * |dg r| + A ^ 2) := by
          ext r; rw [← sq_abs (dg r)]; ring
        have hi1 : IntegrableOn (fun r => (dg r) ^ 2) (Ioc t s) :=
          (hdg_cont.pow 2).continuousOn.integrableOn_compact isCompact_Icc
            |>.mono_set Ioc_subset_Icc_self
        have hi2 : IntegrableOn (fun r => |dg r|) (Ioc t s) :=
          hdg_cont.abs.continuousOn.integrableOn_compact isCompact_Icc
            |>.mono_set Ioc_subset_Icc_self
        have hi3 : IntegrableOn (fun _ : ℝ => A ^ 2) (Ioc t s) :=
          continuousOn_const.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
        have hi1' : IntegrableOn (fun r => (s - t) ^ 2 * (dg r) ^ 2) (Ioc t s) :=
          hi1.const_mul _
        have hi2' : IntegrableOn (fun r => (-2 * (s - t) * A) * |dg r|) (Ioc t s) :=
          hi2.const_mul _
        have hi23' : IntegrableOn (fun r => (-2 * (s - t) * A) * |dg r| + A ^ 2) (Ioc t s) :=
          hi2'.add hi3
        rw [hexp, integral_add hi1' hi23', integral_add hi2' hi3,
          integral_const_mul, integral_const_mul, setIntegral_const,
          Real.volume_real_Ioc_of_le ht.2.le, smul_eq_mul] at hquad
        have hfactor : (s - t) * ((s - t) * (∫ r in Ioc t s, (dg r) ^ 2) - A ^ 2) ≥ 0 := by
          linarith
        exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hfactor hlen)
      have hsub_int : ∫ r in Ioc t s, (dg r) ^ 2 ≤ J := by
        change ∫ r in Ioc t s, (dg r) ^ 2 ≤ ∫ r in Ioo (-s) s, ng r
        rw [← integral_Ioc_eq_integral_Ioo]
        have hi_ng : IntegrableOn ng (Ioc (-s) s) :=
          hng_cont.continuousOn.integrableOn_compact isCompact_Icc
            |>.mono_set Ioc_subset_Icc_self
        calc ∫ r in Ioc t s, (dg r) ^ 2
            ≤ ∫ r in Ioc t s, ng r := by
              refine setIntegral_mono_on ?_ (hi_ng.mono_set (Ioc_subset_Ioc_left ht.1.le))
                measurableSet_Ioc fun r _ => hdg_le_ng r
              exact (hdg_cont.pow 2).continuousOn.integrableOn_compact isCompact_Icc
                |>.mono_set Ioc_subset_Icc_self
          _ ≤ ∫ r in Ioc (-s) s, ng r :=
              setIntegral_mono_set hi_ng (Eventually.of_forall fun r => sq_nonneg _)
                (Eventually.of_forall fun r hr => ⟨lt_trans ht.1 hr.1, hr.2⟩)
      calc (g t) ^ 2 = |∫ r in t..s, dg r| ^ 2 := by rw [hgt, neg_sq, sq_abs]
        _ ≤ (∫ r in Ioc t s, |dg r|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs_int 2
        _ ≤ (s - t) * ∫ r in Ioc t s, (dg r) ^ 2 := hcs
        _ ≤ (s - t) * J := mul_le_mul_of_nonneg_left hsub_int hlen.le
        _ ≤ 2 * J := mul_le_mul_of_nonneg_right hlen2 hJ_nn
    have hind_l : (fun t : ℝ => unitBall.indicator (fun y => (w y) ^ 2) (e.symm (yz, t))) =
        (Ioo (-s) s).indicator (fun t => (g t) ^ 2) := by
      ext t; by_cases h : e.symm (yz, t) ∈ unitBall
      · have h' : t ∈ Ioo (-s) s := by rwa [← hslice]
        simp [h, h', g]
      · have h' : t ∉ Ioo (-s) s := by rwa [← hslice]
        simp [h, h']
    have hind_r : (fun t : ℝ => unitBall.indicator (fun y => ‖gradVec w y‖ ^ 2) (e.symm (yz, t))) =
        (Ioo (-s) s).indicator ng := by
      ext t; by_cases h : e.symm (yz, t) ∈ unitBall
      · have h' : t ∈ Ioo (-s) s := by rwa [← hslice]
        simp [h, h', ng]
      · have h' : t ∉ Ioo (-s) s := by rwa [← hslice]
        simp [h, h']
    rw [hind_l, hind_r, integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo]
    have hi_g2 : IntegrableOn (fun t => (g t) ^ 2) (Ioo (-s) s) :=
      (hg_cont.pow 2).continuousOn.integrableOn_compact isCompact_Icc
        |>.mono_set Ioo_subset_Icc_self
    have hi_c : IntegrableOn (fun _ : ℝ => 2 * J) (Ioo (-s) s) :=
      continuousOn_const.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self
    calc ∫ t in Ioo (-s) s, (g t) ^ 2
        ≤ ∫ _ in Ioo (-s) s, (2 * J) := setIntegral_mono_on hi_g2 hi_c measurableSet_Ioo hpt
      _ = (s - (-s)) * (2 * J) := by
          rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
      _ = (2 * s) * (2 * J) := by ring
      _ ≤ (2 * 1) * (2 * J) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by norm_num) hJ_nn)
      _ = 2 ^ 2 * J := by ring
  · have hempty : ∀ t : ℝ, e.symm (yz, t) ∉ unitBall := by
      intro t ht
      rw [hmem_iff] at ht
      linarith [sq_nonneg t]
    simp [hempty]

/-! ### Integration by parts (divergence theorem) for compactly supported tests in `unitBall` -/

private lemma ibp_unitBall (F : Fin 3 → E3 → ℝ) (f : E3 → ℝ)
    (hF : ∀ i : Fin 3, ContDiff ℝ 1 (F i))
    (hdiv : ∀ x ∈ unitBall, -(∑ i : Fin 3, partialDeriv (F i) i x) = f x)
    (φ : E3 → ℝ) (hφ : ContDiff ℝ SmoothOrder φ) (hsupp : tsupport φ ⊆ unitBall) :
    ∫ x in unitBall, (∑ i : Fin 3, partialDeriv φ i x * F i x) =
      ∫ x in unitBall, f x * φ x := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp [SmoothOrder])
  have hzero_out : ∀ x : E3, x ∉ tsupport φ → φ x = 0 ∧ ∀ i : Fin 3, partialDeriv φ i x = 0 := by
    intro x hx
    refine ⟨image_eq_zero_of_notMem_tsupport hx, fun i => ?_⟩
    have hev : φ =ᶠ[𝓝 x] 0 := by
      filter_upwards [isOpen_compl_iff.mpr (isClosed_tsupport φ) |>.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hfd : HasFDerivAt φ (0 : E3 →L[ℝ] ℝ) x :=
      (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev
    simp [partialDeriv, hfd.fderiv]
  have hcoord : ∀ i : Fin 3,
      ∫ x in unitBall, (partialDeriv φ i x * F i x + φ x * partialDeriv (F i) i x) = 0 := by
    intro i
    let g : E3 → ℝ := fun x => partialDeriv φ i x * F i x + φ x * partialDeriv (F i) i x
    have hg_cont : Continuous g := by
      have hp1 : Continuous (fun x => partialDeriv φ i x) :=
        (hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hp2 : Continuous (fun x => partialDeriv (F i) i x) :=
        ((hF i).continuous_fderiv one_ne_zero).clm_apply continuous_const
      exact (hp1.mul (hF i).continuous).add (hφ1.continuous.mul hp2)
    have hg_out : ∀ x : E3, x ∉ unitBall → g x = 0 := by
      intro x hx
      have hxt : x ∉ tsupport φ := fun h => hx (hsupp h)
      rcases hzero_out x hxt with ⟨h0, hd0⟩
      simp [g, h0, hd0 i]
    have hg_int : Integrable g volume := by
      have hcs : HasCompactSupport g := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) 1) ?_
        intro x hx
        apply Metric.ball_subset_closedBall
        by_contra hnb
        exact hx (hg_out x hnb)
      exact hg_cont.integrable_of_hasCompactSupport hcs
    have hset_eq : ∫ x in unitBall, g x = ∫ x : E3, g x := by
      have hms : MeasurableSet unitBall := Metric.isOpen_ball.measurableSet
      rw [← integral_indicator hms]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ unitBall
      · simp [hx]
      · simp [hx, hg_out x hx]
    rw [hset_eq]
    let e := e3SplitEquiv i
    have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
      (e3Split_measurePreserving i).symm
    rw [← hmp.integral_comp e.symm.measurableEmbedding g]
    have hg_int' : Integrable (fun p => g (e.symm p)) (volume.prod volume) :=
      (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hg_int
    rw [integral_prod _ hg_int']
    refine integral_eq_zero_of_ae (Eventually.of_forall fun yz => ?_)
    let H : ℝ → ℝ := fun t => φ (e.symm (yz, t)) * F i (e.symm (yz, t))
    have hH_deriv : ∀ t : ℝ, HasDerivAt H (g (e.symm (yz, t))) t := by
      intro t
      have hd1 := hasDerivAt_line φ (e.symm (yz, t)) i
        ((hφ1.differentiable one_ne_zero) (e.symm (yz, t)))
      have hd2 := hasDerivAt_line (F i) (e.symm (yz, t)) i
        (((hF i).differentiable one_ne_zero) (e.symm (yz, t)))
      rw [e3Split_symm_coord i yz t] at hd1 hd2
      have hd1' : HasDerivAt (fun r => φ (e.symm (yz, r)))
          (partialDeriv φ i (e.symm (yz, t))) t :=
        hd1.congr_of_eventuallyEq (Eventually.of_forall fun r => by
          change φ (e.symm (yz, r)) = φ (updE3 (e.symm (yz, t)) i r)
          rw [e3Split_symm_update])
      have hd2' : HasDerivAt (fun r => F i (e.symm (yz, r)))
          (partialDeriv (F i) i (e.symm (yz, t))) t :=
        hd2.congr_of_eventuallyEq (Eventually.of_forall fun r => by
          change F i (e.symm (yz, r)) = F i (updE3 (e.symm (yz, t)) i r)
          rw [e3Split_symm_update])
      exact hd1'.mul hd2'
    have hout_t : ∀ t : ℝ, 1 ≤ |t| → e.symm (yz, t) ∉ unitBall := by
      intro t ht hmem
      rw [unitBall, Metric.mem_ball, dist_zero_right] at hmem
      have hc : |t| ≤ ‖e.symm (yz, t)‖ := by
        have := norm_le_pi_norm (WithLp.ofLp (e.symm (yz, t))) i
        have hsq : t ^ 2 ≤ ‖e.symm (yz, t)‖ ^ 2 := by
          have hns := norm_sq_eq (e.symm (yz, t))
          have hci := e3Split_symm_coord i yz t
          have h0 := sq_nonneg ((e.symm (yz, t)) 0)
          have h1 := sq_nonneg ((e.symm (yz, t)) 1)
          have h2 := sq_nonneg ((e.symm (yz, t)) 2)
          fin_cases i
          · change (e.symm (yz, t)) 0 = t at hci; rw [hci] at hns; linarith
          · change (e.symm (yz, t)) 1 = t at hci; rw [hci] at hns; linarith
          · change (e.symm (yz, t)) 2 = t at hci; rw [hci] at hns; linarith
        nlinarith [norm_nonneg (e.symm (yz, t)), abs_nonneg t, sq_abs t]
      linarith
    have hind : (fun t : ℝ => g (e.symm (yz, t))) =
        (Ioc (-2 : ℝ) 2).indicator (fun t => g (e.symm (yz, t))) := by
      ext t
      by_cases ht : t ∈ Ioc (-2 : ℝ) 2
      · simp [ht]
      · have habs : 1 ≤ |t| := by
          rw [mem_Ioc, not_and_or] at ht
          rcases ht with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        simp [ht, hg_out _ (hout_t t habs)]
    change ∫ t : ℝ, g (e.symm (yz, t)) = 0
    rw [hind, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
    have hg_ci : IntervalIntegrable (fun t => g (e.symm (yz, t))) volume (-2) 2 :=
      (hg_cont.comp
        ((e3Split_symm_cont _).comp (Continuous.prodMk_right yz))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hH_deriv t) hg_ci]
    have hH2 : H 2 = 0 := by
      have hnb := hout_t 2 (by norm_num)
      simp [H, (hzero_out _ (fun h => hnb (hsupp h))).1]
    have hHm2 : H (-2) = 0 := by
      have hnb := hout_t (-2) (by norm_num)
      simp [H, (hzero_out _ (fun h => hnb (hsupp h))).1]
    rw [hH2, hHm2, sub_self]
  have hint1 : ∀ i : Fin 3,
      IntegrableOn (fun x => partialDeriv φ i x * F i x) unitBall := by
    intro i
    have hc : Continuous (fun x => partialDeriv φ i x * F i x) :=
      ((hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul (hF i).continuous
    exact hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E3) 1)
      |>.mono_set Metric.ball_subset_closedBall
  have hint2 : ∀ i : Fin 3,
      IntegrableOn (fun x => φ x * partialDeriv (F i) i x) unitBall := by
    intro i
    have hc : Continuous (fun x => φ x * partialDeriv (F i) i x) :=
      hφ1.continuous.mul (((hF i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
    exact hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E3) 1)
      |>.mono_set Metric.ball_subset_closedBall
  have hsum_zero : (∫ x in unitBall, ∑ i : Fin 3, partialDeriv φ i x * F i x) +
      (∫ x in unitBall, ∑ i : Fin 3, φ x * partialDeriv (F i) i x) = 0 := by
    rw [integral_finsetSum Finset.univ fun i _ => hint1 i,
      integral_finsetSum Finset.univ fun i _ => hint2 i,
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← integral_add (hint1 i) (hint2 i)]
    exact hcoord i
  have hrhs_eq : ∫ x in unitBall, f x * φ x =
      -(∫ x in unitBall, ∑ i : Fin 3, φ x * partialDeriv (F i) i x) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    rw [← hdiv x hx, neg_mul, neg_inj, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hrhs_eq]
  linarith

/-! ### Holder norms and `L^∞` norms on `unitBall` -/

private lemma matMaxNorm_nonneg (M : Mat3) : 0 ≤ matMaxNorm M := by
  have h := Finset.le_sup' (fun p : Fin 3 × Fin 3 => |M p.1 p.2|)
    (Finset.mem_univ ((0 : Fin 3), (0 : Fin 3)))
  exact le_trans (abs_nonneg _) h

private lemma matMaxNorm_le_iff (M : Mat3) (K : ℝ) :
    matMaxNorm M ≤ K ↔ ∀ i j : Fin 3, |M i j| ≤ K := by
  simp only [matMaxNorm, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left, Prod.forall]

private lemma isHolderOn_of_contDiff {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (M : E3 → Mat3) (hM : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => M x i j)) :
    IsHolderOn unitBall α M := by
  have hK : IsCompact (closure unitBall) := by
    rw [closure_unitBall]; exact isCompact_closedBall (0 : E3) 1
  have hne : (closure unitBall).Nonempty := ⟨0, by simp [closure_unitBall]⟩
  have hconv : Convex ℝ (closure unitBall) := by
    rw [closure_unitBall]; exact convex_closedBall (0 : E3) 1
  have hbd0 : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ x ∈ closure unitBall, matMaxNorm (M x) ≤ K₀ := by
    have hcont : Continuous (fun x => matMaxNorm (M x)) := by
      exact Continuous.finset_sup'_apply Finset.univ_nonempty
        fun p _ => (hM p.1 p.2).continuous.abs
    rcases hK.exists_isMaxOn hne hcont.continuousOn with ⟨x₀, hx₀, hmax⟩
    exact ⟨matMaxNorm (M x₀), matMaxNorm_nonneg _, fun x hx => hmax hx⟩
  have hbd1 : ∀ i j : Fin 3, ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ closure unitBall, ∀ y ∈ closure unitBall,
      |M x i j - M y i j| ≤ L * dist x y := by
    intro i j
    have hc : Continuous (fun x => ‖fderiv ℝ (fun z => M z i j) x‖) :=
      ((hM i j).continuous_fderiv one_ne_zero).norm
    rcases hK.exists_isMaxOn hne hc.continuousOn with ⟨x₀, hx₀, hmax⟩
    refine ⟨‖fderiv ℝ (fun z => M z i j) x₀‖, norm_nonneg _, fun x hx y hy => ?_⟩
    have hmvt := hconv.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hM i j).differentiable one_ne_zero z) (fun z hz => hmax hz) hy hx
    simpa [Real.norm_eq_abs, dist_eq_norm] using hmvt
  choose L hLnn hLlip using hbd1
  let Lmax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : Fin 3 × Fin 3 => L p.1 p.2)
  have hLmax_nn : 0 ≤ Lmax :=
    le_trans (hLnn 0 0) (Finset.le_sup' (fun p : Fin 3 × Fin 3 => L p.1 p.2)
      (Finset.mem_univ ((0 : Fin 3), (0 : Fin 3))))
  refine ⟨hbd0, ⟨2 * Lmax, mul_nonneg zero_le_two hLmax_nn, fun x hx y hy => ?_⟩⟩
  rw [matMaxNorm_le_iff]
  intro i j
  have hlip : |M x i j - M y i j| ≤ Lmax * dist x y :=
    le_trans (hLlip i j x hx y hy)
      (mul_le_mul_of_nonneg_right
        (Finset.le_sup' (fun p : Fin 3 × Fin 3 => L p.1 p.2) (Finset.mem_univ (i, j)))
        dist_nonneg)
  have hd_le2 : dist x y ≤ 2 := by
    rw [closure_unitBall] at hx hy
    calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
      _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]
      _ ≤ 1 + 1 := add_le_add hx hy
      _ = 2 := by norm_num
  have hd_pow : dist x y ≤ 2 * dist x y ^ α := by
    by_cases hd0 : dist x y = 0
    · rw [hd0, Real.zero_rpow hα0.ne', mul_zero]
    · have hdp : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
      have hsplit : dist x y = dist x y ^ (1 - α) * dist x y ^ α := by
        rw [← Real.rpow_add hdp, sub_add_cancel, Real.rpow_one]
      have h1a : dist x y ^ (1 - α) ≤ 2 := by
        calc dist x y ^ (1 - α) ≤ (2 : ℝ) ^ (1 - α) :=
              Real.rpow_le_rpow hdp.le hd_le2 (by linarith)
          _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
      calc dist x y = dist x y ^ (1 - α) * dist x y ^ α := hsplit
        _ ≤ 2 * dist x y ^ α := mul_le_mul_of_nonneg_right h1a (Real.rpow_nonneg hdp.le α)
  calc |(M x - M y) i j| = |M x i j - M y i j| := rfl
    _ ≤ Lmax * dist x y := hlip
    _ ≤ Lmax * (2 * dist x y ^ α) := mul_le_mul_of_nonneg_left hd_pow hLmax_nn
    _ = 2 * Lmax * dist x y ^ α := by ring

private def Bmat : Mat3 := Matrix.diagonal ![2, -1, -1]

private def Bfield : E3 → Mat3 := fun _ => Bmat

private lemma Bfield_symm : IsSymmetricOn unitBall Bfield := by
  intro _ _
  ext i j
  by_cases hij : i = j
  · subst hij; rfl
  · simp [Bfield, Bmat, Matrix.diagonal, hij, Ne.symm hij]

private lemma Bmat_maxNorm : matMaxNorm Bmat = 2 := by
  apply le_antisymm
  · rw [matMaxNorm_le_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Bmat, Matrix.diagonal]
  · have h := Finset.le_sup' (fun p : Fin 3 × Fin 3 => |Bmat p.1 p.2|)
      (Finset.mem_univ ((0 : Fin 3), (0 : Fin 3)))
    have h00 : |Bmat 0 0| = 2 := by simp [Bmat]
    change 2 ≤ Finset.univ.sup' Finset.univ_nonempty fun p : Fin 3 × Fin 3 => |Bmat p.1 p.2|
    exact h00 ▸ h

private lemma Bfield_holder {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsHolderOn unitBall α Bfield :=
  isHolderOn_of_contDiff hα0 hα1 Bfield fun _ _ => contDiff_const

private lemma Bfield_holderNorm (α : ℝ) : holderNorm unitBall α Bfield = 2 := by
  unfold holderNorm
  have hs1 : { r : ℝ | ∃ x ∈ closure unitBall, r = matMaxNorm (Bfield x) } = {2} := by
    ext r
    simp only [mem_ofPred_eq, Bfield, Bmat_maxNorm, mem_singleton_iff]
    exact ⟨fun ⟨_, _, hr⟩ => hr, fun hr => ⟨0, by simp [closure_unitBall], hr⟩⟩
  have hs2 : { r : ℝ | ∃ x ∈ closure unitBall, ∃ y ∈ closure unitBall, x ≠ y ∧
      r = matMaxNorm (Bfield x - Bfield y) / dist x y ^ α } = {0} := by
    have h0 : matMaxNorm (0 : Mat3) = 0 :=
      le_antisymm ((matMaxNorm_le_iff 0 0).mpr fun _ _ => by simp) (matMaxNorm_nonneg 0)
    ext r
    simp only [mem_ofPred_eq, Bfield, sub_self, h0, zero_div, mem_singleton_iff]
    refine ⟨fun ⟨_, _, _, _, _, hr⟩ => hr, fun hr => ?_⟩
    refine ⟨0, by simp [closure_unitBall], vec3 (1 / 2) 0 0, ?_, ?_, hr⟩
    · rw [closure_unitBall, Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖vec3 (1 / 2) 0 0‖ ^ 2 = 1 / 4 := by
        rw [norm_sq_eq]; simp [vec3]; norm_num
      nlinarith [norm_nonneg (vec3 (1 / 2) 0 0)]
    · intro heq
      have := congrArg (fun z : E3 => z 0) heq
      simp [vec3] at this
  rw [hs1, hs2, csSup_singleton, csSup_singleton, add_zero]

private lemma memLp_top_of_continuous_bound {F : Type*} [NormedAddCommGroup F]
    (g : E3 → F) (hg : Continuous g) (M : ℝ) (hM : 0 ≤ M)
    (hbd : ∀ x ∈ unitBall, ‖g x‖ ≤ M) :
    MemLp g ⊤ (volume.restrict unitBall) ∧
      (eLpNorm g ⊤ (volume.restrict unitBall)).toReal ≤ M := by
  have hmp : MemLp g ⊤ (volume.restrict unitBall) :=
    ⟨hg.aestronglyMeasurable, by
      rw [eLpNorm_exponent_top]
      refine lt_of_le_of_lt (essSup_le_of_ae_le (ENNReal.ofReal M) ?_) ENNReal.ofReal_lt_top
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hbd x hx)⟩
  refine ⟨hmp, ?_⟩
  have hle : eLpNorm g ⊤ (volume.restrict unitBall) ≤ ENNReal.ofReal M := by
    rw [eLpNorm_exponent_top]
    refine essSup_le_of_ae_le (ENNReal.ofReal M) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hbd x hx)
  exact (ENNReal.toReal_le_of_le_ofReal hM hle)

private lemma le_linfty_of_continuous_at {F : Type*} [NormedAddCommGroup F]
    (g : E3 → F) (hg : Continuous g) (hmp : MemLp g ⊤ (volume.restrict unitBall))
    (x₀ : E3) (hx₀ : x₀ ∈ unitBall) :
    ‖g x₀‖ ≤ (eLpNorm g ⊤ (volume.restrict unitBall)).toReal := by
  by_contra hlt
  have hgt : (eLpNorm g ⊤ (volume.restrict unitBall)).toReal < ‖g x₀‖ := not_le.mp hlt
  set S : ℝ := (eLpNorm g ⊤ (volume.restrict unitBall)).toReal
  have hSgt : S < ‖g x₀‖ := hgt
  let m : ℝ := (S + ‖g x₀‖) / 2
  have hm1 : S < m := by dsimp [m]; linarith
  have hm2 : m < ‖g x₀‖ := by dsimp [m]; linarith
  have hopen : IsOpen ({ x : E3 | m < ‖g x‖ } ∩ unitBall) :=
    (isOpen_lt continuous_const hg.norm).inter Metric.isOpen_ball
  have hmem : x₀ ∈ { x : E3 | m < ‖g x‖ } ∩ unitBall := ⟨hm2, hx₀⟩
  rcases Metric.isOpen_iff.mp hopen x₀ hmem with ⟨r, hr, hsub⟩
  have hpos_meas : (0 : ℝ≥0∞) < (volume.restrict unitBall) (Metric.ball x₀ r) := by
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
      inter_eq_self_of_subset_left (fun y hy => (hsub hy).2)]
    exact Metric.measure_ball_pos volume x₀ hr
  have hae : ∀ᵐ x ∂(volume.restrict unitBall), ‖g x‖ₑ ≤ eLpNorm g ⊤ (volume.restrict unitBall) := by
    rw [eLpNorm_exponent_top]
    exact ae_le_essSup
  have hex : ∃ x ∈ Metric.ball x₀ r, ‖g x‖ₑ ≤ eLpNorm g ⊤ (volume.restrict unitBall) := by
    by_contra hno
    have hnull : (volume.restrict unitBall) (Metric.ball x₀ r) = 0 :=
      measure_mono_null (fun x hx hle => hno ⟨x, hx, hle⟩) (ae_iff.mp hae)
    exact hpos_meas.ne' hnull
  rcases hex with ⟨x, hx, hle⟩
  have hfin : eLpNorm g ⊤ (volume.restrict unitBall) ≠ ⊤ := hmp.2.ne
  have hnorm_le : ‖g x‖ ≤ S := by
    have h1 := ENNReal.toReal_mono hfin hle
    rwa [toReal_enorm] at h1
  have hnorm_gt : m < ‖g x‖ := (hsub hx).1
  linarith

/-! ### Closed-form radial high-anisotropy counterexample family -/

private noncomputable def sigmaFn (s : ℝ) : ℝ :=
  8 * (s + 1) ^ 2 / (s ^ 2 + 2 * s + 8)

private noncomputable def dSigmaFn (s : ℝ) : ℝ :=
  112 * (s + 1) / (s ^ 2 + 2 * s + 8) ^ 2

private lemma denom_pos (s : ℝ) : 0 < s ^ 2 + 2 * s + 8 := by
  have : s ^ 2 + 2 * s + 8 = (s + 1) ^ 2 + 7 := by ring
  linarith [sq_nonneg (s + 1)]

private lemma hasDerivAt_sigmaFn (s : ℝ) : HasDerivAt sigmaFn (dSigmaFn s) s := by
  have hnum : HasDerivAt (fun t : ℝ => 8 * (t + 1) ^ 2) (16 * (s + 1)) s := by
    have h1 := ((hasDerivAt_id' s).add_const (1 : ℝ)).pow 2
    exact (h1.const_mul 8).congr_deriv (by ring)
  have hden : HasDerivAt (fun t : ℝ => t ^ 2 + 2 * t + 8) (2 * s + 2) s := by
    have h1 := (hasDerivAt_id' s).pow 2
    have h2 := (hasDerivAt_id' s).const_mul 2
    exact ((h1.add h2).add_const 8).congr_deriv (by ring)
  exact (hnum.div hden (denom_pos s).ne').congr_deriv (by
    unfold dSigmaFn
    have hne : s ^ 2 + 2 * s + 8 ≠ 0 := (denom_pos s).ne'
    field_simp
    ring)

private lemma sigmaFn_bounds {s : ℝ} (hs : 0 ≤ s) : 1 ≤ sigmaFn s ∧ sigmaFn s ≤ 8 := by
  have hd := denom_pos s
  unfold sigmaFn
  refine ⟨?_, ?_⟩
  · rw [one_le_div hd]; nlinarith [sq_nonneg s]
  · rw [div_le_iff₀ hd]; nlinarith [sq_nonneg s]

private lemma s_mul_dSigmaFn_bounds {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ s * dSigmaFn s ∧ s * dSigmaFn s ≤ 4 := by
  have hd := denom_pos s
  unfold dSigmaFn
  refine ⟨by positivity, ?_⟩
  rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hd)]
  have hpoly : 4 * (s ^ 2 + 2 * s + 8) ^ 2 - s * (112 * (s + 1)) =
      4 * (s ^ 2 - 4) ^ 2 + 16 * s ^ 3 + 16 * s + 192 := by ring
  have hs3 : 0 ≤ s ^ 3 := pow_nonneg hs 3
  linarith [sq_nonneg (s ^ 2 - 4)]

private noncomputable def psiFn (s : ℝ) : ℝ :=
  20 * sigmaFn s + 8 * s * dSigmaFn s - 6

private lemma psiFn_cont : Continuous psiFn := by
  have hcS : Continuous sigmaFn :=
    (continuous_const.mul ((continuous_id.add continuous_const).pow 2)).div
      (((continuous_id.pow 2).add (continuous_const.mul continuous_id)).add continuous_const)
      fun s => (denom_pos s).ne'
  have hcdS : Continuous dSigmaFn :=
    (continuous_const.mul (continuous_id.add continuous_const)).div
      ((((continuous_id.pow 2).add (continuous_const.mul continuous_id)).add
        continuous_const).pow 2)
      fun s => (sq_pos_of_pos (denom_pos s)).ne'
  exact ((continuous_const.mul hcS).add ((continuous_const.mul continuous_id).mul hcdS)).sub
    continuous_const

private lemma psiFn_bounds {s : ℝ} (hs : 0 ≤ s) : 14 ≤ psiFn s ∧ psiFn s ≤ 186 := by
  have h1 := sigmaFn_bounds hs
  have h2 := s_mul_dSigmaFn_bounds hs
  unfold psiFn
  exact ⟨by linarith, by linarith⟩

private noncomputable def tauFn (ε q : ℝ) : ℝ :=
  7 * (q + 2 * ε ^ 2) / (q ^ 2 + 2 * ε ^ 2 * q + 8 * ε ^ 4)

private lemma tauDen_pos {ε : ℝ} (hε : 0 < ε) (q : ℝ) :
    0 < q ^ 2 + 2 * ε ^ 2 * q + 8 * ε ^ 4 := by
  have : q ^ 2 + 2 * ε ^ 2 * q + 8 * ε ^ 4 = (q + ε ^ 2) ^ 2 + 7 * ε ^ 4 := by ring
  have h4 : 0 < ε ^ 4 := pow_pos hε 4
  linarith [sq_nonneg (q + ε ^ 2)]

private lemma tauFn_nonneg {ε q : ℝ} (hε : 0 < ε) (hq : 0 ≤ q) : 0 ≤ tauFn ε q := by
  unfold tauFn
  exact div_nonneg (by positivity) (tauDen_pos hε q).le

private lemma tauFn_mul_eq {ε : ℝ} (hε : 0 < ε) (q : ℝ) :
    1 + q * tauFn ε q = sigmaFn (q / ε ^ 2) := by
  unfold tauFn sigmaFn
  have he2 : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε).ne'
  rw [mul_div_assoc', one_add_div (tauDen_pos hε q).ne', div_eq_div_iff (tauDen_pos hε q).ne'
    (denom_pos (q / ε ^ 2)).ne']
  field_simp
  ring

private lemma hasDerivAt_tauFn {ε : ℝ} (hε : 0 < ε) (q : ℝ) :
    HasDerivAt (tauFn ε)
      ((7 * (q ^ 2 + 2 * ε ^ 2 * q + 8 * ε ^ 4) -
        7 * (q + 2 * ε ^ 2) * (2 * q + 2 * ε ^ 2)) /
        (q ^ 2 + 2 * ε ^ 2 * q + 8 * ε ^ 4) ^ 2) q := by
  have hnum : HasDerivAt (fun t : ℝ => 7 * (t + 2 * ε ^ 2)) 7 q := by
    simpa using ((hasDerivAt_id' q).add_const (2 * ε ^ 2)).const_mul 7
  have hden : HasDerivAt (fun t : ℝ => t ^ 2 + 2 * ε ^ 2 * t + 8 * ε ^ 4)
      (2 * q + 2 * ε ^ 2) q := by
    have h1 := (hasDerivAt_id' q).pow 2
    have h2 := (hasDerivAt_id' q).const_mul (2 * ε ^ 2)
    exact ((h1.add h2).add_const (8 * ε ^ 4)).congr_deriv (by ring)
  exact hnum.div hden (tauDen_pos hε q).ne'

private lemma tauFn_contDiff {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 1 (tauFn ε) :=
  ((contDiff_const.mul (contDiff_id.add contDiff_const)).div
    (((contDiff_id.pow 2).add (contDiff_const.mul contDiff_id)).add contDiff_const)
    fun q => (tauDen_pos hε q).ne')

private noncomputable def Atilde (ε : ℝ) (x : E3) : Mat3 :=
  fun i j => (if i = j then 1 else 0) + tauFn ε (‖x‖ ^ 2) * x i * x j

private noncomputable def Afield (ε δ : ℝ) (x : E3) : Mat3 :=
  Atilde ε x - δ • Bmat

private lemma Afield_add_eq (ε δ : ℝ) :
    (fun x : E3 => Afield ε δ x + δ • Bfield x) = Atilde ε := by
  ext x i j
  simp [Afield, Bfield]

private lemma Atilde_entry_contDiff {ε : ℝ} (hε : 0 < ε) (i j : Fin 3) :
    ContDiff ℝ 1 (fun x : E3 => Atilde ε x i j) := by
  have hns : ContDiff ℝ 1 (fun x : E3 => ‖x‖ ^ 2) :=
    contDiff_norm_sq.of_le (by simp [SmoothOrder])
  have hci : ContDiff ℝ 1 (fun x : E3 => x i) :=
    (contDiff_coord i).of_le (by simp [SmoothOrder])
  have hcj : ContDiff ℝ 1 (fun x : E3 => x j) :=
    (contDiff_coord j).of_le (by simp [SmoothOrder])
  exact contDiff_const.add ((((tauFn_contDiff hε).comp hns).mul hci).mul hcj)

private lemma Afield_symm (ε δ : ℝ) : IsSymmetricOn unitBall (Afield ε δ) := by
  intro x _
  ext i j
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp [Afield, Atilde, Bmat, Matrix.diagonal, hij, hji]
    ring

private lemma Afield_holder {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 < ε) (δ : ℝ) :
    IsHolderOn unitBall α (Afield ε δ) :=
  isHolderOn_of_contDiff hα0 hα1 (Afield ε δ) fun i j =>
    (Atilde_entry_contDiff hε i j).sub contDiff_const

private lemma Atilde_elliptic {ε : ℝ} (hε : 0 < ε) (c : ℝ) (hc : c < 1) :
    IsEllipticOn unitBall c (Atilde ε) := by
  intro x _ ξ hξ
  have hpos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
  have htau : 0 ≤ tauFn ε (‖x‖ ^ 2) := tauFn_nonneg hε (sq_nonneg _)
  have hqf : (∑ i : Fin 3, ∑ j : Fin 3, Atilde ε x i j * ξ i * ξ j) =
      ‖ξ‖ ^ 2 + tauFn ε (‖x‖ ^ 2) * (x 0 * ξ 0 + x 1 * ξ 1 + x 2 * ξ 2) ^ 2 := by
    rw [norm_sq_eq ξ]
    simp only [Fin.sum_univ_three, Fin.isValue, Atilde]
    norm_num [Fin.ext_iff]
    ring
  rw [hqf]
  have hnn : 0 ≤ tauFn ε (‖x‖ ^ 2) * (x 0 * ξ 0 + x 1 * ξ 1 + x 2 * ξ 2) ^ 2 :=
    mul_nonneg htau (sq_nonneg _)
  nlinarith

private lemma Afield_elliptic {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) :
    IsEllipticOn unitBall (1 / 2) (Afield ε δ) := by
  intro x _ ξ hξ
  have hpos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
  have htau : 0 ≤ tauFn ε (‖x‖ ^ 2) := tauFn_nonneg hε (sq_nonneg _)
  have hqf : (∑ i : Fin 3, ∑ j : Fin 3, Afield ε δ x i j * ξ i * ξ j) =
      ‖ξ‖ ^ 2 + tauFn ε (‖x‖ ^ 2) * (x 0 * ξ 0 + x 1 * ξ 1 + x 2 * ξ 2) ^ 2 -
        δ * (2 * ξ 0 ^ 2 - ξ 1 ^ 2 - ξ 2 ^ 2) := by
    rw [norm_sq_eq ξ]
    simp only [Fin.sum_univ_three, Fin.isValue, Afield, Atilde, Bmat, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num [Fin.ext_iff]
    ring
  have hBbd : δ * (2 * ξ 0 ^ 2 - ξ 1 ^ 2 - ξ 2 ^ 2) ≤ 2 * δ * ‖ξ‖ ^ 2 := by
    rw [norm_sq_eq ξ]
    nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1), sq_nonneg (ξ 2)]
  have hnn : 0 ≤ tauFn ε (‖x‖ ^ 2) * (x 0 * ξ 0 + x 1 * ξ 1 + x 2 * ξ 2) ^ 2 :=
    mul_nonneg htau (sq_nonneg _)
  rw [hqf]
  nlinarith

/-! ### Exact closed-form unperturbed and perturbed solutions `u_ε` and `v_ε` -/

private noncomputable def Gfn (ε q : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..q, psiFn (t / ε ^ 2)

private lemma hasDerivAt_Gfn (ε q : ℝ) :
    HasDerivAt (Gfn ε) ((1 / 2 : ℝ) * psiFn (q / ε ^ 2)) q := by
  have hc : Continuous (fun t : ℝ => psiFn (t / ε ^ 2)) :=
    psiFn_cont.comp (continuous_id.div_const (ε ^ 2))
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 q)
    (hc.stronglyMeasurableAtFilter volume (𝓝 q)) hc.continuousAt).const_mul (1 / 2)

private lemma Gfn_bounds {ε q : ℝ} (hε : 0 < ε) (hq : 0 ≤ q) :
    7 * q ≤ Gfn ε q ∧ Gfn ε q ≤ 93 * q := by
  have hc : Continuous (fun t : ℝ => psiFn (t / ε ^ 2)) :=
    psiFn_cont.comp (continuous_id.div_const (ε ^ 2))
  have hlo : ∫ _ in (0 : ℝ)..q, (14 : ℝ) ≤ ∫ t in (0 : ℝ)..q, psiFn (t / ε ^ 2) :=
    intervalIntegral.integral_mono_on hq (continuous_const.intervalIntegrable 0 q)
      (hc.intervalIntegrable 0 q) fun t ht =>
        (psiFn_bounds (div_nonneg ht.1 (sq_pos_of_pos hε).le)).1
  have hhi : ∫ t in (0 : ℝ)..q, psiFn (t / ε ^ 2) ≤ ∫ _ in (0 : ℝ)..q, (186 : ℝ) :=
    intervalIntegral.integral_mono_on hq (hc.intervalIntegrable 0 q)
      (continuous_const.intervalIntegrable 0 q) fun t ht =>
        (psiFn_bounds (div_nonneg ht.1 (sq_pos_of_pos hε).le)).2
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hlo hhi
  unfold Gfn
  exact ⟨by linarith, by linarith⟩

private noncomputable def gFn (ε q : ℝ) : ℝ :=
  ((3 / 2 : ℝ) * q + 3 * ε ^ 2) * (q + ε ^ 2) ^ (-(7 / 4 : ℝ))

private noncomputable def dgFn (ε q : ℝ) : ℝ :=
  (-(9 / 8 : ℝ) * q - (15 / 4 : ℝ) * ε ^ 2) * (q + ε ^ 2) ^ (-(11 / 4 : ℝ))

private noncomputable def ddgFn (ε q : ℝ) : ℝ :=
  ((63 / 32 : ℝ) * q + (147 / 16 : ℝ) * ε ^ 2) * (q + ε ^ 2) ^ (-(15 / 4 : ℝ))

private lemma hasDerivAt_gFn {ε q : ℝ} (hqe : 0 < q + ε ^ 2) :
    HasDerivAt (gFn ε) (dgFn ε q) q := by
  have h1 : HasDerivAt (fun t : ℝ => (3 / 2 : ℝ) * t + 3 * ε ^ 2) (3 / 2) q := by
    simpa using ((hasDerivAt_id' q).const_mul (3 / 2 : ℝ)).add_const (3 * ε ^ 2)
  have h2 : HasDerivAt (fun t : ℝ => (t + ε ^ 2) ^ (-(7 / 4 : ℝ)))
      (-(7 / 4 : ℝ) * (q + ε ^ 2) ^ (-(7 / 4 : ℝ) - 1)) q := by
    have h := ((hasDerivAt_id' q).add_const (ε ^ 2)).rpow_const
      (p := -(7 / 4 : ℝ)) (Or.inl hqe.ne')
    exact h.congr_deriv (by ring)
  refine (h1.mul h2).congr_deriv ?_
  unfold dgFn
  have hpow : (q + ε ^ 2) ^ (-(7 / 4 : ℝ)) =
      (q + ε ^ 2) * (q + ε ^ 2) ^ (-(11 / 4 : ℝ)) := by
    conv_rhs => enter [1]; rw [← Real.rpow_one (q + ε ^ 2)]
    rw [← Real.rpow_add hqe]
    norm_num
  have hsub : (-(7 / 4 : ℝ) - 1) = -(11 / 4 : ℝ) := by norm_num
  rw [hpow, hsub]
  ring

private lemma hasDerivAt_dgFn {ε q : ℝ} (hqe : 0 < q + ε ^ 2) :
    HasDerivAt (dgFn ε) (ddgFn ε q) q := by
  have h1 : HasDerivAt (fun t : ℝ => -(9 / 8 : ℝ) * t - (15 / 4 : ℝ) * ε ^ 2) (-(9 / 8)) q := by
    simpa using ((hasDerivAt_id' q).const_mul (-(9 / 8 : ℝ))).sub_const ((15 / 4 : ℝ) * ε ^ 2)
  have h2 : HasDerivAt (fun t : ℝ => (t + ε ^ 2) ^ (-(11 / 4 : ℝ)))
      (-(11 / 4 : ℝ) * (q + ε ^ 2) ^ (-(11 / 4 : ℝ) - 1)) q := by
    have h := ((hasDerivAt_id' q).add_const (ε ^ 2)).rpow_const
      (p := -(11 / 4 : ℝ)) (Or.inl hqe.ne')
    exact h.congr_deriv (by ring)
  refine (h1.mul h2).congr_deriv ?_
  unfold ddgFn
  have hpow : (q + ε ^ 2) ^ (-(11 / 4 : ℝ)) =
      (q + ε ^ 2) * (q + ε ^ 2) ^ (-(15 / 4 : ℝ)) := by
    conv_rhs => enter [1]; rw [← Real.rpow_one (q + ε ^ 2)]
    rw [← Real.rpow_add hqe]
    norm_num
  have hsub : (-(11 / 4 : ℝ) - 1) = -(15 / 4 : ℝ) := by norm_num
  rw [hpow, hsub]
  ring

private lemma c1_bounds {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) :
    1 ≤ gFn ε 1 ∧ gFn ε 1 ≤ 2 := by
  unfold gFn
  have he2 : ε ^ 2 ≤ 1 / 16 := by nlinarith
  have hpos : (0 : ℝ) < 1 + ε ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · have hpow : (17 / 16 : ℝ) ^ (-(7 / 4 : ℝ)) ≤ (1 + ε ^ 2) ^ (-(7 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by norm_num)
    have h17 : (17 / 16 : ℝ) ^ (-(7 / 4 : ℝ)) ≥ (17 / 16 : ℝ) ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hval : (17 / 16 : ℝ) ^ (-(2 : ℝ)) = 256 / 289 := by norm_num
    have hnum : (3 / 2 : ℝ) ≤ (3 / 2 : ℝ) * 1 + 3 * ε ^ 2 := by nlinarith [sq_nonneg ε]
    have h256 : (256 / 289 : ℝ) ≤ (1 + ε ^ 2) ^ (-(7 / 4 : ℝ)) :=
      le_trans (hval ▸ h17) hpow
    have hnn_num : (0 : ℝ) ≤ (3 / 2 : ℝ) * 1 + 3 * ε ^ 2 := by positivity
    calc (1 : ℝ) ≤ (3 / 2 : ℝ) * (256 / 289) := by norm_num
      _ ≤ ((3 / 2 : ℝ) * 1 + 3 * ε ^ 2) * (1 + ε ^ 2) ^ (-(7 / 4 : ℝ)) :=
          mul_le_mul hnum h256 (by norm_num) hnn_num
  · have hpow : (1 + ε ^ 2) ^ (-(7 / 4 : ℝ)) ≤ (1 : ℝ) ^ (-(7 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos one_pos (by linarith [sq_nonneg ε]) (by norm_num)
    rw [Real.one_rpow] at hpow
    have hnum : (3 / 2 : ℝ) * 1 + 3 * ε ^ 2 ≤ 2 := by linarith
    calc ((3 / 2 : ℝ) * 1 + 3 * ε ^ 2) * (1 + ε ^ 2) ^ (-(7 / 4 : ℝ))
        ≤ 2 * 1 := mul_le_mul hnum hpow (Real.rpow_nonneg hpos.le _) (by norm_num)
      _ = 2 := mul_one 2

private def Q2 (x : E3) : ℝ := 2 * x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2

private def dQ2 (i : Fin 3) (x : E3) : ℝ :=
  (if i = 0 then 4 else -2) * x i

private lemma hasFDerivAt_Q2 (x : E3) :
    HasFDerivAt Q2
      ((4 * x 0) • coordCLM 0 +
       (-2 * x 1) • coordCLM 1 +
       (-2 * x 2) • coordCLM 2) x := by
  have h0 : HasFDerivAt (fun y : E3 => 2 * y 0 ^ 2)
      ((4 * x 0) • coordCLM 0) x := by
    refine (((hasFDerivAt_coord 0 x).pow 2).const_mul 2).congr_fderiv ?_
    ext v; simp; ring
  have h1 : HasFDerivAt (fun y : E3 => y 1 ^ 2)
      ((2 * x 1) • coordCLM 1) x := by
    simpa [pow_one] using (hasFDerivAt_coord 1 x).pow 2
  have h2 : HasFDerivAt (fun y : E3 => y 2 ^ 2)
      ((2 * x 2) • coordCLM 2) x := by
    simpa [pow_one] using (hasFDerivAt_coord 2 x).pow 2
  refine ((h0.sub h1).sub h2).congr_fderiv ?_
  ext v; simp; ring

private noncomputable def uRaw (ε : ℝ) (x : E3) : ℝ :=
  (gFn ε 1 / 2) * ∫ q in (1 : ℝ)..(‖x‖ ^ 2), Gfn ε q

private noncomputable def wRaw (ε δ : ℝ) (x : E3) : ℝ :=
  δ * (gFn ε (‖x‖ ^ 2) - gFn ε 1 * ‖x‖ ^ 2) * Q2 x

private noncomputable def vRaw (ε δ : ℝ) (x : E3) : ℝ :=
  uRaw ε x + wRaw ε δ x

private noncomputable def fRaw (ε δ : ℝ) (x : E3) : ℝ :=
  -gFn ε 1 * ((3 * sigmaFn (‖x‖ ^ 2 / ε ^ 2) +
    2 * (‖x‖ ^ 2 / ε ^ 2) * dSigmaFn (‖x‖ ^ 2 / ε ^ 2)) * Gfn ε (‖x‖ ^ 2) +
    ‖x‖ ^ 2 * sigmaFn (‖x‖ ^ 2 / ε ^ 2) * psiFn (‖x‖ ^ 2 / ε ^ 2)) +
    δ * gFn ε 1 * psiFn (‖x‖ ^ 2 / ε ^ 2) * Q2 x

private lemma hasFDerivAt_uRaw (ε : ℝ) (x : E3) :
    HasFDerivAt (uRaw ε)
      ((gFn ε 1 * Gfn ε (‖x‖ ^ 2)) •
        (x 0 • coordCLM 0 +
         x 1 • coordCLM 1 +
         x 2 • coordCLM 2)) x := by
  have hcG : Continuous (Gfn ε) :=
    Differentiable.continuous fun q => (hasDerivAt_Gfn ε q).differentiableAt
  have hint := intervalIntegral.integral_hasDerivAt_right (hcG.intervalIntegrable 1 (‖x‖ ^ 2))
    (hcG.stronglyMeasurableAtFilter volume (𝓝 (‖x‖ ^ 2))) hcG.continuousAt
  have houter : HasDerivAt (fun r : ℝ => (gFn ε 1 / 2) * ∫ q in (1 : ℝ)..r, Gfn ε q)
      ((gFn ε 1 / 2) * Gfn ε (‖x‖ ^ 2)) (‖x‖ ^ 2) := hint.const_mul (gFn ε 1 / 2)
  refine (houter.comp_hasFDerivAt x (hasFDerivAt_norm_sq x)).congr_fderiv ?_
  ext v; simp; ring

private lemma partialDeriv_uRaw (ε : ℝ) (i : Fin 3) (x : E3) :
    partialDeriv (uRaw ε) i x = gFn ε 1 * Gfn ε (‖x‖ ^ 2) * x i := by
  unfold partialDeriv
  rw [(hasFDerivAt_uRaw ε x).fderiv]
  fin_cases i <;> simp [stdBasis, coordCLM]

private lemma hasFDerivAt_wRaw {ε : ℝ} (hε : 0 < ε) (δ : ℝ) (x : E3) :
    HasFDerivAt (wRaw ε δ)
      (δ • (let q := ‖x‖ ^ 2
        let g := gFn ε q - gFn ε 1 * q
        let dg := dgFn ε q - gFn ε 1
        (2 * dg * Q2 x) •
          (x 0 • coordCLM 0 +
           x 1 • coordCLM 1 +
           x 2 • coordCLM 2) +
        g • ((4 * x 0) • coordCLM 0 +
             (-2 * x 1) • coordCLM 1 +
             (-2 * x 2) • coordCLM 2))) x := by
  have hqe : 0 < ‖x‖ ^ 2 + ε ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)
  have hg : HasDerivAt (fun q : ℝ => gFn ε q - gFn ε 1 * q) (dgFn ε (‖x‖ ^ 2) - gFn ε 1)
      (‖x‖ ^ 2) :=
    (hasDerivAt_gFn hqe).sub (by simpa using (hasDerivAt_id' (‖x‖ ^ 2)).const_mul (gFn ε 1))
  have hcomp := hg.comp_hasFDerivAt x (hasFDerivAt_norm_sq x)
  have hcomp' : HasFDerivAt (fun y : E3 => gFn ε (‖y‖ ^ 2) - gFn ε 1 * ‖y‖ ^ 2) _ x := hcomp
  have hprod0 : HasFDerivAt
      (fun y : E3 => δ * ((gFn ε (‖y‖ ^ 2) - gFn ε 1 * ‖y‖ ^ 2) * Q2 y)) _ x :=
    (hcomp'.mul (hasFDerivAt_Q2 x)).const_mul δ
  have hfn : (fun y : E3 => δ * ((gFn ε (‖y‖ ^ 2) - gFn ε 1 * ‖y‖ ^ 2) * Q2 y)) =
      wRaw ε δ := by ext y; simp [wRaw, mul_assoc]
  rw [hfn] at hprod0
  refine hprod0.congr_fderiv ?_
  ext v
  simp [coordCLM]
  ring

private lemma partialDeriv_wRaw {ε : ℝ} (hε : 0 < ε) (δ : ℝ) (i : Fin 3) (x : E3) :
    partialDeriv (wRaw ε δ) i x =
      δ * (2 * (dgFn ε (‖x‖ ^ 2) - gFn ε 1) * x i * Q2 x +
        (gFn ε (‖x‖ ^ 2) - gFn ε 1 * ‖x‖ ^ 2) * dQ2 i x) := by
  unfold partialDeriv
  rw [(hasFDerivAt_wRaw hε δ x).fderiv]
  fin_cases i <;> simp [stdBasis, coordCLM, dQ2] <;> ring

private lemma partialDeriv_vRaw {ε : ℝ} (hε : 0 < ε) (δ : ℝ) (i : Fin 3) (x : E3) :
    partialDeriv (vRaw ε δ) i x = partialDeriv (uRaw ε) i x + partialDeriv (wRaw ε δ) i x := by
  unfold partialDeriv vRaw
  have h1 := hasFDerivAt_uRaw ε x
  have h2 := hasFDerivAt_wRaw hε δ x
  have h12 : HasFDerivAt (fun y => uRaw ε y + wRaw ε δ y) _ x := h1.add h2
  change fderiv ℝ (fun y => uRaw ε y + wRaw ε δ y) x (stdBasis i) = _
  rw [h12.fderiv, ← h1.fderiv, ← h2.fderiv]
  rfl

private lemma partialDeriv_radial_mul_coord (a da : ℝ) (φ : ℝ → ℝ) (x : E3) (i : Fin 3)
    (hφ : HasDerivAt φ da (‖x‖ ^ 2)) (ha : φ (‖x‖ ^ 2) = a) :
    partialDeriv (fun y : E3 => φ (‖y‖ ^ 2) * y i) i x = a + 2 * da * x i ^ 2 := by
  unfold partialDeriv
  have h1 : HasFDerivAt (fun y : E3 => φ (‖y‖ ^ 2)) _ x :=
    hφ.comp_hasFDerivAt x (hasFDerivAt_norm_sq x)
  have h2 : HasFDerivAt (fun y : E3 => φ (‖y‖ ^ 2) * y i) _ x :=
    h1.mul (hasFDerivAt_coord i x)
  rw [h2.fderiv, ha]
  fin_cases i <;> simp [stdBasis, coordCLM] <;> ring

private lemma sum_div_radial_vec (φ : ℝ → ℝ) (da : ℝ) (x : E3)
    (hφ : HasDerivAt φ da (‖x‖ ^ 2)) :
    (∑ i : Fin 3, partialDeriv (fun y : E3 => φ (‖y‖ ^ 2) * y i) i x) =
      3 * φ (‖x‖ ^ 2) + 2 * ‖x‖ ^ 2 * da := by
  rw [Fin.sum_univ_three,
    partialDeriv_radial_mul_coord _ da φ x 0 hφ rfl,
    partialDeriv_radial_mul_coord _ da φ x 1 hφ rfl,
    partialDeriv_radial_mul_coord _ da φ x 2 hφ rfl, norm_sq_eq x]
  ring

private lemma sum_div_radial_Q2_vec (φ : ℝ → ℝ) (da : ℝ) (x : E3)
    (hφ : HasDerivAt φ da (‖x‖ ^ 2)) :
    (∑ i : Fin 3, partialDeriv (fun y : E3 => φ (‖y‖ ^ 2) * Q2 y * y i) i x) =
      (5 * φ (‖x‖ ^ 2) + 2 * ‖x‖ ^ 2 * da) * Q2 x := by
  have hpt : ∀ i : Fin 3,
      partialDeriv (fun y : E3 => φ (‖y‖ ^ 2) * Q2 y * y i) i x =
        2 * da * x i ^ 2 * Q2 x + φ (‖x‖ ^ 2) * dQ2 i x * x i + φ (‖x‖ ^ 2) * Q2 x := by
    intro i
    unfold partialDeriv
    have h1 : HasFDerivAt (fun y : E3 => φ (‖y‖ ^ 2)) _ x :=
      hφ.comp_hasFDerivAt x (hasFDerivAt_norm_sq x)
    have h12 : HasFDerivAt (fun y : E3 => φ (‖y‖ ^ 2) * Q2 y) _ x :=
      h1.mul (hasFDerivAt_Q2 x)
    have h2 : HasFDerivAt (fun y : E3 => φ (‖y‖ ^ 2) * Q2 y * y i) _ x :=
      h12.mul (hasFDerivAt_coord i x)
    rw [h2.fderiv]
    fin_cases i <;> simp [stdBasis, coordCLM, dQ2] <;> ring
  rw [Fin.sum_univ_three, hpt 0, hpt 1, hpt 2, norm_sq_eq x]
  simp only [dQ2, Q2, Fin.isValue]
  norm_num [Fin.ext_iff]
  ring

private lemma sum_div_radial_dQ2 (φ : ℝ → ℝ) (da : ℝ) (x : E3)
    (hφ : HasDerivAt φ da (‖x‖ ^ 2)) :
    (∑ i : Fin 3, partialDeriv (fun y : E3 => φ (‖y‖ ^ 2) * dQ2 i y) i x) =
      4 * da * Q2 x := by
  have hpt : ∀ i : Fin 3,
      partialDeriv (fun y : E3 => φ (‖y‖ ^ 2) * dQ2 i y) i x =
        2 * da * x i * dQ2 i x + φ (‖x‖ ^ 2) * (if i = 0 then 4 else -2) := by
    intro i
    unfold partialDeriv
    have h1 : HasFDerivAt (fun y : E3 => φ (‖y‖ ^ 2)) _ x :=
      hφ.comp_hasFDerivAt x (hasFDerivAt_norm_sq x)
    have h2 : HasFDerivAt (dQ2 i) _ x :=
      (hasFDerivAt_coord i x).const_mul (if i = 0 then (4 : ℝ) else -2)
    have h3 : HasFDerivAt (fun y : E3 => φ (‖y‖ ^ 2) * dQ2 i y) _ x := h1.mul h2
    rw [h3.fderiv]
    fin_cases i <;> simp [stdBasis, coordCLM, dQ2] <;> ring
  rw [Fin.sum_univ_three, hpt 0, hpt 1, hpt 2]
  simp only [dQ2, Q2, Fin.isValue]
  norm_num [Fin.ext_iff]
  ring

/-! ### Exact pointwise flux identities `-div(A ∇u) = f` and `-div((A + δ B) ∇v) = f` -/

private noncomputable def fluxOf (M : E3 → Mat3) (w : E3 → ℝ) (i : Fin 3) (x : E3) : ℝ :=
  ∑ j : Fin 3, M x i j * partialDeriv w j x

private lemma Atilde_mul_x {ε : ℝ} (hε : 0 < ε) (x : E3) (i : Fin 3) :
    (∑ j : Fin 3, Atilde ε x i j * x j) = sigmaFn (‖x‖ ^ 2 / ε ^ 2) * x i := by
  rw [← tauFn_mul_eq hε (‖x‖ ^ 2)]
  have hns := norm_sq_eq x
  fin_cases i
  · simp only [Fin.sum_univ_three, Fin.isValue, Atilde]; norm_num [Fin.ext_iff]
    linear_combination -(tauFn ε (‖x‖ ^ 2) * x 0) * hns
  · simp only [Fin.sum_univ_three, Fin.isValue, Atilde]; norm_num [Fin.ext_iff]
    linear_combination -(tauFn ε (‖x‖ ^ 2) * x 1) * hns
  · have h2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
    rw [h2]
    simp only [Fin.sum_univ_three, Fin.isValue, Atilde]; norm_num [Fin.ext_iff]
    linear_combination -(tauFn ε (‖x‖ ^ 2) * x 2) * hns

private lemma Atilde_mul_dQ2 (ε : ℝ) (x : E3) (i : Fin 3) :
    (∑ j : Fin 3, Atilde ε x i j * dQ2 j x) =
      dQ2 i x + 2 * tauFn ε (‖x‖ ^ 2) * Q2 x * x i := by
  fin_cases i
  · change (∑ j : Fin 3, Atilde ε x 0 j * dQ2 j x) = _
    simp only [Fin.sum_univ_three, Fin.isValue, Atilde, dQ2, Q2]; norm_num [Fin.ext_iff]; ring
  · change (∑ j : Fin 3, Atilde ε x 1 j * dQ2 j x) = _
    simp only [Fin.sum_univ_three, Fin.isValue, Atilde, dQ2, Q2]; norm_num [Fin.ext_iff]; ring
  · have h2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
    rw [h2]
    simp only [Fin.sum_univ_three, Fin.isValue, Atilde, dQ2, Q2]; norm_num [Fin.ext_iff]; ring

private lemma flux_uRaw_eq {ε : ℝ} (hε : 0 < ε) (δ : ℝ) (i : Fin 3) (x : E3) :
    fluxOf (Afield ε δ) (uRaw ε) i x =
      gFn ε 1 * (sigmaFn (‖x‖ ^ 2 / ε ^ 2) * Gfn ε (‖x‖ ^ 2)) * x i -
        (δ * gFn ε 1 / 2) * (Gfn ε (‖x‖ ^ 2) * dQ2 i x) := by
  unfold fluxOf
  simp_rw [partialDeriv_uRaw]
  have h1 := Atilde_mul_x hε x i
  have hsplit : (∑ j : Fin 3, Afield ε δ x i j * (gFn ε 1 * Gfn ε (‖x‖ ^ 2) * x j)) =
      (gFn ε 1 * Gfn ε (‖x‖ ^ 2)) * (∑ j : Fin 3, Atilde ε x i j * x j) -
      δ * (gFn ε 1 * Gfn ε (‖x‖ ^ 2)) * (∑ j : Fin 3, Bmat i j * x j) := by
    simp only [Fin.sum_univ_three, Afield, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hBx : (∑ j : Fin 3, Bmat i j * x j) = (1 / 2 : ℝ) * dQ2 i x := by
    fin_cases i
    · simp [Fin.sum_univ_three, Bmat, dQ2]; ring
    · simp [Fin.sum_univ_three, Bmat, dQ2]
    · simp [Fin.sum_univ_three, Bmat, dQ2]
  rw [hsplit, h1, hBx]
  ring

private lemma div_flux_uRaw {ε : ℝ} (hε : 0 < ε) (δ : ℝ) (x : E3) :
    -(∑ i : Fin 3, partialDeriv (fluxOf (Afield ε δ) (uRaw ε) i) i x) = fRaw ε δ x := by
  have he2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  let q := ‖x‖ ^ 2
  let s := q / ε ^ 2
  have hφ1 : HasDerivAt (fun r : ℝ => gFn ε 1 * (sigmaFn (r / ε ^ 2) * Gfn ε r))
      (gFn ε 1 * ((dSigmaFn s / ε ^ 2) * Gfn ε q + sigmaFn s * ((1 / 2) * psiFn s))) q := by
    have hS : HasDerivAt (fun r : ℝ => sigmaFn (r / ε ^ 2)) (dSigmaFn s / ε ^ 2) q := by
      have hd : HasDerivAt (sigmaFn ∘ fun r : ℝ => r / ε ^ 2) _ q :=
        (hasDerivAt_sigmaFn s).comp q ((hasDerivAt_id' q).div_const (ε ^ 2))
      exact hd.congr_deriv (by ring)
    exact (hS.mul (hasDerivAt_Gfn ε q)).const_mul (gFn ε 1)
  have hφ2 : HasDerivAt (fun r : ℝ => (δ * gFn ε 1 / 2) * Gfn ε r)
      ((δ * gFn ε 1 / 2) * ((1 / 2) * psiFn s)) q :=
    (hasDerivAt_Gfn ε q).const_mul (δ * gFn ε 1 / 2)
  have hfn : ∀ i : Fin 3, fluxOf (Afield ε δ) (uRaw ε) i =
      fun y : E3 =>
        (gFn ε 1 * (sigmaFn (‖y‖ ^ 2 / ε ^ 2) * Gfn ε (‖y‖ ^ 2))) * y i -
          ((δ * gFn ε 1 / 2) * Gfn ε (‖y‖ ^ 2)) * dQ2 i y := by
    intro i; ext y; rw [flux_uRaw_eq hε δ i y]; ring
  have hsub : ∀ i : Fin 3,
      partialDeriv (fluxOf (Afield ε δ) (uRaw ε) i) i x =
        partialDeriv (fun y : E3 =>
          (gFn ε 1 * (sigmaFn (‖y‖ ^ 2 / ε ^ 2) * Gfn ε (‖y‖ ^ 2))) * y i) i x -
        partialDeriv (fun y : E3 =>
          ((δ * gFn ε 1 / 2) * Gfn ε (‖y‖ ^ 2)) * dQ2 i y) i x := by
    intro i
    rw [hfn i]
    unfold partialDeriv
    have ha1 : HasFDerivAt
        (fun y : E3 => gFn ε 1 * (sigmaFn (‖y‖ ^ 2 / ε ^ 2) * Gfn ε (‖y‖ ^ 2)))
        _ x :=
      HasDerivAt.comp_hasFDerivAt (f := fun y : E3 => ‖y‖ ^ 2) x hφ1 (hasFDerivAt_norm_sq x)
    have hd1 : HasFDerivAt (fun y : E3 =>
        (gFn ε 1 * (sigmaFn (‖y‖ ^ 2 / ε ^ 2) * Gfn ε (‖y‖ ^ 2))) * y i) _ x :=
      ha1.mul (hasFDerivAt_coord i x)
    have ha2 : HasFDerivAt (fun y : E3 => (δ * gFn ε 1 / 2) * Gfn ε (‖y‖ ^ 2)) _ x :=
      HasDerivAt.comp_hasFDerivAt (f := fun y : E3 => ‖y‖ ^ 2) x hφ2 (hasFDerivAt_norm_sq x)
    have hb2 : HasFDerivAt (dQ2 i) _ x :=
      (hasFDerivAt_coord i x).const_mul (if i = (0 : Fin 3) then (4 : ℝ) else -2)
    have hd2 : HasFDerivAt (fun y : E3 => ((δ * gFn ε 1 / 2) * Gfn ε (‖y‖ ^ 2)) * dQ2 i y) _ x :=
      ha2.mul hb2
    have h12 : HasFDerivAt (fun y : E3 =>
        (gFn ε 1 * (sigmaFn (‖y‖ ^ 2 / ε ^ 2) * Gfn ε (‖y‖ ^ 2))) * y i -
        ((δ * gFn ε 1 / 2) * Gfn ε (‖y‖ ^ 2)) * dQ2 i y) _ x := hd1.sub hd2
    rw [h12.fderiv, hd1.fderiv, hd2.fderiv]
    rfl
  simp_rw [hsub, Finset.sum_sub_distrib, sum_div_radial_vec _ _ x hφ1,
    sum_div_radial_dQ2 _ _ x hφ2]
  unfold fRaw
  have hqs : q * (dSigmaFn s / ε ^ 2) = s * dSigmaFn s := by
    dsimp [s]; ring
  change -(3 * (gFn ε 1 * (sigmaFn s * Gfn ε q)) +
      2 * q * (gFn ε 1 * (dSigmaFn s / ε ^ 2 * Gfn ε q + sigmaFn s * (1 / 2 * psiFn s))) -
      4 * (δ * gFn ε 1 / 2 * (1 / 2 * psiFn s)) * Q2 x) =
    -gFn ε 1 * ((3 * sigmaFn s + 2 * s * dSigmaFn s) * Gfn ε q + q * sigmaFn s * psiFn s) +
      δ * gFn ε 1 * psiFn s * Q2 x
  linear_combination -(2 * gFn ε 1 * Gfn ε q) * hqs

/-- The fundamental cancellation: `-div(Atilde_ε ∇(g_ε(|x|²) Q₂(x))) = 0` everywhere on `ℝ³`. -/
private lemma div_flux_wRaw {ε : ℝ} (hε : 0 < ε) (δ : ℝ) (x : E3) :
    -(∑ i : Fin 3, partialDeriv (fluxOf (Atilde ε) (wRaw ε δ) i) i x) =
      δ * gFn ε 1 * psiFn (‖x‖ ^ 2 / ε ^ 2) * Q2 x := by
  let aFn : ℝ → ℝ := fun q =>
    2 * sigmaFn (q / ε ^ 2) * (dgFn ε q - gFn ε 1) +
      2 * tauFn ε q * (gFn ε q - gFn ε 1 * q)
  let bFn : ℝ → ℝ := fun q => gFn ε q - gFn ε 1 * q
  have hflux : ∀ i : Fin 3, fluxOf (Atilde ε) (wRaw ε δ) i =
      fun y : E3 => (δ * aFn (‖y‖ ^ 2)) * Q2 y * y i + (δ * bFn (‖y‖ ^ 2)) * dQ2 i y := by
    intro i; ext y
    unfold fluxOf
    simp_rw [partialDeriv_wRaw hε δ]
    have hmx := Atilde_mul_x hε y i
    have hmd := Atilde_mul_dQ2 ε y i
    have hlin : (∑ j : Fin 3, Atilde ε y i j *
        (δ * (2 * (dgFn ε (‖y‖ ^ 2) - gFn ε 1) * y j * Q2 y +
          (gFn ε (‖y‖ ^ 2) - gFn ε 1 * ‖y‖ ^ 2) * dQ2 j y))) =
        δ * (2 * (dgFn ε (‖y‖ ^ 2) - gFn ε 1) * Q2 y) * (∑ j : Fin 3, Atilde ε y i j * y j) +
        δ * (gFn ε (‖y‖ ^ 2) - gFn ε 1 * ‖y‖ ^ 2) * (∑ j : Fin 3, Atilde ε y i j * dQ2 j y) := by
      simp only [Fin.sum_univ_three]; ring
    rw [hlin, hmx, hmd]
    dsimp only [aFn, bFn]
    ring
  let q := ‖x‖ ^ 2
  let s := q / ε ^ 2
  have he2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hqe : 0 < q + ε ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) he2
  let dtau := (7 * (q ^ 2 + 2 * ε ^ 2 * q + 8 * ε ^ 4) -
      7 * (q + 2 * ε ^ 2) * (2 * q + 2 * ε ^ 2)) /
      (q ^ 2 + 2 * ε ^ 2 * q + 8 * ε ^ 4) ^ 2
  let da := 2 * (dSigmaFn s / ε ^ 2) * (dgFn ε q - gFn ε 1) +
      2 * sigmaFn s * ddgFn ε q +
      2 * dtau * (gFn ε q - gFn ε 1 * q) +
      2 * tauFn ε q * (dgFn ε q - gFn ε 1)
  let db := dgFn ε q - gFn ε 1
  have hda : HasDerivAt (fun r => δ * aFn r) (δ * da) q := by
    have hS : HasDerivAt (fun r : ℝ => sigmaFn (r / ε ^ 2)) (dSigmaFn s / ε ^ 2) q := by
      have hd : HasDerivAt (sigmaFn ∘ fun r : ℝ => r / ε ^ 2) _ q :=
        (hasDerivAt_sigmaFn s).comp q ((hasDerivAt_id' q).div_const (ε ^ 2))
      exact hd.congr_deriv (by ring)
    have hdg : HasDerivAt (fun r : ℝ => dgFn ε r - gFn ε 1) (ddgFn ε q) q :=
      (hasDerivAt_dgFn hqe).sub_const _
    have hg : HasDerivAt bFn db q :=
      (hasDerivAt_gFn hqe).sub (by simpa using (hasDerivAt_id' q).const_mul (gFn ε 1))
    have ht1 := (hS.const_mul 2).mul hdg
    have ht2 := ((hasDerivAt_tauFn hε q).const_mul 2).mul hg
    exact ((ht1.add ht2).const_mul δ).congr_deriv (by dsimp [da, db, bFn, dtau, s, q]; ring)
  have hdb : HasDerivAt (fun r => δ * bFn r) (δ * db) q :=
    ((hasDerivAt_gFn hqe).sub
      (by simpa using (hasDerivAt_id' q).const_mul (gFn ε 1))).const_mul δ
  have hadd : ∀ i : Fin 3,
      partialDeriv (fluxOf (Atilde ε) (wRaw ε δ) i) i x =
        partialDeriv (fun y : E3 => (δ * aFn (‖y‖ ^ 2)) * Q2 y * y i) i x +
        partialDeriv (fun y : E3 => (δ * bFn (‖y‖ ^ 2)) * dQ2 i y) i x := by
    intro i
    rw [hflux i]
    unfold partialDeriv
    have ha1 : HasFDerivAt (fun y : E3 => δ * aFn (‖y‖ ^ 2)) _ x :=
      HasDerivAt.comp_hasFDerivAt (f := fun y : E3 => ‖y‖ ^ 2) x hda (hasFDerivAt_norm_sq x)
    have ha1Q : HasFDerivAt (fun y : E3 => δ * aFn (‖y‖ ^ 2) * Q2 y) _ x :=
      ha1.mul (hasFDerivAt_Q2 x)
    have hd1 : HasFDerivAt (fun y : E3 => δ * aFn (‖y‖ ^ 2) * Q2 y * y i) _ x :=
      ha1Q.mul (hasFDerivAt_coord i x)
    have ha2 : HasFDerivAt (fun y : E3 => δ * bFn (‖y‖ ^ 2)) _ x :=
      HasDerivAt.comp_hasFDerivAt (f := fun y : E3 => ‖y‖ ^ 2) x hdb (hasFDerivAt_norm_sq x)
    have hb2 : HasFDerivAt (dQ2 i) _ x :=
      (hasFDerivAt_coord i x).const_mul (if i = (0 : Fin 3) then (4 : ℝ) else -2)
    have hd2 : HasFDerivAt (fun y : E3 => δ * bFn (‖y‖ ^ 2) * dQ2 i y) _ x := ha2.mul hb2
    have h12 : HasFDerivAt (fun y : E3 =>
        δ * aFn (‖y‖ ^ 2) * Q2 y * y i + δ * bFn (‖y‖ ^ 2) * dQ2 i y) _ x := hd1.add hd2
    rw [h12.fderiv, hd1.fderiv, hd2.fderiv]
    rfl
  simp_rw [hadd, Finset.sum_add_distrib, sum_div_radial_Q2_vec _ _ x hda,
    sum_div_radial_dQ2 _ _ x hdb]
  -- Split the homogeneous `g_ε` part (identically 0!) and the `-c₁ q` part (equals `c₁ ψ(s)`).
  have hhom : 5 * (2 * sigmaFn s * dgFn ε q + 2 * tauFn ε q * gFn ε q) +
      2 * q * (2 * (dSigmaFn s / ε ^ 2) * dgFn ε q + 2 * sigmaFn s * ddgFn ε q +
        2 * dtau * gFn ε q + 2 * tauFn ε q * dgFn ε q) +
      4 * dgFn ε q = 0 := by
    let P : ℝ := (q + ε ^ 2) ^ (-(15 / 4 : ℝ))
    have hp7 : (q + ε ^ 2) ^ (-(7 / 4 : ℝ)) = (q + ε ^ 2) ^ 2 * P := by
      have : (q + ε ^ 2) ^ 2 = (q + ε ^ 2) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      rw [this, ← Real.rpow_add hqe]; norm_num
    have hp11 : (q + ε ^ 2) ^ (-(11 / 4 : ℝ)) = (q + ε ^ 2) * P := by
      conv_rhs => enter [1]; rw [← Real.rpow_one (q + ε ^ 2)]
      rw [← Real.rpow_add hqe]; norm_num
    have hg_eq : gFn ε q = ((3 / 2 : ℝ) * q + 3 * ε ^ 2) * (q + ε ^ 2) ^ 2 * P := by
      unfold gFn; rw [hp7]; ring
    have hdg_eq : dgFn ε q = (-(9 / 8 : ℝ) * q - (15 / 4 : ℝ) * ε ^ 2) * (q + ε ^ 2) * P := by
      unfold dgFn; rw [hp11]; ring
    have hddg_eq : ddgFn ε q = ((63 / 32 : ℝ) * q + (147 / 16 : ℝ) * ε ^ 2) * P := rfl
    have hS_eq : sigmaFn s = 8 * (q + ε ^ 2) ^ 2 / (q ^ 2 + 2 * ε ^ 2 * q + 8 * ε ^ 4) := by
      dsimp [s]; unfold sigmaFn
      have h1 : ε ^ 2 ≠ 0 := he2.ne'
      rw [div_eq_div_iff (denom_pos (q / ε ^ 2)).ne' (tauDen_pos hε q).ne']
      field_simp
    have hdS_eq : dSigmaFn s / ε ^ 2 =
        112 * ε ^ 4 * (q + ε ^ 2) / (q ^ 2 + 2 * ε ^ 2 * q + 8 * ε ^ 4) ^ 2 := by
      dsimp [s]; unfold dSigmaFn
      have h1 : ε ^ 2 ≠ 0 := he2.ne'
      rw [div_div, div_eq_div_iff (mul_ne_zero (sq_pos_of_pos (denom_pos (q / ε ^ 2))).ne' h1)
        (sq_pos_of_pos (tauDen_pos hε q)).ne']
      field_simp
    rw [hg_eq, hdg_eq, hddg_eq, hS_eq, hdS_eq]
    dsimp only [dtau]
    unfold tauFn
    set D : ℝ := q ^ 2 + 2 * ε ^ 2 * q + 8 * ε ^ 4
    have hD : D ≠ 0 := (tauDen_pos hε q).ne'
    field_simp [hD]
    dsimp only [D]
    ring
  have hpoly : 5 * (2 * sigmaFn s + 2 * q * tauFn ε q) +
      2 * q * (2 * (dSigmaFn s / ε ^ 2) + 2 * q * dtau + 2 * tauFn ε q) + 4 = psiFn s := by
    have hqt : q * tauFn ε q = sigmaFn s - 1 := by
      have := tauFn_mul_eq hε q; dsimp [s]; linarith
    have hdt : q * dtau + tauFn ε q = dSigmaFn s / ε ^ 2 := by
      have hd1 : HasDerivAt (fun r : ℝ => 1 + r * tauFn ε r) (q * dtau + tauFn ε q) q := by
        have hm := (hasDerivAt_id' q).mul (hasDerivAt_tauFn hε q)
        exact (hm.const_add 1).congr_deriv (by dsimp [dtau]; ring)
      have hd2 : HasDerivAt (fun r : ℝ => sigmaFn (r / ε ^ 2)) (dSigmaFn s / ε ^ 2) q := by
        have hd : HasDerivAt (sigmaFn ∘ fun r : ℝ => r / ε ^ 2) _ q :=
          (hasDerivAt_sigmaFn s).comp q ((hasDerivAt_id' q).div_const (ε ^ 2))
        exact hd.congr_deriv (by ring)
      have heq : (fun r : ℝ => 1 + r * tauFn ε r) = fun r : ℝ => sigmaFn (r / ε ^ 2) :=
        funext (tauFn_mul_eq hε)
      rw [heq] at hd1
      exact hd1.unique hd2
    have hqs : q * (dSigmaFn s / ε ^ 2) = s * dSigmaFn s := by dsimp [s]; ring
    unfold psiFn
    linear_combination 10 * hqt + 4 * q * hdt + 8 * hqs
  dsimp only [aFn, bFn, da, db, q, s] at hhom hpoly ⊢
  linear_combination (-δ * Q2 x) * hhom + (δ * gFn ε 1 * Q2 x) * hpoly

private lemma div_flux_vRaw {ε : ℝ} (hε : 0 < ε) (δ : ℝ) (x : E3) :
    -(∑ i : Fin 3, partialDeriv (fluxOf (Atilde ε) (vRaw ε δ) i) i x) = fRaw ε δ x := by
  have hflux_add : ∀ i : Fin 3, fluxOf (Atilde ε) (vRaw ε δ) i =
      fun y : E3 => fluxOf (Atilde ε) (uRaw ε) i y + fluxOf (Atilde ε) (wRaw ε δ) i y := by
    intro i; ext y
    unfold fluxOf
    simp_rw [partialDeriv_vRaw hε δ, mul_add, Finset.sum_add_distrib]
  have hflux_u0 : ∀ i : Fin 3, fluxOf (Atilde ε) (uRaw ε) i = fluxOf (Afield ε 0) (uRaw ε) i := by
    intro i; ext y; simp [fluxOf, Afield]
  have hdu := div_flux_uRaw hε 0 x
  have hdw := div_flux_wRaw hε δ x
  have hcd_u0 : ∀ i : Fin 3, ContDiff ℝ 1 (fluxOf (Atilde ε) (uRaw ε) i) := by
    intro i
    refine ContDiff.sum fun j _ => (Atilde_entry_contDiff hε i j).mul ?_
    have heq : partialDeriv (uRaw ε) j =
        fun y : E3 => gFn ε 1 * Gfn ε (‖y‖ ^ 2) * y j := funext (partialDeriv_uRaw ε j)
    rw [heq]
    have hG1 : ContDiff ℝ 1 (Gfn ε) :=
      contDiff_one_iff_deriv.mpr ⟨fun q => (hasDerivAt_Gfn ε q).differentiableAt, by
        have : deriv (Gfn ε) = fun q => (1 / 2 : ℝ) * psiFn (q / ε ^ 2) :=
          funext fun q => (hasDerivAt_Gfn ε q).deriv
        rw [this]
        exact continuous_const.mul (psiFn_cont.comp (continuous_id.div_const (ε ^ 2)))⟩
    exact (contDiff_const.mul (hG1.comp (contDiff_norm_sq.of_le (by simp [SmoothOrder])))).mul
      ((contDiff_coord j).of_le (by simp [SmoothOrder]))
  have hcd_w : ∀ i : Fin 3, ContDiff ℝ 1 (fluxOf (Atilde ε) (wRaw ε δ) i) := by
    intro i
    refine ContDiff.sum fun j _ => (Atilde_entry_contDiff hε i j).mul ?_
    have heq : partialDeriv (wRaw ε δ) j =
        fun y : E3 => δ * (2 * (dgFn ε (‖y‖ ^ 2) - gFn ε 1) * y j * Q2 y +
          (gFn ε (‖y‖ ^ 2) - gFn ε 1 * ‖y‖ ^ 2) * dQ2 j y) :=
      funext (partialDeriv_wRaw hε δ j)
    rw [heq]
    have hns : ContDiff ℝ 1 (fun y : E3 => ‖y‖ ^ 2) :=
      contDiff_norm_sq.of_le (by simp [SmoothOrder])
    have hcj : ContDiff ℝ 1 (fun y : E3 => y j) :=
      (contDiff_coord j).of_le (by simp [SmoothOrder])
    have hQ : ContDiff ℝ 1 Q2 :=
      (((contDiff_const.mul (((contDiff_coord 0).of_le (by simp [SmoothOrder])).pow 2)).sub
        (((contDiff_coord 1).of_le (by simp [SmoothOrder])).pow 2)).sub
        (((contDiff_coord 2).of_le (by simp [SmoothOrder])).pow 2))
    have hdQ : ContDiff ℝ 1 (dQ2 j) := contDiff_const.mul hcj
    have hpos : ∀ y : E3, ‖y‖ ^ 2 + ε ^ 2 ≠ 0 :=
      fun y => (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)).ne'
    have hg1 : ContDiff ℝ 1 (fun y : E3 => gFn ε (‖y‖ ^ 2)) :=
      ((contDiff_const.mul hns).add contDiff_const).mul
        ((hns.add contDiff_const).rpow_const_of_ne hpos)
    have hdg1 : ContDiff ℝ 1 (fun y : E3 => dgFn ε (‖y‖ ^ 2)) :=
      ((contDiff_const.mul hns).sub contDiff_const).mul
        ((hns.add contDiff_const).rpow_const_of_ne hpos)
    exact contDiff_const.mul
      (((((contDiff_const.mul (hdg1.sub contDiff_const)).mul hcj).mul hQ)).add
        ((hg1.sub (contDiff_const.mul hns)).mul hdQ))
  have hsplit : ∀ i : Fin 3,
      partialDeriv (fluxOf (Atilde ε) (vRaw ε δ) i) i x =
        partialDeriv (fluxOf (Afield ε 0) (uRaw ε) i) i x +
        partialDeriv (fluxOf (Atilde ε) (wRaw ε δ) i) i x := by
    intro i
    rw [hflux_add i, ← hflux_u0 i]
    unfold partialDeriv
    have hd1 := ((hcd_u0 i).differentiable one_ne_zero x).hasFDerivAt
    have hd2 := ((hcd_w i).differentiable one_ne_zero x).hasFDerivAt
    have h12 : HasFDerivAt (fun y => fluxOf (Atilde ε) (uRaw ε) i y +
        fluxOf (Atilde ε) (wRaw ε δ) i y) _ x := hd1.add hd2
    rw [h12.fderiv]
    rfl
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hf_split : fRaw ε δ x = fRaw ε 0 x + δ * gFn ε 1 * psiFn (‖x‖ ^ 2 / ε ^ 2) * Q2 x := by
    unfold fRaw; ring
  rw [hf_split]
  linarith

/-! ### Smoothness, weak Dirichlet solutions, uniform bounds, and gradient blow-up -/

private lemma Gfn_contDiff1 (ε : ℝ) : ContDiff ℝ 1 (Gfn ε) :=
  contDiff_one_iff_deriv.mpr ⟨fun q => (hasDerivAt_Gfn ε q).differentiableAt, by
    have h : deriv (Gfn ε) = fun q => (1 / 2 : ℝ) * psiFn (q / ε ^ 2) :=
      funext fun q => (hasDerivAt_Gfn ε q).deriv
    rw [h]
    exact continuous_const.mul (psiFn_cont.comp (continuous_id.div_const (ε ^ 2)))⟩

private lemma gFn_comp_contDiff1 {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (fun x : E3 => gFn ε (‖x‖ ^ 2)) := by
  have hns : ContDiff ℝ 1 (fun x : E3 => ‖x‖ ^ 2) :=
    contDiff_norm_sq.of_le (by simp [SmoothOrder])
  have hpos : ∀ x : E3, ‖x‖ ^ 2 + ε ^ 2 ≠ 0 :=
    fun x => (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)).ne'
  exact ((contDiff_const.mul hns).add contDiff_const).mul
    ((hns.add contDiff_const).rpow_const_of_ne hpos)

private lemma dgFn_comp_contDiff1 {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (fun x : E3 => dgFn ε (‖x‖ ^ 2)) := by
  have hns : ContDiff ℝ 1 (fun x : E3 => ‖x‖ ^ 2) :=
    contDiff_norm_sq.of_le (by simp [SmoothOrder])
  have hpos : ∀ x : E3, ‖x‖ ^ 2 + ε ^ 2 ≠ 0 :=
    fun x => (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)).ne'
  exact ((contDiff_const.mul hns).sub contDiff_const).mul
    ((hns.add contDiff_const).rpow_const_of_ne hpos)

private lemma flux_uRaw_contDiff1 {ε : ℝ} (hε : 0 < ε) (δ : ℝ) (i : Fin 3) :
    ContDiff ℝ 1 (fluxOf (Afield ε δ) (uRaw ε) i) := by
  refine ContDiff.sum fun j _ => ((Atilde_entry_contDiff hε i j).sub contDiff_const).mul ?_
  have heq : partialDeriv (uRaw ε) j =
      fun y : E3 => gFn ε 1 * Gfn ε (‖y‖ ^ 2) * y j := funext (partialDeriv_uRaw ε j)
  rw [heq]
  exact (contDiff_const.mul
    ((Gfn_contDiff1 ε).comp (contDiff_norm_sq.of_le (by simp [SmoothOrder])))).mul
    ((contDiff_coord j).of_le (by simp [SmoothOrder]))

private lemma flux_wRaw_contDiff1 {ε : ℝ} (hε : 0 < ε) (δ : ℝ) (i : Fin 3) :
    ContDiff ℝ 1 (fluxOf (Atilde ε) (wRaw ε δ) i) := by
  have hns : ContDiff ℝ 1 (fun y : E3 => ‖y‖ ^ 2) :=
    contDiff_norm_sq.of_le (by simp [SmoothOrder])
  have hQ : ContDiff ℝ 1 Q2 :=
    ((contDiff_const.mul (((contDiff_coord 0).of_le (by simp [SmoothOrder])).pow 2)).sub
      (((contDiff_coord 1).of_le (by simp [SmoothOrder])).pow 2)).sub
      (((contDiff_coord 2).of_le (by simp [SmoothOrder])).pow 2)
  refine ContDiff.sum fun j _ => (Atilde_entry_contDiff hε i j).mul ?_
  have heq : partialDeriv (wRaw ε δ) j =
      fun y : E3 => δ * (2 * (dgFn ε (‖y‖ ^ 2) - gFn ε 1) * y j * Q2 y +
        (gFn ε (‖y‖ ^ 2) - gFn ε 1 * ‖y‖ ^ 2) * dQ2 j y) :=
    funext (partialDeriv_wRaw hε δ j)
  rw [heq]
  have hcj : ContDiff ℝ 1 (fun y : E3 => y j) :=
    (contDiff_coord j).of_le (by simp [SmoothOrder])
  exact contDiff_const.mul
    (((((contDiff_const.mul ((dgFn_comp_contDiff1 hε).sub contDiff_const)).mul hcj).mul hQ)).add
      (((gFn_comp_contDiff1 hε).sub (contDiff_const.mul hns)).mul (contDiff_const.mul hcj)))

private lemma flux_vRaw_contDiff1 {ε : ℝ} (hε : 0 < ε) (δ : ℝ) (i : Fin 3) :
    ContDiff ℝ 1 (fluxOf (Atilde ε) (vRaw ε δ) i) := by
  have heq : fluxOf (Atilde ε) (vRaw ε δ) i =
      fun y : E3 => fluxOf (Afield ε 0) (uRaw ε) i y + fluxOf (Atilde ε) (wRaw ε δ) i y := by
    ext y; simp [fluxOf, Afield, partialDeriv_vRaw hε δ, mul_add, Finset.sum_add_distrib]
  rw [heq]
  exact (flux_uRaw_contDiff1 hε 0 i).add (flux_wRaw_contDiff1 hε δ i)

private lemma uRaw_isSol {ε : ℝ} (hε : 0 < ε) (δ : ℝ) :
    IsDirichletSolution unitBall (Afield ε δ) (fRaw ε δ) (uRaw ε) := by
  have hdiff : Differentiable ℝ (uRaw ε) := fun x => (hasFDerivAt_uRaw ε x).differentiableAt
  have hcont_fd : Continuous (fun x : E3 => fderiv ℝ (uRaw ε) x) := by
    have heq : (fun x : E3 => fderiv ℝ (uRaw ε) x) = fun x : E3 =>
        (gFn ε 1 * Gfn ε (‖x‖ ^ 2)) •
          (x 0 • coordCLM 0 +
           x 1 • coordCLM 1 +
           x 2 • coordCLM 2) :=
      funext fun x => (hasFDerivAt_uRaw ε x).fderiv
    rw [heq]
    have hcG : Continuous (fun x : E3 => gFn ε 1 * Gfn ε (‖x‖ ^ 2)) :=
      continuous_const.mul ((Gfn_contDiff1 ε).continuous.comp contDiff_norm_sq.continuous)
    have hcL : Continuous (fun x : E3 =>
        x 0 • coordCLM 0 +
        x 1 • coordCLM 1 +
        x 2 • coordCLM 2) :=
      (((contDiff_coord 0).continuous.smul continuous_const).add
        ((contDiff_coord 1).continuous.smul continuous_const)).add
        ((contDiff_coord 2).continuous.smul continuous_const)
    exact hcG.smul hcL
  refine ⟨hdiff.continuous.continuousOn, hdiff.differentiableOn, hcont_fd.continuousOn, ?_, ?_⟩
  · intro x hx
    rw [frontier_unitBall, Metric.mem_sphere, dist_zero_right] at hx
    simp [uRaw, hx]
  · intro φ hφ _ hsupp
    have := ibp_unitBall (fluxOf (Afield ε δ) (uRaw ε)) (fRaw ε δ)
      (flux_uRaw_contDiff1 hε δ) (fun x _ => div_flux_uRaw hε δ x) φ hφ hsupp
    simpa only [fluxOf, Finset.mul_sum] using this

private lemma vRaw_isSol {ε : ℝ} (hε : 0 < ε) (δ : ℝ) :
    IsDirichletSolution unitBall (fun x => Afield ε δ x + δ • Bfield x)
      (fRaw ε δ) (vRaw ε δ) := by
  rw [Afield_add_eq]
  have hdiff : Differentiable ℝ (vRaw ε δ) :=
    fun x => ((hasFDerivAt_uRaw ε x).add (hasFDerivAt_wRaw hε δ x)).differentiableAt
  have hcont_fd : Continuous (fun x : E3 => fderiv ℝ (vRaw ε δ) x) := by
    have hfd_eq : ∀ x : E3, fderiv ℝ (vRaw ε δ) x =
        (partialDeriv (vRaw ε δ) 0 x) • coordCLM 0 +
        (partialDeriv (vRaw ε δ) 1 x) • coordCLM 1 +
        (partialDeriv (vRaw ε δ) 2 x) • coordCLM 2 := by
      intro x
      ext v
      have hv : v = v 0 • stdBasis 0 + v 1 • stdBasis 1 + v 2 • stdBasis 2 := by
        ext j; fin_cases j <;> simp [stdBasis]
      conv_lhs => rw [hv]
      simp [map_add, map_smul, partialDeriv, coordCLM, mul_comm]
    rw [funext hfd_eq]
    have hcp : ∀ i : Fin 3, Continuous (partialDeriv (vRaw ε δ) i) := by
      intro i
      have heq : partialDeriv (vRaw ε δ) i = fun x =>
          gFn ε 1 * Gfn ε (‖x‖ ^ 2) * x i +
            δ * (2 * (dgFn ε (‖x‖ ^ 2) - gFn ε 1) * x i * Q2 x +
              (gFn ε (‖x‖ ^ 2) - gFn ε 1 * ‖x‖ ^ 2) * dQ2 i x) := by
        ext x; rw [partialDeriv_vRaw hε δ, partialDeriv_uRaw, partialDeriv_wRaw hε δ]
      rw [heq]
      have hQ : Continuous Q2 :=
        ((continuous_const.mul ((contDiff_coord 0).continuous.pow 2)).sub
          ((contDiff_coord 1).continuous.pow 2)).sub ((contDiff_coord 2).continuous.pow 2)
      have h1 : Continuous (fun x : E3 => gFn ε 1 * Gfn ε (‖x‖ ^ 2) * x i) :=
        (continuous_const.mul ((Gfn_contDiff1 ε).continuous.comp contDiff_norm_sq.continuous)).mul
          (contDiff_coord i).continuous
      have h2 : Continuous (fun x : E3 =>
          2 * (dgFn ε (‖x‖ ^ 2) - gFn ε 1) * x i * Q2 x) :=
        ((continuous_const.mul ((dgFn_comp_contDiff1 hε).continuous.sub continuous_const)).mul
          (contDiff_coord i).continuous).mul hQ
      have h3 : Continuous (fun x : E3 =>
          (gFn ε (‖x‖ ^ 2) - gFn ε 1 * ‖x‖ ^ 2) * dQ2 i x) :=
        ((gFn_comp_contDiff1 hε).continuous.sub
          (continuous_const.mul contDiff_norm_sq.continuous)).mul
          (continuous_const.mul (contDiff_coord i).continuous)
      exact h1.add (continuous_const.mul (h2.add h3))
    exact (((hcp 0).smul continuous_const).add ((hcp 1).smul continuous_const)).add
      ((hcp 2).smul continuous_const)
  refine ⟨hdiff.continuous.continuousOn, hdiff.differentiableOn, hcont_fd.continuousOn, ?_, ?_⟩
  · intro x hx
    rw [frontier_unitBall, Metric.mem_sphere, dist_zero_right] at hx
    simp [vRaw, uRaw, wRaw, hx]
  · intro φ hφ _ hsupp
    have := ibp_unitBall (fluxOf (Atilde ε) (vRaw ε δ)) (fRaw ε δ)
      (flux_vRaw_contDiff1 hε δ) (fun x _ => div_flux_vRaw hε δ x) φ hφ hsupp
    simpa only [fluxOf, Finset.mul_sum] using this

private lemma fRaw_cont (ε δ : ℝ) : Continuous (fRaw ε δ) := by
  have hcS : Continuous (fun x : E3 => sigmaFn (‖x‖ ^ 2 / ε ^ 2)) :=
    ((continuous_const.mul ((continuous_id.add continuous_const).pow 2)).div
      (((continuous_id.pow 2).add (continuous_const.mul continuous_id)).add continuous_const)
      fun s => (denom_pos s).ne').comp (contDiff_norm_sq.continuous.div_const (ε ^ 2))
  have hcdS : Continuous (fun x : E3 => dSigmaFn (‖x‖ ^ 2 / ε ^ 2)) :=
    ((continuous_const.mul (continuous_id.add continuous_const)).div
      ((((continuous_id.pow 2).add (continuous_const.mul continuous_id)).add
        continuous_const).pow 2)
      fun s => (sq_pos_of_pos (denom_pos s)).ne').comp
      (contDiff_norm_sq.continuous.div_const (ε ^ 2))
  have hcP : Continuous (fun x : E3 => psiFn (‖x‖ ^ 2 / ε ^ 2)) :=
    psiFn_cont.comp (contDiff_norm_sq.continuous.div_const (ε ^ 2))
  have hcG : Continuous (fun x : E3 => Gfn ε (‖x‖ ^ 2)) :=
    (Gfn_contDiff1 ε).continuous.comp contDiff_norm_sq.continuous
  have hcQ : Continuous Q2 :=
    ((continuous_const.mul ((contDiff_coord 0).continuous.pow 2)).sub
      ((contDiff_coord 1).continuous.pow 2)).sub ((contDiff_coord 2).continuous.pow 2)
  have hcs : Continuous (fun x : E3 => ‖x‖ ^ 2 / ε ^ 2) :=
    contDiff_norm_sq.continuous.div_const (ε ^ 2)
  change Continuous (fun x : E3 =>
    -gFn ε 1 * ((3 * sigmaFn (‖x‖ ^ 2 / ε ^ 2) +
      2 * (‖x‖ ^ 2 / ε ^ 2) * dSigmaFn (‖x‖ ^ 2 / ε ^ 2)) * Gfn ε (‖x‖ ^ 2) +
      ‖x‖ ^ 2 * sigmaFn (‖x‖ ^ 2 / ε ^ 2) * psiFn (‖x‖ ^ 2 / ε ^ 2)) +
      δ * gFn ε 1 * psiFn (‖x‖ ^ 2 / ε ^ 2) * Q2 x)
  exact (continuous_const.mul
    ((((continuous_const.mul hcS).add ((continuous_const.mul hcs).mul hcdS)).mul hcG).add
      ((contDiff_norm_sq.continuous.mul hcS).mul hcP))).add
    ((continuous_const.mul hcP).mul hcQ)

private lemma fRaw_linfty_bounds {ε δ : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 4)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) :
    MemLp (fRaw ε δ) ⊤ (volume.restrict unitBall) ∧
      8 ≤ linftyNorm unitBall (fRaw ε δ) ∧ linftyNorm unitBall (fRaw ε δ) ≤ 10000 := by
  have hc1 := c1_bounds hε0 hε
  have hupper : ∀ x ∈ unitBall, ‖fRaw ε δ x‖ ≤ 10000 := by
    intro x hx
    rw [unitBall, Metric.mem_ball, dist_zero_right] at hx
    have hq0 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
    have hq1 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    have hs0 : 0 ≤ ‖x‖ ^ 2 / ε ^ 2 := div_nonneg hq0 (sq_pos_of_pos hε0).le
    have hS := sigmaFn_bounds hs0
    have hdS := s_mul_dSigmaFn_bounds hs0
    have hP := psiFn_bounds hs0
    have hG := Gfn_bounds hε0 hq0
    have hG1 : Gfn ε (‖x‖ ^ 2) ≤ 93 := by linarith
    have hQ : |Q2 x| ≤ 2 := by
      have hns := norm_sq_eq x
      rw [abs_le]
      exact ⟨by unfold Q2; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)],
             by unfold Q2; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]⟩
    have ht1_nn : 0 ≤ (3 * sigmaFn (‖x‖ ^ 2 / ε ^ 2) +
        2 * (‖x‖ ^ 2 / ε ^ 2) * dSigmaFn (‖x‖ ^ 2 / ε ^ 2)) * Gfn ε (‖x‖ ^ 2) +
        ‖x‖ ^ 2 * sigmaFn (‖x‖ ^ 2 / ε ^ 2) * psiFn (‖x‖ ^ 2 / ε ^ 2) := by
      have ha : 0 ≤ 3 * sigmaFn (‖x‖ ^ 2 / ε ^ 2) +
          2 * (‖x‖ ^ 2 / ε ^ 2) * dSigmaFn (‖x‖ ^ 2 / ε ^ 2) := by linarith
      have hb : 0 ≤ Gfn ε (‖x‖ ^ 2) := by linarith
      have hc : 0 ≤ ‖x‖ ^ 2 * sigmaFn (‖x‖ ^ 2 / ε ^ 2) * psiFn (‖x‖ ^ 2 / ε ^ 2) :=
        mul_nonneg (mul_nonneg hq0 (by linarith)) (by linarith)
      linarith [mul_nonneg ha hb]
    have ht1_le : (3 * sigmaFn (‖x‖ ^ 2 / ε ^ 2) +
        2 * (‖x‖ ^ 2 / ε ^ 2) * dSigmaFn (‖x‖ ^ 2 / ε ^ 2)) * Gfn ε (‖x‖ ^ 2) +
        ‖x‖ ^ 2 * sigmaFn (‖x‖ ^ 2 / ε ^ 2) * psiFn (‖x‖ ^ 2 / ε ^ 2) ≤ 4464 := by
      have hp1 : (3 * sigmaFn (‖x‖ ^ 2 / ε ^ 2) +
          2 * (‖x‖ ^ 2 / ε ^ 2) * dSigmaFn (‖x‖ ^ 2 / ε ^ 2)) * Gfn ε (‖x‖ ^ 2) ≤ 32 * 93 :=
        mul_le_mul (by linarith) hG1 (by linarith) (by norm_num)
      have hp2 : ‖x‖ ^ 2 * sigmaFn (‖x‖ ^ 2 / ε ^ 2) ≤ 8 := by
        simpa using mul_le_mul hq1 hS.2 (by linarith) zero_le_one
      have hp3 : ‖x‖ ^ 2 * sigmaFn (‖x‖ ^ 2 / ε ^ 2) * psiFn (‖x‖ ^ 2 / ε ^ 2) ≤ 8 * 186 :=
        mul_le_mul hp2 hP.2 (by linarith) (by norm_num)
      linarith
    have ht2_le : |δ * gFn ε 1 * psiFn (‖x‖ ^ 2 / ε ^ 2) * Q2 x| ≤ 93 := by
      have hnn3 : 0 ≤ δ * gFn ε 1 * psiFn (‖x‖ ^ 2 / ε ^ 2) :=
        mul_nonneg (mul_nonneg hδ0.le (by linarith)) (by linarith)
      rw [abs_mul, abs_of_nonneg hnn3]
      have h1 : δ * gFn ε 1 ≤ (1 / 8 : ℝ) * 2 :=
        mul_le_mul hδ hc1.2 (by linarith) (by norm_num)
      have h2 : δ * gFn ε 1 * psiFn (‖x‖ ^ 2 / ε ^ 2) ≤ (1 / 4 : ℝ) * 186 :=
        mul_le_mul (by linarith) hP.2 (by linarith) (by norm_num)
      nlinarith [abs_nonneg (Q2 x)]
    rw [Real.norm_eq_abs]
    unfold fRaw
    calc |-gFn ε 1 * ((3 * sigmaFn (‖x‖ ^ 2 / ε ^ 2) +
            2 * (‖x‖ ^ 2 / ε ^ 2) * dSigmaFn (‖x‖ ^ 2 / ε ^ 2)) * Gfn ε (‖x‖ ^ 2) +
            ‖x‖ ^ 2 * sigmaFn (‖x‖ ^ 2 / ε ^ 2) * psiFn (‖x‖ ^ 2 / ε ^ 2)) +
            δ * gFn ε 1 * psiFn (‖x‖ ^ 2 / ε ^ 2) * Q2 x|
        ≤ gFn ε 1 * 4464 + 93 := by
          have habs := abs_add_le
            (-gFn ε 1 * ((3 * sigmaFn (‖x‖ ^ 2 / ε ^ 2) +
              2 * (‖x‖ ^ 2 / ε ^ 2) * dSigmaFn (‖x‖ ^ 2 / ε ^ 2)) * Gfn ε (‖x‖ ^ 2) +
              ‖x‖ ^ 2 * sigmaFn (‖x‖ ^ 2 / ε ^ 2) * psiFn (‖x‖ ^ 2 / ε ^ 2)))
            (δ * gFn ε 1 * psiFn (‖x‖ ^ 2 / ε ^ 2) * Q2 x)
          have h1 : |-gFn ε 1 * ((3 * sigmaFn (‖x‖ ^ 2 / ε ^ 2) +
              2 * (‖x‖ ^ 2 / ε ^ 2) * dSigmaFn (‖x‖ ^ 2 / ε ^ 2)) * Gfn ε (‖x‖ ^ 2) +
              ‖x‖ ^ 2 * sigmaFn (‖x‖ ^ 2 / ε ^ 2) * psiFn (‖x‖ ^ 2 / ε ^ 2))| =
              gFn ε 1 * ((3 * sigmaFn (‖x‖ ^ 2 / ε ^ 2) +
              2 * (‖x‖ ^ 2 / ε ^ 2) * dSigmaFn (‖x‖ ^ 2 / ε ^ 2)) * Gfn ε (‖x‖ ^ 2) +
              ‖x‖ ^ 2 * sigmaFn (‖x‖ ^ 2 / ε ^ 2) * psiFn (‖x‖ ^ 2 / ε ^ 2)) := by
            rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) ht1_nn)]
          rw [h1] at habs
          linarith [mul_le_mul_of_nonneg_left ht1_le (by linarith : 0 ≤ gFn ε 1)]
      _ ≤ 10000 := by linarith
  rcases memLp_top_of_continuous_bound (fRaw ε δ) (fRaw_cont ε δ) 10000 (by norm_num) hupper
    with ⟨hmp, hhi⟩
  refine ⟨hmp, ?_, hhi⟩
  let x₀ : E3 := vec3 0 (1 / 2) 0
  have hx₀_sq : ‖x₀‖ ^ 2 = 1 / 4 := by rw [norm_sq_eq]; simp [x₀, vec3]; norm_num
  have hx₀_mem : x₀ ∈ unitBall := by
    rw [unitBall, Metric.mem_ball, dist_zero_right]
    nlinarith [norm_nonneg x₀]
  have hQ0 : Q2 x₀ = -(1 / 4) := by simp [Q2, x₀, vec3]; norm_num
  have hs0 : 0 ≤ ‖x₀‖ ^ 2 / ε ^ 2 := div_nonneg (by linarith) (sq_pos_of_pos hε0).le
  have hS := sigmaFn_bounds hs0
  have hdS := s_mul_dSigmaFn_bounds hs0
  have hP := psiFn_bounds hs0
  have hG := Gfn_bounds hε0 (by linarith : 0 ≤ ‖x₀‖ ^ 2)
  have hpt_le : fRaw ε δ x₀ ≤ -8 := by
    unfold fRaw
    rw [hQ0]
    have hG_lo : (7 / 4 : ℝ) ≤ Gfn ε (‖x₀‖ ^ 2) := by linarith
    have hp1 : (3 : ℝ) * (7 / 4) ≤ (3 * sigmaFn (‖x₀‖ ^ 2 / ε ^ 2) +
        2 * (‖x₀‖ ^ 2 / ε ^ 2) * dSigmaFn (‖x₀‖ ^ 2 / ε ^ 2)) * Gfn ε (‖x₀‖ ^ 2) :=
      mul_le_mul (by linarith) hG_lo (by norm_num) (by linarith)
    have hp2 : (1 / 4 : ℝ) * 14 ≤
        ‖x₀‖ ^ 2 * sigmaFn (‖x₀‖ ^ 2 / ε ^ 2) * psiFn (‖x₀‖ ^ 2 / ε ^ 2) := by
      have h14 : (1 / 4 : ℝ) ≤ ‖x₀‖ ^ 2 * sigmaFn (‖x₀‖ ^ 2 / ε ^ 2) := by
        calc (1 / 4 : ℝ) = (1 / 4) * 1 := by ring
          _ ≤ ‖x₀‖ ^ 2 * sigmaFn (‖x₀‖ ^ 2 / ε ^ 2) :=
              mul_le_mul (by linarith) hS.1 zero_le_one (by linarith)
      exact mul_le_mul h14 hP.1 (by norm_num) (by linarith)
    have hsum : (35 / 4 : ℝ) ≤ (3 * sigmaFn (‖x₀‖ ^ 2 / ε ^ 2) +
        2 * (‖x₀‖ ^ 2 / ε ^ 2) * dSigmaFn (‖x₀‖ ^ 2 / ε ^ 2)) * Gfn ε (‖x₀‖ ^ 2) +
        ‖x₀‖ ^ 2 * sigmaFn (‖x₀‖ ^ 2 / ε ^ 2) * psiFn (‖x₀‖ ^ 2 / ε ^ 2) := by linarith
    have hprod1 : (35 / 4 : ℝ) ≤ gFn ε 1 * ((3 * sigmaFn (‖x₀‖ ^ 2 / ε ^ 2) +
        2 * (‖x₀‖ ^ 2 / ε ^ 2) * dSigmaFn (‖x₀‖ ^ 2 / ε ^ 2)) * Gfn ε (‖x₀‖ ^ 2) +
        ‖x₀‖ ^ 2 * sigmaFn (‖x₀‖ ^ 2 / ε ^ 2) * psiFn (‖x₀‖ ^ 2 / ε ^ 2)) := by
      calc (35 / 4 : ℝ) = 1 * (35 / 4) := by ring
        _ ≤ _ := mul_le_mul hc1.1 hsum (by norm_num) (by linarith)
    have hprod2 : 0 ≤ δ * gFn ε 1 * psiFn (‖x₀‖ ^ 2 / ε ^ 2) :=
      mul_nonneg (mul_nonneg hδ0.le (by linarith)) (by linarith)
    nlinarith
  have hnorm8 : (8 : ℝ) ≤ ‖fRaw ε δ x₀‖ := by
    rw [Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith
  exact le_trans hnorm8 (le_linfty_of_continuous_at (fRaw ε δ) (fRaw_cont ε δ) hmp x₀ hx₀_mem)

private lemma vRaw_blowup {ε δ : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 4)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8) :
    2 * δ * ε ^ (-(1 / 2 : ℝ)) - 1 ≤ ‖gradVec (vRaw ε δ) (vec3 ε 0 0)‖ := by
  let x₀ : E3 := vec3 ε 0 0
  have hx₀_sq : ‖x₀‖ ^ 2 = ε ^ 2 := by rw [norm_sq_eq]; simp [x₀, vec3]
  have hQ0 : Q2 x₀ = 2 * ε ^ 2 := by simp [Q2, x₀, vec3]
  have hdQ0 : dQ2 0 x₀ = 4 * ε := by simp [dQ2, x₀, vec3]
  have hc1 := c1_bounds hε0 hε
  have hG := Gfn_bounds hε0 (sq_nonneg ε)
  have hu_nn : 0 ≤ partialDeriv (uRaw ε) 0 x₀ := by
    rw [partialDeriv_uRaw, hx₀_sq]
    have hx00 : x₀ 0 = ε := rfl
    rw [hx00]
    have hG_nn : 0 ≤ Gfn ε (ε ^ 2) := by nlinarith [sq_nonneg ε]
    have hc1_nn : 0 ≤ gFn ε 1 := by linarith
    positivity
  have hmain_term :
      2 * dgFn ε (ε ^ 2) * ε * (2 * ε ^ 2) + gFn ε (ε ^ 2) * (4 * ε) =
        (33 / 2 : ℝ) * (2 : ℝ) ^ (-(11 / 4 : ℝ)) * ε ^ (-(1 / 2 : ℝ)) := by
    unfold dgFn gFn
    have h2e : ε ^ 2 + ε ^ 2 = 2 * ε ^ 2 := by ring
    have he2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
    have hp7 : (2 * ε ^ 2) ^ (-(7 / 4 : ℝ)) =
        (2 : ℝ) ^ (-(7 / 4 : ℝ)) * ε ^ (-(7 / 2 : ℝ)) := by
      rw [Real.mul_rpow zero_le_two he2_pos.le, ← Real.rpow_natCast ε 2,
        ← Real.rpow_mul hε0.le]
      norm_num
    have hp11 : (2 * ε ^ 2) ^ (-(11 / 4 : ℝ)) =
        (2 : ℝ) ^ (-(11 / 4 : ℝ)) * ε ^ (-(11 / 2 : ℝ)) := by
      rw [Real.mul_rpow zero_le_two he2_pos.le, ← Real.rpow_natCast ε 2,
        ← Real.rpow_mul hε0.le]
      norm_num
    have h2_7 : (2 : ℝ) ^ (-(7 / 4 : ℝ)) = 2 * (2 : ℝ) ^ (-(11 / 4 : ℝ)) := by
      conv_rhs => enter [1]; rw [← Real.rpow_one 2]
      rw [← Real.rpow_add two_pos]; norm_num
    have he3 : ε ^ (3 : ℕ) * ε ^ (-(7 / 2 : ℝ)) = ε ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast ε 3, ← Real.rpow_add hε0]; norm_num
    have he5 : ε ^ (5 : ℕ) * ε ^ (-(11 / 2 : ℝ)) = ε ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast ε 5, ← Real.rpow_add hε0]; norm_num
    rw [h2e, hp7, hp11, h2_7]
    calc 2 * ((-(9 / 8 : ℝ) * ε ^ 2 - (15 / 4 : ℝ) * ε ^ 2) *
            ((2 : ℝ) ^ (-(11 / 4 : ℝ)) * ε ^ (-(11 / 2 : ℝ)))) * ε * (2 * ε ^ 2) +
          ((3 / 2 : ℝ) * ε ^ 2 + 3 * ε ^ 2) *
            (2 * (2 : ℝ) ^ (-(11 / 4 : ℝ)) * ε ^ (-(7 / 2 : ℝ))) * (4 * ε)
        = (-(39 / 2 : ℝ)) * (2 : ℝ) ^ (-(11 / 4 : ℝ)) * (ε ^ (5 : ℕ) * ε ^ (-(11 / 2 : ℝ))) +
          36 * (2 : ℝ) ^ (-(11 / 4 : ℝ)) * (ε ^ (3 : ℕ) * ε ^ (-(7 / 2 : ℝ))) := by ring
      _ = (33 / 2 : ℝ) * (2 : ℝ) ^ (-(11 / 4 : ℝ)) * ε ^ (-(1 / 2 : ℝ)) := by
          rw [he5, he3]; ring
  have hcoef : (2 : ℝ) ≤ (33 / 2 : ℝ) * (2 : ℝ) ^ (-(11 / 4 : ℝ)) := by
    have h2 : (2 : ℝ) ^ (-(3 : ℝ)) ≤ (2 : ℝ) ^ (-(11 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    have hval : (2 : ℝ) ^ (-(3 : ℝ)) = 1 / 8 := by norm_num
    linarith
  have hw_lo : 2 * δ * ε ^ (-(1 / 2 : ℝ)) - 1 ≤ partialDeriv (wRaw ε δ) 0 x₀ := by
    rw [partialDeriv_wRaw hε0 δ, hx₀_sq, hQ0, hdQ0]
    have hx00 : x₀ 0 = ε := rfl
    rw [hx00]
    have hsplit : δ * (2 * (dgFn ε (ε ^ 2) - gFn ε 1) * ε * (2 * ε ^ 2) +
        (gFn ε (ε ^ 2) - gFn ε 1 * ε ^ 2) * (4 * ε)) =
        δ * (2 * dgFn ε (ε ^ 2) * ε * (2 * ε ^ 2) + gFn ε (ε ^ 2) * (4 * ε)) -
        8 * δ * gFn ε 1 * ε ^ 3 := by ring
    rw [hsplit, hmain_term]
    have he_pos : 0 < ε ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hε0 _
    have h1 : 2 * δ * ε ^ (-(1 / 2 : ℝ)) ≤
        δ * ((33 / 2 : ℝ) * (2 : ℝ) ^ (-(11 / 4 : ℝ)) * ε ^ (-(1 / 2 : ℝ))) := by
      have := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hδ0.le he_pos.le)
      linarith
    have he3 : ε ^ 3 ≤ 1 / 64 := by nlinarith [sq_nonneg ε]
    have h2 : 8 * δ * gFn ε 1 * ε ^ 3 ≤ 1 := by
      have hdg : δ * gFn ε 1 ≤ 1 / 4 := by
        have := mul_le_mul hδ hc1.2 (by linarith) (by norm_num)
        linarith
      have : 8 * (δ * gFn ε 1) * ε ^ 3 ≤ 8 * (1 / 4) * (1 / 64) := by
        have hm1 : 8 * (δ * gFn ε 1) ≤ 8 * (1 / 4) := by linarith
        exact mul_le_mul hm1 he3 (pow_nonneg hε0.le 3) (by norm_num)
      linarith
    linarith
  have hpd_lo : 2 * δ * ε ^ (-(1 / 2 : ℝ)) - 1 ≤ partialDeriv (vRaw ε δ) 0 x₀ := by
    rw [partialDeriv_vRaw hε0 δ]; linarith
  have hpd_le_norm : partialDeriv (vRaw ε δ) 0 x₀ ≤ ‖gradVec (vRaw ε δ) x₀‖ := by
    have hsq : (gradVec (vRaw ε δ) x₀ 0) ^ 2 ≤ ‖gradVec (vRaw ε δ) x₀‖ ^ 2 := by
      rw [norm_sq_eq]
      linarith [sq_nonneg (gradVec (vRaw ε δ) x₀ 1), sq_nonneg (gradVec (vRaw ε δ) x₀ 2)]
    have habs : |partialDeriv (vRaw ε δ) 0 x₀| ≤ ‖gradVec (vRaw ε δ) x₀‖ := by
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at h
    exact le_trans (le_abs_self _) habs
  exact le_trans hpd_lo hpd_le_norm

private lemma gradVec_smul (w : E3 → ℝ) (hdiff : Differentiable ℝ w) (a : ℝ) :
    gradVec (fun y => a * w y) = fun x => a • gradVec w x := by
  ext x i
  simp [gradVec, partialDeriv, ((hdiff x).hasFDerivAt.const_mul a).fderiv]

private lemma disproof : ¬ (type_of% @OMA.S_mo_443253.main) := by
  intro hmain
  let C_u : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ _ _ _ => 24
  rcases hmain (1 / 2) (by norm_num) (by norm_num) C_u with ⟨δ₀, C_v, hδ₀_pos, hest⟩
  let δ : ℝ := min (δ₀ 2 (domainVol unitBall) (1 / 2) 1 2) (1 / 8)
  have hδ0 : 0 < δ :=
    lt_min (hδ₀_pos 2 (domainVol unitBall) (1 / 2) 1 2 (by norm_num) unitBall_vol_pos
      (by norm_num) zero_le_one (by norm_num)) (by norm_num)
  have hδ_le0 : δ ≤ δ₀ 2 (domainVol unitBall) (1 / 2) 1 2 := min_le_left _ _
  have hδ_le8 : δ ≤ 1 / 8 := min_le_right _ _
  let M : ℝ := max (C_v 2 (domainVol unitBall) (1 / 2) 1 δ 2) 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  let K : ℝ := 10000 * M + 2
  have hK_pos : 0 < K := by positivity
  let ε : ℝ := min (1 / 4) ((δ / K) ^ 2)
  have hε0 : 0 < ε := lt_min (by norm_num) (sq_pos_of_pos (div_pos hδ0 hK_pos))
  have hε4 : ε ≤ 1 / 4 := min_le_left _ _
  have hεK : ε ≤ (δ / K) ^ 2 := min_le_right _ _
  rcases fRaw_linfty_bounds hε0 hε4 hδ0 hδ_le8 with ⟨hf_mp, hf_lo, hf_hi⟩
  let N : ℝ := linftyNorm unitBall (fRaw ε δ)
  have hN_pos : 0 < N := by change 8 ≤ N at hf_lo; linarith
  let f : E3 → ℝ := fun x => N⁻¹ * fRaw ε δ x
  let u : E3 → ℝ := fun x => N⁻¹ * uRaw ε x
  let v : E3 → ℝ := fun x => N⁻¹ * vRaw ε δ x
  have hf_mem : MemLp f ⊤ (volume.restrict unitBall) := hf_mp.const_mul N⁻¹
  have hf_norm : linftyNorm unitBall f = 1 := by
    unfold linftyNorm f
    have hsm : (fun x => N⁻¹ * fRaw ε δ x) = N⁻¹ • fRaw ε δ := rfl
    rw [hsm, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hN_pos)]
    exact inv_mul_cancel₀ hN_pos.ne'
  have hu_diff : Differentiable ℝ (uRaw ε) := fun x => (hasFDerivAt_uRaw ε x).differentiableAt
  have hv_diff : Differentiable ℝ (vRaw ε δ) :=
    fun x => ((hasFDerivAt_uRaw ε x).add (hasFDerivAt_wRaw hε0 δ x)).differentiableAt
  have hu_sol : IsDirichletSolution unitBall (Afield ε δ) f u := by
    rcases uRaw_isSol hε0 δ with ⟨hc, hd, hcfd, hb, hibp⟩
    refine ⟨continuousOn_const.mul hc, hd.const_mul N⁻¹, ?_, fun x hx => by simp [u, hb x hx], ?_⟩
    · have heq : (fun x => fderiv ℝ u x) = fun x => N⁻¹ • fderiv ℝ (uRaw ε) x :=
        funext fun x => ((hu_diff x).hasFDerivAt.const_mul N⁻¹).fderiv
      rw [heq]; exact (continuousOn_const (c := N⁻¹)).smul hcfd
    · intro φ hφ hcs hsupp
      have hl : ∫ x in unitBall, (∑ i : Fin 3, ∑ j : Fin 3,
          partialDeriv φ i x * (Afield ε δ x i j * partialDeriv u j x)) =
          N⁻¹ * ∫ x in unitBall, (∑ i : Fin 3, ∑ j : Fin 3,
            partialDeriv φ i x * (Afield ε δ x i j * partialDeriv (uRaw ε) j x)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
        have hp : ∀ j : Fin 3, partialDeriv u j x = N⁻¹ * partialDeriv (uRaw ε) j x :=
          fun j => by simp [partialDeriv, u, ((hu_diff x).hasFDerivAt.const_mul N⁻¹).fderiv]
        simp_rw [hp, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hr : ∫ x in unitBall, f x * φ x = N⁻¹ * ∫ x in unitBall, fRaw ε δ x * φ x := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_ball fun x _ => by simp only [f]; ring
      rw [hl, hr, hibp φ hφ hcs hsupp]
  have hv_sol : IsDirichletSolution unitBall (fun x => Afield ε δ x + δ • Bfield x) f v := by
    rcases vRaw_isSol hε0 δ with ⟨hc, hd, hcfd, hb, hibp⟩
    refine ⟨continuousOn_const.mul hc, hd.const_mul N⁻¹, ?_, fun x hx => by simp [v, hb x hx], ?_⟩
    · have heq : (fun x => fderiv ℝ v x) = fun x => N⁻¹ • fderiv ℝ (vRaw ε δ) x :=
        funext fun x => ((hv_diff x).hasFDerivAt.const_mul N⁻¹).fderiv
      rw [heq]; exact (continuousOn_const (c := N⁻¹)).smul hcfd
    · intro φ hφ hcs hsupp
      have hl : ∫ x in unitBall, (∑ i : Fin 3, ∑ j : Fin 3,
          partialDeriv φ i x * ((Afield ε δ x + δ • Bfield x) i j * partialDeriv v j x)) =
          N⁻¹ * ∫ x in unitBall, (∑ i : Fin 3, ∑ j : Fin 3,
            partialDeriv φ i x *
              ((Afield ε δ x + δ • Bfield x) i j * partialDeriv (vRaw ε δ) j x)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
        have hp : ∀ j : Fin 3, partialDeriv v j x = N⁻¹ * partialDeriv (vRaw ε δ) j x :=
          fun j => by simp [partialDeriv, v, ((hv_diff x).hasFDerivAt.const_mul N⁻¹).fderiv]
        simp_rw [hp, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hr : ∫ x in unitBall, f x * φ x = N⁻¹ * ∫ x in unitBall, fRaw ε δ x * φ x := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_ball fun x _ => by simp only [f]; ring
      rw [hl, hr, hibp φ hφ hcs hsupp]
  have hgu_cont : Continuous (gradVec u) := by
    rw [gradVec_smul (uRaw ε) hu_diff N⁻¹]
    refine (continuous_const (y := N⁻¹)).smul
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    have heq : partialDeriv (uRaw ε) i = fun x => gFn ε 1 * Gfn ε (‖x‖ ^ 2) * x i :=
      funext (partialDeriv_uRaw ε i)
    rw [heq]
    exact (continuous_const.mul ((Gfn_contDiff1 ε).continuous.comp contDiff_norm_sq.continuous)).mul
      (contDiff_coord i).continuous
  have hgu_bd : ∀ x ∈ unitBall, ‖gradVec u x‖ ≤ 24 := by
    intro x hx
    rw [unitBall, Metric.mem_ball, dist_zero_right] at hx
    have hge : gradVec u = fun y => N⁻¹ • gradVec (uRaw ε) y := gradVec_smul _ hu_diff N⁻¹
    have hraw_eq : gradVec (uRaw ε) x = (gFn ε 1 * Gfn ε (‖x‖ ^ 2)) • x := by
      ext i; simp [gradVec, partialDeriv_uRaw, smul_eq_mul]
    rw [congrFun hge x, hraw_eq, norm_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hN_pos), Real.norm_eq_abs]
    have hc1 := c1_bounds hε0 hε4
    have hq1 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    have hG := Gfn_bounds hε0 (sq_nonneg ‖x‖)
    have hG_nn : 0 ≤ Gfn ε (‖x‖ ^ 2) := by nlinarith [sq_nonneg ‖x‖]
    have hG_le : Gfn ε (‖x‖ ^ 2) ≤ 93 := by linarith
    rw [abs_of_nonneg (mul_nonneg (by linarith) hG_nn)]
    have hprod : gFn ε 1 * Gfn ε (‖x‖ ^ 2) * ‖x‖ ≤ 186 := by
      have h1 : gFn ε 1 * Gfn ε (‖x‖ ^ 2) ≤ 2 * 93 :=
        mul_le_mul hc1.2 hG_le hG_nn (by norm_num)
      calc gFn ε 1 * Gfn ε (‖x‖ ^ 2) * ‖x‖ ≤ 186 * 1 :=
            mul_le_mul (by linarith) hx.le (norm_nonneg x) (by norm_num)
        _ = 186 := mul_one 186
    have hN8 : (8 : ℝ) ≤ N := hf_lo
    have hinv : N⁻¹ ≤ 1 / 8 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hN8
    calc N⁻¹ * (gFn ε 1 * Gfn ε (‖x‖ ^ 2) * ‖x‖)
        ≤ (1 / 8 : ℝ) * 186 :=
          mul_le_mul hinv hprod
            (mul_nonneg (mul_nonneg (by linarith) hG_nn) (norm_nonneg x)) (by norm_num)
      _ ≤ 24 := by norm_num
  rcases memLp_top_of_continuous_bound (gradVec u) hgu_cont 24 (by norm_num) hgu_bd
    with ⟨hgu_mp, hgu_le⟩
  have hgv_cont : Continuous (gradVec v) := by
    have hcv_fd : Continuous (fun x : E3 => fderiv ℝ v x) := by
      have heq : (fun x => fderiv ℝ v x) = fun x => N⁻¹ • fderiv ℝ (vRaw ε δ) x :=
        funext fun x => ((hv_diff x).hasFDerivAt.const_mul N⁻¹).fderiv
      rw [heq]
      -- Assemble from continuous partial derivatives
      refine (continuous_const (y := N⁻¹)).smul ?_
      have hfd_eq : ∀ x : E3, fderiv ℝ (vRaw ε δ) x =
          (partialDeriv (vRaw ε δ) 0 x) • coordCLM 0 +
          (partialDeriv (vRaw ε δ) 1 x) • coordCLM 1 +
          (partialDeriv (vRaw ε δ) 2 x) • coordCLM 2 := by
        intro x; ext z
        have hz : z = z 0 • stdBasis 0 + z 1 • stdBasis 1 + z 2 • stdBasis 2 := by
          ext j; fin_cases j <;> simp [stdBasis]
        conv_lhs => rw [hz]
        simp [map_add, map_smul, partialDeriv, coordCLM, mul_comm]
      rw [funext hfd_eq]
      have hQ : Continuous Q2 :=
        ((continuous_const.mul ((contDiff_coord 0).continuous.pow 2)).sub
          ((contDiff_coord 1).continuous.pow 2)).sub ((contDiff_coord 2).continuous.pow 2)
      have hcp : ∀ i : Fin 3, Continuous (partialDeriv (vRaw ε δ) i) := fun i => by
        have heq2 : partialDeriv (vRaw ε δ) i = fun x =>
            gFn ε 1 * Gfn ε (‖x‖ ^ 2) * x i +
              δ * (2 * (dgFn ε (‖x‖ ^ 2) - gFn ε 1) * x i * Q2 x +
                (gFn ε (‖x‖ ^ 2) - gFn ε 1 * ‖x‖ ^ 2) * dQ2 i x) := by
          ext x; rw [partialDeriv_vRaw hε0 δ, partialDeriv_uRaw, partialDeriv_wRaw hε0 δ]
        rw [heq2]
        exact ((continuous_const.mul
            ((Gfn_contDiff1 ε).continuous.comp contDiff_norm_sq.continuous)).mul
            (contDiff_coord i).continuous).add
          (continuous_const.mul
            ((((continuous_const.mul
                ((dgFn_comp_contDiff1 hε0).continuous.sub continuous_const)).mul
                (contDiff_coord i).continuous).mul hQ).add
              (((gFn_comp_contDiff1 hε0).continuous.sub
                (continuous_const.mul contDiff_norm_sq.continuous)).mul
                (continuous_const.mul (contDiff_coord i).continuous))))
      exact (((hcp 0).smul continuous_const).add ((hcp 1).smul continuous_const)).add
        ((hcp 2).smul continuous_const)
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => hcv_fd.clm_apply continuous_const)
  have hgv_mp : MemLp (gradVec v) ⊤ (volume.restrict unitBall) := by
    have hK : IsCompact (closure unitBall) := by
      rw [closure_unitBall]; exact isCompact_closedBall (0 : E3) 1
    rcases hK.exists_isMaxOn ⟨0, by simp [closure_unitBall]⟩ hgv_cont.norm.continuousOn
      with ⟨z₀, _, hzmax⟩
    exact (memLp_top_of_continuous_bound (gradVec v) hgv_cont ‖gradVec v z₀‖ (norm_nonneg _)
      fun x hx => hzmax (subset_closure hx)).1
  have hBnorm : holderNorm unitBall (1 / 2) Bfield = 2 := Bfield_holderNorm (1 / 2)
  have hδ_ok : δ ≤ δ₀ 2 (domainVol unitBall) (1 / 2) (linftyNorm unitBall f)
      (holderNorm unitBall (1 / 2) Bfield) := by
    rwa [hf_norm, hBnorm]
  have hApB_ell : IsEllipticOn unitBall ((1 / 2 : ℝ) / 2)
      (fun x => Afield ε δ x + δ • Bfield x) := by
    rw [Afield_add_eq]
    exact Atilde_elliptic hε0 _ (by norm_num)
  have hv_upper : gradLinftyNorm unitBall v ≤ C_v 2 (domainVol unitBall) (1 / 2) 1 δ 2 := by
    have h := hest unitBall 2 (1 / 2) δ (Afield ε δ) Bfield f u v
      unitBall_isSmoothDomain unitBall_isPoincareConstant (by norm_num)
      (Afield_symm ε δ) (Afield_holder (by norm_num) (by norm_num) hε0 δ)
      (Afield_elliptic hε0 hδ0 hδ_le8) Bfield_symm (Bfield_holder (by norm_num) (by norm_num))
      hf_mem hδ0 hδ_ok hApB_ell hu_sol hv_sol hgu_mp hgv_mp hgu_le
    rwa [hf_norm, hBnorm] at h
  -- Contradict `hv_upper` by evaluating `‖gradVec v (vec3 ε 0 0)‖`.
  have hxε_mem : vec3 ε 0 0 ∈ unitBall := by
    rw [unitBall, Metric.mem_ball, dist_zero_right]
    have hsq : ‖vec3 ε 0 0‖ ^ 2 = ε ^ 2 := by rw [norm_sq_eq]; simp [vec3]
    nlinarith [norm_nonneg (vec3 ε 0 0)]
  have hv_pt : ‖gradVec v (vec3 ε 0 0)‖ ≤ gradLinftyNorm unitBall v :=
    le_linfty_of_continuous_at (gradVec v) hgv_cont hgv_mp (vec3 ε 0 0) hxε_mem
  have hv_raw := vRaw_blowup hε0 hε4 hδ0 hδ_le8
  have hsqrt_le : Real.sqrt ε ≤ δ / K := by
    have h := Real.sqrt_le_sqrt hεK
    rwa [Real.sqrt_sq (div_pos hδ0 hK_pos).le] at h
  have hrpow_ge : K / δ ≤ ε ^ (-(1 / 2 : ℝ)) := by
    have hrw : ε ^ (-(1 / 2 : ℝ)) = (Real.sqrt ε)⁻¹ := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hε0.le]
    rw [hrw, ← inv_div]
    exact inv_anti₀ (Real.sqrt_pos.mpr hε0) hsqrt_le
  have h2d : 2 * K ≤ 2 * δ * ε ^ (-(1 / 2 : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hrpow_ge (by positivity : 0 ≤ 2 * δ)
    have hsimp : 2 * δ * (K / δ) = 2 * K := by field_simp [hδ0.ne']
    linarith
  have hraw_ge : 10000 * M + 1 ≤ ‖gradVec (vRaw ε δ) (vec3 ε 0 0)‖ := by
    dsimp [K] at h2d
    linarith
  have hN_le : N ≤ 10000 := hf_hi
  have hv_gt : M < ‖gradVec v (vec3 ε 0 0)‖ := by
    have hge : gradVec v = fun y => N⁻¹ • gradVec (vRaw ε δ) y := gradVec_smul _ hv_diff N⁻¹
    rw [congrFun hge (vec3 ε 0 0), norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN_pos)]
    have hinv : (10000 : ℝ)⁻¹ ≤ N⁻¹ := inv_anti₀ hN_pos hN_le
    calc M < (10000 : ℝ)⁻¹ * (10000 * M + 1) := by linarith
      _ ≤ N⁻¹ * ‖gradVec (vRaw ε δ) (vec3 ε 0 0)‖ :=
          mul_le_mul hinv hraw_ge (by positivity) (inv_pos.mpr hN_pos).le
  have hM_ge : C_v 2 (domainVol unitBall) (1 / 2) 1 δ 2 ≤ M := le_max_left _ _
  linarith

end MO443253Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443253.main) :=
  MO443253Proof.disproof
