import OMAStatements.S_mo_389862
import Mathlib.Analysis.Complex.Poisson
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Order.Filter.AtTopBot.Interval

open Filter MeasureTheory Complex Set Metric
open scoped BigOperators ENNReal ComplexConjugate Real Topology
noncomputable section

namespace OMA.S_mo_389862

private abbrev Torus := AddCircle (1 : ℝ)
private abbrev haar : Measure Torus := AddCircle.haarAddCircle

private def q0 (x : Torus) : ℂ := fourier 1 x

private lemma q4 (n : ℤ) (x : Torus) : ‖fourier n x‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

private lemma q3 (x : Torus) : ‖q0 x‖ = 1 := q4 1 x

private lemma q7 : Continuous q0 := (fourier 1).continuous

private lemma qe : Function.Injective q0 := by
  intro x y h
  apply AddCircle.injective_toCircle (T := 1) one_ne_zero
  exact Subtype.coe_injective (by simpa only [q0, fourier_one] using h)

private lemma qn : (volume : Measure Torus) = haar := by
  simp [AddCircle.volume_eq_smul_haarAddCircle]

private lemma qg (r t : ℝ) :
    circleMap 0 r ((2 * π) * t) = (r : ℂ) * q0 (t : Torus) := by
  rw [q0, fourier_coe_apply]
  simp only [circleMap, zero_add, Int.cast_one, mul_one, Complex.ofReal_one, div_one, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  congr 2
  ring

private lemma qf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℂ → E) (r : ℝ) :
    Real.circleAverage F 0 r = ∫ x, F ((r : ℂ) * q0 x) ∂haar := by
  rw [← qn, ← AddCircle.intervalIntegral_preimage 1 0, zero_add]
  simp_rw [← qg]
  rw [intervalIntegral.integral_comp_mul_left (f := fun t => F (circleMap 0 r t))
    (show 2 * π ≠ 0 by positivity), mul_zero, mul_one, Real.circleAverage_def]

private lemma qj {g : Torus → ℂ} (hg : Integrable g haar) :
    CircleIntegrable (Function.extend q0 g 0) 0 1 := by
  have hfun : ∀ t : ℝ,
      Function.extend q0 g 0 (circleMap 0 1 t) = g ((t / (2 * π) : ℝ) : Torus) := by
    intro t
    have h := qg 1 (t / (2 * π))
    have ht : (2 * π) * (t / (2 * π)) = t := by
      field_simp
    rw [ht, ofReal_one, one_mul] at h
    rw [h, qe.extend_apply]
  have h₁ : IntervalIntegrable (fun t : ℝ => g (t : Torus)) volume 0 1 := by
    rw [intervalIntegrable_iff, uIoc_of_le zero_le_one]
    change Integrable _ (volume.restrict (Ioc 0 1))
    rw [← qn] at hg
    simpa only [Function.comp_def, zero_add] using
      (AddCircle.measurePreserving_mk 1 0).integrable_comp_of_integrable hg
  simp only [CircleIntegrable, hfun]
  simpa [div_eq_inv_mul, show 2 * π ≠ 0 by positivity] using
    h₁.comp_mul_left (c := (2 * π)⁻¹)

private lemma qd {f c : Torus → ℂ} (hf : Integrable f haar)
    (hc : Continuous c) : Integrable (fun t => c t * f t) haar := by
  obtain ⟨K, hK⟩ := (isCompact_range hc.norm).bddAbove
  change Integrable (c * f) haar
  simpa only [smul_eq_mul] using
    hf.bdd_smul (𝕜 := ℂ) K hc.aestronglyMeasurable (ae_of_all _ fun t => hK ⟨t, rfl⟩)

private def q1 (f : Torus → ℂ) (z : ℂ) : ℂ :=
  ∫ t, (q0 t / (q0 t - z)) * f t ∂haar

private lemma q6 {z : ℂ} (hz : ‖z‖ < 1) (t : Torus) :
    q0 t - z ≠ 0 := by
  intro h
  rw [← sub_eq_zero.mp h, q3] at hz
  exact (lt_irrefl _ hz)

private lemma q2 {f : Torus → ℂ} (hf : Integrable f haar) {z : ℂ} (hz : ‖z‖ < 1) :
    Integrable (fun t => (q0 t / (q0 t - z)) * f t) haar :=
  qd hf (q7.div
    (q7.sub continuous_const) (q6 hz))

private lemma qG (f : Torus → ℂ) : q1 f 0 = ∫ t, f t ∂haar := by
  apply integral_congr_ae
  filter_upwards with t
  have ht := q6 (z := 0) (by simp) t
  simp_all

private lemma qw {z : ℂ} (hz : ‖z‖ < 1) (t : Torus) :
    herglotzRieszKernel 0 z (q0 t) = 2 * (q0 t / (q0 t - z)) - 1 := by
  simp only [herglotzRieszKernel_def, sub_zero]
  field_simp [q6 hz t]
  ring

private lemma qm {f : Torus → ℂ} (hf : Integrable f haar) :
    DifferentiableOn ℂ (q1 f) (ball 0 1) := by
  let H := fun z : ℂ => Real.circleAverage
    (fun w => herglotzRieszKernel 0 z w • Function.extend q0 f 0 w) 0 1
  have hH : DifferentiableOn ℂ H (ball 0 1) :=
    differentiableOn_circleAverage_herglotzRieszKernel_smul (qj hf)
  refine ((hH.add_const (∫ t, f t ∂haar)).div_const (2 : ℂ)).congr ?_
  intro z hz
  have hz' : ‖z‖ < 1 := by simpa using hz
  have heq : H z = 2 * q1 f z - ∫ t, f t ∂haar := by
    dsimp only [H]
    rw [qf]
    simp only [ofReal_one, one_mul, qe.extend_apply, qw hz', smul_eq_mul,
      sub_mul, mul_assoc]
    rw [integral_sub ((q2 hf hz').const_mul _) (by simpa using hf)]
    simp [q1, integral_const_mul]
  rw [heq]
  ring

private lemma q5 {g : Torus → ℝ} (hg : Integrable g haar) :
    Integrable (fun t => (g t : ℂ)) haar := ofRealCLM.integrable_comp hg

private lemma qs {g : Torus → ℝ} (hg : Integrable g haar) (hg₀ : ∀ t, 0 ≤ g t)
    {z : ℂ} (hz : ‖z‖ < 1) : 0 ≤ (q1 (fun t => (g t : ℂ)) z).re := by
  rw [q1]
  have hi := q2 (q5 hg) hz
  change 0 ≤ reCLM (∫ t, (q0 t / (q0 t - z)) * (g t : ℂ) ∂haar)
  rw [← reCLM.integral_comp_comm hi]
  change 0 ≤ ∫ t, ((q0 t / (q0 t - z)) * (g t : ℂ)).re ∂haar
  apply integral_nonneg
  intro t
  change 0 ≤ ((q0 t / (q0 t - z)) * (g t : ℂ)).re
  rw [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  refine mul_nonneg ?_ (hg₀ t)
  have hp : 0 ≤ poissonKernel 0 z (q0 t) := by
    rw [poissonKernel_def, sub_zero, sub_zero, q3]
    exact div_nonneg (by nlinarith [norm_nonneg z]) (sq_nonneg _)
  rw [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply, qw hz t] at hp
  simp [mul_re] at hp
  linarith

private lemma qo (a : ℝ) (ha : 0 ≤ a) (z : ℂ) (hz : 0 ≤ z.re) :
    a ≤ ‖(a : ℂ) + z‖ ∧ ‖z‖ ≤ ‖(a : ℂ) + z‖ := by
  constructor
  · simpa using (le_add_of_nonneg_right hz).trans (re_le_norm ((a : ℂ) + z))
  · have hs : ‖(a : ℂ) + z‖ ^ 2 = ‖z‖ ^ 2 + a ^ 2 + 2 * a * z.re := by
      simp only [← normSq_eq_norm_sq, normSq_apply, add_re, add_im, ofReal_re, ofReal_im, zero_add]
      ring
    apply le_of_not_gt
    intro hlt
    have hlt' := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hlt
    nlinarith [mul_nonneg ha hz, sq_nonneg a]

private lemma qb {g : Torus → ℝ} (hg : Integrable g haar) (hg₀ : ∀ x, 0 ≤ g x)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) {a : ℝ} (ha : 0 < a) :
    haar.real {x | a < ‖q1 (fun t => (g t : ℂ)) ((r : ℂ) * q0 x)‖} ≤
      4 / a * ∫ x, g x ∂haar := by
  let b := a / 2
  have hb : 0 < b := by dsimp [b]; positivity
  let G := q1 (fun t => (g t : ℂ))
  let F := fun z : ℂ => 1 - (b : ℂ) / ((b : ℂ) + G z)
  have hG : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (G z).re :=
    fun z hz => qs hg hg₀ (by simpa using hz)
  have hnorm : ∀ z ∈ ball (0 : ℂ) 1, b ≤ ‖(b : ℂ) + G z‖ ∧ ‖G z‖ ≤ ‖(b : ℂ) + G z‖ :=
    fun z hz => qo b hb.le (G z) (hG z hz)
  have hden : ∀ z ∈ ball (0 : ℂ) 1, (b : ℂ) + G z ≠ 0 := by
    intro z hz h
    have := (hnorm z hz).1
    rw [h, norm_zero] at this
    linarith
  have hF : DifferentiableOn ℂ F (ball 0 1) := by
    have hDiff := qm (q5 hg)
    exact ((differentiableOn_const (c := (b : ℂ))).div (hDiff.const_add _) hden).const_sub 1
  let Z := fun x : Torus => (r : ℂ) * q0 x
  have hZnorm (x : Torus) : ‖Z x‖ = r := by
    simp [Z, q3, norm_real, abs_of_nonneg hr₀]
  have hZ (x : Torus) : Z x ∈ ball (0 : ℂ) 1 := by
    simpa [mem_ball_zero_iff, hZnorm x] using hr₁
  have hcont : Continuous (F ∘ Z) :=
    hF.continuousOn.comp_continuous (continuous_const.mul q7) hZ
  have hint : Integrable (F ∘ Z) haar := hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hm : (∫ x, ((F ∘ Z) x).re ∂haar) = (F 0).re := by
    change (∫ x, reCLM ((F ∘ Z) x) ∂haar) = reCLM (F 0)
    rw [reCLM.integral_comp_comm hint]
    change reCLM (∫ x, F ((r : ℂ) * q0 x) ∂haar) = reCLM (F 0)
    rw [← qf]
    congr 1
    have hDiff := hF.mono (closedBall_subset_ball (show |r| < 1 by rwa [abs_of_nonneg hr₀]))
    refine DiffContOnCl.circleAverage ?_
    exact ⟨hDiff.mono ball_subset_closedBall, hDiff.continuousOn.mono closure_ball_subset_closedBall⟩
  have hQ (x : Torus) :
      ‖(b : ℂ) / ((b : ℂ) + G (Z x))‖ = b / ‖(b : ℂ) + G (Z x)‖ := by
    rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_nonneg hb.le]
  have hF₀ (x : Torus) : 0 ≤ (F (Z x)).re := by
    dsimp only [F]
    rw [sub_re, one_re, sub_nonneg]
    refine (re_le_norm _).trans ?_
    rw [hQ]
    exact div_le_one_of_le₀ (hnorm _ (hZ x)).1 (norm_nonneg _)
  have hFs (x : Torus) (hx : a < ‖G (Z x)‖) : 1 / 2 ≤ (F (Z x)).re := by
    have hD := hx.trans_le (hnorm _ (hZ x)).2
    have hp : 0 < ‖(b : ℂ) + G (Z x)‖ := ha.trans hD
    have hQ' : ‖(b : ℂ) / ((b : ℂ) + G (Z x))‖ ≤ 1 / 2 := by
      rw [hQ, div_le_iff₀ hp]
      dsimp [b]
      linarith
    dsimp only [F]
    rw [sub_re, one_re]
    linarith [(re_le_norm ((b : ℂ) / ((b : ℂ) + G (Z x)))).trans hQ']
  let m := ∫ x, g x ∂haar
  have hm₀ : 0 ≤ m := integral_nonneg hg₀
  have hG0 : G 0 = (m : ℂ) := by
    change q1 (fun t => (g t : ℂ)) 0 = _
    rw [qG, integral_complex_ofReal]
  have hbM : 0 < b + m := add_pos_of_pos_of_nonneg hb hm₀
  have hF0 : (F 0).re ≤ m / b := by
    dsimp only [F]
    rw [sub_re, one_re, hG0, ← ofReal_add, ← ofReal_div, ofReal_re]
    calc
      1 - b / (b + m) = m / (b + m) := by field_simp; ring
      _ ≤ m / b := div_le_div_of_nonneg_left hm₀ hb (le_add_of_nonneg_right hm₀)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hF₀)
    (reCLM.integrable_comp hint) (1 / 2)
  have hsub : {x | a < ‖G (Z x)‖} ⊆ {x | 1 / 2 ≤ (F (Z x)).re} :=
    fun x hx => hFs x hx
  have hmass : (1 / 2 : ℝ) * haar.real {x | a < ‖G (Z x)‖} ≤ m / b := by
    refine (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by norm_num)).trans ?_
    exact hmarkov.trans (hm.le.trans hF0)
  change haar.real {x | a < ‖G (Z x)‖} ≤ 4 / a * m
  dsimp [b] at hmass
  rw [le_div_iff₀ (by positivity : 0 < a / 2)] at hmass
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  linarith [show (1 / 2 : ℝ) * haar.real {x | a < ‖G (Z x)‖} * (a / 2) =
      (haar.real {x | a < ‖G (Z x)‖} * a) / 4 by ring]

private def mass (f : Torus → ℂ) : ℝ := ∫ x, ‖f x‖ ∂haar

private lemma qE (f : Torus → ℂ) : 0 ≤ mass f :=
  integral_nonneg fun _ => norm_nonneg _

private lemma qI {f g : Torus → ℂ} (hf : Integrable f haar)
    (hg : Integrable g haar) {z : ℂ} (hz : ‖z‖ < 1) :
    q1 (f + g) z = q1 f z + q1 g z := by
  simp only [q1, Pi.add_apply, mul_add]
  exact integral_add (q2 hf hz) (q2 hg hz)

private lemma qH {f g : Torus → ℂ} (hf : Integrable f haar)
    (hg : Integrable g haar) {z : ℂ} (hz : ‖z‖ < 1) :
    q1 (f - g) z = q1 f z - q1 g z := by
  simp only [q1, Pi.sub_apply, mul_sub]
  exact integral_sub (q2 hf hz) (q2 hg hz)

private lemma qt (f : Torus → ℂ) (c z : ℂ) :
    q1 (fun x => c * f x) z = c * q1 f z := by
  simp only [q1, mul_left_comm _ c, integral_const_mul]

private lemma qq {f g h : Torus → ℂ} {a : ℝ}
    (hpoint : ∀ x, ‖f x‖ ≤ ‖g x‖ + ‖h x‖) :
    haar.real {x | a < ‖f x‖} ≤
      haar.real {x | a / 2 < ‖g x‖} + haar.real {x | a / 2 < ‖h x‖} := by
  refine (measureReal_mono (s₂ := {x | a / 2 < ‖g x‖} ∪ {x | a / 2 < ‖h x‖}) ?_).trans
    (measureReal_union_le _ _)
  intro x hx
  by_contra hnot
  change a < ‖f x‖ at hx
  have hboth : ¬ (a / 2 < ‖g x‖ ∨ a / 2 < ‖h x‖) := hnot
  push Not at hboth
  linarith [hpoint x, hboth.1, hboth.2]

private lemma qh {g : Torus → ℝ} (hg : Integrable g haar)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) {a : ℝ} (ha : 0 < a) :
    haar.real {x | a < ‖q1 (fun t => (g t : ℂ)) ((r : ℂ) * q0 x)‖} ≤
      16 / a * ∫ x, ‖g x‖ ∂haar := by
  let gp := fun t => max (g t) 0
  let gn := fun t => max (-g t) 0
  have hp₀ (x : Torus) : 0 ≤ gp x := le_max_right _ _
  have hn₀ (x : Torus) : 0 ≤ gn x := le_max_right _ _
  have hp_le (x : Torus) : gp x ≤ ‖g x‖ := max_le (by simp [le_abs_self]) (norm_nonneg _)
  have hn_le (x : Torus) : gn x ≤ ‖g x‖ := max_le (by simp [neg_le_abs]) (norm_nonneg _)
  have hp : Integrable gp haar := hg.norm.mono'
    ((continuous_id.max continuous_const).comp_aestronglyMeasurable hg.aestronglyMeasurable)
    (ae_of_all _ fun x => by simpa only [Real.norm_of_nonneg (hp₀ x)] using hp_le x)
  have hn : Integrable gn haar := hg.norm.mono'
    ((continuous_neg.max continuous_const).comp_aestronglyMeasurable hg.aestronglyMeasurable)
    (ae_of_all _ fun x => by simpa only [Real.norm_of_nonneg (hn₀ x)] using hn_le x)
  have hrep : (fun t => (g t : ℂ)) = (fun t => (gp t : ℂ)) - (fun t => (gn t : ℂ)) := by
    ext1 t
    change (g t : ℂ) = (gp t : ℂ) - (gn t : ℂ)
    rw [← ofReal_sub]
    congr 1
    dsimp [gp, gn]
    by_cases ht : 0 ≤ g t
    · rw [max_eq_left ht, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right (le_of_not_ge ht), max_eq_left (by linarith), zero_sub, neg_neg]
  have hdecomp (x : Torus) :
      ‖q1 (fun t => (g t : ℂ)) ((r : ℂ) * q0 x)‖ ≤
        ‖q1 (fun t => (gp t : ℂ)) ((r : ℂ) * q0 x)‖ +
          ‖q1 (fun t => (gn t : ℂ)) ((r : ℂ) * q0 x)‖ := by
    have hz : ‖(r : ℂ) * q0 x‖ < 1 := by
      simpa [q3, norm_real, abs_of_nonneg hr₀] using hr₁
    rw [hrep, qH (q5 hp) (q5 hn) hz]
    exact norm_sub_le _ _
  refine (qq hdecomp).trans ?_
  have hpos : 0 < a / 2 := by positivity
  have hpB := qb hp hp₀ hr₀ hr₁ hpos
  have hnB := qb hn hn₀ hr₀ hr₁ hpos
  refine (add_le_add hpB hnB).trans ?_
  have hpM := integral_mono hp hg.norm hp_le
  have hnM := integral_mono hn hg.norm hn_le
  have h := mul_le_mul_of_nonneg_left (add_le_add hpM hnM)
    (show 0 ≤ 4 / (a / 2) by positivity)
  calc
    _ = (4 / (a / 2)) * ((∫ x, gp x ∂haar) + ∫ x, gn x ∂haar) := by ring
    _ ≤ _ := h
    _ = _ := by ring

private lemma qv {f : Torus → ℂ} (hf : Integrable f haar)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) {a : ℝ} (ha : 0 < a) :
    haar.real {x | a < ‖q1 f ((r : ℂ) * q0 x)‖} ≤ 64 / a * mass f := by
  let g := fun t => (f t).re
  let h := fun t => (f t).im
  have hg : Integrable g haar := reCLM.integrable_comp hf
  have hh : Integrable h haar := imCLM.integrable_comp hf
  have hrep : f = (fun t => (g t : ℂ)) + (fun t => I * (h t : ℂ)) := by
    ext1 t
    simp [g, h, mul_comm I]
  have hdecomp (x : Torus) :
      ‖q1 f ((r : ℂ) * q0 x)‖ ≤
        ‖q1 (fun t => (g t : ℂ)) ((r : ℂ) * q0 x)‖ +
          ‖q1 (fun t => (h t : ℂ)) ((r : ℂ) * q0 x)‖ := by
    have hz : ‖(r : ℂ) * q0 x‖ < 1 := by
      simpa [q3, norm_real, abs_of_nonneg hr₀] using hr₁
    rw [hrep, qI (q5 hg)
      ((q5 hh).const_mul I) hz, qt]
    simpa using norm_add_le (q1 (fun t => (g t : ℂ)) ((r : ℂ) * q0 x))
      (I * q1 (fun t => (h t : ℂ)) ((r : ℂ) * q0 x))
  refine (qq hdecomp).trans ?_
  have hpos : 0 < a / 2 := by positivity
  refine (add_le_add (qh hg hr₀ hr₁ hpos)
    (qh hh hr₀ hr₁ hpos)).trans ?_
  have hgM : (∫ x, ‖g x‖ ∂haar) ≤ mass f :=
    integral_mono hg.norm hf.norm fun x => by simpa [g] using abs_re_le_norm (f x)
  have hhM : (∫ x, ‖h x‖ ∂haar) ≤ mass f :=
    integral_mono hh.norm hf.norm fun x => by simpa [h] using abs_im_le_norm (f x)
  have hbound := mul_le_mul_of_nonneg_left (add_le_add hgM hhM)
    (show 0 ≤ 16 / (a / 2) by positivity)
  calc
    _ = (16 / (a / 2)) * ((∫ x, ‖g x‖ ∂haar) + ∫ x, ‖h x‖ ∂haar) := by ring
    _ ≤ _ := hbound
    _ = _ := by ring

private def qa (n : ℤ) (f : Torus → ℂ) : Torus → ℂ := fun x => fourier n x * f x

private lemma q9 (n : ℤ) {f : Torus → ℂ} (hf : Integrable f haar) :
    Integrable (qa n f) haar := hf.fourier_smul n

private lemma qp (n : ℤ) (f : Torus → ℂ) : mass (qa n f) = mass f := by
  simp only [mass, qa, norm_mul, q4, one_mul]

private lemma qz (f : Torus → ℂ) (n j : ℤ) :
    fourierCoeff (qa n f) j = fourierCoeff f (j - n) := by
  unfold fourierCoeff qa
  apply integral_congr_ae
  filter_upwards with t
  simp only [smul_eq_mul, ← mul_assoc, ← fourier_add]
  rw [show -j + n = -(j - n) by omega]

private lemma qx (j : ℕ) (x : Torus) :
    fourier (j : ℤ) x = q0 x ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ, fourier_add, ih, pow_succ]
    rfl

private lemma ql (j : ℕ) (t : Torus) :
    fourier (-(j : ℤ)) t = (q0 t)⁻¹ ^ j := by
  have hne : fourier (j : ℤ) t ≠ 0 := by
    intro h
    have := q4 (j : ℤ) t
    simp [h] at this
  have hprod : fourier (-(j : ℤ)) t * fourier (j : ℤ) t = 1 := by
    rw [← fourier_add, neg_add_cancel, fourier_zero]
  rw [← mul_inv_cancel_right₀ hne (fourier (-(j : ℤ)) t), hprod, one_mul,
    qx, inv_pow]

private def q8 (k : ℕ) (r : ℝ) (f : Torus → ℂ) (x : Torus) : ℂ :=
  ∑ j ∈ Finset.range k, (r : ℂ) ^ j * fourier (j : ℤ) x * fourierCoeff f (j : ℤ)

private lemma qA (k : ℕ) (w v : ℂ) (hw : w ≠ 0) (hv : w - v ≠ 0) :
    ∑ j ∈ Finset.range k, (v / w) ^ j =
      w / (w - v) - v ^ k * (w / (w - v) * w⁻¹ ^ k) := by
  have hsub : 1 - v / w = (w - v) / w := by field_simp
  have hne : 1 - v / w ≠ 0 := by rw [hsub]; exact div_ne_zero hv hw
  calc
    _ = (1 - (v / w) ^ k) / (1 - v / w) := (eq_div_iff hne).2 (geom_sum_mul_neg _ _)
    _ = _ := by
      rw [hsub, div_pow, inv_pow]
      field_simp

private lemma qr (k : ℕ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    {f : Torus → ℂ} (hf : Integrable f haar) (x : Torus) :
    q8 k r f x =
      q1 f ((r : ℂ) * q0 x) -
        ((r : ℂ) * q0 x) ^ k *
          q1 (qa (-(k : ℤ)) f) ((r : ℂ) * q0 x) := by
  let z := (r : ℂ) * q0 x
  have hz : ‖z‖ < 1 := by
    simpa [z, q3, norm_real, abs_of_nonneg hr₀] using hr₁
  have hL : q8 k r f x = ∫ t, (∑ j ∈ Finset.range k, (z / q0 t) ^ j) * f t ∂haar := by
    unfold q8 fourierCoeff
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      simp only [z, mul_pow, div_eq_mul_inv, inv_pow, qx,
        ql, smul_eq_mul, mul_assoc]
    · intro j hj
      apply qd hf
      apply Continuous.pow
      exact continuous_const.div q7 fun t => by
        intro h
        have := q3 t
        simp [h] at this
  rw [hL]
  change _ = q1 f z - z ^ k * q1 (qa (-(k : ℤ)) f) z
  unfold q1
  rw [← integral_const_mul, ← integral_sub (q2 hf hz)
    ((q2 (q9 _ hf) hz).const_mul _)]
  apply integral_congr_ae
  filter_upwards with t
  have hw : q0 t ≠ 0 := by
    intro ht
    have := q3 t
    simp [ht] at this
  rw [qA k _ _ hw (q6 hz t), sub_mul]
  simp only [qa, ql, mul_assoc]

private lemma qC (k : ℕ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    {f : Torus → ℂ} (hf : Integrable f haar) {a : ℝ} (ha : 0 < a) :
    haar.real {x | a < ‖q8 k r f x‖} ≤ 256 / a * mass f := by
  have hpoint (x : Torus) :
      ‖q8 k r f x‖ ≤ ‖q1 f ((r : ℂ) * q0 x)‖ +
        ‖q1 (qa (-(k : ℤ)) f) ((r : ℂ) * q0 x)‖ := by
    rw [qr k hr₀ hr₁ hf]
    refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
    simp only [norm_mul, norm_pow, q3, mul_one]
    refine mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ?_)
    simpa [norm_real, abs_of_nonneg hr₀] using hr₁.le
  refine (qq hpoint).trans ?_
  have hpos : 0 < a / 2 := by positivity
  refine (add_le_add (qv hf hr₀ hr₁ hpos)
    (qv (q9 _ hf) hr₀ hr₁ hpos)).trans ?_
  rw [qp]
  ring_nf
  rfl

private lemma qB (f : Torus → ℂ) (n : ℤ) : ‖fourierCoeff f n‖ ≤ mass f := by
  unfold fourierCoeff mass
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [smul_eq_mul, norm_mul, q4, one_mul]

private lemma qu (k : ℕ) (r : ℝ) (f : Torus → ℂ) (x : Torus) :
    ‖q8 k 1 f x - q8 k r f x‖ ≤
      ∑ j ∈ Finset.range k, ‖(1 : ℂ) - (r : ℂ) ^ j‖ * mass f := by
  simp only [q8, ofReal_one, one_pow, ← Finset.sum_sub_distrib, ← sub_mul]
  refine (norm_sum_le (Finset.range k) (fun j =>
    ((1 : ℂ) - (r : ℂ) ^ j) * fourier (j : ℤ) x * fourierCoeff f (j : ℤ))).trans ?_
  apply Finset.sum_le_sum
  intro j hj
  simp only [norm_mul, q4, mul_one]
  exact mul_le_mul_of_nonneg_left (qB f (j : ℤ)) (norm_nonneg _)

private lemma qD (k : ℕ) {f : Torus → ℂ} (hf : Integrable f haar)
    {a : ℝ} (ha : 0 < a) :
    haar.real {x | a < ‖q8 k 1 f x‖} ≤ 512 / a * mass f := by
  let E := fun r : ℝ => ∑ j ∈ Finset.range k, ‖(1 : ℂ) - (r : ℂ) ^ j‖ * mass f
  have hc : Continuous E := by
    dsimp only [E]
    exact continuous_finsetSum _ fun j _ => by fun_prop
  have hE : E 1 = 0 := by simp [E]
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hc.continuousAt (a / 2) (by positivity)
  obtain ⟨r, hr, hr₁⟩ := exists_between (show max 0 (1 - δ) < (1 : ℝ) by
    exact max_lt zero_lt_one (by linarith))
  have hr₀ : 0 ≤ r := (le_max_left _ _).trans hr.le
  have hdist : dist r (1 : ℝ) < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr₁.le)]
    linarith [(le_max_right 0 (1 - δ)).trans_lt hr]
  have herr : E r < a / 2 := by
    have h := hnear hdist
    rwa [hE, Real.dist_eq, sub_zero,
      abs_of_nonneg (Finset.sum_nonneg fun j hj => mul_nonneg (norm_nonneg _) (qE f))] at h
  have hsubset : {x | a < ‖q8 k 1 f x‖} ⊆ {x | a / 2 < ‖q8 k r f x‖} := by
    intro x hx
    change a < ‖q8 k 1 f x‖ at hx
    change a / 2 < ‖q8 k r f x‖
    have htriangle := norm_le_insert' (q8 k 1 f x) (q8 k r f x)
    have hdiff := (qu k r f x).trans_lt herr
    linarith
  refine (measureReal_mono hsubset).trans ((qC k hr₀ hr₁ hf (by positivity)).trans ?_)
  ring_nf
  rfl

private lemma qi (N : ℕ) (f : Torus → ℂ) (x : Torus) :
    partialSum N f x =
      fourier (-(N : ℤ)) x * q8 (2 * N + 1) 1 (qa (N : ℤ) f) x := by
  simp only [partialSum, q8, ofReal_one, one_pow, one_mul, Finset.mul_sum]
  symm
  apply Finset.sum_bij (fun (j : ℕ) _ => (j : ℤ) - (N : ℤ))
  · intro j hj
    simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢
    omega
  · intro i hi j hj hij
    omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    let j := (m + (N : ℤ)).toNat
    have hj : (j : ℤ) = m + (N : ℤ) := Int.toNat_of_nonneg (by omega)
    refine ⟨j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rw [qz, ← mul_assoc, ← fourier_add, neg_add_eq_sub, mul_comm]

private lemma qk (N : ℕ) {f : Torus → ℂ} (hf : Integrable f haar) {a : ℝ}
    (ha : 0 < a) : haar.real {x | a < ‖partialSum N f x‖} ≤ 512 / a * mass f := by
  simp_rw [qi N f, norm_mul, q4, one_mul]
  rw [← qp (N : ℤ) f]
  exact qD (2 * N + 1) (q9 _ hf) ha

private lemma qy (N : ℕ) {f g : Torus → ℂ}
    (hf : Integrable f haar) (hg : Integrable g haar) (x : Torus) :
    partialSum N (f - g) x = partialSum N f x - partialSum N g x := by
  have hcoeff (j : ℤ) : fourierCoeff (f - g) j = fourierCoeff f j - fourierCoeff g j := by
    simp only [fourierCoeff, Pi.sub_apply, smul_sub]
    exact integral_sub (hf.fourier_smul _) (hg.fourier_smul _)
  simp only [partialSum, hcoeff, sub_mul, Finset.sum_sub_distrib]

private lemma qc (g : C(Torus, ℂ)) :
    TendstoInMeasure haar (fun N => partialSum N g) atTop g := by
  let g₂ : Lp ℂ 2 haar := ContinuousMap.toLp 2 haar ℂ g
  let Q := fun N : ℕ => ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    fourierCoeff g₂ j • fourierLp (T := 1) 2 j
  have hQ : Tendsto Q atTop (𝓝 g₂) :=
    (hasSum_fourier_series_L2 g₂).comp (Finset.tendsto_Icc_neg (R := ℤ))
  have hmono (j : ℤ) :
      ⇑(fourierCoeff g₂ j • (fourierLp 2 j : Lp ℂ 2 haar)) =ᵐ[haar]
        fun x => fourierCoeff g j * fourier j x := by
    filter_upwards [Lp.coeFn_smul (fourierCoeff g₂ j) (fourierLp 2 j),
        coeFn_fourierLp (T := 1) 2 j] with x h₁ h₂
    simpa only [Pi.smul_apply, smul_eq_mul, h₂, g₂, fourierCoeff_toLp] using h₁
  have hleft (N : ℕ) : ⇑(Q N) =ᵐ[haar] partialSum N g := by
    change (⇑(Q N)) =ᵐ[haar] (fun x =>
      ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fourierCoeff g j * fourier j x)
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    filter_upwards [(eventually_all_finite (Finset.Icc (-(N : ℤ)) (N : ℤ)).finite_toSet).2
        (fun j _ => hmono j)] with x hx
    exact Finset.sum_congr rfl fun j hj => hx j hj
  exact (tendstoInMeasure_of_tendsto_Lp hQ).congr hleft (ContinuousMap.coeFn_toLp haar g)

private lemma qF {f : Torus → ℂ} (hf : Integrable f haar) {a : ℝ} (ha : 0 < a) :
    haar.real {x | a < ‖f x‖} ≤ 1 / a * mass f := by
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => norm_nonneg (f x)) hf.norm a
  have hsub : {x | a < ‖f x‖} ⊆ {x | a ≤ ‖f x‖} := fun _ hx => (show a < ‖f _‖ from hx).le
  have hd := (mul_le_mul_of_nonneg_left (measureReal_mono hsub) ha.le).trans h
  rw [one_div, inv_mul_eq_div, le_div_iff₀ ha]
  simpa only [mass, mul_comm] using hd

private lemma fourier_inMeasure
    (weak : ∀ N : ℕ, ∀ {f : Torus → ℂ}, Integrable f haar → ∀ {a : ℝ}, 0 < a →
      haar.real {x | a < ‖partialSum N f x‖} ≤ 512 / a * mass f)
    {f : Torus → ℂ} (hf : Integrable f haar) :
    TendstoInMeasure haar (fun N => partialSum N f) atTop f := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  apply tendsto_order.2
  refine ⟨fun c hc => Eventually.of_forall fun _ => hc.trans_le measureReal_nonneg, ?_⟩
  intro η hη
  let a := ε / 4
  have ha : 0 < a := by dsimp [a]; positivity
  let δ := η * a / 2048
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨g, -, hgdist, hgcont, hg⟩ := hf.exists_hasCompactSupport_integral_sub_le hδ
  have hmass : mass (f - g) ≤ δ := hgdist
  have hconvg := qc (⟨g, hgcont⟩ : C(Torus, ℂ))
  have hmid : ∀ᶠ N : ℕ in atTop, haar.real {x | a ≤ ‖partialSum N g x - g x‖} < η / 2 :=
    ((tendstoInMeasure_iff_measureReal_norm.mp hconvg) a ha).eventually_lt_const
      (show 0 < η / 2 by positivity)
  filter_upwards [hmid] with N hN
  let A := {x | a < ‖partialSum N (f - g) x‖}
  let B := {x | a ≤ ‖partialSum N g x - g x‖}
  let D := {x : Torus | a < ‖f x - g x‖}
  have hA : haar.real A ≤ 512 / a * δ :=
    (weak N (hf.sub hg) ha).trans
      (mul_le_mul_of_nonneg_left hmass (by positivity))
  have hD : haar.real D ≤ 1 / a * δ :=
    (qF (hf.sub hg) ha).trans
      (mul_le_mul_of_nonneg_left hmass (by positivity))
  have hsub : {x | ε ≤ ‖partialSum N f x - f x‖} ⊆ A ∪ B ∪ D := by
    intro x hx
    by_contra hs
    change ¬ ((a < ‖partialSum N (f - g) x‖ ∨ a ≤ ‖partialSum N g x - g x‖) ∨
      a < ‖f x - g x‖) at hs
    push Not at hs
    have heq : partialSum N f x - f x =
        partialSum N (f - g) x + (partialSum N g x - g x) - (f x - g x) := by
      rw [qy N hf hg]
      ring
    have htriangle : ‖partialSum N f x - f x‖ ≤
        ‖partialSum N (f - g) x‖ + ‖partialSum N g x - g x‖ + ‖f x - g x‖ := by
      rw [heq]
      exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    change ε ≤ ‖partialSum N f x - f x‖ at hx
    dsimp [a] at hs
    linarith [hs.1.1, hs.1.2, hs.2]
  have hbound := (measureReal_mono (μ := haar) hsub).trans <|
    (measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le A B) _)
  have hconst : 512 / a * δ + 1 / a * δ < η / 2 := by
    dsimp [δ]
    field_simp
    nlinarith [mul_pos hη ha]
  change haar.real B < η / 2 at hN
  linarith

private lemma fourier_subsequence
    (weak : ∀ N : ℕ, ∀ {f : Torus → ℂ}, Integrable f haar → ∀ {a : ℝ}, 0 < a →
      haar.real {x | a < ‖partialSum N f x‖} ≤ 512 / a * mass f)
    {f : Torus → ℂ} (hf : Integrable f haar) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ (∀ m, 0 < u m) ∧
      ∀ᵐ x ∂haar, Tendsto (fun m => partialSum (u m) f x) atTop (𝓝 (f x)) := by
  obtain ⟨u, hu, hconv⟩ := (fourier_inMeasure weak hf).exists_seq_tendsto_ae
  refine ⟨fun m => u (m + 1), fun i j hij => hu (Nat.add_lt_add_right hij 1),
    fun m => (Nat.zero_le (u 0)).trans_lt (hu (Nat.zero_lt_succ m)), ?_⟩
  filter_upwards [hconv] with x hx
  exact hx.comp (tendsto_add_atTop_nat 1)

end OMA.S_mo_389862

open OMA.S_mo_389862

theorem OMA.solution : type_of% @OMA.S_mo_389862.main := by
  refine ⟨⟨512, by norm_num, ?_⟩, ?_⟩
  · intro f hf a ha N _
    exact qk N hf ha
  · intro f hf
    exact fourier_subsequence (fun N _ hf' _ ha => qk N hf' ha) hf

