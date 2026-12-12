import OMAStatements.S_mo_157915
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

-- Credit: @AgenticEdge-CA
-- The square witness is suggested by the desk notes of @davidNbreslauer.
open Set MeasureTheory OMA.S_mo_157915
open scoped Pointwise
noncomputable section
namespace SquareVolume

abbrev P := ℝ × ℝ
def Q := Metric.ball (0 : P) 1
def t : ℝ := 761 / 1000

lemma memQ (z : P) : z ∈ Q ↔ |z.1| < 1 ∧ |z.2| < 1 := by
  simp [Q, Metric.mem_ball, Prod.norm_def, Real.norm_eq_abs]

lemma center (v : P) : forward Q 0 v = ‖v‖ := by
  simp only [forward, zero_add, Set.ofPred_mem_eq, Q, gauge_ball zero_le_one, div_one]

lemma inside {z : P} (h : ‖z‖ ≤ t) : z ∈ ballOne Q 0 := by
  unfold t at h
  refine ⟨mem_ball_zero_iff.mpr (by linarith), ?_⟩
  rw [sub_zero, center, center, norm_neg, show (2 : ℝ) = 1 + 1 by norm_num,
    Real.exp_add]
  have he := Real.exp_one_gt_d9
  have hh : (738 : ℝ) / 100 < Real.exp 1 * Real.exp 1 := by nlinarith
  nlinarith

lemma smallRef : hyperbolicReference 2 < 1087 / 1000 := by
  have hi : (∫ x in (0:ℝ)..1, Real.sinh x) = Real.cosh 1 - Real.cosh 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => Real.hasDerivAt_cosh x) (Real.continuous_sinh.intervalIntegrable _ _)
  norm_num [hyperbolicReference, hi, Real.cosh_eq, Real.exp_neg]
  have h : (Real.exp 1)⁻¹ < 368 / 1000 := by
    rw [inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]
    linarith [Real.exp_one_gt_d9]
  linarith [Real.exp_one_lt_d9]

lemma slopes {p : P} (hp : p ∈ Q) (w : P) :
    w.1 / (1 - p.1) ≤ forward Q p w ∧
    -w.1 / (1 + p.1) ≤ forward Q p w ∧
    w.2 / (1 - p.2) ≤ forward Q p w ∧
    -w.2 / (1 + p.2) ≤ forward Q p w := by
  have ho : IsOpen {z : P | p + z ∈ Q} :=
    Metric.isOpen_ball.preimage (continuous_const.add continuous_id)
  have ha : Absorbent ℝ {z : P | p + z ∈ Q} :=
    absorbent_nhds_zero (ho.mem_nhds (by simpa using hp))
  obtain ⟨h1, h2⟩ := (memQ p).mp hp
  rw [abs_lt] at h1 h2
  unfold forward gauge
  refine ⟨le_csInf ha.gauge_set_nonempty ?_, le_csInf ha.gauge_set_nonempty ?_,
    le_csInf ha.gauge_set_nonempty ?_, le_csInf ha.gauge_set_nonempty ?_⟩
  all_goals
    rintro r ⟨hr, v, hv, rfl⟩
    obtain ⟨hx, hy⟩ := (memQ (p+v)).mp hv
    simp only [abs_lt, Prod.fst_add, Prod.snd_add] at hx hy
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [div_le_iff₀ (by linarith)]
    nlinarith

abbrev vol : Measure P := (volume : Measure ℝ).prod (volume : Measure ℝ)

-- On the sector |b| ≤ a, two affine cuts bound the upper edge of the
-- tangent ball. Central symmetry gives the lower edge.
def cut (a b u : ℝ) := (1+b) / (1-a) * max 0 (u - (1-a)*(1+b))
def top (a b u : ℝ) := 1 - b^2 - cut a b u - cut a (-b) (-u)

lemma cap {a b u v : ℝ} (ha : a < 1) (hb : |b| ≤ a)
    (hv : v ≤ 1 - b^2)
    (h1 : u / (1-a) + v / (1+b) ≤ 2)
    (h2 : -u / (1-a) + v / (1-b) ≤ 2) :
    v ≤ top a b u := by
  rw [abs_le] at hb
  have pa : 0 < 1-a := by linarith
  have pb : 0 < 1+b := by linarith
  have mb : 0 < 1-b := by linarith
  have hh := mul_pos pa pb
  have hk := mul_pos pa mb
  field_simp at h1 h2
  unfold top cut
  rw [← sub_eq_add_neg]
  simp only [max_def]
  split_ifs <;> field_simp <;> nlinarith

lemma bounds {a b u v : ℝ} (ha : a < 1) (hb : |b| ≤ a)
    (hw : (u,v) ∈ indicatrix Q (a,b)) :
    u ∈ Icc (-(1-a^2)) (1-a^2) ∧ v ∈ Icc (-top a b (-u)) (top a b u) := by
  have ha0 := (abs_nonneg b).trans hb
  have hp : (a,b) ∈ Q := (memQ _).mpr ⟨by simpa [abs_of_nonneg ha0], hb.trans_lt ha⟩
  have h := slopes hp (u,v)
  have k := slopes hp (-(u,v))
  change forward Q (a,b) (u,v) + forward Q (a,b) (-(u,v)) ≤ 2 at hw
  simp only [Prod.fst_neg, Prod.snd_neg, neg_neg] at k
  have range (x y : ℝ) (hx : |x| < 1)
      (h₁ : y / (1-x) + y / (1+x) ≤ 2)
      (h₂ : -y / (1-x) + -y / (1+x) ≤ 2) : |y| ≤ 1-x^2 := by
    rw [abs_lt] at hx
    have hx1 : 0 < 1-x := by linarith
    have hx2 : 0 < 1+x := by linarith
    field_simp at h₁ h₂
    rw [abs_le]
    constructor <;> nlinarith
  have hu := range a u (by rwa [abs_of_nonneg ha0]) (by linarith) (by linarith)
  have hv := range b v (hb.trans_lt ha) (by linarith) (by linarith)
  refine ⟨abs_le.mp hu, neg_le.mp ?_, cap ha hb (le_trans (le_abs_self _) hv)
    (by linarith) (by linarith)⟩
  apply cap ha hb ((neg_le_abs _).trans hv)
  · linarith
  · rw [neg_neg]; linarith

lemma topNonneg {a b u : ℝ} (ha : a < 1) (hb : |b| ≤ a)
    (hu : |u| ≤ 1 - a^2) : 0 ≤ top a b u := by
  rw [abs_le] at hb hu
  have pa : 0 < 1-a := by linarith
  have pb : 0 < 1+b := by linarith
  have mb : 0 < 1-b := by linarith
  apply cap ha (abs_le.mpr hb)
  · nlinarith [mul_pos pb mb]
  · rw [zero_div, add_zero, div_le_iff₀ pa]
    nlinarith [sq_nonneg (1-a)]
  · rw [zero_div, add_zero, div_le_iff₀ pa]
    nlinarith [sq_nonneg (1-a)]

lemma ramp {D L : ℝ} (hl : -D ≤ L) (hr : L ≤ D) :
    (∫ u in -D..D, max 0 (u-L)) = (D-L)^2/2 := by
  have hc : Continuous (fun u : ℝ => max 0 (u-L)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-D) L)
    (hc.intervalIntegrable L D)]
  have hl' : (∫ u in -D..L, max 0 (u-L)) = ∫ _ in -D..L, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hl]
    exact fun u hu => max_eq_left (sub_nonpos.mpr hu.2)
  have hr' : (∫ u in L..D, max 0 (u-L)) = ∫ u in L..D, u-L := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hr]
    exact fun u hu => max_eq_right (sub_nonneg.mpr hu.1)
  rw [hl', hr', intervalIntegral.integral_zero,
    intervalIntegral.integral_sub ((show Continuous (fun u : ℝ => u) from continuous_id).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), integral_id, intervalIntegral.integral_const,
    smul_eq_mul]
  ring

lemma cutInt {a b : ℝ} (ha : a < 1) (hb : |b| ≤ a) :
    (∫ u in -(1-a^2)..(1-a^2), cut a b u) =
    (1-a)*(1+b)*(a-b)^2/2 := by
  rw [abs_le] at hb
  have pa : 0 < 1-a := by linarith
  have pl : -(1-a^2) ≤ (1-a)*(1+b) := by
    nlinarith [mul_pos pa (show 0 < 1+b by linarith), mul_pos pa (show 0 < 1+a by linarith)]
  have pr : (1-a)*(1+b) ≤ 1-a^2 := by nlinarith
  unfold cut
  rw [intervalIntegral.integral_const_mul, ramp pl pr]
  field_simp
  ring

lemma topCont (a b : ℝ) : Continuous (top a b) := by
  unfold top cut
  fun_prop

lemma topInt {a b : ℝ} (ha : a < 1) (hb : |b| ≤ a) :
    (∫ u in -(1-a^2)..(1-a^2), top a b u) =
    (1-a)*(2+2*a-a^2-3*b^2) := by
  have hc (b : ℝ) : Continuous (cut a b) := by unfold cut; fun_prop
  unfold top
  rw [intervalIntegral.integral_sub
        ((show Continuous (fun u => 1-b^2-cut a b u) from continuous_const.sub (hc b)).intervalIntegrable _ _)
        ((show Continuous (fun u => cut a (-b) (-u)) from (hc (-b)).comp continuous_neg).intervalIntegrable _ _),
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        ((hc b).intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_comp_neg (cut a (-b)), neg_neg,
      cutInt ha hb, cutInt ha (show |-b| ≤ a by rwa [abs_neg])]
  ring

lemma band {f g : ℝ → ℝ} {l r : ℝ} (hf : Continuous f) (hg : Continuous g)
    (hl : l ≤ r) (hfg : ∀ u ∈ Icc l r, f u ≤ g u) :
    vol {p : P | p.1 ∈ Icc l r ∧ p.2 ∈ Icc (f p.1) (g p.1)} =
      ENNReal.ofReal (∫ u in l..r, g u - f u) := by
  rw [intervalIntegral.integral_of_le hl, ← integral_Icc_eq_integral_Ioc]
  change _ = ENNReal.ofReal (∫ u in Icc l r, (g - f) u)
  rw [← volume_regionBetween_eq_integral (hf.integrableOn_Icc) (hg.integrableOn_Icc)
    measurableSet_Icc hfg]
  unfold vol
  rw [Measure.prod_apply (measurableSet_region_between_cc hf.measurable hg.measurable
    measurableSet_Icc), Measure.prod_apply
    (measurableSet_regionBetween hf.measurable hg.measurable measurableSet_Icc)]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ Icc l r
  · simp only [preimage, mem_ofPred_eq, regionBetween, hx, true_and, ofPred_mem_eq]
    rw [Real.volume_Icc, Real.volume_Ioo]
  · simp only [preimage, mem_ofPred_eq, regionBetween, hx, false_and]

def area (a b : ℝ) := 2*(1-a)*(2+2*a-a^2-3*b^2)

lemma areaLe {a b : ℝ} (ha : a < 1) (hb : |b| ≤ a) :
    vol (indicatrix Q (a,b)) ≤ ENNReal.ofReal (area a b) := by
  have ha0 := (abs_nonneg b).trans hb
  have hd : -(1-a^2) ≤ 1-a^2 := by nlinarith
  have hf : Continuous (fun u => -top a b (-u)) := ((topCont a b).comp continuous_neg).neg
  have hfg (u : ℝ) (hu : u ∈ Icc (-(1-a^2)) (1-a^2)) :
      -top a b (-u) ≤ top a b u := by
    have hh := abs_le.mpr hu
    exact (neg_nonpos.mpr (topNonneg ha hb (by rwa [abs_neg]))).trans (topNonneg ha hb hh)
  refine (measure_mono (fun (p : P) (hp : p ∈ indicatrix Q (a,b)) =>
    bounds ha hb hp) : vol (indicatrix Q (a,b)) ≤ vol {p : P |
    p.1 ∈ Icc (-(1-a^2)) (1-a^2) ∧ p.2 ∈ Icc (-top a b (-p.1)) (top a b p.1)}).trans ?_
  rw [band hf (topCont a b) hd hfg, intervalIntegral.integral_sub
    ((topCont a b).intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg (top a b),
    neg_neg, topInt ha hb]
  exact le_of_eq (congrArg ENNReal.ofReal (by unfold area; ring))

lemma areaPos {p : P} (hp : p ∈ Q) : 0 < vol (indicatrix Q p) := by
  let S := {w : P | p + w ∈ Q}
  have hs : IsOpen S := Metric.isOpen_ball.preimage (continuous_const.add continuous_id)
  have hz : (0 : P) ∈ S := by simpa [S] using hp
  refine ((hs.inter (hs.preimage continuous_neg)).measure_pos vol
    ⟨0, hz, by simpa only [mem_preimage, neg_zero] using hz⟩).trans_le (measure_mono ?_)
  intro w hw
  have h₁ : forward Q p w < 1 := gauge_lt_one_of_mem_of_isOpen hs hw.1
  have h₂ : forward Q p (-w) < 1 := gauge_lt_one_of_mem_of_isOpen hs hw.2
  change forward Q p w + forward Q p (-w) ≤ 2
  linarith

-- Use 1/x ≥ 2c - x*c² with c = 43/(200*(1-a)). After integrating
-- over b, the only non-polynomial term is a multiple of 1/(1-a).
def lower (a b : ℝ) :=
  ((8600 - 1849 * (2+2*a-a^2)) + 5547 * b^2) / (20000*(1-a))

def slice (a : ℝ) := (4902*((1-a)⁻¹-1) - 3698*a^2) / 10000

def density (p : P) := (vol.real (indicatrix Q p))⁻¹

lemma lowerBound {a b : ℝ} (ha : a < 1) (hb : |b| ≤ a) :
    lower a b ≤ density (a,b) := by
  have ha0 := (abs_nonneg b).trans hb
  have hp : (a,b) ∈ Q := (memQ _).mpr ⟨by simpa [abs_of_nonneg ha0], hb.trans_lt ha⟩
  have he := areaLe ha hb
  have ha' : 0 < area a b := ENNReal.ofReal_pos.mp ((areaPos hp).trans_le he)
  have hne := ne_of_lt (he.trans_lt ENNReal.ofReal_lt_top)
  have hx : 0 < vol.real (indicatrix Q (a,b)) :=
    ENNReal.toReal_pos (areaPos hp).ne' hne
  have hle : vol.real (indicatrix Q (a,b)) ≤ area a b := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal ha'.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  apply le_trans _ (one_div_le_one_div_of_le hx hle |>.trans_eq (one_div _))
  let c := (43 : ℝ) / (200*(1-a))
  have hp' : 0 < 1-a := by linarith
  have hid : lower a b = 2*c - area a b*c^2 := by
    unfold lower area c
    field_simp
    ring
  rw [hid, le_div_iff₀ ha']
  nlinarith [sq_nonneg (1-area a b*c)]

lemma sliceInt {a : ℝ} (ha : a < 1) :
    (∫ b in -a..a, lower a b) = slice a := by
  unfold lower slice
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add,
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
      integral_pow]
  · have pa : 0 < 1-a := by linarith
    norm_num
    field_simp
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma outerInt : (∫ a in (0:ℝ)..t, slice a) =
    (4902*(-Real.log (1-t)-t) - 3698*t^3/3) / 10000 := by
  have hi : (∫ a in (0:ℝ)..t, (1-a)⁻¹) = -Real.log (1-t) := by
    rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹) 1, sub_zero,
      integral_inv_of_pos (by norm_num [t]) zero_lt_one, one_div, Real.log_inv]
  have hc : ContinuousOn (fun a : ℝ => (1-a)⁻¹) (uIcc 0 t) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    rw [uIcc_of_le (by norm_num [t] : 0 ≤ t)]
    intro a ha
    have h := ha.2
    unfold t at h
    dsimp
    linarith
  unfold slice
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub, hi,
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, integral_pow]
  · norm_num
    ring
  all_goals first | exact Continuous.intervalIntegrable (by fun_prop) _ _ |
    apply ContinuousOn.intervalIntegrable; fun_prop

lemma enough : 1087 / 1000 < 4 * ∫ a in (0:ℝ)..t, slice a := by
  rw [outerInt]
  have h := Real.log_le_sub_one_of_pos (show 0 < 2*2*(1-t) by norm_num [t])
  rw [Real.log_mul (by norm_num) (by norm_num [t]),
    Real.log_mul (by norm_num) (by norm_num)] at h
  unfold t at *
  linarith [Real.log_two_gt_d9]

-- The four sectors omit the diagonals. Only a lower bound is needed.
def wedge : Set P := {p | p.1 ∈ Ioc 0 t ∧ p.2 ∈ Ioo (-p.1) p.1}

lemma wedgeMeas : MeasurableSet wedge :=
  measurableSet_regionBetween measurable_neg measurable_id measurableSet_Ioc

lemma wedgeNorm {p : P} (hp : p ∈ wedge) : ‖p‖ ≤ t := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp.1.1]
  exact max_le hp.1.2 ((abs_lt.mpr hp.2).le.trans hp.1.2)

def test (p : P) := lower p.1 p.2

lemma testInt : IntegrableOn test wedge vol := by
  have hc : ContinuousOn test (Icc (0:ℝ) t ×ˢ Icc (-t) t) := by
    unfold test lower
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro p hp
    have h := hp.1.2
    unfold t at h
    dsimp
    linarith
  apply (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
  intro p hp
  exact ⟨⟨hp.1.1.le,hp.1.2⟩, abs_le.mp ((abs_lt.mpr hp.2).le.trans hp.1.2)⟩

lemma wedgeInt : (∫ p in wedge, test p ∂vol) = ∫ a in (0:ℝ)..t, slice a := by
  have hi := (integrable_indicator_iff wedgeMeas).mpr testInt
  have hs : wedge ⊆ Ioc (0:ℝ) t ×ˢ (univ : Set ℝ) := fun _ h => ⟨h.1, mem_univ _⟩
  have hh := setIntegral_prod (wedge.indicator test)
    (hi.integrableOn (s := Ioc (0:ℝ) t ×ˢ (univ : Set ℝ)))
  rw [setIntegral_indicator wedgeMeas, inter_eq_self_of_subset_right hs] at hh
  rw [intervalIntegral.integral_of_le (by norm_num [t] : 0 ≤ t)]
  refine hh.trans (setIntegral_congr_fun measurableSet_Ioc ?_)
  intro a ha
  have he : (fun b => wedge.indicator test (a,b)) = (Ioo (-a) a).indicator (lower a) := by
    funext b
    simp only [indicator, wedge, mem_ofPred_eq, ha, true_and, test]
    split <;> simp_all only
  have ha' := ha.2
  unfold t at ha'
  dsimp only
  rw [setIntegral_univ, he, integral_indicator measurableSet_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [ha.1]),
      sliceInt (by linarith)]

lemma wedgeBound (hi : IntegrableOn density wedge vol) :
    (∫ a in (0:ℝ)..t, slice a) ≤ ∫ p in wedge, density p ∂vol := by
  rw [← wedgeInt]
  apply setIntegral_mono_on testInt hi wedgeMeas
  intro p hp
  have h := hp.1.2
  unfold t at h
  exact lowerBound (by linarith : p.1 < 1) (abs_lt.mpr hp.2).le

lemma symmetry (e : P ≃ᵐ P) (hm : MeasurePreserving e vol vol)
    (hn : ∀ w, e (-w) = -e w)
    (he : ∀ p w : P, ∀ r : ℝ, ‖e p + r • e w‖ = ‖p + r • w‖)
    (S : Set P) :
    (∫ p in e ⁻¹' S, density p ∂vol) = ∫ p in S, density p ∂vol := by
  have hg (p w : P) : forward Q (e p) (e w) = forward Q p w := by
    simp only [forward, gauge_def', Q, mem_ofPred_eq, mem_ball_zero_iff, he]
  have hd (p : P) : density (e p) = density p := by
    have hx : e ⁻¹' indicatrix Q (e p) = indicatrix Q p := by
      ext w
      simp only [mem_preimage, indicatrix, mem_ofPred_eq, ← hn, hg]
    unfold density
    rw [measureReal_def, measureReal_def, ← hm.measure_preimage_equiv, hx]
  simpa only [hd] using hm.setIntegral_preimage_emb e.measurableEmbedding density S

def horizontal := wedge ∪ (Neg.neg ⁻¹' wedge)
def four := horizontal ∪ (Prod.swap ⁻¹' horizontal)

lemma horizProp {p : P} (h : p ∈ horizontal) : ‖p‖ ≤ t ∧ |p.2| < |p.1| := by
  rcases h with h | h
  · exact ⟨wedgeNorm h, (abs_lt.mpr h.2).trans_le (le_abs_self _)⟩
  · change -p ∈ wedge at h
    have hh : |(-p).2| < |(-p).1| := (abs_lt.mpr h.2).trans_le (le_abs_self _)
    simpa using And.intro (wedgeNorm h) hh

lemma fourSub : four ⊆ ballOne Q 0 := by
  intro p hp
  apply inside
  rcases hp with hp | hp
  · exact (horizProp hp).1
  · have h := (horizProp (p := p.swap) hp).1
    simpa only [Prod.norm_def, Prod.fst_swap, Prod.snd_swap, max_comm] using h

lemma fourInt (hi : IntegrableOn density four vol) :
    (∫ p in four, density p ∂vol) = 4 * ∫ p in wedge, density p ∂vol := by
  have hn : (∫ p in Neg.neg ⁻¹' wedge, density p ∂vol) = ∫ p in wedge, density p ∂vol := by
    refine symmetry (MeasurableEquiv.neg P) (Measure.measurePreserving_neg vol)
      (fun w => rfl) ?_ wedge
    intro p w r
    change ‖-p + r • (-w)‖ = _
    rw [smul_neg, ← neg_add, norm_neg]
  have hs : (∫ p in Prod.swap ⁻¹' horizontal, density p ∂vol) =
      ∫ p in horizontal, density p ∂vol := by
    refine symmetry MeasurableEquiv.prodComm Measure.measurePreserving_swap
      (fun w => rfl) ?_ horizontal
    intro p w r
    change ‖(p + r • w).swap‖ = _
    simp [Prod.norm_def, max_comm]
  have hdn : Disjoint wedge (Neg.neg ⁻¹' wedge) := by
    apply disjoint_left.mpr
    intro p hp hq
    have h : 0 < -p.1 := (show -p ∈ wedge from hq).1.1
    linarith [hp.1.1]
  have hds : Disjoint horizontal (Prod.swap ⁻¹' horizontal) := by
    apply disjoint_left.mpr
    intro p hp hq
    exact (horizProp hp).2.asymm (horizProp (p := p.swap) hq).2
  have hm : MeasurableSet horizontal := wedgeMeas.union (measurable_neg wedgeMeas)
  have hh : IntegrableOn density horizontal vol := hi.mono_set subset_union_left
  have he : (∫ p in horizontal, density p ∂vol) = 2 * ∫ p in wedge, density p ∂vol := by
    rw [horizontal, setIntegral_union hdn (measurable_neg wedgeMeas)
      (hh.mono_set subset_union_left) (hh.mono_set subset_union_right), hn, two_mul]
  rw [four, setIntegral_union hds (measurable_swap hm) hh (hi.mono_set subset_union_right),
    hs, he]
  ring

end SquareVolume

open SquareVolume

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157915.main) := by
  intro h
  have h2 := h (ℝ × ℝ) vol (by simp [Module.finrank_prod])
  have hm : normalizedVolume vol Q 0 ∈ volumeValues vol :=
    ⟨Q, 0, Metric.isOpen_ball, convex_ball _ _, Metric.isBounded_ball,
      Metric.mem_ball_self zero_lt_one, rfl⟩
  have hl : 1 ≤ ∫ p in ballOne Q 0, density p ∂vol := h2.1.1 hm
  have hu : (∫ p in ballOne Q 0, density p ∂vol) ≤ hyperbolicReference 2 := by
    have hu' := h2.2.1 hm
    norm_num [Module.finrank_prod] at hu'
    exact hu'
  -- A nonintegrable density would give zero, contradicting the proposed infimum.
  have hi : IntegrableOn density (ballOne Q 0) vol := by
    by_contra hn
    rw [integral_undef hn] at hl
    norm_num at hl
  have hf := hi.mono_set fourSub
  have hw : IntegrableOn density wedge vol :=
    hf.mono_set (subset_union_left.trans subset_union_left)
  have hn : ∀ᵐ p ∂vol.restrict (ballOne Q 0), 0 ≤ density p :=
    Filter.Eventually.of_forall (fun p => inv_nonneg.mpr measureReal_nonneg)
  have hc := setIntegral_mono_set (s := four) hi hn (Filter.Eventually.of_forall fourSub)
  rw [fourInt hf] at hc
  have hs := wedgeBound hw
  have he := enough
  have hr := smallRef
  linarith only [hs, he, hr, hc, hu]
