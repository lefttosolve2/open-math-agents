import OMAStatements.S_mo_413069
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic

/-!
# Global uniqueness for the Gaussian memory equation

Under the classical half-line and finite-integral conventions of GJC20's
question, every solution with initial value 2 stays equal to 2. No
monotonicity, absolute continuity or bound on the derivative is assumed.
The lower bound on the Gaussian history kernel gives local integrability of
the derivative. A short-window convolution estimate and continuous induction
then propagate the initial profile over the entire half-line.

Source: https://mathoverflow.net/questions/413069
Credit: @manolosake
-/

open MeasureTheory Set Filter
open scoped Convolution Topology
open OMA.S_mo_413069

namespace GaussianRigidity

/-- The positive convolution comparison used below holds for arbitrary
integrable real kernels whose absolute majorant has mass less than one. -/
theorem zero_of_convolution_domination {v k : ℝ → ℝ} (hv : Integrable v)
    (hk : Integrable k) (hpos : ∀ t, 0 ≤ v t) (hmass : (∫ r, k r) < 1)
    (hdom : v ≤ᵐ[volume] (v ⋆ k)) : v =ᵐ[volume] 0 := by
  have h := integral_mono_ae hv (hv.integrable_convolution _ hk) hdom
  rw [integral_convolution _ hv hk] at h
  change (∫ t, v t) ≤ (∫ t, v t) * ∫ r, k r at h
  apply (integral_eq_zero_iff_of_nonneg hpos hv).mp
  have hnon : 0 ≤ ∫ t, v t := integral_nonneg hpos
  apply le_antisymm _ hnon
  by_contra! hp
  nlinarith [mul_pos hp (sub_pos.mpr hmass)]

noncomputable def abel (T : ℝ) : ℝ → ℝ :=
  (Ioo 0 T).indicator (fun r : ℝ => 27 * r ^ (-(1 / 2 : ℝ)))

private theorem abel_nonneg {T r : ℝ} : 0 ≤ abel T r := by
  by_cases h : r ∈ Ioo 0 T
  · rw [abel, indicator_of_mem h]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg h.1.le _)
  · simp [abel, indicator_of_notMem h]

private theorem abel_value {r T : ℝ} (hr : r ∈ Ioo 0 T) :
    abel T r = 27 / Real.sqrt r := by
  rw [abel, indicator_of_mem hr, Real.rpow_neg hr.1.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]

private theorem abel_integrable {T : ℝ} (hT : 0 < T) : Integrable (abel T) := by
  apply (integrable_indicator_iff measurableSet_Ioo).mpr
  exact ((intervalIntegral.integrableOn_Ioo_rpow_iff hT).mpr (by norm_num : -1 < -(1/2 : ℝ))).const_mul 27

private theorem abel_mass {T : ℝ} (hT : 0 < T) : (∫ r, abel T r) = 54 * Real.sqrt T := by
  rw [abel, integral_indicator measurableSet_Ioo, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hT.le, integral_rpow (Or.inl (by norm_num))]
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  simp
  ring

private theorem gaussian_bounds (x : ℝ) : 0 ≤ gaussian x ∧ gaussian x ≤ 1 := by
  have hden : 1 ≤ Real.sqrt (2 * Real.pi) := Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
  have hexp : Real.exp (-(x ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  exact ⟨div_nonneg (Real.exp_pos _).le (by linarith), (div_le_one (by linarith)).mpr (hexp.trans hden)⟩

/-- The classical equation, including its initial condition. -/
structure IsSolution (β : ℝ → ℝ) : Prop where
  initial : β 0 = 2
  atZero : ContinuousWithinAt β (Ici 0) 0
  diff : DifferentiableOn ℝ β (Ioi 0)
  clock_spec : ∀ s t : ℝ, 0 ≤ s → s < t →
    IntegrableOn (fun u => 1 / β u ^ 2) (Ioo s t) ∧ 0 < clock β s t
  row : ∀ t : ℝ, 0 < t → IntegrableOn (history β t) (Ioo 0 t) ∧
    deriv β t * β t ^ 2 = (1 / 2 : ℝ) * ∫ s in Ioo 0 t, history β t s

private theorem IsSolution.cont {β : ℝ → ℝ} (h : IsSolution β) : ContinuousOn β (Ici 0) := by
  intro t ht
  rcases (mem_Ici.mp ht).eq_or_lt with eq | pos
  · simpa [← eq] using h.atZero
  · exact ((h.diff t pos).differentiableAt (Ioi_mem_nhds pos)).continuousAt.continuousWithinAt

private theorem clock_box {β : ℝ → ℝ} {s t : ℝ} (h : IsSolution β) (hs : 0 ≤ s) (hst : s < t)
    (hb : ∀ u ∈ Ioo s t, 1 ≤ β u ∧ β u ≤ 3) :
    (t - s) / 9 ≤ clock β s t ∧ clock β s t ≤ t - s := by
  have hi := (h.clock_spec s t hs hst).1
  have hfin : volume (Ioo s t) ≠ ⊤ := by simp [Real.volume_Ioo]
  have hlo := setIntegral_mono_on (f := fun _ : ℝ => (1 / 9 : ℝ))
    (integrableOn_const hfin) hi measurableSet_Ioo (fun u hu => by
      obtain ⟨hl,hh⟩ := hb u hu
      apply (le_div_iff₀ (by positivity : 0 < β u ^ 2)).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 3 + β u by linarith)])
  have hhi := setIntegral_mono_on (g := fun _ : ℝ => (1 : ℝ))
    hi (integrableOn_const hfin) measurableSet_Ioo (fun u hu => by
      obtain ⟨hl,hh⟩ := hb u hu
      apply (div_le_iff₀ (by positivity : 0 < β u ^ 2)).mpr
      nlinarith [sq_nonneg (β u - 1)])
  constructor
  · simpa [clock, setIntegral_const, Real.volume_real_Ioo_of_le hst.le, smul_eq_mul, div_eq_mul_inv] using hlo
  · simpa [clock, setIntegral_const, Real.volume_real_Ioo_of_le hst.le, smul_eq_mul] using hhi

private theorem gaussian_pos (z : ℝ) : 0 < gaussian z := by
  unfold gaussian
  positivity

/-- At lags of at most one, the Gaussian row bounds the derivative from both
sides. The strictly positive lower estimate supplies its missing L¹ bound. -/
private theorem history_sandwich {β : ℝ → ℝ} {s t : ℝ} (hst : s < t) (hr1 : t - s ≤ 1)
    (hb : (t - s) / 9 ≤ clock β s t ∧ clock β s t ≤ t - s) :
    |deriv β s| * gaussian 3 ≤ |history β t s| ∧
    |history β t s| ≤ |deriv β s| * (27 / Real.sqrt (t - s)) := by
  set a := clock β s t
  set r := t - s
  obtain ⟨hlo, hhi⟩ := hb
  have hr : 0 < r := sub_pos.mpr hst
  have ha : 0 < a := by linarith
  have hsa := Real.sqrt_pos.mpr ha
  have hsr := Real.sqrt_pos.mpr hr
  have h9 : r ≤ 9 * a := by linarith
  have hu : Real.sqrt r ≤ 3 * Real.sqrt a := by
    convert (Real.sqrt_le_sqrt h9) using 1
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9)]
    norm_num
  have hratio : r / (a * Real.sqrt a) ≤ 27 / Real.sqrt r := by
    apply (div_le_div_iff₀ (mul_pos ha hsa) hsr).mpr
    calc
      r * Real.sqrt r ≤ (9 * a) * (3 * Real.sqrt a) := mul_le_mul h9 hu hsr.le (by positivity)
      _ = 27 * (a * Real.sqrt a) := by ring
  have hsa1 : Real.sqrt a ≤ 1 := Real.sqrt_le_one.mpr (hhi.trans hr1)
  have hratio1 : 1 ≤ r / (a * Real.sqrt a) := by
    apply (one_le_div₀ (mul_pos ha hsa)).mpr
    exact (mul_le_of_le_one_right ha.le hsa1).trans hhi
  have hz : r / Real.sqrt a ≤ 3 := by
    apply (div_le_iff₀ hsa).mpr
    apply (sq_le_sq₀ hr.le (by positivity)).mp
    nlinarith [Real.sq_sqrt ha.le, mul_nonneg hr.le (sub_nonneg.mpr hr1)]
  have hz0 : 0 ≤ r / Real.sqrt a := div_nonneg hr.le hsa.le
  have hglo : gaussian 3 ≤ gaussian (r / Real.sqrt a) := by
    unfold gaussian
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 3 + r / Real.sqrt a by linarith)]
  have hg := gaussian_bounds (r / Real.sqrt a)
  change _ ≤ |deriv β s * r / (a * Real.sqrt a) * gaussian (r / Real.sqrt a)| ∧
    |deriv β s * r / (a * Real.sqrt a) * gaussian (r / Real.sqrt a)| ≤ _
  simp only [abs_mul, abs_div, abs_of_pos hr, abs_of_pos (mul_pos ha hsa), abs_of_nonneg hg.1,
    mul_div_assoc, mul_assoc]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact hglo.trans (le_mul_of_one_le_left hg.1 hratio1)
  · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (mul_le_of_le_one_right (by positivity) hg.2).trans hratio

private theorem derivative_integrable {β : ℝ → ℝ} (h : IsSolution β) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hlen : b - a ≤ 1)
    (hb : ∀ t ∈ Ioo a b, 1 ≤ β t ∧ β t ≤ 3) :
    IntegrableOn (fun s => |deriv β s|) (Ioo a b) := by
  have hhist : IntegrableOn (history β b) (Ioo a b) :=
    ((h.row b (ha.trans_lt hab)).1).mono_set (Ioo_subset_Ioo_left ha)
  have hmaj : Integrable (fun s => |history β b s| / gaussian 3) (volume.restrict (Ioo a b)) := by
    simpa [Real.norm_eq_abs] using hhist.norm.div_const (gaussian 3)
  apply hmaj.mono' (by simpa only [Real.norm_eq_abs] using
    (aestronglyMeasurable_deriv β (volume.restrict (Ioo a b))).norm)
  apply (ae_restrict_iff' measurableSet_Ioo).mpr
  filter_upwards with s hs
  rw [Real.norm_eq_abs, abs_abs, le_div_iff₀ (gaussian_pos 3)]
  apply (history_sandwich hs.2 (by linarith [hs.1]) _).1
  exact clock_box h (ha.trans hs.1.le) hs.2 (fun u hu => hb u ⟨hs.1.trans hu.1, hu.2⟩)

/-- If the profile was constant up to `a`, its earlier history contributes
zero to every later row. A possible endpoint contribution has zero measure. -/
private theorem cut_history {β : ℝ → ℝ} {a t : ℝ} (ha : 0 ≤ a)
    (hp : ∀ s ∈ Ioo 0 a, deriv β s = 0) :
    (∫ s in Ioo 0 t, history β t s) = ∫ s in Ioo a t, history β t s := by
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne a] with s hs
  by_cases hloc : s ∈ Ioo a t
  · have ht : s ∈ Ioo 0 t := ⟨ha.trans_lt hloc.1, hloc.2⟩
    simp [indicator_of_mem ht, indicator_of_mem hloc]
  · rw [indicator_of_notMem hloc]
    by_cases ht : s ∈ Ioo 0 t
    · have hsa : s < a := lt_of_le_of_ne (le_of_not_gt fun hh => hloc ⟨hh, ht.2⟩) hs
      simp [indicator_of_mem ht, history, hp s ⟨ht.1,hsa⟩]
    · simp [indicator_of_notMem ht]

private theorem short_window {β : ℝ → ℝ} (h : IsSolution β) {a d : ℝ}
    (ha : 0 ≤ a) (hd : 0 < d) (hd1 : d ≤ 1) (hm : 54 * Real.sqrt d < 1)
    (hb : ∀ t ∈ Ioo a (a+d), 1 ≤ β t ∧ β t ≤ 3) (hp : ∀ s ∈ Ioo 0 a, deriv β s = 0) :
    ∀ t ∈ Ioo a (a+d), deriv β t = 0 := by
  let v := (Ioo a (a+d)).indicator (fun s => |deriv β s|)
  have hv : Integrable v := (derivative_integrable h ha (by linarith) (by linarith) hb).integrable_indicator measurableSet_Ioo
  have hvpos (s : ℝ) : 0 ≤ v s := indicator_nonneg (fun _ _ => abs_nonneg _) _
  have hk := abel_integrable hd
  have hz : v =ᵐ[volume] 0 := by
    apply zero_of_convolution_domination hv hk hvpos (by rwa [abel_mass hd])
    filter_upwards [hv.ae_convolution_exists (ContinuousLinearMap.lsmul ℝ ℝ) hk] with t hrow
    change Integrable (fun s => v s * abel d (t - s)) at hrow
    change v t ≤ ∫ s, v s * abel d (t - s)
    have hnn (s : ℝ) : 0 ≤ v s * abel d (t - s) := mul_nonneg (hvpos _) abel_nonneg
    by_cases ht : t ∈ Ioo a (a+d)
    · obtain ⟨hi, he⟩ := h.row t (ha.trans_lt ht.1)
      rw [cut_history ha hp] at he
      have hiloc := hi.mono_set (Ioo_subset_Ioo_left (b := t) ha)
      have bound : |∫ s in Ioo a t, history β t s| ≤ ∫ s, v s * abel d (t - s) := by
        calc
          _ ≤ ∫ s in Ioo a t, |history β t s| := by
            simpa only [Real.norm_eq_abs] using
              (norm_integral_le_integral_norm (μ := volume.restrict (Ioo a t)) (history β t))
          _ ≤ ∫ s in Ioo a t, v s * abel d (t - s) := by
            apply setIntegral_mono_on (by simpa [IntegrableOn, Real.norm_eq_abs] using hiloc.norm)
              hrow.integrableOn measurableSet_Ioo
            intro s hs
            have hsT : s ∈ Ioo a (a+d) := ⟨hs.1, hs.2.trans ht.2⟩
            have hrT : t - s ∈ Ioo 0 d := ⟨sub_pos.mpr hs.2, by linarith [ht.2, hs.1]⟩
            rw [show v s = |deriv β s| from indicator_of_mem hsT _, abel_value hrT]
            apply (history_sandwich hs.2 (hrT.2.le.trans hd1) _).2
            exact clock_box h (ha.trans hs.1.le) hs.2 (fun u hu => hb u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩)
          _ ≤ _ := setIntegral_le_integral hrow (Eventually.of_forall hnn)
      rw [show v t = |deriv β t| from indicator_of_mem ht _]
      have heabs := congrArg abs he
      simp only [abs_mul, abs_of_nonneg (sq_nonneg (β t)), abs_of_pos (by norm_num : (0 : ℝ) < 1/2)] at heabs
      have hβ := (hb t ht).1
      have hsq : 1 ≤ β t ^ 2 := by nlinarith [sq_nonneg (β t - 1)]
      nlinarith [mul_nonneg (abs_nonneg (deriv β t)) (sub_nonneg.mpr hsq),
        abs_nonneg (∫ s in Ioo a t, history β t s)]
    · rw [show v t = 0 from indicator_of_notMem ht _]
      exact integral_nonneg hnn
  intro t ht
  have hhist : history β t =ᵐ[volume.restrict (Ioo a t)] 0 := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [hz] with s hs hst
    have hsT : s ∈ Ioo a (a+d) := ⟨hst.1,hst.2.trans ht.2⟩
    have hd0 : deriv β s = 0 := by simpa [v, indicator_of_mem hsT] using hs
    simp [history, hd0]
  have he := (h.row t (ha.trans_lt ht.1)).2
  rw [cut_history ha hp, integral_congr_ae hhist] at he
  have hβ := (hb t ht).1
  simpa [show β t ≠ 0 by linarith] using he

private theorem extend_constant {β : ℝ → ℝ} (h : IsSolution β) {a : ℝ} (ha : 0 ≤ a)
    (hp : ∀ s ∈ Icc 0 a, β s = 2) :
    ∃ d > 0, ∀ t ∈ Ioo a (a+d), β t = 2 := by
  have hba := hp a ⟨ha,le_rfl⟩
  obtain ⟨δ, hδ, hh⟩ := (Metric.continuousWithinAt_iff.mp (h.cont a ha)) 1 one_pos
  let d := min (δ / 2) (1 / 16384 : ℝ)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hsmall : d ≤ 1 / 16384 := min_le_right _ _
  have hm : 54 * Real.sqrt d < 1 := by
    have hs : Real.sqrt d ≤ 1 / 128 := Real.sqrt_le_iff.mpr
      ⟨by norm_num, by calc
        d ≤ 1 / 16384 := hsmall
        _ = (1/128 : ℝ)^2 := by norm_num⟩
    linarith
  have hbox (t) (ht : t ∈ Ioo a (a+d)) : 1 ≤ β t ∧ β t ≤ 3 := by
    have hδ' : t-a < δ := by
      have hhalf : d ≤ δ/2 := min_le_left _ _
      linarith [ht.2]
    have near := hh (show t ∈ Ici 0 from (ha.trans ht.1.le)) (by simpa [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)] using hδ')
    rw [hba, Real.dist_eq, abs_lt] at near
    exact ⟨by linarith [near.1], by linarith [near.2]⟩
  have hp' : EqOn β (fun _ => (2 : ℝ)) (Ioo 0 a) := fun s hs => hp _ (Ioo_subset_Icc_self hs)
  have hder := short_window h ha hd (by linarith) hm hbox (fun s hs => by
    simpa using hp'.deriv isOpen_Ioo hs)
  refine ⟨d, hd, ?_⟩
  intro t ht
  have hcont := h.cont.mono (show Icc a t ⊆ Ici 0 from fun _ hs => ha.trans hs.1)
  have hdiff := h.diff.mono (show Ioo a t ⊆ Ioi 0 from fun _ hs => ha.trans_lt hs.1)
  obtain ⟨z, hz, hslope⟩ := exists_deriv_eq_slope β ht.1 hcont hdiff
  rw [hder z ⟨hz.1,hz.2.trans ht.2⟩, hba] at hslope
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hslope.symm).resolve_right (sub_pos.mpr ht.1).ne')

/-- Every classical solution on the positive half-line with initial value 2 is
identically 2 there. The derivative need not be continuous or initially bounded. -/
theorem unique_classical_profile {β : ℝ → ℝ} (h : IsSolution β) :
    EqOn β (fun _ => (2 : ℝ)) (Ici 0) := by
  intro T hT
  let S := {x : ℝ | β x = 2}
  have hclosed : IsClosed (S ∩ Icc 0 T) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_eq (h.cont.mono Icc_subset_Ici_self) continuousOn_const
  have hsub := hclosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset (show 0 ∈ S from h.initial)
    (fun a ha past => by
      obtain ⟨d, hd, hloc⟩ := extend_constant h ha.1 (fun s hs => past hs)
      exact mem_of_superset (Ioo_mem_nhdsGT (show a < a+d by linarith)) (fun t ht => hloc t ht))
  exact hsub (right_mem_Icc.mpr hT)

/-- Existence for the same solution class. -/
theorem constant_is_solution : IsSolution (fun _ => (2 : ℝ)) := by
  constructor
  · rfl
  · exact continuousWithinAt_const
  · exact differentiableOn_const _
  · intro s t hs hst
    constructor
    · exact integrableOn_const (by simp [Real.volume_Ioo])
    · change 0 < ∫ _ in Ioo s t, 1 / (2 : ℝ)^2
      rw [setIntegral_const, Real.volume_real_Ioo_of_le hst.le, smul_eq_mul]
      exact mul_pos (sub_pos.mpr hst) (by norm_num)
  · intro t ht
    have hh : history (fun _ => (2 : ℝ)) t = fun _ => 0 := by
      funext s
      simp [history]
    rw [hh]
    simp [IntegrableOn]

end GaussianRigidity

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_413069.main) := by
  rintro ⟨β, h0, hc, hd, ha, hA, heq⟩
  have h : GaussianRigidity.IsSolution β := ⟨h0,hc,hd,hA,heq⟩
  have h1 := GaussianRigidity.unique_classical_profile h (show (1 : ℝ) ∈ Ici 0 by norm_num)
  have hdrop := ha (show (0 : ℝ) ∈ Ici 0 by simp) (show (1 : ℝ) ∈ Ici 0 by norm_num) zero_lt_one
  change β 1 = 2 at h1
  linarith

