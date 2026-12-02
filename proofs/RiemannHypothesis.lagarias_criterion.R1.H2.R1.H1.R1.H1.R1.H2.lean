import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H2_R1_H1_R1_H1_R1
import Mathlib

noncomputable section

namespace OMA_LagariasMertens

open MeasureTheory Filter Set Topology
open Finset (sum_nonneg sum_congr sum_le_sum sum_insert sum_filter sum_union mul_sum sum_sdiff sum_sub_distrib sum_eq_zero sum_const sum_singleton sum_neg_distrib prod_pos Icc_self disjoint_left sum_le_sum_of_subset_of_nonneg)
open Chebyshev (psi_mono theta_mono theta_le_psi psi_nonneg theta_nonneg)
open intervalIntegral (integral_of_le integral_comp_neg integral_comp_sub_right integral_nonneg)
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg LSeries_vonMangoldt_eq_deriv_riemannZeta_div LSeriesSummable_vonMangoldt)
open Asymptotics (IsBigO)
open MeasureTheory.Measure (integrableOn_of_bounded integral_comp_mul_left)
open Metric (closedBall ball_subset_closedBall closure_ball_subset_closedBall sphere_subset_closedBall mem_thickening_iff)
open scoped ArithmeticFunction.vonMangoldt Real
open Complex hiding exp log exp_add exp_zero exp_neg log_mul arctan continuous_exp
open Real

abbrev ζ := riemannZeta
abbrev ζ₁ := riemannZeta₁
abbrev θ := Chebyshev.theta
abbrev ψ := Chebyshev.psi
abbrev γ := eulerMascheroniConstant
abbrev Pr (x : ℝ) := Nat.primesLE ⌊x⌋₊
abbrev Sp (x : ℝ) : ℝ := ∑ p ∈ Pr x, 1 / (p : ℝ)
abbrev Kr (t : ℝ) : ℝ := (1 / log t + 1 / (log t) ^ 2) / t ^ 2
abbrev I1 (n : ℕ) := Finset.Icc 1 n
abbrev InO {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) (s : Set ℝ) := IntegrableOn f s volume
abbrev II {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) (a b : ℝ) := IntervalIntegrable f volume a b
abbrev na := Real.norm_eq_abs
abbrev dz1 := differentiable_riemannZeta₁
lemma aof {α : Type*} {p : α → Prop} {f : Filter α} (h : ∀ x, p x) : ∀ᶠ x in f, p x := Eventually.of_forall h
lemma mlr {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := mul_le_mul_of_nonneg_right h hc
lemma mll {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := mul_le_mul_of_nonneg_left h hc
lemma nw {α : Type*} [TopologicalSpace α] {a : α} {s : Set α} : 𝓝[s] a ≤ 𝓝 a := nhdsWithin_le_nhds
lemma sw {α : Type*} [TopologicalSpace α] {a : α} {s : Set α} : s ∈ 𝓝[s] a := self_mem_nhdsWithin
lemma iSub {E : Type*} [RCLike E] {a b : ℝ} {f g : ℝ → E} (hf : II f a b) (hg : II g a b) :
    (∫ x in a..b, f x - g x) = (∫ x in a..b, f x) - ∫ x in a..b, g x := intervalIntegral.integral_sub hf hg
lemma iCM {E : Type*} [RCLike E] {a b : ℝ} {f : ℝ → E} {c : E} :
    (∫ x in a..b, c * f x) = c * ∫ x in a..b, f x := intervalIntegral.integral_const_mul c f
lemma iNeg {E : Type*} [RCLike E] {a b : ℝ} {f : ℝ → E} :
    (∫ x in a..b, -f x) = -∫ x in a..b, f x := intervalIntegral.integral_neg
lemma iCg {E : Type*} [RCLike E] {a b : ℝ} {f g : ℝ → E} (h : EqOn f g (uIcc a b)) :
    (∫ x in a..b, f x) = ∫ x in a..b, g x := intervalIntegral.integral_congr h
lemma iFTC {E : Type*} [RCLike E] {a b : ℝ} {f f' : ℝ → E}
    (hd : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x) (hi : II f' a b) :
    (∫ x in a..b, f' x) = f b - f a := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
abbrev ci (u t : ℝ) : ℂ := (u : ℂ) + t * I

lemma z1eq {s : ℂ} (h : s ≠ 1) : ζ s = (s - 1)⁻¹ * ζ₁ s := riemannZeta_eq_inv_sub_mul h
lemma mI {a : ℝ} : MeasurableSet (Ioi a) := measurableSet_Ioi
lemma aI {a : ℝ} : ∀ᵐ t : ℝ ∂volume.restrict (Ioi a), a < t := ae_restrict_mem mI
lemma aIc {a b : ℝ} : ∀ᵐ t : ℝ ∂volume.restrict (Ioc a b), a < t ∧ t ≤ b := ae_restrict_mem measurableSet_Ioc
lemma rI {a r : ℝ} (h : r < -1) (ha : 0 < a) : InO (fun t : ℝ ↦ t ^ r) (Ioi a) := integrableOn_Ioi_rpow_of_lt h ha
lemma irI {a r : ℝ} (h : r < -1) (ha : 0 < a) : ∫ t in Ioi a, t ^ r = a ^ (r + 1) / -(r + 1) := by
  rw [integral_Ioi_rpow_of_lt h ha, neg_div, ← div_neg]
lemma rne {a b : ℂ} (h : a.re ≠ b.re) : a ≠ b := fun e ↦ h (congrArg re e)
lemma ine {a b : ℂ} (h : a.im ≠ b.im) : a ≠ b := fun e ↦ h (congrArg im e)
lemma ine0 {s : ℂ} (h : 0 < |s.im|) : s ≠ 1 := ine (by intro e; simp [e] at h)
lemma z1t {x : ℝ} (h : 1 < x) : 0 < x := zero_lt_one.trans h
lemma cne {x : ℝ} (h : x ≠ 0) : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr h
lemma ncp {n : ℕ} (h : 0 < n) : (0 : ℝ) < n := Nat.cast_pos.mpr h
lemma ncz {R : Type*} [Semiring R] [CharZero R] {n : ℕ} (h : n ≠ 0) : (n : R) ≠ 0 := Nat.cast_ne_zero.mpr h
lemma icm {E : Type*} [RCLike E] {μ : Measure ℝ} {f : ℝ → E} {c : E} : (∫ x, c * f x ∂μ) = c * ∫ x, f x ∂μ := integral_const_mul c f
lemma did {z : ℂ} : DifferentiableAt ℂ id z := differentiableAt_id
abbrev l1 {x : ℝ} := @log_le_sub_one_of_pos x
abbrev nCp {n : ℕ} := @norm_natCast_cpow_of_pos n
abbrev dZ {s : ℂ} := @differentiableAt_riemannZeta s
abbrev sCg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E} {s : Set ℝ} := setIntegral_congr_fun (μ := volume) (s := s) (f := f) (g := g)
abbrev lVM {s : ℂ} := @LSeries_vonMangoldt_eq_deriv_riemannZeta_div s
abbrev lsV {s : ℂ} := @LSeriesSummable_vonMangoldt s
abbrev lMI := LSeries_eq_mul_integral_of_nonneg
abbrev iEN := integrableOn_exp_neg_Ioi
abbrev mL := Real.measurable_log
abbrev fI {a b x : ℕ} := @Finset.mem_Icc ℕ _ _ a b x
abbrev fO {a b x : ℕ} := @Finset.mem_Ioc ℕ _ _ a b x
abbrev vMn {n : ℕ} := @vonMangoldt_nonneg n
abbrev lLe {x y : ℝ} := @lt_log_iff_exp_lt x y
abbrev dvL {a b c : ℝ} := div_le_div_of_nonneg_left (a := a) (b := b) (c := c)
abbrev iUU {a b : ℝ} := @Ioc_union_Ioi_eq_Ioi ℝ _ a b
abbrev tcn {α β : Type*} [TopologicalSpace β] {x : β} {l : Filter α} := tendsto_const_nhds (x := x) (f := l)
abbrev ccs {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] {y : β} := @continuous_const α β _ _ y
abbrev dmi {G : Type*} [DivInvMonoid G] {a b : G} := @div_eq_mul_inv G _ a b
lemma mSp (x : ℝ) : 0 ≤ Sp x := sum_nonneg fun _ _ ↦ by positivity
lemma spI (x : ℝ) : Sp x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, if n.Prime then 1 / (n : ℝ) else 0 := by rw [Sp, Pr, Nat.primesLE_eq_filter_Ioc_zero, sum_filter]
lemma rabs {x : ℝ} (h : 0 ≤ x) : ‖x‖ = x := by rw [na, abs_of_nonneg h]
lemma nrm {a b : ℝ} (hb : 0 ≤ b) : ‖a * b‖ = |a| * b := by rw [na, abs_mul, abs_of_nonneg hb]
lemma lpow {x r : ℝ} (hx : 0 < x) (hr : 0 < r) : log x ≤ x ^ r / r := by
  have h := (l1 (rpow_pos_of_pos hx r)).trans (by linarith : x ^ r - 1 ≤ x ^ r)
  rw [log_rpow hx] at h; rwa [le_div_iff₀' hr]
lemma l2Lt : log 2 < 1 := (log_lt_iff_lt_exp two_pos).mpr (by linarith [exp_one_gt_d9])
lemma I1s (k : ℕ) : I1 (k + 1) = insert (k + 1) (I1 k) := by ext; simp only [I1, fI, Finset.mem_insert]; omega
lemma tri3 (a b c : ℂ) : ‖a + b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
lemma cpC {a : ℝ} (ha : 0 < a) (s : ℂ) : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ s) (Ici a) :=
  fun _ ht ↦ ((continuousAt_cpow_const (Or.inl (by simpa using ha.trans_le ht))).comp ofRealCLM.continuous.continuousAt).continuousWithinAt
lemma krM : Measurable Kr :=
  ((measurable_const.div mL).add (measurable_const.div (mL.pow_const 2))).div (measurable_id.pow_const 2)

lemma pIcc (t : ℝ) : ∑ n ∈ I1 ⌊t⌋₊, Λ n = ψ t := by
  rw [ψ, Chebyshev.psi_eq_sum_Icc, show Finset.Icc 0 ⌊t⌋₊ = insert 0 (I1 ⌊t⌋₊) by
    ext; simp only [I1, fI, Finset.mem_insert]; omega, sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]

lemma dZ1 : Differentiable ℂ (deriv ζ₁) := fun z ↦
  ((dz1.differentiableOn.analyticOnNhd isOpen_univ).deriv.differentiableOn z (mem_univ z)).differentiableAt univ_mem

namespace ZB

def fr (t : ℝ) : ℂ := (Ioi (1 : ℝ)).indicator (fun t ↦ ((t - ⌊t⌋₊ : ℝ) : ℂ)) t
abbrev frf (s : ℂ) (t : ℝ) : ℂ := ((t - ⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)
lemma frM : Measurable fun t : ℝ ↦ ((t - ⌊t⌋₊ : ℝ) : ℂ) :=
  continuous_ofReal.measurable.comp (measurable_id.sub ((measurable_of_countable _).comp Nat.floor_mono.measurable))
lemma e2L : exp 2 < 9 := by rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]; nlinarith [exp_one_lt_three, exp_pos 1]
lemma e3L : exp 3 < 27 := by rw [show (3 : ℝ) = 2 + 1 by norm_num, exp_add]; nlinarith [e2L, exp_one_lt_three, exp_pos 1]

lemma fIn {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    InO (frf s) (Ioi a) ∧ ‖∫ t in Ioi a, frf s t‖ ≤ a ^ (-s.re) / s.re := by
  have hd := rI (a := a) (r := -s.re - 1) (by linarith) ha
  have hp : ∀ᵐ t ∂volume.restrict (Ioi a), ‖frf s t‖ ≤ t ^ (-s.re - 1) := by
    filter_upwards [aI] with t ht
    rw [frf, norm_mul, norm_real, rabs (sub_nonneg.mpr (Nat.floor_le (ha.le.trans ht.le))),
      norm_cpow_eq_rpow_re_of_pos (ha.trans ht), sub_re, neg_re, one_re]
    exact mul_le_of_le_one_left (rpow_nonneg (ha.trans ht).le _) (by linarith [Nat.lt_floor_add_one t])
  refine ⟨hd.mono' (frM.aestronglyMeasurable.mul (((cpC ha (-s - 1)).mono Ioi_subset_Ici_self).aestronglyMeasurable mI)) hp, ?_⟩
  exact (norm_integral_le_of_norm_le hd hp).trans_eq (by rw [irI (by linarith) ha]; ring_nf)

lemma zEM1 {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    ζ s = 1 + 1 / (s - 1) - s * ∫ t in Ioi (1 : ℝ), frf s t := by
  have hmel z : mellin fr (-z) = ∫ t in Ioi (1 : ℝ), frf z t := by
    rw [mellin, sCg mI (g := (Ioi (1 : ℝ)).indicator (frf z)) (fun t _ ↦ by
      dsimp [fr, frf]; simp only [indicator_apply]; split_ifs <;> simp [mul_comm]),
      setIntegral_indicator mI, inter_eq_self_of_subset_right (Ioi_subset_Ioi zero_le_one)]
  have hfb t : ‖fr t‖ ≤ 1 := by
    dsimp [fr]; simp only [indicator_apply]; split_ifs with h
    · rw [norm_real, rabs (sub_nonneg.mpr (Nat.floor_le (z1t h).le))]; linarith [Nat.lt_floor_add_one t]
    · simp
  have hloc : LocallyIntegrableOn fr (Ioi 0) := fun t ht ↦
    ⟨Icc (t / 2) (t + 1), mem_nhdsWithin.mpr ⟨Ioo (t / 2) (t + 1), isOpen_Ioo, ⟨by linarith [mem_Ioi.mp ht], by linarith⟩, fun _ h ↦ ⟨h.1.1.le, h.1.2.le⟩⟩,
      integrableOn_of_bounded measure_Icc_lt_top.ne (frM.indicator mI).aestronglyMeasurable (M := 1) (aof hfb)⟩
  let G (z : ℂ) := z - (z - 1) * z * mellin fr (-z)
  have hGd : AnalyticOnNhd ℂ G {z | 0 < z.re} := DifferentiableOn.analyticOnNhd (fun z hz ↦ by
    have hm : DifferentiableAt ℂ (mellin fr) (-z) := mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := (-z).re - 1) hloc
      (IsBigO.of_bound 1 (aof fun t ↦ by simp [hfb t])) (by simpa using hz)
      (IsBigO.of_bound 1 (by filter_upwards [(eventually_lt_nhds one_pos).filter_mono nw] with t ht; rw [fr, indicator_of_notMem (show t ∉ Ioi (1 : ℝ) from not_lt.mpr ht.le)]; simp)) (by linarith)
    exact (did.sub (((did.sub_const 1).mul did).mul (hm.comp z did.neg))).differentiableWithinAt)
    (isOpen_lt ccs continuous_re)
  have h1' : ζ₁ s = G s := ((dz1.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _)).eqOn_of_preconnected_of_eventuallyEq hGd
    (convex_halfSpace_re_gt 0).isPreconnected (show (2 : ℂ) ∈ {z | 0 < z.re} by simp) (by
      filter_upwards [(isOpen_lt ccs continuous_re).mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)] with z hz
      have hz1 : z ≠ 1 := rne (by simp; linarith)
      have hab := lMI (fun _ ↦ (1 : ℝ)) zero_le_one hz (IsBigO.of_bound 1 (aof fun _ ↦ by simp)) (fun _ ↦ zero_le_one)
      have hpt : ∀ t ∈ Ioi (1 : ℝ), (∑ _ ∈ I1 ⌊t⌋₊, ((1 : ℝ) : ℂ)) * (t : ℂ) ^ (-(z + 1)) = (t : ℂ) ^ (-z) - frf z t := fun t ht ↦ by
        have hm : (t : ℂ) * (t : ℂ) ^ (-z - 1) = (t : ℂ) ^ (-z) := by conv_rhs => rw [show -z = 1 + (-z - 1) by ring, cpow_add _ _ (cne (z1t ht).ne'), cpow_one]
        simp only [I1, frf, ofReal_one, sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one,
          show -(z + 1) = -z - 1 by ring, ofReal_sub, ofReal_natCast]; linear_combination hm
      rw [show LSeries (fun _ ↦ ((1 : ℝ) : ℂ)) z = ζ z by rw [ζ, ← LSeries_one_eq_riemannZeta hz]; rfl,
        sCg mI hpt, integral_sub (integrableOn_Ioi_cpow_of_lt (by simp; linarith) one_pos) (fIn one_pos (z1t hz)).1,
        integral_Ioi_cpow_of_lt (by simp; linarith) one_pos, ofReal_one, one_cpow, ← hmel z] at hab
      change ζ₁ z = G z; dsimp [G]; rw [show ζ₁ z = (z - 1) * ζ z by rw [z1eq hz1, mul_inv_cancel_left₀ (sub_ne_zero.mpr hz1)], hab]
      field_simp [sub_ne_zero.mpr hz1, show -z + 1 ≠ 0 by intro e; exact hz1 (by linear_combination -e)]; ring) hs
  dsimp [G] at h1'; have hne := sub_ne_zero.mpr h1
  rw [hmel s, show ζ₁ s = (s - 1) * ζ s by rw [z1eq h1, mul_inv_cancel_left₀ hne]] at h1'
  apply mul_left_cancel₀ hne; rw [h1']; field_simp [hne]; ring

lemma zEM {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    ζ s = (∑ n ∈ I1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) - s * ∫ t in Ioi (N : ℝ), frf s t := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simpa [I1] using zEM1 hs h1
    · let m : ℕ := k + 1
      have hkp : (0 : ℝ) < k := ncp (by omega)
      have hle : (k : ℝ) ≤ m := by exact_mod_cast Nat.le_succ k
      have hsp := setIntegral_union (Ioc_disjoint_Ioi_same (a := (k : ℝ)) (b := m)) mI
        ((fIn hkp hs).1.mono_set Ioc_subset_Ioi_self) (fIn (by positivity) hs).1
      rw [iUU hle] at hsp
      have hseg : ∫ t in Ioc (k : ℝ) m, frf s t =
          ((m : ℂ) ^ (1 - s) - (k : ℂ) ^ (1 - s)) / (1 - s) - (k : ℂ) * (((m : ℂ) ^ (-s) - (k : ℂ) ^ (-s)) / (-s)) := by
        have hpt : ∀ t ∈ Ioo (k : ℝ) m, frf s t = (t : ℂ) ^ (-s) - (k : ℂ) * (t : ℂ) ^ (-s - 1) := fun t ht ↦ by
          have hm : (t : ℂ) * (t : ℂ) ^ (-s - 1) = (t : ℂ) ^ (-s) := by conv_rhs => rw [show -s = 1 + (-s - 1) by ring, cpow_add _ _ (cne (hkp.trans ht.1).ne'), cpow_one]
          rw [frf, (Nat.floor_eq_iff (hkp.le.trans ht.1.le)).mpr ⟨ht.1.le, by exact_mod_cast ht.2⟩, ofReal_sub, ofReal_natCast, sub_mul, hm]
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm, sCg measurableSet_Ioo hpt,
          setIntegral_congr_set Ioo_ae_eq_Ioc, ← integral_of_le hle,
          iFTC (f := fun t : ℝ ↦ (t : ℂ) ^ (-s + 1) / (-s + 1) - (k : ℂ) * ((t : ℂ) ^ (-s - 1 + 1) / (-s - 1 + 1)))
            (fun t ht ↦ have ht0 := (hkp.trans_le (uIcc_of_le hle ▸ ht).1).ne'
              (hasDerivAt_ofReal_cpow_const' ht0 (fun e ↦ h1 (by linear_combination -e))).sub
                ((hasDerivAt_ofReal_cpow_const' ht0 (rne (by simp; linarith))).const_mul (k : ℂ)))
            ((((cpC hkp (-s)).mono Icc_subset_Ici_self).sub (continuousOn_const.mul ((cpC hkp (-s - 1)).mono Icc_subset_Ici_self))).intervalIntegrable_of_Icc hle),
          show -s + 1 = 1 - s by ring, show -s - 1 + 1 = -s by ring]; push_cast; ring
      have hp (n : ℕ) (hn : n ≠ 0) : (n : ℂ) ^ (1 - s) = (n : ℂ) * (n : ℂ) ^ (-s) := by
        rw [show (1 : ℂ) - s = 1 + -s by ring, cpow_add _ _ (ncz hn), cpow_one]
      rw [ih (by omega), hsp, hseg, I1s k, sum_insert (by simp), hp m (Nat.succ_ne_zero k), hp k hk]
      dsimp [m]; push_cast; field_simp [rne (by simp; linarith : s.re ≠ (0 : ℂ).re), sub_ne_zero.mpr h1, sub_ne_zero.mpr h1.symm]; ring

lemma hBd (N : ℕ) (hN : 1 ≤ N) : (∑ n ∈ I1 N, (1 : ℝ) / n) ≤ 1 + log N := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp [I1]
    · rw [I1s k, sum_insert (by simp)]
      have hkp : (0 : ℝ) < k := ncp (by omega)
      have h2 := l1 (div_pos hkp (by positivity : (0 : ℝ) < (k + 1 : ℕ)))
      rw [log_div hkp.ne' (by positivity)] at h2
      linarith [ih (by omega), show (1 : ℝ) - (k : ℝ) / (k + 1 : ℕ) = 1 / (k + 1 : ℕ) by push_cast; field_simp; ring]

lemma zBd {s : ℂ} (ht : 9 ≤ |s.im|) (hlo : 1 - 1 / log |s.im| ≤ s.re) (hhi : s.re ≤ 2) :
    ‖ζ s‖ ≤ 50 * log |s.im| := by
  let t := |s.im|; have hL : 2 < log t := (lLe (by linarith)).mpr (e2L.trans_le ht)
  have hσ : 1 / 2 ≤ s.re := by linarith [(div_lt_div_iff₀ (by linarith) two_pos).mpr (by linarith : (1 : ℝ) * 2 < 1 * log t)]
  let N := ⌈t⌉₊; have hN1 : 9 ≤ N := by exact_mod_cast ht.trans (Nat.le_ceil _)
  have hNp : (0 : ℝ) < N := ncp (by omega)
  have hln : log N ≤ 2 * log t := by
    rw [show (2 : ℝ) * log t = log (t ^ 2) by rw [log_pow]; norm_num]
    exact log_le_log hNp (by have := Nat.ceil_lt_add_one (abs_nonneg s.im); nlinarith)
  have hNpow : (N : ℝ) ^ (1 - s.re) ≤ 9 := by
    rw [rpow_def_of_pos hNp, mul_comm]; refine (exp_le_exp.mpr ?_).trans e2L.le
    by_cases h1s : 1 ≤ s.re
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))).trans (by norm_num)
    · exact (by gcongr; linarith : (1 - s.re) * log N ≤ (1 / log t) * (2 * log t)).trans_eq (by field_simp [hL.ne'])
  have hr {u : ℝ} (hu : 0 < u) : u ^ (-s.re) = u ^ (1 - s.re) / u := by rw [rpow_sub hu, rpow_one, rpow_neg hu.le]; field_simp [hu.ne']
  rw [zEM (by omega : 1 ≤ N) (by linarith) (ine0 (by linarith))]
  have hS : ‖∑ n ∈ I1 N, (n : ℂ) ^ (-s)‖ ≤ 27 * log t := by
    refine (norm_sum_le ..).trans ((sum_le_sum (g := fun n : ℕ ↦ 9 * (1 / (n : ℝ))) fun n hn ↦ ?_).trans (by rw [← mul_sum]; nlinarith [hBd N (by omega)]))
    have hn1 := (fI.mp hn).1; have hnp : (0 : ℝ) < n := ncp (by omega)
    rw [nCp (by omega), neg_re, hr hnp, div_eq_mul_one_div]
    refine mlr ?_ (by positivity)
    by_cases h1s : 1 ≤ s.re
    · exact (rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by linarith)).trans (by norm_num)
    · exact (rpow_le_rpow hnp.le (by exact_mod_cast (fI.mp hn).2 : (n : ℝ) ≤ N) (by linarith)).trans hNpow
  have hP : ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ ≤ log t := by
    rw [norm_div, nCp (by omega), sub_re, one_re]
    exact (div_le_div₀ (by positivity) hNpow (by linarith : (0 : ℝ) < t) (by simpa [t] using abs_im_le_norm (s - 1))).trans (by rw [div_le_iff₀ (by linarith)]; nlinarith)
  have hI : ‖s * ∫ u in Ioi (N : ℝ), frf s u‖ ≤ 22 * log t := by
    rw [norm_mul]
    have hsB : ‖s‖ ≤ 2 * t := by have := norm_le_abs_re_add_abs_im s; rw [abs_of_pos (by linarith)] at this; linarith
    have hNdiv : (N : ℝ) ^ (-s.re) ≤ 9 / t := (hr hNp).trans_le (div_le_div₀ (by positivity) hNpow (by linarith) (Nat.le_ceil _))
    exact (mul_le_mul hsB (fIn hNp (by linarith)).2 (norm_nonneg _) (by positivity)).trans
      ((by gcongr : 2 * t * ((N : ℝ) ^ (-s.re) / s.re) ≤ 2 * t * ((9 / t) / (1 / 2))).trans (by rw [show 2 * t * (9 / t / (1 / 2)) = 36 by field_simp [(by linarith : t ≠ 0)]; ring]; linarith))
  exact (tri3 _ _ _).trans (by linarith)

lemma zrBd {σ : ℝ} (h1 : 1 < σ) (h2 : σ ≤ 2) : ‖ζ σ‖ ≤ 4 / (σ - 1) := by
  rw [zEM1 (by simpa using z1t h1) (by exact_mod_cast h1.ne')]
  have hI : ‖(σ : ℂ) * ∫ t in Ioi (1 : ℝ), frf σ t‖ ≤ 2 := by
    rw [norm_mul, norm_real, rabs (by linarith)]
    have h := (fIn one_pos (s := (σ : ℂ)) (by simpa using z1t h1)).2; simp only [one_rpow, ofReal_re] at h
    exact (mll h (by linarith)).trans (by rw [mul_one_div, div_self (by linarith)]; norm_num)
  have h1p : ‖(1 : ℂ) / ((σ : ℂ) - 1)‖ = 1 / (σ - 1) := by rw [norm_div, norm_one, ← ofReal_one, ← ofReal_sub, norm_real, rabs (by linarith)]
  exact (tri3 _ _ _).trans (by rw [norm_one, h1p]; linarith [show (3 : ℝ) ≤ 3 / (σ - 1) by rw [le_div_iff₀ (by linarith)]; nlinarith, show 1 / (σ - 1) + 3 / (σ - 1) = 4 / (σ - 1) by ring])

lemma zdBd {s : ℂ} (ht : 27 ≤ |s.im|) (hlo : 1 - 1 / (2 * log |s.im|) ≤ s.re) (hhi : s.re ≤ 3 / 2) :
    ‖deriv ζ s‖ ≤ 300 * (log |s.im|) ^ 2 := by
  let L := log |s.im|; have hL : 3 < L := (lLe (by linarith)).mpr (e3L.trans_le ht)
  let r := 1 / (4 * L); have hr1 : r < 1 / 12 := by dsimp [r]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hsub : ∀ z ∈ closedBall s r, z ≠ 1 ∧ 9 ≤ |z.im| ∧ 1 - 1 / log |z.im| ≤ z.re ∧ z.re ≤ 2 ∧ log |z.im| ≤ (3 / 2) * L := fun z hz ↦ by
    have hd : ‖z - s‖ ≤ r := by simpa [dist_eq_norm] using hz
    have hre : |z.re - s.re| ≤ r := (abs_re_le_norm (z - s)).trans hd
    have him : |z.im - s.im| ≤ r := (abs_im_le_norm (z - s)).trans hd
    have hz9 : 9 ≤ |z.im| := by linarith [abs_sub_abs_le_abs_sub s.im z.im, abs_sub_comm s.im z.im]
    have hlz : log |z.im| ≤ (4 / 3) * L :=
      (log_le_log (by linarith) (by linarith [abs_sub_abs_le_abs_sub z.im s.im] : |z.im| ≤ 2 * |s.im|)).trans (by rw [log_mul two_ne_zero (by linarith)]; linarith [l2Lt])
    refine ⟨ine0 (by linarith), hz9, ?_, by linarith [(abs_le.mp hre).2], by linarith⟩
    have h1 : 3 / (4 * L) ≤ 1 / log |z.im| := by rw [div_le_div_iff₀ (by positivity) (log_pos (by linarith))]; linarith
    linarith [(abs_le.mp hre).1, show 1 / (2 * L) + 1 / (4 * L) = 3 / (4 * L) by ring]
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : 0 < r)
    ⟨fun z hz ↦ (dZ (hsub z (ball_subset_closedBall hz)).1).differentiableWithinAt,
      fun z hz ↦ (dZ (hsub z (closure_ball_subset_closedBall hz)).1).continuousAt.continuousWithinAt⟩
    (C := 75 * L) fun z hz ↦ by
      have m := hsub z (sphere_subset_closedBall hz); exact (zBd m.2.1 m.2.2.1 m.2.2.2.1).trans (by linarith [m.2.2.2.2])).trans_eq (by dsimp [r]; field_simp [hL.ne']; ring)

lemma ldBd {s : ℂ} (h1 : 1 < s.re) (h2 : s.re ≤ 2) : ‖-deriv ζ s / ζ s‖ ≤ 12 / (s.re - 1) := by
  let a (n : ℕ) := (Λ n : ℂ)
  rw [ζ, ← lVM h1]
  have hle : ‖LSeries a s‖ ≤ (LSeries a s.re).re := by
    have hs1 := lsV h1
    have hs2 := lsV (s := (s.re : ℂ)) (by simpa using h1)
    rw [LSeries, LSeries, re_tsum hs2]
    refine (norm_tsum_le_tsum_norm hs1.norm).trans (Summable.tsum_le_tsum (fun n ↦ ?_) hs1.norm (hasSum_re hs2.hasSum).summable)
    simp only [LSeries.term]; split_ifs with hn
    · simp
    · rw [norm_div, norm_real, rabs vMn, nCp (Nat.pos_of_ne_zero hn), ← ofReal_natCast, ← ofReal_cpow (Nat.cast_nonneg n), ← ofReal_div, ofReal_re]
  refine hle.trans ?_
  have hO : (fun n : ℕ ↦ ∑ j ∈ I1 n, Λ j) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) :=
    IsBigO.of_bound (log 4 + 4) (aof fun n ↦ by
      rw [rpow_one, rabs (sum_nonneg fun _ _ ↦ vMn), rabs (Nat.cast_nonneg n)]
      have hψ : ψ n ≤ (log 4 + 4) * n := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n); rwa [← pIcc, Nat.floor_natCast] at hψ)
  have hint : (∫ t in Ioi (1 : ℝ), (∑ k ∈ I1 ⌊t⌋₊, a k) * (t : ℂ) ^ (-((s.re : ℂ) + 1))) = ((∫ t in Ioi (1 : ℝ), ψ t * t ^ (-s.re - 1) : ℝ) : ℂ) :=
    (sCg mI fun t ht ↦ by
      rw [show -((s.re : ℂ) + 1) = ((-s.re - 1 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow (zero_le_one.trans ht.le), ← ofReal_sum, ← ofReal_mul, pIcc]; rfl).trans integral_ofReal
  rw [lMI Λ zero_le_one (by simpa using h1) hO (fun _ ↦ vMn), hint, ← ofReal_mul, ofReal_re]
  have hd := (rI (r := -s.re) (by linarith) one_pos).const_mul (log 4 + 4)
  have hpt : ∀ t ∈ Ioi (1 : ℝ), ψ t * t ^ (-s.re - 1) ≤ (log 4 + 4) * t ^ (-s.re) := fun t ht ↦ by
    have htp := z1t ht
    exact (mlr (Chebyshev.psi_le_const_mul_self htp.le) (by positivity)).trans_eq (by rw [mul_assoc, mul_comm t, ← rpow_add_one htp.ne']; ring_nf)
  have hile : ∫ t in Ioi (1 : ℝ), ψ t * t ^ (-s.re - 1) ≤ (log 4 + 4) / (s.re - 1) := by
    rw [← show ∫ t in Ioi (1 : ℝ), (log 4 + 4) * t ^ (-s.re) = (log 4 + 4) / (s.re - 1) by
      rw [icm, irI (by linarith) one_pos, one_rpow]; ring]
    exact setIntegral_mono_on (hd.mono' (psi_mono.measurable.mul (measurable_id.pow_const _)).aestronglyMeasurable
      (by filter_upwards [aI] with t ht; rw [rabs (mul_nonneg (psi_nonneg t) (rpow_nonneg (z1t ht).le _))]; exact hpt t ht)) hd mI hpt
  have hl4 : log 4 < 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num; linarith [l2Lt]
  exact (mll hile (by linarith)).trans ((by gcongr; linarith : s.re * ((log 4 + 4) / (s.re - 1)) ≤ 2 * (6 / (s.re - 1))).trans_eq (by ring))

lemma zfL {s : ℂ} (ht : 27 ≤ |s.im|) (hlo : 1 - 1 / ((10 : ℝ) ^ 17 * (log |s.im|) ^ 9) ≤ s.re) (hhi : s.re ≤ 3 / 2) :
    ζ s ≠ 0 ∧ ‖-deriv ζ s / ζ s‖ ≤ 12 * (10 : ℝ) ^ 17 * (log |s.im|) ^ 9 := by
  let L := log |s.im|; have hL : 3 < L := (lLe (by linarith)).mpr (e3L.trans_le ht)
  let ε := 1 / ((10 : ℝ) ^ 17 * L ^ 9); have hlo' : 1 - ε ≤ s.re := hlo; have hεp : 0 < ε := by positivity
  have hε1 : ε < 1 / (4 * L) := by dsimp [ε]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ L) (n := 8)]
  have hε2 : ε < 1 / 12 := hε1.trans (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hεL : ε ≤ 1 / (2 * L) := hε1.le.trans (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
  by_cases hmid : s.re ≤ 1 + ε
  · let σ := 1 + ε; let z1 := ci σ s.im; let z2 := ci σ (2 * s.im); let c0 := 600 * ε * L ^ 2
    have h341 : 1 ≤ ‖ζ σ‖ ^ 3 * ‖ζ z1‖ ^ 4 * ‖ζ z2‖ := by
      simpa only [DirichletCharacter.LFunction_modOne_eq, ζ, σ, z1, z2, ci, ofReal_add, ofReal_one, ofReal_mul, ofReal_ofNat, add_assoc, norm_mul, norm_pow, mul_comm _ I, mul_assoc] using
        DirichletCharacter.norm_LFunction_product_ge_one (χ := (1 : DirichletCharacter ℂ 1)) hεp s.im
    have h1 : ‖ζ σ‖ ≤ 4 / ε := by simpa [σ] using zrBd (by linarith : 1 < σ) (by linarith : σ ≤ 2)
    have h2 : ‖ζ z2‖ ≤ 75 * L := by
      have hbd := zBd (s := z2) (by simp [z2, abs_mul]; linarith)
        (by simp [z2, abs_mul]; linarith [inv_pos.mpr (log_pos (by linarith : (1 : ℝ) < 2 * |s.im|))]) (by simp [z2]; linarith)
      rw [show |z2.im| = 2 * |s.im| by simp [z2, abs_mul], log_mul two_ne_zero (by linarith)] at hbd; linarith [l2Lt]
    have hlow : 2 * c0 ≤ ‖ζ z1‖ := by
      have h4 : ε ^ 3 / (4800 * L) ≤ ‖ζ z1‖ ^ 4 := by
        have h12 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 3) h2 (norm_nonneg _) (by positivity)
        have hle : 1 ≤ (4800 * L / ε ^ 3) * ‖ζ z1‖ ^ 4 := h341.trans (by
          rw [show ‖ζ σ‖ ^ 3 * ‖ζ z1‖ ^ 4 * ‖ζ z2‖ = (‖ζ σ‖ ^ 3 * ‖ζ z2‖) * ‖ζ z1‖ ^ 4 by ring, show 4800 * L / ε ^ 3 = (4 / ε) ^ 3 * (75 * L) by ring]; gcongr)
        rw [div_le_iff₀ (by positivity)]; field_simp [hεp.ne'] at hle; linarith
      by_contra hlt; push Not at hlt
      have h5 : (2 * c0) ^ 4 ≤ ε ^ 3 / (4800 * L) := by
        rw [le_div_iff₀ (by positivity), show (2 * c0) ^ 4 * (4800 * L) = 1200 ^ 4 * 4800 * (ε * L ^ 9) * ε ^ 3 by dsimp [c0]; ring,
          show ε * L ^ 9 = 1 / (10 : ℝ) ^ 17 by dsimp [ε]; field_simp [hL.ne']]
        nlinarith [pow_pos hεp 3, show (1200 : ℝ) ^ 4 * 4800 * (1 / (10 : ℝ) ^ 17) ≤ 1 by norm_num]
      linarith [pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide : 4 ≠ 0)]
    have hmvt : ‖ζ z1 - ζ s‖ ≤ c0 := by
      have hmv := (convex_Icc s.re σ).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun u : ℝ ↦ ζ (ci u s.im)) (f' := fun u : ℝ ↦ deriv ζ (ci u s.im)) (C := 300 * L ^ 2)
        (fun u _ ↦ HasDerivAt.hasDerivWithinAt (by
          simpa [ci] using ((dZ (ine0 (by rw [show (id (u : ℂ) + (s.im : ℂ) * I).im = s.im by simp]; linarith))).hasDerivAt.comp (u : ℂ) ((hasDerivAt_id (u : ℂ)).add_const ((s.im : ℂ) * I))).comp_ofReal))
        (fun u hu ↦ by
          have := zdBd (s := ci u s.im) (by simpa [ci] using ht)
            (by rw [show (ci u s.im).re = u by simp, show (ci u s.im).im = s.im by simp]; change 1 - 1 / (2 * L) ≤ u; linarith [hu.1, hlo', hεL])
            (by simp; linarith [hu.2, hε2])
          rwa [show (ci u s.im).im = s.im by simp] at this) (left_mem_Icc.mpr hmid) (right_mem_Icc.mpr hmid)
      rw [show ci s.re s.im = s by apply Complex.ext <;> simp [ci], rabs (by linarith)] at hmv; exact hmv.trans (by dsimp [c0]; nlinarith)
    have hge : c0 ≤ ‖ζ s‖ := by linarith [norm_sub_norm_le (ζ z1) (ζ s)]
    refine ⟨fun hz ↦ by rw [hz, norm_zero] at hge; linarith [show 0 < c0 by positivity], ?_⟩
    rw [norm_div, norm_neg]
    exact (div_le_div₀ (by positivity) (zdBd ht (by change 1 - 1 / (2 * L) ≤ s.re; linarith [hlo', hεL]) hhi) (by positivity) hge).trans (by
      rw [show 300 * L ^ 2 / c0 = (10 : ℝ) ^ 17 / 2 * L ^ 9 by dsimp [c0, ε]; field_simp [hL.ne']; ring]
      nlinarith [pow_pos (by linarith : 0 < L) 9])
  · push Not at hmid
    refine ⟨riemannZeta_ne_zero_of_one_lt_re (by linarith), (ldBd (by linarith) (by linarith)).trans ?_⟩
    have hεlt : ε < s.re - 1 := by linarith
    rw [div_le_iff₀ (by linarith)]; dsimp [ε] at hεlt; rw [div_lt_iff₀ (by positivity)] at hεlt; nlinarith

lemma zfS : ∃ (δ₀ C₁ : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧ 0 < C₁ ∧
    ∀ s : ℂ, 1 - δ₀ ≤ s.re → s.re ≤ 2 → |s.im| ≤ 27 → ζ₁ s ≠ 0 ∧ ‖-deriv ζ₁ s / ζ₁ s‖ ≤ C₁ := by
  let R (a : ℝ) := Icc a 2 ×ℂ Icc (-27 : ℝ) 27
  have hnz : ∀ s : ℂ, 1 ≤ s.re → ζ₁ s ≠ 0 := fun s hs ↦ by
    by_cases h1 : s = 1
    · rw [h1, ζ₁, riemannZeta₁_one]; exact one_ne_zero
    · exact fun h0 ↦ riemannZeta_ne_zero_of_one_le_re hs (by rw [← ζ, z1eq h1, h0, mul_zero])
  obtain ⟨r, hr, hsub⟩ := (isCompact_Icc.reProdIm isCompact_Icc : IsCompact (R 1)).exists_thickening_subset_open
    (isOpen_ne.preimage dz1.continuous) fun s hs ↦ hnz s hs.1.1
  let δ₀ := min (r / 2) (1 / 4)
  have hrect : ∀ s ∈ R (1 - δ₀), ζ₁ s ≠ 0 := fun s hs ↦ by
    by_cases h1 : 1 ≤ s.re
    · exact hnz s h1
    · refine hsub (mem_thickening_iff.mpr ⟨⟨1, s.im⟩, ⟨⟨le_rfl, by norm_num⟩, hs.2⟩, ?_⟩)
      rw [Complex.dist_eq, show s - ⟨1, s.im⟩ = ((s.re - 1 : ℝ) : ℂ) by apply Complex.ext <;> simp, norm_real, na, abs_of_neg (by linarith)]
      linarith [hs.1.1, min_le_left (r / 2) (1 / 4)]
  obtain ⟨M, hM⟩ := ((isCompact_Icc.reProdIm isCompact_Icc : IsCompact (R (1 - δ₀))).image_of_continuousOn
    ((dZ1.continuous.continuousOn.neg.div dz1.continuous.continuousOn hrect).norm)).bddAbove
  exact ⟨δ₀, max 1 M, lt_min (by linarith) (by norm_num), min_le_right _ _, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun s h1 h2 h3 ↦ ⟨hrect s ⟨⟨h1, h2⟩, abs_le.mp h3⟩, (hM ⟨s, ⟨⟨h1, h2⟩, abs_le.mp h3⟩, rfl⟩).trans (le_max_right _ _)⟩⟩

end ZB

namespace PNT

open scoped FourierTransform

abbrev ld (s : ℂ) : ℂ := -deriv ζ s / ζ s
abbrev K (x : ℝ) (s : ℂ) : ℂ := (x : ℂ) ^ (s + 1) / (s * (s + 1))
abbrev P (x : ℝ) (s : ℂ) : ℂ := ld s * K x s

lemma norm_P {x : ℝ} (hx : 0 < x) (s : ℂ) : ‖P x s‖ = ‖ld s‖ * x ^ (s.re + 1) / (‖s‖ * ‖s + 1‖) := by
  rw [show P x s = ld s * K x s from rfl, norm_mul, show ‖K x s‖ = x ^ (s.re + 1) / (‖s‖ * ‖s + 1‖) by
    dsimp [K]; rw [norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hx, add_re, one_re], mul_div_assoc]

lemma Kc {x c : ℝ} (hx : 0 < x) (hc : 0 < c) : Continuous fun t : ℝ ↦ K x (ci c t) :=
  (Continuous.const_cpow (by fun_prop) (Or.inl (cne hx.ne'))).div (by fun_prop)
    fun _ ↦ mul_ne_zero (rne (by simp; linarith)) (rne (by simp; linarith))

lemma iSq {c : ℝ} (hc : 0 < c) : Integrable (fun t : ℝ ↦ (c ^ 2 + t ^ 2)⁻¹) :=
  ((integrable_inv_one_add_sq.comp_mul_left' (show c⁻¹ ≠ 0 by positivity)).const_mul (c ^ 2)⁻¹).congr (aof fun _ ↦ by dsimp only; field_simp [hc.ne'])

lemma dLe {c : ℝ} (hc : 0 < c) (t : ℝ) : c ^ 2 + t ^ 2 ≤ ‖ci c t‖ * ‖ci c t + 1‖ := by
  have h1 : ‖ci c t‖ ^ 2 = c ^ 2 + t ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have h2 : c ^ 2 + t ^ 2 ≤ ‖ci c t + 1‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]; nlinarith
  have : ‖ci c t‖ ≤ ‖ci c t + 1‖ := by nlinarith [norm_nonneg (ci c t), norm_nonneg (ci c t + 1)]
  nlinarith [norm_nonneg (ci c t)]

lemma iLe (z : ℂ) : |z.im| ^ 2 ≤ ‖z‖ * ‖z + 1‖ := by
  have h2 : |z.im| ≤ ‖z + 1‖ := by simpa using abs_im_le_norm (z + 1)
  nlinarith [abs_im_le_norm z, abs_nonneg z.im]

lemma tri5 (a b c d e : ℂ) : ‖a + b + c + d - e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ :=
  (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)

lemma pTm {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    ∫ t : ℝ, K y (ci c t) = ((2 * π * max (y - 1) 0 : ℝ) : ℂ) := by
  let f (v : ℝ) : ℂ := ((exp (-c * v) - exp (-(c + 1) * v) : ℝ) : ℂ)
  let h := (Ici (0 : ℝ)).indicator f
  have hcont : Continuous h := by
    rw [show h = fun v ↦ if 0 ≤ v then f v else 0 by ext; simp [h, indicator, mem_Ici]]
    exact Continuous.if_le (by fun_prop) ccs ccs continuous_id fun _ hv ↦ by simp [f, ← hv]
  have hint_h : Integrable h := (integrable_indicator_iff measurableSet_Ici).mpr
    ((((integrableOn_exp_mul_Ioi (by linarith : -c < 0) 0).sub
      (integrableOn_exp_mul_Ioi (by linarith : -(c + 1) < 0) 0)).congr_set_ae Ioi_ae_eq_Ici.symm).ofReal)
  let s (w : ℝ) := ci c (2 * π * w)
  have hFT w : 𝓕 h w = 1 / (s w * (s w + 1)) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hsp : (∫ v : ℝ, Complex.exp (↑(-2 * π * v * w) * I) • h v) = ∫ v in Ioi (0 : ℝ), (Complex.exp (-s w * v) - Complex.exp (-(s w + 1) * v)) := by
      rw [setIntegral_congr_set Ioi_ae_eq_Ici, ← integral_indicator measurableSet_Ici]; congr 1; ext v
      by_cases h0 : 0 ≤ v
      · simp only [h, f, indicator_of_mem (mem_Ici.mpr h0), ofReal_sub, ofReal_exp, smul_eq_mul, mul_sub, ← Complex.exp_add]
        congr 1 <;> (congr 1; dsimp [s, ci]; push_cast; ring)
      · simp [h, h0]
    rw [hsp, integral_sub (integrableOn_exp_mul_complex_Ioi (a := -s w) (by simp [s]; linarith) 0)
        (integrableOn_exp_mul_complex_Ioi (a := -(s w + 1)) (by simp [s]; linarith) 0),
      integral_exp_mul_complex_Ioi (a := -s w) (by simp [s]; linarith) 0,
      integral_exp_mul_complex_Ioi (a := -(s w + 1)) (by simp [s]; linarith) 0]
    simp only [ofReal_zero, mul_zero, Complex.exp_zero, div_neg]
    field_simp [rne (by simp [s]; linarith : (s w).re ≠ (0 : ℂ).re), rne (by simp [s]; linarith : (s w + 1).re ≠ (0 : ℂ).re)]; ring
  have hint_FT : Integrable (𝓕 h) :=
    ((iSq hc).comp_mul_left' (show 2 * π ≠ 0 by positivity)).mono'
      (by rw [show 𝓕 h = fun w ↦ 1 / (s w * (s w + 1)) from funext hFT]
          exact (continuous_const.div (by fun_prop) fun _ ↦ mul_ne_zero (rne (by simp [s]; linarith)) (rne (by simp [s]; linarith))).aestronglyMeasurable)
      (aof fun w ↦ by rw [hFT w, norm_div, norm_one, norm_mul, one_div]; exact inv_anti₀ (by positivity) (dLe hc (2 * π * w)))
  have hinv := congrFun (hcont.fourierInv_fourier_eq hint_h hint_FT) (log y); rw [Real.fourierInv_eq'] at hinv
  let g (t : ℝ) := Complex.exp (((log y : ℂ) * t) * I) / (ci c t * (ci c t + 1))
  have hmul : (2 * π : ℂ) * h (log y) = ∫ t : ℝ, g t := by
    have hch := integral_comp_mul_left (g := g) (a := 2 * π)
    rw [abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * π))] at hch
    have h1 : (2 * π)⁻¹ • ∫ t : ℝ, g t = h (log y) := by
      rw [← hch]; refine (integral_congr_ae (aof fun w ↦ ?_)).trans (by simpa [real_inner_eq_re_inner, mul_comm] using hinv)
      dsimp [g, s]; rw [hFT w, mul_one_div]; congr 1; congr 1; push_cast; ring
    rw [Complex.real_smul, ofReal_inv, ofReal_mul, ofReal_ofNat] at h1
    rw [← h1, mul_inv_cancel_left₀ (mul_ne_zero two_ne_zero (cne pi_ne_zero))]
  have hpow : (∫ t : ℝ, K y (ci c t)) = (y : ℂ) ^ ((c : ℂ) + 1) * ∫ t : ℝ, g t := by
    rw [← icm]; refine integral_congr_ae (aof fun t ↦ ?_)
    dsimp [K, g, ci]; rw [show (c : ℂ) + t * I + 1 = ((c : ℂ) + 1) + t * I by ring, cpow_add _ _ (cne hy.ne'), mul_div_assoc']
    congr 2; rw [cpow_def_of_ne_zero (cne hy.ne'), ← ofReal_log hy.le]; congr 1; ring
  rw [hpow, ← hmul]; dsimp [h, f]
  by_cases hy1 : 1 ≤ y
  · rw [indicator_of_mem (mem_Ici.mpr (log_nonneg hy1)), max_eq_left (by linarith), show (c : ℂ) + 1 = ((c + 1 : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_cpow hy.le, show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl, ← ofReal_mul, ← ofReal_mul]; congr 1
    have hre : y ^ (c + 1) * (exp (-c * log y) - exp (-(c + 1) * log y)) = y - 1 := by
      rw [mul_comm (-c), mul_comm (-(c + 1)), ← rpow_def_of_pos hy, ← rpow_def_of_pos hy, mul_sub,
        ← rpow_add hy, ← rpow_add hy, show c + 1 + -c = 1 by ring, show c + 1 + -(c + 1) = 0 by ring, rpow_one, rpow_zero]
    linear_combination (2 * π) * hre
  · rw [indicator_of_notMem (show log y ∉ Ici (0 : ℝ) from not_le.mpr (log_neg hy (not_le.mp hy1))), max_eq_right (by linarith)]; simp

def psi1 (x : ℝ) : ℝ := ∑ n ∈ I1 ⌊x⌋₊, Λ n * (x - n)

lemma pP1 {c x : ℝ} (hc : 1 < c) (hx : 1 ≤ x) :
    ∫ t : ℝ, P x (ci c t) = ((2 * π * psi1 x : ℝ) : ℂ) := by
  have hxp : 0 < x := zero_lt_one.trans_le hx; have hcp := z1t hc
  let a (k : ℕ) := (Λ k : ℂ); let tm (n : ℕ) := LSeries.term a (c : ℂ) n; let F (n : ℕ) (t : ℝ) := LSeries.term a (ci c t) n * K x (ci c t)
  have hrew : (fun t ↦ P x (ci c t)) = fun t ↦ ∑' n : ℕ, F n t := by
    ext t; dsimp [P, ld, F, a, ζ]; rw [← lVM (by simp; exact hc), LSeries, ← tsum_mul_right]
  have hFm (n : ℕ) : AEStronglyMeasurable (F n) volume := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F]; exact aestronglyMeasurable_const
    · exact (((ccs (y := a n)).div (Continuous.const_cpow (by fun_prop : Continuous (ci c)) (Or.inl (ncz hn)))
        fun _ ↦ cpow_ne_zero_iff.mpr (Or.inl (ncz hn))).mul (Kc hxp hcp)).aestronglyMeasurable.congr
        (aof fun _ ↦ by simp [F, LSeries.term, hn])
  have hFsum : ∑' n : ℕ, ∫⁻ t : ℝ, ‖F n t‖ₑ ≠ ⊤ := by
    have hle (n : ℕ) : ∫⁻ t : ℝ, ‖F n t‖ₑ ≤ ENNReal.ofReal ((‖tm n‖ * x ^ (c + 1)) * ∫ t : ℝ, (c ^ 2 + t ^ 2)⁻¹) := by
      rw [← icm, ofReal_integral_eq_lintegral_ofReal ((iSq hcp).const_mul _) (aof fun _ ↦ by positivity)]
      refine lintegral_mono fun t ↦ ?_; rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
      have htn : ‖LSeries.term a (ci c t) n‖ = ‖tm n‖ := by
        simp only [tm, LSeries.term]; split_ifs with hn
        · rfl
        · rw [norm_div, norm_div, nCp (Nat.pos_of_ne_zero hn), nCp (Nat.pos_of_ne_zero hn)]; simp
      dsimp [F]; rw [norm_mul, htn, ← dmi, mul_div_assoc]
      refine mll ?_ (norm_nonneg _)
      dsimp [K]; rw [norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hxp, show (ci c t + 1).re = c + 1 by simp]
      exact dvL (by positivity) (by positivity) (dLe hcp t)
    exact ne_top_of_le_ne_top (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (((lsV (by simp; exact hc)).norm.mul_right _).mul_right _)]
      exact ENNReal.ofReal_ne_top) (ENNReal.tsum_le_tsum hle)
  have hterm (n : ℕ) : ∫ t : ℝ, F n t = ((2 * π * (if 1 ≤ n ∧ n ≤ ⌊x⌋₊ then Λ n * (x - n) else 0) : ℝ) : ℂ) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F]
    · have hnp : (0 : ℝ) < n := ncp (Nat.pos_of_ne_zero hn)
      have hFn t : F n t = ((Λ n * n : ℝ) : ℂ) * K (x / n) (ci c t) := by
        simp only [F, K, a, LSeries.term, if_neg hn]; have h1 : (n : ℂ) ≠ 0 := ncz hn
        have hdiv : ((x / n : ℝ) : ℂ) ^ (ci c t + 1) = (x : ℂ) ^ (ci c t + 1) / ((n : ℂ) * (n : ℂ) ^ ci c t) := by
          rw [show (n : ℂ) * (n : ℂ) ^ ci c t = (n : ℂ) ^ (ci c t + 1) by rw [cpow_add (ci c t) 1 h1, cpow_one, mul_comm],
            cpow_def_of_ne_zero (cne (div_pos hxp hnp).ne'), cpow_def_of_ne_zero (cne hxp.ne'), cpow_def_of_ne_zero h1,
            ← Complex.exp_sub, ← ofReal_log (div_pos hxp hnp).le, log_div hxp.ne' hnp.ne', ← ofReal_natCast, ← ofReal_log hxp.le, ← ofReal_log hnp.le]
          congr 1; push_cast; ring
        rw [hdiv, ofReal_mul, ofReal_natCast]; field_simp [h1, (cpow_ne_zero_iff.mpr (Or.inl h1) : (n : ℂ) ^ ci c t ≠ 0)]
      simp_rw [hFn, icm, pTm hcp (div_pos hxp hnp), ← ofReal_mul]; congr 1
      by_cases hle : n ≤ ⌊x⌋₊
      · rw [if_pos ⟨Nat.one_le_iff_ne_zero.mpr hn, hle⟩, max_eq_left (by rw [sub_nonneg, one_le_div hnp]; exact (Nat.le_floor_iff hxp.le).mp hle)]; field_simp [hnp.ne']
      · rw [if_neg (by tauto), max_eq_right (by rw [sub_nonpos, div_le_one hnp]; exact (Nat.lt_of_floor_lt (not_le.mp hle)).le)]; ring
  rw [hrew, integral_tsum hFm hFsum, tsum_congr hterm, tsum_eq_sum (s := I1 ⌊x⌋₊) fun n hn ↦ by simp only [I1, fI] at hn; simp [hn],
    sum_congr rfl fun n hn ↦ by rw [if_pos (fI.mp hn)],
    show (∑ n ∈ I1 ⌊x⌋₊, ((2 * π * (Λ n * (x - n)) : ℝ) : ℂ)) = ((2 * π * psi1 x : ℝ) : ℂ) by dsimp [psi1]; rw [mul_sum, ofReal_sum]]

lemma rIv {a b T : ℝ} (ha : a < 1) (hb : 1 < b) (hT : 0 < T) :
    (∫ u in a..b, (ci u (-T) - 1)⁻¹) - (∫ u in a..b, (ci u T - 1)⁻¹) +
      I * (∫ t in (-T)..T, (ci b t - 1)⁻¹) - I * (∫ t in (-T)..T, (ci a t - 1)⁻¹) = 2 * π * I := by
  have seg {u v : ℝ} (c₀ w : ℂ) (hs : ∀ t ∈ uIcc u v, c₀ + w * t ∈ slitPlane) :
      w * ∫ t in u..v, (c₀ + w * t)⁻¹ = Complex.log (c₀ + w * v) - Complex.log (c₀ + w * u) := by
    rw [← iCM]
    exact iFTC (f := fun t : ℝ ↦ Complex.log (c₀ + w * t)) (f' := fun t : ℝ ↦ w * (c₀ + w * t)⁻¹)
      (fun t ht ↦ (((((hasDerivAt_id (t : ℂ)).const_mul w).const_add c₀).clog (hs t ht)).comp_ofReal).congr_deriv (by rw [mul_one, dmi]; rfl))
      ((continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ slitPlane_ne_zero (hs t ht))).intervalIntegrable)
  have h1 := seg (u := a) (v := b) (-1 - T * I) 1 (fun _ _ ↦ Or.inr (by simp; linarith))
  have h2 := seg (u := a) (v := b) (-1 + T * I) 1 (fun _ _ ↦ Or.inr (by simp; linarith))
  have h3 := seg (u := -T) (v := T) (b - 1) I (fun _ _ ↦ Or.inl (by simp; linarith))
  have h4 := seg (u := -T) (v := T) (1 - a) (-I) (fun _ _ ↦ Or.inl (by simp; linarith))
  let u1 : ℂ := 1 - a + -I * T; let u2 : ℂ := 1 - a + -I * (-T : ℝ)
  rw [one_mul, show (fun u : ℝ ↦ (-1 - T * I + 1 * u)⁻¹) = fun u ↦ (ci u (-T) - 1)⁻¹ by ext; dsimp [ci]; push_cast; ring,
    show (-1 - T * I + 1 * b : ℂ) = b - 1 + I * (-T : ℝ) by push_cast; ring, show (-1 - T * I + 1 * a : ℂ) = -u2 by dsimp [u2]; push_cast; ring] at h1
  rw [one_mul, show (fun u : ℝ ↦ (-1 + T * I + 1 * u)⁻¹) = fun u ↦ (ci u T - 1)⁻¹ by ext; dsimp [ci]; ring,
    show (-1 + T * I + 1 * b : ℂ) = b - 1 + I * T by ring, show (-1 + T * I + 1 * a : ℂ) = -u1 by dsimp [u1]; ring] at h2
  rw [show (fun t : ℝ ↦ (b - 1 + I * t)⁻¹) = fun t ↦ (ci b t - 1)⁻¹ by ext; dsimp [ci]; ring] at h3
  rw [show (fun t : ℝ ↦ (1 - a + -I * t)⁻¹) = fun t ↦ -(ci a t - 1)⁻¹ by ext; rw [← inv_neg]; congr 1; dsimp [ci]; ring, iNeg, neg_mul, mul_neg, neg_neg] at h4
  have hp : Complex.log (-u1) - Complex.log u1 = π * I := by rw [Complex.log, Complex.log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg (by simp [u1]; linarith)]; push_cast; ring
  have hm : Complex.log (-u2) - Complex.log u2 = -π * I := by rw [Complex.log, Complex.log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos (by simp [u2]; linarith)]; push_cast; ring
  linear_combination h1 - h2 + h3 - h4 + hp - hm

lemma sSp {u v : ℝ} (huv : u ≤ v) {R₀ : ℂ} {f g : ℂ → ℂ} {γ : ℝ → ℂ} {U : Set ℂ}
    (hg : ∀ s ≠ 1, g s = f s - R₀ / (s - 1)) (hgc : ContinuousOn g U) (hγc : Continuous γ)
    (hγU : ∀ t ∈ Icc u v, γ t ∈ U) (hγ1 : ∀ t, γ t ≠ 1) :
    ∫ t in u..v, g (γ t) = (∫ t in u..v, f (γ t)) - R₀ * ∫ t in u..v, (γ t - 1)⁻¹ := by
  have h1 t : g (γ t) = f (γ t) - R₀ * (γ t - 1)⁻¹ := by rw [hg _ (hγ1 t), dmi]
  have hcR : II (fun t ↦ R₀ * (γ t - 1)⁻¹) u v :=
    (continuous_const.mul (Continuous.inv₀ (hγc.sub ccs) fun t ↦ sub_ne_zero.mpr (hγ1 t))).intervalIntegrable u v
  have hcF : II (fun t ↦ f (γ t)) u v := by
    rw [show (fun t ↦ f (γ t)) = fun t ↦ g (γ t) + R₀ * (γ t - 1)⁻¹ by ext t; rw [h1 t]; ring]
    exact ((hgc.comp hγc.continuousOn hγU).intervalIntegrable_of_Icc huv).add hcR
  simp_rw [h1]; rw [iSub hcF hcR, iCM]

lemma rPl {a b T : ℝ} {R₀ : ℂ} {f g : ℂ → ℂ} (ha : a < 1) (hb : 1 < b) (hT : 0 < T)
    (hg : ∀ s ≠ 1, g s = f s - R₀ / (s - 1)) (hgc : ContinuousOn g (Icc a b ×ℂ Icc (-T) T))
    (hgd : ∀ s ∈ Ioo a b ×ℂ Ioo (-T) T, s ≠ 1 → DifferentiableAt ℂ g s) :
    (∫ u in a..b, f (ci u (-T))) - (∫ u in a..b, f (ci u T)) +
      I * (∫ t in (-T)..T, f (ci b t)) - I * (∫ t in (-T)..T, f (ci a t)) = 2 * π * I * R₀ := by
  have hab : a ≤ b := by linarith
  have hTT : -T ≤ T := by linarith
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable g ⟨a, -T⟩ ⟨b, T⟩ {1}
    (countable_singleton 1) (by simpa [uIcc_of_le hab, uIcc_of_le hTT] using hgc)
    (fun s hs ↦ hgd s (by simpa [min_eq_left hab, max_eq_right hab, min_eq_left hTT, max_eq_right hTT] using hs.1) hs.2)
  simp only [smul_eq_mul] at hrect
  change (∫ u in a..b, g (ci u (-T))) - (∫ u in a..b, g (ci u T)) +
    I * (∫ t in (-T)..T, g (ci b t)) - I * (∫ t in (-T)..T, g (ci a t)) = 0 at hrect
  rw [sSp hab (γ := fun u ↦ ci u (-T)) hg hgc (by fun_prop) (fun _ hu ↦ by simp [mem_reProdIm, hu.1, hu.2]; linarith) (fun _ ↦ ine (by simp; linarith)),
      sSp hab (γ := fun u ↦ ci u T) hg hgc (by fun_prop) (fun _ hu ↦ by simp [mem_reProdIm, hu.1, hu.2]; linarith) (fun _ ↦ ine (by simp; linarith)),
      sSp hTT (γ := ci b) hg hgc (by fun_prop) (fun _ ht ↦ by simp [mem_reProdIm, ht.1, ht.2, hab]) (fun _ ↦ rne (by simp; linarith)),
      sSp hTT (γ := ci a) hg hgc (by fun_prop) (fun _ ht ↦ by simp [mem_reProdIm, ht.1, ht.2, hab]) (fun _ ↦ rne (by simp; linarith))] at hrect
  linear_combination hrect + R₀ * rIv ha hb hT

lemma lEq {s : ℂ} (h1 : s ≠ 1) (hz1 : ζ₁ s ≠ 0) : ld s = (s - 1)⁻¹ - deriv ζ₁ s / ζ₁ s := by
  have hne := sub_ne_zero.mpr h1
  have hd : HasDerivAt ζ (-((s - 1) ^ 2)⁻¹ * ζ₁ s + (s - 1)⁻¹ * deriv ζ₁ s) s :=
    ((by simpa [neg_div, one_div] using ((hasDerivAt_id s).sub_const 1).fun_inv hne : HasDerivAt (fun z : ℂ ↦ (z - 1)⁻¹) _ s).mul
      (dz1 s).hasDerivAt).congr_of_eventuallyEq (by filter_upwards [isOpen_ne.mem_nhds h1] with z hz using z1eq hz)
  dsimp [ld]; rw [hd.deriv, z1eq h1]; field_simp [hne, hz1]; ring

abbrev A (L : ℝ) : ℝ := (10 : ℝ) ^ 17 * (5 * log L) ^ 9

lemma pEB {δ₀ C₁ : ℝ} (hδ0 : 0 < δ₀) (hC1 : 0 < C₁) :
    ∀ᶠ L : ℝ in atTop,
      100 ≤ L ∧ 1 ≤ log L ∧ 12 * A L / L ^ 4 ≤ 1 ∧
      (12 + C₁) * (A L + δ₀⁻¹) * exp (-(min δ₀ (1 / A L)) * L) ≤ 1 / L ^ 2 := by
  let K₀ : ℝ := (10 : ℝ) ^ 17 * (100 : ℝ) ^ 9; let B := (12 + C₁) * (K₀ + δ₀⁻¹)
  let c₂ := min δ₀ (1 / K₀); have hc2 : 0 < c₂ := lt_min hδ0 (by positivity); have hB : 0 < B := by positivity
  have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5).comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_atTop hc2)
  filter_upwards [eventually_gt_atTop (max (max 100 (exp 1)) (12 * K₀)), hlim.eventually (Iio_mem_nhds (by positivity : 0 < c₂ ^ 5 / B))] with L hL hE
  have hL100 : 100 ≤ L := ((le_max_left 100 _).trans (le_max_left _ _)).trans hL.le
  have hLp : 0 < L := by linarith
  have hL1 : 1 ≤ log L := ((lLe hLp).mpr (((le_max_right 100 _).trans (le_max_left _ _)).trans_lt hL)).le
  have hK : 12 * K₀ < L := (le_max_right _ _).trans_lt hL
  let r := L ^ ((1 : ℝ) / 2); have hrp : 0 < r := by positivity
  have h9 : A L ≤ K₀ * r := by
    have h1 := lpow hLp (by norm_num : (0 : ℝ) < 1 / 18)
    have hp : (5 * log L) ^ 9 ≤ (100 : ℝ) ^ 9 * r :=
      (pow_le_pow_left₀ (by positivity) (by linarith [rpow_nonneg hLp.le ((1 : ℝ) / 18)] : 5 * log L ≤ 100 * L ^ ((1 : ℝ) / 18)) 9).trans_eq
        (by dsimp [r]; rw [mul_pow, ← rpow_natCast (L ^ _), ← rpow_mul hLp.le]; norm_num)
    dsimp [A, K₀]; nlinarith
  have hrt : r ≤ L := (rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq (rpow_one L)
  have hsqL : r * r = L := by dsimp [r]; rw [← rpow_add hLp]; norm_num
  refine ⟨hL100, hL1, by rw [div_le_one (by positivity)]; nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ L) (by norm_num : 2 ≤ 4)], ?_⟩
  have hu : c₂ * r ≤ min δ₀ (1 / A L) * L := by
    rw [min_mul_of_nonneg _ _ hLp.le]
    refine le_min ((mlr (min_le_left _ _) hrp.le).trans (mll hrt hδ0.le)) ((mlr (min_le_right _ _) hrp.le).trans ?_)
    rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by dsimp [A]; positivity)]; nlinarith
  have hfac : A L + δ₀⁻¹ ≤ (K₀ + δ₀⁻¹) * r := by nlinarith [one_le_rpow (by linarith : (1 : ℝ) ≤ L) (by norm_num : (0 : ℝ) ≤ 1 / 2), inv_pos.mpr hδ0]
  have hpow : (c₂ * r) ^ 5 = c₂ ^ 5 * (r * L ^ 2) := by
    dsimp [r]; rw [mul_pow, ← rpow_natCast (L ^ _), ← rpow_mul hLp.le, ← rpow_natCast L 2, ← rpow_add hLp]; norm_num
  rw [le_div_iff₀ (by positivity)]
  calc (12 + C₁) * (A L + δ₀⁻¹) * exp (-(min δ₀ (1 / A L)) * L) * L ^ 2
      ≤ (12 + C₁) * ((K₀ + δ₀⁻¹) * r) * exp (-(c₂ * r)) * L ^ 2 := by gcongr; rw [neg_mul]; exact neg_le_neg hu
    _ = (B / c₂ ^ 5) * ((c₂ * r) ^ 5 * exp (-(c₂ * r))) := by dsimp [B]; rw [hpow]; field_simp [hc2.ne']
    _ ≤ (B / c₂ ^ 5) * (c₂ ^ 5 / B) := mll hE.le (by positivity)
    _ = 1 := by field_simp [hB.ne', hc2.ne']

lemma pCt {x a c T : ℝ} (hxp : 1 < x) (ha0 : 0 < a) (ha1 : a < 1) (hc1 : 1 < c) (hc2 : c ≤ 2) (hTp : 0 < T)
    (hnz : ∀ s ∈ Icc a c ×ℂ Icc (-T) T, s ≠ 1 → ζ₁ s ≠ 0) :
    ((2 * π * (psi1 x - x ^ 2 / 2) : ℝ) : ℂ) =
      (∫ t in Iic (-T), P x (ci c t)) + (∫ t in Ioi T, P x (ci c t)) + (∫ t in (-T)..T, P x (ci a t)) +
      I * (∫ u in a..c, P x (ci u (-T))) - I * (∫ u in a..c, P x (ci u T)) := by
  let R := ((x ^ 2 / 2 : ℝ) : ℂ); let Kx := K x
  have hhKd (s : ℂ) (hs : 0 < s.re) : DifferentiableAt ℂ Kx s :=
    ((did.add_const 1).const_cpow (Or.inl (cne (z1t hxp).ne'))).div
      (did.mul (did.add_const 1)) (mul_ne_zero (rne (by simp; linarith)) (rne (by simp; linarith)))
  have hhK1 : Kx 1 = R := by dsimp [Kx, K, R]; rw [show (1 : ℂ) + 1 = (2 : ℕ) by norm_num, cpow_natCast]; push_cast; ring
  let g (s : ℂ) := if s = 1 then deriv Kx 1 - (deriv ζ₁ 1 / ζ₁ 1) * Kx 1 else P x s - R / (s - 1)
  let q (z : ℂ) := (Kx z - Kx 1) / (z - 1) - (deriv ζ₁ z / ζ₁ z) * Kx z
  have hgeq z (hz1 : z ≠ 1) (hznz : ζ₁ z ≠ 0) : g z = q z := by dsimp [g, q, P]; rw [if_neg hz1, lEq hz1 hznz, hhK1]; ring
  have heq s (h1 : s ≠ 1) (hnzs : ζ₁ s ≠ 0) : g =ᶠ[𝓝 s] q := by
    filter_upwards [isOpen_ne.mem_nhds h1, (isOpen_ne.preimage dz1.continuous).mem_nhds hnzs] with z hz1 hznz using hgeq z hz1 hznz
  have hqd s (h0 : 0 < s.re) (h1 : s ≠ 1) (hnzs : ζ₁ s ≠ 0) : DifferentiableAt ℂ q s :=
    (((hhKd s h0).sub_const _).div (did.sub_const 1) (sub_ne_zero.mpr h1)).sub (((dZ1 s).div (dz1 s) hnzs).mul (hhKd s h0))
  have hgd : ∀ s ∈ Ioo a c ×ℂ Ioo (-T) T, s ≠ 1 → DifferentiableAt ℂ g s := fun s hs h1 ↦ by
    have hnzs := hnz s ⟨⟨hs.1.1.le, hs.1.2.le⟩, ⟨hs.2.1.le, hs.2.2.le⟩⟩ h1
    exact (hqd s (by linarith [hs.1.1]) h1 hnzs).congr_of_eventuallyEq (heq s h1 hnzs)
  have hgc : ContinuousOn g (Icc a c ×ℂ Icc (-T) T) := fun s hs ↦ by
    by_cases h1 : s = 1
    · subst h1; have hnz1 : ζ₁ 1 ≠ 0 := by rw [ζ₁, riemannZeta₁_one]; exact one_ne_zero
      have ht1 := (hasDerivAt_iff_tendsto_slope.mp (hhKd 1 (by simp)).hasDerivAt).congr fun z ↦ slope_def_field Kx 1 z
      have ht2 := ((((dZ1 1).continuousAt.div (dz1 1).continuousAt hnz1).mul (hhKd 1 (by simp)).continuousAt).tendsto).mono_left (nw (s := {1}ᶜ))
      refine (continuousAt_iff_punctured_nhds.mpr ((show g 1 = deriv Kx 1 - (deriv ζ₁ / ζ₁ * Kx) 1 by simp [g]) ▸ (ht1.sub ht2).congr' ?_)).continuousWithinAt
      filter_upwards [sw, nw ((isOpen_ne.preimage dz1.continuous).mem_nhds hnz1)] with z hz1 hznz using (hgeq z hz1 hznz).symm
    · have hnzs := hnz s hs h1
      exact ((hqd s (by linarith [hs.1.1]) h1 hnzs).continuousAt.congr (heq s h1 hnzs).symm).continuousWithinAt
  have hshift := rPl ha1 hc1 hTp (R₀ := R) (f := P x) (g := g) (fun _ h1 ↦ by dsimp [g]; rw [if_neg h1]) hgc hgd
  have hFi : Integrable (fun t ↦ P x (ci c t)) := by
    have hnzc t : ζ₁ (ci c t) ≠ 0 := fun h0 ↦
      riemannZeta_ne_zero_of_one_lt_re (s := ci c t) (by simp; exact hc1) (by rw [← ζ, z1eq (rne (by simp; linarith)), h0, mul_zero])
    refine ((iSq (z1t hc1)).const_mul (12 / (c - 1) * x ^ (c + 1))).mono' ?_ (aof fun t ↦ ?_)
    · have hldc : Continuous fun t ↦ ld (ci c t) := by
        rw [show (fun t ↦ ld (ci c t)) = fun t ↦ (ci c t - 1)⁻¹ - deriv ζ₁ (ci c t) / ζ₁ (ci c t) from funext fun t ↦ lEq (rne (by simp; linarith)) (hnzc t)]
        exact (Continuous.inv₀ (by fun_prop) fun _ ↦ rne (by simp; linarith)).sub ((dZ1.continuous.comp (by fun_prop)).div (dz1.continuous.comp (by fun_prop)) hnzc)
      exact (hldc.mul (Kc (z1t hxp) (z1t hc1))).aestronglyMeasurable
    · rw [norm_P (z1t hxp), show (ci c t).re = c by simp, ← dmi]
      exact div_le_div₀ (by positivity) (mlr (by simpa [ld, ci] using ZB.ldBd (s := ci c t) (by simp; exact hc1) (by simp; exact hc2)) (by positivity))
        (by positivity) (dLe (z1t hc1) t)
  have hsp := integral_add_compl (s := Iic (-T)) measurableSet_Iic hFi
  rw [compl_Iic, ← iUU (by linarith : -T ≤ T), setIntegral_union Ioc_disjoint_Ioi_same mI hFi.integrableOn hFi.integrableOn,
    ← integral_of_le (by linarith : -T ≤ T)] at hsp
  have hper' := pP1 hc1 hxp.le; have hI := congrArg ((-I) * ·) hshift
  rw [← hsp] at hper'; dsimp [R] at hI; push_cast at hper' hI ⊢
  linear_combination -hper' + hI + (∫ t in (-T)..T, P x (ci c t)) * I_sq - (∫ t in (-T)..T, P x (ci a t)) * I_sq - (π * (x : ℂ) ^ 2) * I_sq

lemma p1A : ∃ C > 0, ∀ᶠ x : ℝ in atTop, |psi1 x - x ^ 2 / 2| ≤ C * x ^ 2 / (log x) ^ 2 := by
  obtain ⟨δ₀, C₁, hδ0, hδ0le, hC1, hsmall⟩ := ZB.zfS
  refine ⟨100, by norm_num, ?_⟩
  filter_upwards [tendsto_log_atTop.eventually (pEB hδ0 hC1), eventually_gt_atTop (exp 100)] with x ⟨hL100, hLL1, hHbd, hVbd⟩ hx_big
  let L := log x; have hxp : 1 < x := (one_lt_exp_iff.mpr (by norm_num)).trans hx_big
  have hxp0 := z1t hxp; have hLp : 0 < L := by linarith
  let c := 1 + 1 / L; let T := L ^ 3; let q := x ^ 2 / L ^ 2; let Q := (12 + C₁) * (A L + δ₀⁻¹)
  let F (u t : ℝ) := P x (ci u t)
  have hF u t : ‖F u t‖ = ‖ld (ci u t)‖ * x ^ (u + 1) / (‖ci u t‖ * ‖ci u t + 1‖) := by rw [norm_P hxp0]; simp
  have hc1 : 1 < c := by dsimp [c]; linarith [div_pos one_pos hLp]
  have hc32 : c ≤ 3 / 2 := by dsimp [c]; linarith [(div_le_div_iff₀ hLp two_pos).mpr (by linarith : (1 : ℝ) * 2 ≤ 1 * L)]
  have hT27 : 27 ≤ T := by dsimp [T]; linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hL100 3]
  have hTp : 0 < T := by linarith
  have hlT : log T ≤ 5 * log L := by dsimp [T]; rw [log_pow]; norm_num; linarith
  let δ := min δ₀ (1 / A L); have hδp : 0 < δ := lt_min hδ0 (by dsimp [A]; positivity)
  let a := 1 - δ; have ha34 : 3 / 4 ≤ a := by dsimp [a, δ]; linarith [min_le_left δ₀ (1 / A L)]
  have hxc : x ^ (c + 1) = exp 1 * x ^ 2 := by
    dsimp [c, L]; rw [show 1 + 1 / log x + 1 = 1 / log x + 2 by ring, rpow_add hxp0, rpow_def_of_pos hxp0, rpow_two,
      mul_one_div_cancel (by change log x ≠ 0; linarith)]
  have hxa : x ^ (a + 1) = x ^ 2 * exp (-δ * L) := by
    dsimp [a, L]; rw [show 1 - δ + 1 = 2 + -δ by ring, rpow_add hxp0, rpow_two, rpow_def_of_pos hxp0, mul_comm (log x)]
  have hZ (s : ℂ) (hs : s ∈ Icc a c ×ℂ Icc (-T) T) (ht : 27 ≤ |s.im|) : ζ s ≠ 0 ∧ ‖ld s‖ ≤ 12 * A L := by
    have hll : log |s.im| ≤ 5 * log L := (log_le_log (by linarith) (abs_le.mpr hs.2)).trans hlT
    have hlp : 0 < log |s.im| := log_pos (by linarith)
    have hδle : δ ≤ 1 / ((10 : ℝ) ^ 17 * (log |s.im|) ^ 9) :=
      (min_le_right _ _).trans (dvL zero_le_one (by positivity) (by dsimp [A]; gcongr))
    have hz := ZB.zfL ht (by dsimp [a] at hs; linarith [hs.1.1]) (by linarith [hs.1.2])
    exact ⟨hz.1, hz.2.trans (by dsimp [A]; rw [mul_assoc]; gcongr)⟩
  have hcomb := pCt (a := a) (c := c) (T := T) hxp (by linarith) (by dsimp [a]; linarith) hc1 (by linarith) hTp fun s hs h1 ↦ by
    by_cases him : |s.im| ≤ 27
    · exact (hsmall s (by dsimp [a, δ] at hs; linarith [hs.1.1, min_le_left δ₀ (1 / A L)]) (by linarith [hs.1.2]) him).1
    · exact fun h0 ↦ (hZ s hs (le_of_not_ge him)).1 (by rw [z1eq h1, h0, mul_zero])
  have ht (ε : ℝ) (hε : |ε| = 1) : ‖∫ t in Ioi T, F c (ε * t)‖ ≤ 36 * q := by
    refine (norm_integral_le_of_norm_le ((rI (by norm_num : (-2 : ℝ) < -1) hTp).const_mul (12 * L * (exp 1 * x ^ 2))) ?_).trans ?_
    · filter_upwards [aI] with t ht; have htp := hTp.trans ht
      rw [hF, hxc, rpow_neg htp.le, rpow_two, ← dmi]
      have hld : ‖ld (ci c (ε * t))‖ ≤ 12 * L := by
        simpa [ld, ci, c, div_div_eq_mul_div] using ZB.ldBd (s := ci c (ε * t)) (by simp; exact hc1) (by simp; linarith)
      exact div_le_div₀ (by positivity) (mlr hld (by positivity)) (by positivity) (by simpa [ci, abs_mul, hε, abs_of_pos htp] using iLe (ci c (ε * t)))
    · rw [icm, irI (by norm_num) hTp, show (-2 : ℝ) + 1 = -1 by norm_num, neg_neg, div_one,
        rpow_neg hTp.le, rpow_one, show 12 * L * (exp 1 * x ^ 2) * T⁻¹ = 12 * exp 1 * q by dsimp [T, q]; field_simp [hLp.ne']]
      gcongr; linarith [exp_one_lt_three]
  have hh (σT : ℝ) (hσT : |σT| = T) : ‖∫ u in a..c, F u σT‖ ≤ 3 * q := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 * q) fun u hu ↦ ?_).trans ?_
    · rw [uIoc_of_le (by linarith)] at hu; rw [hF]
      have hld := (hZ (ci u σT) ⟨by simp [hu.1.le, hu.2], by simpa using abs_le.mp hσT.le⟩ (by simp [hσT, hT27])).2
      have hxp' := (rpow_le_rpow_of_exponent_le hxp.le (by linarith [hu.2] : u + 1 ≤ c + 1)).trans_eq hxc
      have hden : T ^ 2 ≤ ‖ci u σT‖ * ‖ci u σT + 1‖ := by simpa [ci, hσT] using iLe (ci u σT)
      calc ‖ld (ci u σT)‖ * x ^ (u + 1) / (‖ci u σT‖ * ‖ci u σT + 1‖) ≤ (12 * A L) * (exp 1 * x ^ 2) / T ^ 2 := by gcongr
        _ = (12 * A L / L ^ 4) * (exp 1 * q) := by dsimp [T, q]; field_simp [hLp.ne']
        _ ≤ 1 * (3 * q) := mul_le_mul hHbd (by gcongr; exact exp_one_lt_three.le) (by positivity) zero_le_one
        _ = _ := one_mul _
    · rw [abs_of_nonneg (by linarith)]; exact mul_le_of_le_one_right (by positivity) (by linarith)
  have hl : ‖∫ t in (-T)..T, F a t‖ ≤ 16 * q := by
    let M₁ := (Q * exp (-δ * L)) * x ^ 2
    have hB t (ht : t ∈ Icc (-T) T) : ‖F a t‖ ≤ (4 * M₁) * (1 + t ^ 2)⁻¹ := by
      rw [hF, hxa]; dsimp [M₁]
      have hld : ‖ld (ci a t)‖ ≤ Q := by
        dsimp [Q]; have hA0 : 0 ≤ A L := by dsimp [A]; positivity
        by_cases ht27 : |t| ≤ 27
        · have hsm := hsmall (ci a t) (by rw [show (ci a t).re = a by simp]; dsimp [a, δ]; linarith [min_le_left δ₀ (1 / A L)]) (by simp [a]; linarith) (by simpa using ht27)
          rw [lEq (rne (by simp [a]; linarith)) hsm.1]
          have h1d : ‖(ci a t - 1)⁻¹‖ ≤ δ⁻¹ := by
            rw [norm_inv]; exact inv_anti₀ hδp (by simpa [ci, a, abs_of_neg (neg_lt_zero.mpr hδp)] using abs_re_le_norm (ci a t - 1))
          have h2d : ‖deriv ζ₁ (ci a t) / ζ₁ (ci a t)‖ ≤ C₁ := by simpa [neg_div, norm_neg] using hsm.2
          have hinvδ : δ⁻¹ ≤ A L + δ₀⁻¹ := by
            dsimp [δ]; rcases min_cases δ₀ (1 / A L) with ⟨e, _⟩ | ⟨e, _⟩
            · rw [e]; linarith
            · rw [e, one_div, inv_inv]; linarith [inv_pos.mpr hδ0]
          have hinv1 : 1 ≤ A L + δ₀⁻¹ := by linarith [(le_inv_comm₀ (by norm_num : (0 : ℝ) < 4) hδ0).mpr (by linarith)]
          exact (norm_sub_le _ _).trans ((add_le_add h1d h2d).trans (by nlinarith only [hinvδ, hinv1, hC1]))
        · exact (hZ (ci a t) ⟨by simp; linarith, by simpa using ht⟩ (by simpa using le_of_not_ge ht27)).2.trans (by nlinarith only [hC1, inv_pos.mpr hδ0, hA0])
      have hden : (1 / 4) * (1 + t ^ 2) ≤ ‖ci a t‖ * ‖ci a t + 1‖ := (by nlinarith only [ha34] : (1 / 4) * (1 + t ^ 2) ≤ a ^ 2 + t ^ 2).trans (dLe (by linarith) t)
      exact (by gcongr : ‖ld (ci a t)‖ * (x ^ 2 * exp (-δ * L)) / (‖ci a t‖ * ‖ci a t + 1‖) ≤
        Q * (x ^ 2 * exp (-δ * L)) / ((1 / 4) * (1 + t ^ 2))).trans_eq (by field_simp)
    have hM1 : M₁ ≤ q := by dsimp [M₁, Q, q]; exact (mlr (by simpa [δ, neg_mul] using hVbd) (by positivity)).trans_eq (by ring)
    have hIa : ∫ t in (-T)..T, (1 + t ^ 2)⁻¹ ≤ 4 := by
      rw [show (∫ t in (-T)..T, (1 + t ^ 2)⁻¹) = arctan T - arctan (-T) by simp [integral_inv_one_add_sq], arctan_neg]
      linarith [arctan_lt_pi_div_two T, pi_lt_four]
    refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith) (aof fun t ht ↦ hB t ⟨ht.1.le, ht.2⟩)
      (integrable_inv_one_add_sq.const_mul _).intervalIntegrable).trans ?_
    rw [iCM]; exact (mul_le_mul (by linarith : 4 * M₁ ≤ 4 * q) hIa (integral_nonneg (by linarith) fun _ _ ↦ by positivity) (by positivity)).trans_eq (by ring)
  have h1 := congrArg (norm : ℂ → ℝ) hcomb
  rw [norm_real, na, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at h1
  have ht2 : ‖∫ t in Iic (-T), F c t‖ ≤ 36 * q := by
    rw [show ∫ t in Iic (-T), F c t = ∫ t in Ioi T, F c (-1 * t) by
      simpa [F, ci] using (integral_comp_neg_Ioi (f := F c) (c := T)).symm]; exact ht (-1) (by norm_num)
  have hnorm : 2 * π * |psi1 x - x ^ 2 / 2| ≤ 94 * q := by
    rw [h1]; exact (tri5 _ _ _ _ _).trans (by
      linarith only [show ‖∫ t in Ioi T, F c t‖ ≤ 36 * q by simpa using ht 1 (by norm_num), ht2, hl,
        show ‖I * ∫ u in a..c, F u (-T)‖ ≤ 3 * q by rw [norm_mul, norm_I, one_mul]; exact hh (-T) (by rw [abs_neg, abs_of_pos hTp]),
        show ‖I * ∫ u in a..c, F u T‖ ≤ 3 * q by rw [norm_mul, norm_I, one_mul]; exact hh T (abs_of_pos hTp)])
  rw [mul_div_assoc]; change |psi1 x - x ^ 2 / 2| ≤ 100 * q
  nlinarith only [hnorm, pi_gt_three, show 0 ≤ q by positivity, abs_nonneg (psi1 x - x ^ 2 / 2)]

lemma pA : ∃ C > 0, ∀ᶠ x : ℝ in atTop, |ψ x - x| ≤ C * x / log x := by
  have pSub {a b : ℝ} (hab : a ≤ b) : psi1 b - psi1 a = (b - a) * ψ a + ∑ n ∈ I1 ⌊b⌋₊ \ I1 ⌊a⌋₊, Λ n * (b - n) := by
    have hsub := Finset.Icc_subset_Icc_right (a := 1) (Nat.floor_mono hab)
    dsimp [psi1]; rw [← sum_sdiff hsub, add_comm (∑ n ∈ _ \ _, _), add_sub_right_comm, ← sum_sub_distrib, ← pIcc, mul_sum]
    congr 1; exact sum_congr rfl fun _ _ ↦ by ring
  obtain ⟨C, hC, h1⟩ := p1A; obtain ⟨X, hX⟩ := eventually_atTop.mp h1
  refine ⟨10 * C + 1, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (max (2 * max X 4) (exp 2))] with x hx
  have hXle : max X 4 < x / 2 := by linarith [(le_max_left _ _).trans_lt hx]
  have hx4 : 4 < x := by linarith [le_max_right X 4]
  have hLx : 2 < log x := (lLe (by linarith)).mpr ((le_max_right _ _).trans_lt hx)
  let h := x / log x; have hhp : 0 < h := by positivity
  have hhle : h ≤ x / 2 := dvL (by linarith) two_pos hLx.le
  have hsq : x ^ 2 / (log x) ^ 2 = h * h := by dsimp [h]; ring
  have hlp := log_le_log (by linarith) (by linarith : x ≤ x + h)
  have hlm : log x / 2 ≤ log (x - h) :=
    (by linarith [l2Lt] : log x / 2 ≤ log x - log 2).trans ((log_div (by linarith) two_ne_zero).symm.trans_le (log_le_log (by linarith) (by linarith)))
  have hEp : psi1 (x + h) - (x + h) ^ 2 / 2 ≤ 4 * C * (h * h) := (le_abs_self _).trans ((hX (x + h) (by linarith [le_max_left X 4])).trans
    ((by gcongr; linarith : C * (x + h) ^ 2 / (log (x + h)) ^ 2 ≤ C * (2 * x) ^ 2 / (log x) ^ 2).trans_eq (by rw [← hsq]; ring)))
  have hEm : psi1 (x - h) - (x - h) ^ 2 / 2 ≤ 4 * C * (h * h) := (le_abs_self _).trans ((hX (x - h) (by linarith [le_max_left X 4])).trans
    ((by gcongr <;> linarith : C * (x - h) ^ 2 / (log (x - h)) ^ 2 ≤ C * x ^ 2 / (log x / 2) ^ 2).trans_eq (by rw [← hsq]; ring)))
  have hE0' := (neg_le_abs _).trans ((hX x (by linarith [le_max_left X 4])).trans_eq (by rw [mul_div_assoc, hsq]))
  have hUp : h * (ψ x - x) ≤ (10 * C + 1) * (h * h) := by
    have hD : h * ψ x ≤ psi1 (x + h) - psi1 x := by
      rw [pSub (by linarith : x ≤ x + h), add_sub_cancel_left]
      exact le_add_of_nonneg_right (sum_nonneg fun n hn ↦ mul_nonneg vMn
        (sub_nonneg.mpr ((Nat.le_floor_iff (by linarith : 0 ≤ x + h)).mp (fI.mp (Finset.mem_sdiff.mp hn).1).2)))
    nlinarith [sq_nonneg h, show (x + h) ^ 2 / 2 - x ^ 2 / 2 = h * x + h ^ 2 / 2 by ring]
  have hLo : h * (x - ψ x) ≤ (10 * C + 1) * (h * h) := by
    have hD : psi1 x - psi1 (x - h) ≤ h * ψ x := by
      have hsub := Finset.Icc_subset_Icc_right (a := 1) (Nat.floor_mono (by linarith : x - h ≤ x))
      rw [pSub (by linarith : x - h ≤ x), sub_sub_cancel, ← pIcc (t := x), ← sum_sdiff hsub, pIcc, mul_add, add_comm (h * ∑ n ∈ _ \ _, _), mul_sum]
      refine add_le_add le_rfl (sum_le_sum fun n hn ↦ ?_)
      have hgt : x - h < n := Nat.lt_of_floor_lt (lt_of_not_ge fun hle ↦
        (Finset.mem_sdiff.mp hn).2 (fI.mpr ⟨(fI.mp (Finset.mem_sdiff.mp hn).1).1, hle⟩))
      rw [mul_comm]; exact mlr (by linarith) vMn
    nlinarith [sq_nonneg h, show x ^ 2 / 2 - (x - h) ^ 2 / 2 = h * x - h ^ 2 / 2 by ring]
  rw [show (10 * C + 1) * x / log x = (10 * C + 1) * h by dsimp [h]; ring]; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

lemma thA : ∃ C > 0, ∀ᶠ x : ℝ in atTop, |θ x - x| ≤ C * x / log x := by
  obtain ⟨C, hC, hψ⟩ := pA; obtain ⟨C₂, hθ⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨C + max C₂ 0 * 2, by positivity, ?_⟩
  filter_upwards [hψ, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hxp := z1t hx1
  have hlog : log x ≤ 2 * x.sqrt := (lpow hxp (by norm_num : (0 : ℝ) < 1 / 2)).trans_eq (by rw [← sqrt_eq_rpow]; ring)
  have hdiff : |ψ x - θ x| ≤ max C₂ 0 * 2 * x / log x := by
    rw [abs_of_nonneg (sub_nonneg.mpr (theta_le_psi x)), le_div_iff₀ (log_pos hx1)]
    exact (mul_le_mul ((hθ x).trans (mlr (le_max_left C₂ 0) (sqrt_nonneg x))) hlog (log_nonneg hx1.le) (by positivity)).trans_eq
      (by linear_combination max C₂ 0 * 2 * mul_self_sqrt hxp.le)
  exact ((show |θ x - x| = |(ψ x - x) - (ψ x - θ x)| by ring_nf).trans_le ((abs_sub _ _).trans (add_le_add hx hdiff))).trans_eq (by ring)

lemma thI : InO (fun t : ℝ ↦ (θ t - t) * Kr t) (Ioi 2) := by
  obtain ⟨C, hC, hθ⟩ := thA; obtain ⟨X, hX⟩ := eventually_atTop.mp hθ; let A := max X 3; have hA3 : 3 ≤ A := le_max_right X 3
  have hm : AEStronglyMeasurable (fun t ↦ (θ t - t) * Kr t) volume := ((theta_mono.measurable.sub measurable_id).mul krM).aestronglyMeasurable
  rw [← iUU (by linarith : (2 : ℝ) ≤ A)]; refine IntegrableOn.union ?_ ?_
  · refine integrableOn_of_bounded measure_Ioc_lt_top.ne hm (M := (|θ A| + A) * ((1 / log 2 + 1 / (log 2) ^ 2) / 4)) ?_
    filter_upwards [aIc] with t ht
    have hlt := log_le_log two_pos ht.1.le; have hltp : 0 < log t := (log_pos one_lt_two).trans_le hlt
    have hK0 : 0 ≤ Kr t := by dsimp [Kr]; positivity
    rw [nrm hK0]
    have h1' : |θ t - t| ≤ |θ A| + A := by
      have := theta_mono ht.2; rw [abs_of_nonneg ((theta_nonneg t).trans this)]
      exact abs_le.mpr ⟨by linarith [ht.1, ht.2, theta_nonneg t], by linarith [ht.1]⟩
    exact mul_le_mul h1' (by dsimp [Kr]; have := ht.1; gcongr; nlinarith) hK0 (by positivity)
  · refine ((integrableOn_inv_div_log_sq_Ioi (by linarith : (1 : ℝ) < A)).const_mul (2 * C)).mono' hm.restrict ?_
    filter_upwards [aI] with t ht
    have htp : 0 < t := by linarith
    have hlt1 : 1 < log t := (lLe htp).mpr (by linarith [exp_one_lt_three])
    have hltp : 0 < log t := by linarith
    have hK0 : 0 ≤ Kr t := by dsimp [Kr]; positivity
    rw [nrm hK0]
    have hsum : 1 / log t + 1 / (log t) ^ 2 ≤ 2 / log t := by
      linarith [dvL zero_le_one hltp (by nlinarith : log t ≤ (log t) ^ 2), show 1 / log t + 1 / log t = 2 / log t by ring]
    exact (mul_le_mul (hX t ((le_max_left X 3).trans ht.le)) (by dsimp [Kr]; gcongr : Kr t ≤ (2 / log t) / t ^ 2) hK0 (by positivity)).trans_eq (by field_simp [htp.ne', hltp.ne'])

end PNT

namespace Mt

lemma rFn {x y : ℝ} (hx : 2 ≤ x) (hy : x ≤ y) :
    Sp y - log (log y) - (Sp x - log (log x)) =
      (θ y - y) / (y * log y) - (θ x - x) / (x * log x) + ∫ t in x..y, (θ t - t) * Kr t := by
  classical
  let a (n : ℕ) : ℝ := if n.Prime then log n else 0
  let f (t : ℝ) := (t * log t)⁻¹
  have h1 t (ht : t ∈ Icc x y) : t ≠ 0 ∧ log t ≠ 0 := ⟨(z1t (by linarith [ht.1])).ne', (log_pos (by linarith [ht.1])).ne'⟩
  have hdf t (ht : t ∈ Icc x y) : HasDerivAt f (-Kr t) t := by
    obtain ⟨ht0, hl⟩ := h1 t ht
    exact (((hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)).inv (mul_ne_zero ht0 hl)).congr_deriv (by dsimp [Kr]; field_simp [ht0, hl])
  have hKc : ContinuousOn Kr (Icc x y) := fun t ht ↦ by
    obtain ⟨ht0, hl⟩ := h1 t ht
    exact (((continuousAt_const.div (continuousAt_log ht0) hl).add
      (continuousAt_const.div ((continuousAt_log ht0).pow 2) (pow_ne_zero 2 hl))).div
      (continuousAt_id.pow 2) (pow_ne_zero 2 ht0)).continuousWithinAt
  have hth t : (∑ n ∈ Finset.Icc 0 ⌊t⌋₊, a n) = θ t := by rw [θ, Chebyshev.theta_eq_sum_Icc, sum_filter]
  have hab := sum_mul_eq_sub_sub_integral_mul a (f := f) (by linarith : 0 ≤ x) hy
    (fun t ht ↦ (hdf t ht).differentiableAt) ((hKc.neg.congr fun t ht ↦ (hdf t ht).deriv).integrableOn_Icc)
  simp only [hth] at hab
  have hval (n : ℕ) : f n * a n = if n.Prime then 1 / (n : ℝ) else 0 := by
    by_cases hn : n.Prime
    · have hl := (log_pos (by exact_mod_cast hn.one_lt : (1 : ℝ) < n)).ne'
      simp only [a, f, if_pos hn]; field_simp [ncz hn.ne_zero, hl]
    · simp [a, hn]
  simp_rw [hval] at hab
  rw [spI, spI, ← show Finset.Ioc 0 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ = Finset.Ioc 0 ⌊y⌋₊ by
    ext; have := Nat.floor_le_floor hy; simp only [Finset.mem_union, fO]; omega,
    sum_union (disjoint_left.mpr fun _ h1 h2 ↦ (not_lt_of_ge (fO.mp h1).2) (fO.mp h2).1)]
  have hI : II (fun t ↦ t * Kr t) x y := (continuousOn_id.mul hKc).intervalIntegrable_of_Icc hy
  have hP : ∫ t in x..y, t * Kr t = (log (log y) - (log y)⁻¹) - (log (log x) - (log x)⁻¹) :=
    iFTC (fun t ht ↦ by
      obtain ⟨ht0, hl⟩ := h1 t (uIcc_of_le hy ▸ ht)
      have h := Real.hasDerivAt_log ht0; exact ((h.log hl).sub (h.inv hl)).congr_deriv (by dsimp [Kr]; field_simp [ht0, hl]; ring)) hI
  have hT : II (fun t ↦ Kr t * θ t) x y := by
    rw [II, intervalIntegrable_iff_integrableOn_Icc_of_le hy]
    exact (integrableOn_mul_sum_Icc (m := 0) a (by linarith : 0 ≤ x) hKc.integrableOn_Icc).congr_fun (fun _ _ ↦ by dsimp only; rw [hth]) measurableSet_Icc
  rw [show (∫ t in Ioc x y, deriv f t * θ t) = -(∫ t in x..y, Kr t * θ t) by
    rw [← integral_of_le hy, ← iNeg]; exact iCg fun t ht ↦ by rw [(hdf t (uIcc_of_le hy ▸ ht)).deriv]; ring] at hab
  rw [show (∫ t in x..y, (θ t - t) * Kr t) = (∫ t in x..y, Kr t * θ t) - ∫ t in x..y, t * Kr t by
    rw [← iSub hT hI]; exact iCg fun _ _ ↦ by ring, hP, hab]; dsimp [f]
  field_simp [(log_pos (by linarith : 1 < x)).ne', (log_pos (by linarith : 1 < y)).ne', (by linarith : x ≠ 0), (by linarith : y ≠ 0)]; ring

lemma thE : Tendsto (fun t : ℝ ↦ (θ t - t) / (t * log t)) atTop (𝓝 0) := by
  obtain ⟨C, _, hθ⟩ := PNT.thA
  refine squeeze_zero_norm' (a := fun t ↦ C / (log t) ^ 2) ?_
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_log_atTop |>.const_div_atTop C)
  filter_upwards [hθ, eventually_gt_atTop (1 : ℝ)] with t ht ht1
  have htp := z1t ht1; have hlp := log_pos ht1
  rw [na, abs_div, abs_of_pos (mul_pos htp hlp)]
  exact (div_le_div_of_nonneg_right ht (by positivity)).trans_eq (by field_simp [htp.ne', hlp.ne'])

def M : ℝ := Sp 2 - log (log 2) - (θ 2 - 2) / (2 * log 2) + ∫ t in Ioi (2 : ℝ), (θ t - t) * Kr t

lemma pLm : Tendsto (fun y : ℝ ↦ Sp y - log (log y)) atTop (𝓝 M) := by
  have h1 := ((thE.sub (tcn (x := (θ 2 - 2) / (2 * log 2)))).add
    (intervalIntegral_tendsto_integral_Ioi (2 : ℝ) PNT.thI tendsto_id)).add (tcn (x := Sp 2 - log (log 2)))
  rw [show (0 - (θ 2 - 2) / (2 * log 2) + ∫ t in Ioi (2 : ℝ), (θ t - t) * Kr t) + (Sp 2 - log (log 2)) = M by dsimp [M]; ring] at h1
  exact h1.congr' (by filter_upwards [eventually_ge_atTop (2 : ℝ)] with y hy; dsimp only [id_eq]; linarith [rFn (x := 2) le_rfl hy])

lemma rEq {x : ℝ} (hx : 2 ≤ x) :
    Sp x = log (log x) + M + (θ x - x) / (x * log x) - ∫ t in Ioi x, (θ t - t) * Kr t := by
  have heq := tendsto_nhds_unique (pLm.sub (tcn (x := Sp x - log (log x))))
    (((thE.sub (tcn (x := (θ x - x) / (x * log x)))).add
      (intervalIntegral_tendsto_integral_Ioi x (PNT.thI.mono_set (Ioi_subset_Ioi hx)) tendsto_id)).congr'
      (by filter_upwards [eventually_ge_atTop x] with y hy using (rFn hx hy).symm))
  linarith

lemma lSB {u : ℝ} (h1 : u < 1) : 0 ≤ -log (1 - u) - u ∧ -log (1 - u) - u ≤ u ^ 2 / (1 - u) := by
  have h1u : 0 < 1 - u := by linarith
  have hhi := l1 (inv_pos.mpr h1u); rw [Real.log_inv] at hhi
  exact ⟨by linarith [l1 h1u], by linarith [show (1 - u)⁻¹ - 1 - u = u ^ 2 / (1 - u) by field_simp [h1u.ne']; ring]⟩

abbrev bd (δ : ℝ) (n : ℕ) : ℝ := if n.Prime then -log (1 - (n : ℝ) ^ (-(1 + δ))) - (n : ℝ) ^ (-(1 + δ)) else 0
abbrev tele (n : ℕ) : ℝ := if 2 ≤ n then (1 : ℝ) / ((n - 1 : ℕ) * (n : ℝ)) else 0
abbrev bNat (n : ℕ) : ℝ := if n.Prime then -log (1 - 1 / (n : ℝ)) - 1 / (n : ℝ) else 0
def B : ℝ := ∑' n : ℕ, bNat n

lemma bDB {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) : 0 ≤ bd δ n ∧ bd δ n ≤ tele n := by
  dsimp [bd, tele]; split_ifs with hp h2
  · have hp1 : (1 : ℝ) < n := by exact_mod_cast hp.one_lt
    have hnp := z1t hp1
    have hule : (n : ℝ) ^ (-(1 + δ)) ≤ 1 / n := by rw [one_div, ← rpow_neg_one]; exact rpow_le_rpow_of_exponent_le hp1.le (by linarith)
    have hbd := lSB (hule.trans_lt ((div_lt_one hnp).mpr hp1))
    have h1pos : 0 < 1 - (1 : ℝ) / n := sub_pos.mpr ((div_lt_one hnp).mpr hp1)
    refine ⟨hbd.1, hbd.2.trans ((by gcongr : ((n : ℝ) ^ (-(1 + δ))) ^ 2 / (1 - (n : ℝ) ^ (-(1 + δ))) ≤ (1 / n) ^ 2 / (1 - 1 / n)).trans_eq ?_)⟩
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; field_simp [hnp.ne', (by linarith : (n : ℝ) - 1 ≠ 0)]
  · exact absurd hp.two_le h2
  · exact ⟨le_rfl, by positivity⟩
  · exact ⟨le_rfl, le_rfl⟩

lemma tSm (N : ℕ) (hN : 1 ≤ N) :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k + N : ℕ) * (k + N + 1 : ℕ))) (1 / (N : ℝ)) := by
  let f (k : ℕ) := (1 : ℝ) / ((k + N : ℕ) : ℝ)
  rw [hasSum_iff_tendsto_nat_of_nonneg fun _ ↦ by positivity]
  have hsum m : (∑ k ∈ Finset.range m, (1 : ℝ) / ((k + N : ℕ) * (k + N + 1 : ℕ))) = f 0 - f m := by
    have hpt k : (1 : ℝ) / ((k + N : ℕ) * (k + N + 1 : ℕ)) = f k - f (k + 1) := by
      have h1 : (0 : ℝ) < (k + N : ℕ) := ncp (by omega)
      have h2 : (0 : ℝ) < ((k + 1) + N : ℕ) := ncp (by omega)
      dsimp [f]; rw [show (k + N + 1 : ℕ) = (k + 1) + N by omega]; push_cast; field_simp [h1.ne', h2.ne']; ring
    simp_rw [hpt, Finset.sum_range_sub' f m]
  simp_rw [hsum]
  have h0 : Tendsto f atTop (𝓝 0) := (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N)).const_div_atTop 1
  simpa [f] using tendsto_const_nhds.sub h0

lemma bNB (n : ℕ) : 0 ≤ bNat n ∧ bNat n ≤ tele n := by simpa [bNat, bd, add_zero, rpow_neg_one, one_div] using bDB le_rfl n

lemma sTl : Summable tele := by
  rw [← summable_nat_add_iff 2]
  exact (tSm 1 le_rfl).summable.congr fun k ↦ by simp [tele]; left; ring

lemma sBN : Summable bNat := Summable.of_nonneg_of_le (fun n ↦ (bNB n).1) (fun n ↦ (bNB n).2) sTl

lemma bTB {x : ℝ} (hx : 2 ≤ x) : B - (∑ p ∈ Pr x, (-log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ))) ≤ 2 / x := by
  let N := ⌊x⌋₊; have hfl : 2 ≤ N := Nat.le_floor hx
  have hsum : (∑ p ∈ Pr x, (-log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ))) = ∑ n ∈ Finset.range (N + 1), bNat n := by
    rw [Pr, Nat.primesLE_eq_filter_Ioc_zero, sum_filter, Finset.range_eq_Ico,
      show Finset.Ico 0 (N + 1) = insert 0 (Finset.Ioc 0 N) by ext; simp only [Finset.mem_Ico, Finset.mem_insert, fO]; omega,
      sum_insert (by simp), show bNat 0 = 0 by simp [bNat], zero_add]
  rw [hsum, show B - ∑ n ∈ Finset.range (N + 1), bNat n = ∑' k : ℕ, bNat (k + (N + 1)) by dsimp [B]; linarith [sBN.sum_add_tsum_nat_add (N + 1)]]
  have hle : ∑' k : ℕ, bNat (k + (N + 1)) ≤ 1 / (N : ℝ) := by
    rw [← (tSm N (by omega)).tsum_eq]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) ((summable_nat_add_iff _).mpr sBN) (tSm N (by omega)).summable
    have h2 := (bNB (k + (N + 1))).2; dsimp [tele] at h2; rw [if_pos (by omega)] at h2
    exact h2.trans_eq (by rw [show k + (N + 1) = k + N + 1 by omega])
  refine hle.trans ?_; rw [div_le_div_iff₀ (ncp (by omega)) (by linarith)]
  have h2fl : (2 : ℝ) ≤ N := by exact_mod_cast hfl
  linarith [Nat.lt_floor_add_one x]

abbrev fl (u : ℝ) : ℝ := log u * exp (-u)
abbrev pw (δ t : ℝ) : ℝ := t ^ (-δ - 1)
abbrev ps (δ : ℝ) : ℝ := ∑' n : ℕ, if n.Prime then (n : ℝ) ^ (-(1 + δ)) else 0

lemma iLE : ∫ t in Ioi (0 : ℝ), fl t = -γ := by
  have heq := ((Complex.hasDerivAt_GammaIntegral (s := 1) (by simp)).congr_of_eventuallyEq (by
    filter_upwards [(isOpen_lt ccs continuous_re).mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re)] with z hz using Complex.Gamma_eq_integral hz)).unique
    Complex.hasDerivAt_Gamma_one
  rw [show (∫ t : ℝ in Ioi (0 : ℝ), (t : ℂ) ^ ((1 : ℂ) - 1) * ((log t : ℂ) * (exp (-t) : ℂ))) = ((∫ t in Ioi (0 : ℝ), fl t : ℝ) : ℂ) from
    (sCg mI fun _ _ ↦ by simp [fl, ofReal_mul]).trans integral_ofReal] at heq
  exact_mod_cast heq

lemma lEI : InO fl (Ioi 0) := by
  have hm : AEStronglyMeasurable fl volume := (mL.mul (continuous_exp.comp continuous_neg).measurable).aestronglyMeasurable
  rw [← iUU zero_le_one]; refine IntegrableOn.union ?_ ?_
  · refine ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).1.const_mul 2).mono' hm.restrict ?_
    filter_upwards [aIc] with u hu
    rw [nrm (exp_pos _).le, abs_of_nonpos (log_nonpos hu.1.le hu.2)]
    have h1 := (l1 (rpow_pos_of_pos hu.1 (-(1 / 2 : ℝ)))).trans (by linarith : u ^ (-(1 / 2 : ℝ)) - 1 ≤ u ^ (-(1 / 2 : ℝ)))
    rw [log_rpow hu.1] at h1
    exact (mul_le_mul (by linarith : -log u ≤ 2 * u ^ (-(1 / 2 : ℝ))) (exp_le_one_iff.mpr (by linarith [hu.1])) (exp_pos _).le (by have := hu.1; positivity)).trans_eq (mul_one _)
  · refine ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 1).const_mul 2).mono' hm.restrict ?_
    filter_upwards [aI] with u hu
    rw [nrm (exp_pos _).le, abs_of_nonneg (log_nonneg hu.le)]
    exact (mlr (by linarith [l1 (z1t hu), add_one_le_exp (u / 2)] : log u ≤ 2 * exp (u / 2)) (exp_pos _).le).trans_eq (by rw [mul_assoc, ← exp_add]; congr 2; ring)

lemma zLm : Tendsto (fun δ : ℝ ↦ log (ζ (1 + (δ : ℂ))).re + log δ) (𝓝[>] 0) (𝓝 0) := by
  have hz1 : Tendsto (fun δ : ℝ ↦ (ζ₁ (1 + (δ : ℂ))).re) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun δ : ℝ ↦ (ζ₁ (1 + (δ : ℂ))).re := continuous_re.comp (dz1.continuous.comp (by fun_prop))
    have h0 := hc.tendsto 0; simp only [ofReal_zero, add_zero, ζ₁, riemannZeta₁_one, one_re] at h0; exact h0.mono_left nw
  refine (by simpa [Function.comp_def, Real.log_one] using (continuousAt_log one_ne_zero).tendsto.comp hz1 :
    Tendsto (fun δ : ℝ ↦ log (ζ₁ (1 + (δ : ℂ))).re) (𝓝[>] 0) (𝓝 0)).congr' ?_
  filter_upwards [sw, hz1.eventually (Ioi_mem_nhds zero_lt_one)] with δ hδ hpos
  have hmul : (ζ₁ (1 + (δ : ℂ))).re = δ * (ζ (1 + (δ : ℂ))).re := by
    have h := z1eq (rne (by simp; linarith [mem_Ioi.mp hδ] : ((1 : ℂ) + (δ : ℂ)).re ≠ (1 : ℂ).re)); rw [add_sub_cancel_left] at h
    simpa using congrArg re (show ζ₁ (1 + (δ : ℂ)) = (δ : ℂ) * ζ (1 + (δ : ℂ)) by rw [h, mul_inv_cancel_left₀ (cne (mem_Ioi.mp hδ).ne')])
  rw [hmul, log_mul (mem_Ioi.mp hδ).ne' (pos_of_mul_pos_right (hmul ▸ hpos) (mem_Ioi.mp hδ).le).ne', add_comm]

lemma euS {δ : ℝ} (hδ : 0 < δ) : log (ζ (1 + (δ : ℂ))).re = ps δ + ∑' n : ℕ, bd δ n := by
  let r (n : ℕ) := (n : ℝ) ^ (-(1 + δ))
  have heul := riemannZeta_eulerProduct_exp_log (s := 1 + (δ : ℂ)) (by simp; exact hδ)
  have hlog (p : Nat.Primes) : -Complex.log (1 - (p : ℂ) ^ (-(1 + (δ : ℂ)))) = ((-log (1 - r p) : ℝ) : ℂ) := by
    have hpp : (0 : ℝ) < (p : ℕ) := ncp p.prop.pos
    have hlt1 : r p < 1 := rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by linarith)
    rw [show (p : ℂ) ^ (-(1 + (δ : ℂ))) = ((r p : ℝ) : ℂ) by
      rw [show -(1 + (δ : ℂ)) = ((-(1 + δ) : ℝ) : ℂ) by push_cast; ring, ← ofReal_natCast, ofReal_cpow hpp.le],
      ← ofReal_one, ← ofReal_sub, ← ofReal_log (by linarith), ofReal_neg]
  have h1sum : Summable (fun n : ℕ ↦ if n.Prime then (n : ℝ) ^ (-(1 + δ)) else 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun n ↦ by
      split_ifs with hp
      · simp only [LSeries.term, if_neg hp.ne_zero, Pi.one_apply, norm_div, norm_one, nCp hp.pos, add_re, one_re, ofReal_re]
        rw [one_div, rpow_neg (Nat.cast_nonneg n)]
      · exact norm_nonneg _) ((LSeriesSummable_one_iff (s := (1 + δ : ℂ))).mpr (by simp; exact hδ)).norm
  have h2sum := Summable.of_nonneg_of_le (fun n ↦ (bDB hδ.le n).1) (fun n ↦ (bDB hδ.le n).2) sTl
  have hS : (∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-(1 + (δ : ℂ))))) =
      (((∑' n : ℕ, if n.Prime then -log (1 - r n) else 0) : ℝ) : ℂ) := by
    simp_rw [hlog]; rw [← Complex.ofReal_tsum]; congr 1
    rw [← tsum_subtype_eq_of_support_subset (s := {n : ℕ | n.Prime}) (fun n hn ↦ by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hn; exact hn.1)]
    exact tsum_congr fun p ↦ by simp [p.prop]
  rw [hS, ← ofReal_exp] at heul
  have hre := congrArg re heul; simp only [ofReal_re] at hre
  rw [← hre, Real.log_exp, ps, ← h1sum.tsum_add h2sum]; exact tsum_congr fun n ↦ by dsimp [bd, r]; split_ifs <;> ring

lemma bLm : Tendsto (fun δ : ℝ ↦ ∑' n : ℕ, bd δ n) (𝓝[>] 0) (𝓝 B) := by
  refine tendsto_tsum_of_dominated_convergence sTl (fun n ↦ ?_) ?_
  · dsimp [bd, bNat]; by_cases hp : n.Prime
    · simp only [if_pos hp]; have hp1 : (1 : ℝ) < n := by exact_mod_cast hp.one_lt
      have hnp := z1t hp1
      have hpow : Tendsto (fun δ : ℝ ↦ (n : ℝ) ^ (-(1 + δ))) (𝓝[>] 0) (𝓝 (1 / (n : ℝ))) := by
        have hc : Continuous fun δ : ℝ ↦ (n : ℝ) ^ (-(1 + δ)) := continuous_const.rpow (continuous_const.add continuous_id).neg fun _ ↦ Or.inl hnp.ne'
        simpa [one_div, rpow_neg_one] using (hc.tendsto 0).mono_left nw
      exact (((continuousAt_log (sub_pos.mpr ((div_lt_one hnp).mpr hp1)).ne').tendsto.comp (tendsto_const_nhds.sub hpow)).neg).sub hpow
    · simp only [if_neg hp]; exact tcn
  · filter_upwards [sw] with δ hδ n; have hbd := bDB (le_of_lt hδ) n; rw [rabs hbd.1]; exact hbd.2

lemma rMs : Measurable Sp :=
  Monotone.measurable fun _ _ h ↦ sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono (Nat.floor_mono h)) fun _ _ _ ↦ by positivity

lemma SpLe {δ t : ℝ} (hδ : 0 < δ) (ht : 1 ≤ t) : Sp t ≤ (1 + 2 / δ) * t ^ (δ / 2) := by
  have hfl : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht)
  have htp : 0 < t := by linarith
  have h1 : Sp t ≤ 1 + log ⌊t⌋₊ := by
    rw [spI]; refine (sum_le_sum fun _ _ ↦ by split_ifs <;> [exact le_rfl; positivity]).trans ?_
    rw [show Finset.Ioc 0 ⌊t⌋₊ = I1 ⌊t⌋₊ by ext; simp only [I1, fO, fI]; omega]; exact ZB.hBd ⌊t⌋₊ hfl
  have h2 : log ⌊t⌋₊ ≤ log t := log_le_log (ncp (by omega)) (Nat.floor_le htp.le)
  have h3 : log t ≤ (2 / δ) * t ^ (δ / 2) := (lpow htp (by positivity : 0 < δ / 2)).trans_eq (by ring)
  nlinarith [one_le_rpow ht (by positivity : 0 ≤ δ / 2)]

lemma SpInt {δ : ℝ} (hδ : 0 < δ) : InO (fun t : ℝ ↦ Sp t * pw δ t) (Ioi 2) :=
  ((rI (by linarith : -δ / 2 - 1 < -1) two_pos).const_mul (1 + 2 / δ)).mono'
    (rMs.mul (measurable_id.pow_const _)).aestronglyMeasurable.restrict (by
      filter_upwards [aI] with t ht; have htp := two_pos.trans ht
      rw [rabs (mul_nonneg (mSp t) (rpow_nonneg htp.le _))]
      calc Sp t * pw δ t ≤ ((1 + 2 / δ) * t ^ (δ / 2)) * pw δ t := by gcongr; exact SpLe hδ (by linarith)
        _ = (1 + 2 / δ) * t ^ (-δ / 2 - 1) := by dsimp [pw]; rw [mul_assoc, ← rpow_add htp]; congr 2; ring)

lemma pDi {δ : ℝ} (hδ : 0 < δ) : ps δ = δ * ∫ t in Ioi (2 : ℝ), Sp t * pw δ t := by
  let a (n : ℕ) : ℝ := if n.Prime then 1 / (n : ℝ) else 0
  have hsum t : (∑ k ∈ I1 ⌊t⌋₊, a k) = Sp t := by
    rw [spI]; exact sum_congr (by ext; simp only [I1, fI, fO]; omega) fun _ _ ↦ rfl
  have hO := IsBigO.of_bound (1 + 2 / δ) (f := fun n : ℕ ↦ ∑ j ∈ I1 n, a j) (g := fun n : ℕ ↦ (n : ℝ) ^ (δ / 2)) (l := atTop) (by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hs := hsum n; rw [Nat.floor_natCast] at hs
    rw [hs, rabs (mSp n), rabs (rpow_nonneg (by linarith) _)]; exact SpLe hδ h1)
  have hab := congrArg re (lMI a (r := δ / 2) (by positivity) (s := (δ : ℂ)) (by simp; linarith) hO
    (fun _ ↦ by dsimp [a]; split_ifs <;> positivity))
  have hLhs : (LSeries (fun n ↦ (a n : ℂ)) (δ : ℂ)).re = ps δ := by
    have ht (n : ℕ) : LSeries.term (fun k ↦ (a k : ℂ)) (δ : ℂ) n = ((if n.Prime then (n : ℝ) ^ (-(1 + δ)) else 0 : ℝ) : ℂ) := by
      by_cases hp : n.Prime
      · have hnp : (0 : ℝ) < n := ncp hp.pos
        simp only [LSeries.term, a, if_neg hp.ne_zero, if_pos hp]
        rw [← ofReal_natCast, ← ofReal_cpow hnp.le, ← ofReal_div]; congr 1
        rw [one_div, dmi, ← rpow_neg_one, ← rpow_neg hnp.le, ← rpow_add hnp]; congr 1; ring
      · simp [LSeries.term, a, hp]
    rw [LSeries, ps]; simp_rw [ht, ← Complex.ofReal_tsum, ofReal_re]
  have hRhs : ((δ : ℂ) * ∫ t in Ioi (1 : ℝ), (∑ k ∈ I1 ⌊t⌋₊, (a k : ℂ)) * (t : ℂ) ^ (-((δ : ℂ) + 1))).re =
      δ * ∫ t in Ioi (2 : ℝ), Sp t * pw δ t := by
    have hi : (∫ t in Ioi (1 : ℝ), (∑ k ∈ I1 ⌊t⌋₊, (a k : ℂ)) * (t : ℂ) ^ (-((δ : ℂ) + 1))) = ((∫ t in Ioi (1 : ℝ), Sp t * pw δ t : ℝ) : ℂ) :=
      (sCg mI fun t ht ↦ by
        rw [show -((δ : ℂ) + 1) = ((-δ - 1 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow (zero_le_one.trans ht.le), ← ofReal_sum, ← ofReal_mul, hsum]; rfl).trans integral_ofReal
    rw [hi, ← ofReal_mul, ofReal_re]; congr 1
    have hz0 : ∀ t ∈ Ioo (1 : ℝ) 2, Sp t * pw δ t = 0 := fun t ht ↦ by
      rw [Sp, Pr, (Nat.floor_eq_iff (n := 1) (by linarith [ht.1])).mpr ⟨by norm_num; exact ht.1.le, by norm_num; exact ht.2⟩, show Nat.primesLE 1 = ∅ by decide]; simp
    rw [← iUU (by norm_num : (1 : ℝ) ≤ 2),
      setIntegral_union Ioc_disjoint_Ioi_same mI (((integrableOn_zero (μ := volume) (s := Ioo (1 : ℝ) 2)).congr_fun (fun t ht ↦ (hz0 t ht).symm) measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Ioc.symm) (SpInt hδ),
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_eq_zero_of_forall_eq_zero hz0, zero_add]
  rwa [hLhs, hRhs] at hab

lemma mbg : M + B = γ := by
  let g (t : ℝ) := Sp t - log (log t); let L2 := log 2; let e (δ u : ℝ) := exp (u / δ); let J (δ : ℝ) := Ioi (δ * L2)
  let K (δ u : ℝ) := (g (e δ u) + log u) * exp (-u)
  have hL2 : 0 < L2 := log_pos one_lt_two
  have hgm : Measurable g := rMs.sub (mL.comp mL)
  have heM δ : Measurable (e δ) := (continuous_exp.comp (continuous_id.div_const δ)).measurable
  have heN : Measurable fun u : ℝ ↦ exp (-u) := (continuous_exp.comp continuous_neg).measurable
  obtain ⟨A₀, hA₀⟩ := Metric.tendsto_atTop.mp pLm 1 one_pos
  let B₀ := max A₀ 2; let C₀ := Sp B₀ + |log L2| + |log (log B₀)| + |M| + 1
  have hC0 : 0 ≤ C₀ := by have := mSp B₀; dsimp [C₀]; positivity
  have hgb : ∀ t > 2, |g t| ≤ C₀ := fun t ht ↦ by
    by_cases h : B₀ ≤ t
    · have := hA₀ t ((le_max_left A₀ 2).trans h); rw [Real.dist_eq] at this
      dsimp [g, C₀]; linarith [abs_sub_abs_le_abs_sub (Sp t - log (log t)) M, mSp B₀, abs_nonneg (log L2), abs_nonneg (log (log B₀))]
    · push Not at h
      have h1 : Sp t ≤ Sp B₀ := sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono (Nat.floor_mono h.le)) fun _ _ _ ↦ by positivity
      have hl1 := log_le_log hL2 (log_le_log two_pos ht.le)
      have hl2 := log_le_log (log_pos (by linarith)) (log_le_log (by linarith) h.le)
      have h2 : |log (log t)| ≤ |log L2| + |log (log B₀)| :=
        abs_le.mpr ⟨by linarith [neg_abs_le (log L2), abs_nonneg (log (log B₀))], by linarith [le_abs_self (log (log B₀)), abs_nonneg (log L2)]⟩
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (mSp t)]; dsimp [C₀]; linarith [abs_nonneg M])
  have he2 {δ u : ℝ} (hδ : 0 < δ) (hu : δ * L2 < u) : 2 < e δ u := by
    rw [← exp_log two_pos]; exact exp_lt_exp.mpr ((lt_div_iff₀ hδ).mpr (by linarith))
  have hs {δ : ℝ} (hδ : 0 < δ) : ps δ + log δ = (∫ u in J δ, K δ u) + (1 - exp (-(δ * L2))) * log δ := by
    have himg : e δ '' J δ = Ioi 2 := by
      ext t; simp only [mem_image, J, mem_Ioi]; constructor
      · rintro ⟨u, hu, rfl⟩; exact he2 hδ hu
      · intro ht; exact ⟨δ * log t, by nlinarith [log_lt_log two_pos ht], by dsimp [e]; rw [mul_div_cancel_left₀ _ hδ.ne', exp_log (two_pos.trans ht)]⟩
    have hch := integral_image_eq_integral_abs_deriv_smul (s := J δ) (f := e δ) (f' := fun u ↦ e δ u / δ) (g := fun t ↦ Sp t * pw δ t) mI
      (fun u _ ↦ ((hasDerivAt_id u).div_const δ |>.exp).hasDerivWithinAt.congr_deriv (by dsimp [e]; ring))
      (fun _ _ _ _ h ↦ (div_left_inj' hδ.ne').mp (exp_injective h))
    rw [himg] at hch
    have hpt : ∀ u ∈ J δ, |e δ u / δ| • (Sp (e δ u) * pw δ (e δ u)) = δ⁻¹ * (K δ u - log δ * exp (-u)) := fun u hu ↦ by
      have hup := lt_trans (mul_pos hδ hL2) hu
      rw [smul_eq_mul, abs_of_pos (div_pos (exp_pos _) hδ), pw, rpow_def_of_pos (exp_pos _), Real.log_exp]
      have hexp : e δ u * exp (u / δ * (-δ - 1)) = exp (-u) := by dsimp [e]; rw [← exp_add]; congr 1; field_simp [hδ.ne']; ring
      dsimp [K, g]; rw [show log (log (e δ u)) = log u - log δ by dsimp [e]; rw [Real.log_exp, log_div hup.ne' hδ.ne']]
      linear_combination δ⁻¹ * Sp (e δ u) * hexp
    have hi1 : InO (fun u ↦ g (e δ u) * exp (-u)) (J δ) :=
      ((iEN (δ * L2)).const_mul C₀).mono' ((hgm.comp (heM δ)).mul heN).aestronglyMeasurable.restrict (by
        filter_upwards [aI] with u hu; rw [nrm (exp_pos _).le]; exact mlr (hgb _ (he2 hδ hu)) (exp_pos _).le)
    have hi2 : InO (K δ) (J δ) := (hi1.add (lEI.mono_set (Ioi_subset_Ioi (mul_pos hδ hL2).le))).congr_fun (fun _ _ ↦ by dsimp [K, fl]; ring) mI
    rw [pDi hδ, hch, sCg mI hpt, icm, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul,
      integral_sub hi2 ((iEN (δ * L2)).const_mul (log δ)), icm, integral_exp_neg_Ioi]; ring
  have h1 : Tendsto (fun δ : ℝ ↦ ∫ u in J δ, K δ u) (𝓝[>] 0) (𝓝 (M - γ)) := by
    have hl : ∫ u in Ioi (0 : ℝ), (M * exp (-u) + fl u) = M - γ := by
      rw [integral_add ((iEN 0).const_mul M) lEI, icm, integral_exp_neg_Ioi_zero, iLE]; ring
    rw [← hl]
    refine (tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
      (F := fun δ u ↦ (J δ).indicator (K δ) u) (f := fun u ↦ M * exp (-u) + fl u) (fun u ↦ C₀ * exp (-u) + ‖fl u‖)
      (aof fun δ ↦ ((((hgm.comp (heM δ)).add mL).mul heN).indicator mI).aestronglyMeasurable)
      (by filter_upwards [sw] with δ hδ; filter_upwards [aI] with u _
          by_cases hu : δ * L2 < u
          · rw [indicator_of_mem (mem_Ioi.mpr hu)]; dsimp [K, fl]; rw [add_mul]
            have hb : |g (e δ u) * exp (-u)| ≤ C₀ * exp (-u) := by rw [abs_mul, abs_of_pos (exp_pos _)]; exact mlr (hgb _ (he2 hδ hu)) (exp_pos _).le
            linarith [abs_add_le (g (e δ u) * exp (-u)) (log u * exp (-u))]
          · rw [indicator_of_notMem (show u ∉ J δ from hu), norm_zero]; positivity)
      (((iEN 0).const_mul C₀).add lEI.norm) (by
        filter_upwards [aI] with u hu
        have h0 : Tendsto (fun δ : ℝ ↦ δ * L2) (𝓝[>] 0) (𝓝 0) := by simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mul_const L2).mono_left nw
        have hd : Tendsto (fun δ : ℝ ↦ u / δ) (𝓝[>] 0) atTop := by simpa [dmi] using tendsto_inv_nhdsGT_zero.const_mul_atTop hu
        exact (((pLm.comp (tendsto_exp_atTop.comp hd)).mul_const (exp (-u))).add (tcn (x := fl u))).congr' (by
          filter_upwards [h0.eventually (Iio_mem_nhds hu)] with δ hδ; rw [indicator_of_mem (mem_Ioi.mpr hδ)]; dsimp [K, g, e, fl]; ring))).congr' (by
      filter_upwards [sw] with δ hδ
      rw [integral_indicator mI, Measure.restrict_restrict mI, inter_eq_self_of_subset_left (Ioi_subset_Ioi (mul_pos hδ hL2).le)])
  have h2 : Tendsto (fun δ : ℝ ↦ (1 - exp (-(δ * L2))) * log δ) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun δ ↦ L2 * |δ * log δ|) ?_ (by simpa using ((Real.continuous_mul_log.tendsto 0).mono_left nw).abs.const_mul L2)
    filter_upwards [sw] with δ hδ
    rw [na, abs_mul, abs_of_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hδ]))), abs_mul, abs_of_pos (a := δ) hδ]
    exact (mlr (by linarith [add_one_le_exp (-(δ * L2))] : 1 - exp (-(δ * L2)) ≤ δ * L2) (abs_nonneg _)).trans_eq (by ring)
  linarith [tendsto_nhds_unique zLm (((h1.add h2).add bLm).congr' (by filter_upwards [sw] with δ hδ; rw [euS hδ, ← hs hδ]; ring))]

end Mt

lemma fPs {N p : ℕ} (hp : p ∈ Nat.primesLE N) : 0 < 1 - 1 / (p : ℝ) :=
  sub_pos.mpr ((div_lt_one (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos)).mpr (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt))

lemma tng {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : log a - log b ≤ (a - b) / b := by
  rw [← log_div ha.ne' hb.ne', show (a - b) / b = a / b - 1 by field_simp [hb.ne']]; exact l1 (div_pos ha hb)

lemma th1 {x : ℝ} (hx : 3 ≤ x) : 1 < θ x := by
  have h3 : θ 3 = log 6 := by rw [θ, Chebyshev.theta_eq_log_primorial, show ⌊(3 : ℝ)⌋₊ = 3 by norm_num, show primorial 3 = 6 by decide]; norm_num
  exact (((lLe (by norm_num)).mpr (exp_one_lt_three.trans (by norm_num))).trans_eq h3.symm).trans_le (theta_mono hx)

lemma tLP {x : ℝ} (hx : 3 ≤ x) : (∫ t in Ioi x, (θ t - t) * Kr t) ≤ ∫ t in Ioi x, (ψ t - t) * Kr t := by
  have hA := PNT.thI.mono_set (Ioi_subset_Ioi (by linarith : (2 : ℝ) ≤ x))
  have hD : InO (fun t ↦ (ψ t - θ t) * Kr t) (Ioi x) := by
    refine ((rI (by norm_num : -(3 / 2 : ℝ) < -1) (by linarith)).const_mul 4).mono'
      ((psi_mono.measurable.sub theta_mono.measurable).mul krM).aestronglyMeasurable.restrict ?_
    filter_upwards [aI] with t ht
    have htp : 0 < t := by linarith
    have hl : 1 < log t := (lLe htp).mpr (exp_one_lt_three.trans (by linarith))
    have hlp : 0 < log t := by linarith
    have hK0 : 0 ≤ Kr t := by dsimp [Kr]; positivity
    rw [rabs (mul_nonneg (sub_nonneg.mpr (theta_le_psi t)) hK0)]
    have hpow : t.sqrt / t ^ 2 = t ^ (-(3 / 2 : ℝ)) := by rw [sqrt_eq_rpow, ← rpow_natCast t 2, dmi, ← rpow_neg htp.le, ← rpow_add htp]; norm_num
    calc (ψ t - θ t) * Kr t ≤ (2 * t.sqrt * log t) * Kr t := mlr (Chebyshev.psi_sub_theta_le (by linarith)) hK0
      _ = (2 * (t.sqrt / t ^ 2)) * (1 + 1 / log t) := by dsimp [Kr]; field_simp [htp.ne', hlp.ne']
      _ ≤ (2 * (t.sqrt / t ^ 2)) * 2 := by gcongr; linarith [(div_le_one hlp).mpr hl.le]
      _ = 4 * t ^ (-(3 / 2 : ℝ)) := by rw [hpow]; ring
  exact setIntegral_mono_on hA ((hA.add hD).congr_fun (fun _ _ ↦ by dsimp only [Pi.add_apply]; ring) mI) mI fun t ht ↦
    mlr (sub_le_sub_right (theta_le_psi t) t) (by have : 0 < log t := log_pos (by linarith [hx.trans_lt ht]); dsimp [Kr]; positivity)

theorem h2 : ∀ᶠ x : ℝ in atTop,
    log (exp eulerMascheroniConstant * log (Chebyshev.theta x) *
        ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - 1 / (p : ℝ))) ≤
      (∫ t in Ioi x, (Chebyshev.psi t - t) * ((1 / log t + 1 / (log t) ^ 2) / t ^ 2)) + 4 / x := by
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
  have hx2 : 2 ≤ x := by linarith
  have hprod := prod_pos (s := Pr x) fun _ hp ↦ fPs hp
  have hlogp := log_pos (th1 hx)
  rw [log_mul (mul_ne_zero (exp_pos _).ne' hlogp.ne') hprod.ne', log_mul (exp_pos _).ne' hlogp.ne',
    Real.log_exp, Real.log_prod fun _ hp ↦ (fPs hp).ne',
    show (∑ p ∈ Pr x, log (1 - 1 / (p : ℝ))) = -(∑ p ∈ Pr x, (-log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ))) - Sp x by
      rw [← sum_neg_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring,
    Mt.rEq hx2]
  have hlp : 0 < log x := log_pos (by linarith)
  have hshift := (tng hlogp hlp).trans ((div_le_div_of_nonneg_right (tng (by linarith [th1 hx]) (by linarith)) hlp.le).trans_eq (div_div ..))
  linarith [Mt.bTB hx2, Mt.mbg, tLP hx, show 2 / x ≤ 4 / x by gcongr; norm_num]

end OMA_LagariasMertens

end

theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_R1_H2_R1_H1_R1_H1_R1.H2 :=
  OMA_LagariasMertens.h2
