import OMAStatements.S_mo_466051
import Mathlib

open MeasureTheory Set Filter Topology Real
open scoped Real

namespace OMA.P_mo_466051
open OMA.S_mo_466051

noncomputable def aT (n : ℕ) (u : ℝ) : ℝ :=
  (2 * π ^ 2 * ((n : ℝ) + 1) ^ 4 * exp (9 * u) - 3 * π * ((n : ℝ) + 1) ^ 2 * exp (5 * u)) *
    exp (-(π * ((n : ℝ) + 1) ^ 2 * exp (4 * u)))
noncomputable def KK (lam : ℝ) : ℝ := 120 * π ^ 2 * exp (|lam| ^ 3 + π + 2)
noncomputable def BB (lam : ℝ) : ℝ := KK lam * ∑' n : ℕ, exp (-(n : ℝ))
noncomputable def gg (lam u : ℝ) : ℝ := exp (lam * u ^ 2) * Phi u
noncomputable def ff (lam : ℝ) (z : ℂ) (u : ℝ) : ℂ := (gg lam u : ℂ) * (Complex.sin (z * u) / u)
noncomputable def CC (r : ℝ) : ℝ := ((r + 1) / 2 * log ((r + 1) / 2) - (r + 1) / 2) / 2

lemma aT_bd (lam : ℝ) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    exp (lam * u ^ 2) * |aT n u| ≤ KK lam * exp (-(n : ℝ)) * exp (-(exp (4 * u) / 2)) := by
  set m : ℝ := (n : ℝ) + 1; have hm1 : 1 ≤ m := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpi3 := pi_gt_three; have hpi0 := pi_pos
  set t := exp (4 * u)
  have h4u : 4 * u + 1 ≤ t := add_one_le_exp (4 * u)
  have hu3 : u ^ 3 ≤ 3 / 32 * t := by have h := pow_div_factorial_le_exp (4 * u) (by linarith) 3; norm_num [Nat.factorial] at h; nlinarith
  have h1 : |2 * π ^ 2 * m ^ 4 * exp (9 * u) - 3 * π * m ^ 2 * exp (5 * u)| ≤ 5 * π ^ 2 * m ^ 4 * exp (9 * u) := by
    have hq : 3 * π * m ^ 2 * exp (5 * u) ≤ 3 * π ^ 2 * m ^ 4 * exp (9 * u) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith : π ≤ π ^ 2) (by norm_num))
        (pow_le_pow_right₀ hm1 (by norm_num)) (by positivity) (by positivity))
        (exp_le_exp.2 (by linarith)) (by positivity) (by positivity)
    rw [abs_le]; constructor <;> nlinarith [show 0 ≤ 3 * π * m ^ 2 * exp (5 * u) by positivity]
  have hlam : lam * u ^ 2 ≤ |lam| ^ 3 + 3 / 32 * t := by
    have e1 := mul_le_mul_of_nonneg_right (le_abs_self lam) (sq_nonneg u)
    have e2 : |lam| * u ^ 2 ≤ |lam| ^ 3 + u ^ 3 := by
      have hl := abs_nonneg lam
      rcases le_total |lam| u with h | h
      · nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg u), pow_nonneg hl 3]
      · nlinarith [mul_le_mul h h hu hl, pow_nonneg hu 3, mul_le_mul_of_nonneg_left (mul_le_mul h h hu hl) hl]
    linarith
  have h4 : m ^ 4 ≤ 24 * exp m := by have h := pow_div_factorial_le_exp m (by linarith) 4; norm_num [Nat.factorial] at h; linarith
  have hexpo : |lam| ^ 3 + 3 / 32 * t + m + 9 / 4 * t + -(π * m ^ 2 * t) ≤ |lam| ^ 3 + π + 2 + -m + -(t / 2) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hpi3.le) (by linarith : (0 : ℝ) ≤ t),
      mul_nonneg hpi0.le (mul_nonneg (by nlinarith : (0 : ℝ) ≤ m ^ 2 - 1) (by linarith : (0 : ℝ) ≤ t - 1)),
      mul_nonneg (sub_nonneg.2 hpi3.le) (sq_nonneg m), mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1) (by linarith : (0 : ℝ) ≤ m)]
  have hB : |2 * π ^ 2 * m ^ 4 * exp (9 * u) - 3 * π * m ^ 2 * exp (5 * u)| ≤ 5 * π ^ 2 * (24 * exp m) * exp (9 / 4 * t) :=
    h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h4 (by positivity)) (exp_le_exp.2 (by linarith)) (by positivity) (by positivity))
  have hc : exp (lam * u ^ 2) * |aT n u| ≤ KK lam * exp (-m) * exp (-(t / 2)) :=
    calc _ = exp (lam * u ^ 2) * |2 * π ^ 2 * m ^ 4 * exp (9 * u) - 3 * π * m ^ 2 * exp (5 * u)| * exp (-(π * m ^ 2 * t)) := by
          unfold aT; rw [abs_mul, abs_of_pos (exp_pos _)]; ring
      _ ≤ exp (|lam| ^ 3 + 3 / 32 * t) * (5 * π ^ 2 * (24 * exp m) * exp (9 / 4 * t)) * exp (-(π * m ^ 2 * t)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (exp_le_exp.2 hlam) hB (abs_nonneg _) (exp_pos _).le) (exp_pos _).le
      _ = 120 * π ^ 2 * exp (|lam| ^ 3 + 3 / 32 * t + m + 9 / 4 * t + -(π * m ^ 2 * t)) := by simp only [exp_add]; ring
      _ ≤ 120 * π ^ 2 * exp (|lam| ^ 3 + π + 2 + -m + -(t / 2)) := mul_le_mul_of_nonneg_left (exp_le_exp.2 hexpo) (by positivity)
      _ = _ := by unfold KK; simp only [exp_add]; ring
  exact hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) (by unfold KK; positivity)) (exp_pos _).le)

lemma aT_abs (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : |aT n u| ≤ KK 0 * exp (-(n : ℝ)) * exp (-(exp (4 * u) / 2)) := by
  simpa using aT_bd 0 n hu

lemma BB_nn (lam : ℝ) : 0 ≤ BB lam := mul_nonneg (by unfold KK; positivity) (tsum_nonneg fun _ => (exp_pos _).le)

lemma gg_bd (lam : ℝ) {u : ℝ} (hu : 0 ≤ u) : ‖(gg lam u : ℂ)‖ ≤ BB lam * exp (-(exp (4 * u) / 2)) := by
  rw [Complex.norm_real, norm_eq_abs, gg]; change |exp (lam * u ^ 2) * ∑' n : ℕ, aT n u| ≤ _
  rw [← tsum_mul_left, ← norm_eq_abs]
  refine tsum_of_norm_bounded ((summable_exp_neg_nat.hasSum.mul_left (KK lam)).mul_right _) fun n => ?_
  rw [norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]; exact aT_bd lam n hu

lemma gg_pos (lam : ℝ) {u : ℝ} (hu : 0 ≤ u) : 0 < gg lam u := by
  have hp n : 0 < aT n u := by
    unfold aT; refine mul_pos ?_ (exp_pos _)
    have hm : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpi3 := pi_gt_three; have e5 := exp_pos (5 * u)
    have k1 : 3 * π * ((n : ℝ) + 1) ^ 2 * exp (5 * u) < 2 * π ^ 2 * ((n : ℝ) + 1) ^ 2 * exp (5 * u) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by nlinarith) (by positivity)) e5
    have k2 : 2 * π ^ 2 * ((n : ℝ) + 1) ^ 2 * exp (5 * u) ≤ 2 * π ^ 2 * ((n : ℝ) + 1) ^ 4 * exp (9 * u) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (by norm_num)) (by positivity)) (exp_le_exp.2 (by linarith)) e5.le (by positivity)
    linarith
  have hs : Summable (fun n => aT n u) := Summable.of_norm_bounded ((summable_exp_neg_nat.mul_left (KK 0)).mul_right _) fun n => by rw [norm_eq_abs]; exact aT_abs n hu
  exact mul_pos (exp_pos _) (hs.tsum_pos (fun n => (hp n).le) 0 (hp 0))

lemma gg_cont (lam : ℝ) : ContinuousOn (gg lam) (Ioi 0) :=
  ((by fun_prop : Continuous fun u : ℝ => exp (lam * u ^ 2)).continuousOn).mul <|
    continuousOn_tsum (u := fun n : ℕ => KK 0 * exp (-(n : ℝ))) (fun n => (by unfold aT; fun_prop : Continuous (aT n)).continuousOn)
      (summable_exp_neg_nat.mul_left _) fun n u hu => by
        rw [norm_eq_abs]
        refine (aT_abs n hu.le).trans ?_
        have h1 : exp (-(exp (4 * u) / 2)) ≤ 1 := exp_le_one_iff.2 (by linarith [exp_pos (4 * u)])
        have h0 : 0 ≤ KK 0 * exp (-(n : ℝ)) := mul_nonneg (by unfold KK; positivity) (exp_pos _).le
        nlinarith

lemma norm_cos_le (w : ℂ) : ‖Complex.cos w‖ ≤ exp ‖w‖ := by
  have e (c : ℂ) (hc : ‖c‖ = ‖w‖) : ‖Complex.exp c‖ ≤ exp ‖w‖ := (Complex.norm_exp_le_exp_norm _).trans (by rw [hc])
  have h3 : ‖2 * Complex.cos w‖ ≤ 2 * exp ‖w‖ := by
    rw [Complex.two_cos]; exact (norm_add_le _ _).trans (by linarith [e (w * Complex.I) (by simp), e (-w * Complex.I) (by simp)])
  rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at h3; linarith

lemma sin_div_bd (z : ℂ) {u : ℝ} (hu : 0 < u) : ‖Complex.sin (z * u) / u‖ ≤ ‖z‖ * exp (‖z‖ * u) := by
  have hn : ‖z * (u : ℂ)‖ = ‖z‖ * u := by rw [norm_mul, Complex.norm_real, norm_eq_abs, abs_of_pos hu]
  have nsl (w : ℂ) : ‖Complex.sin w‖ ≤ ‖w‖ * exp ‖w‖ := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := exp ‖w‖ * ‖w‖)
      (fun x _ => ((hasDerivAt_mul_const (x := (x : ℂ)) w).csin).comp_ofReal.hasDerivWithinAt)
      (fun x hx => by
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ((norm_cos_le _).trans (exp_le_exp.2 ?_)) (norm_nonneg _)
        rw [norm_mul, Complex.norm_real, norm_eq_abs, abs_of_nonneg hx.1]; nlinarith [mul_le_mul_of_nonneg_right hx.2.le (norm_nonneg w)])
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.sin_zero, sub_zero] at h; linarith
  rw [norm_div, Complex.norm_real, norm_eq_abs, abs_of_pos hu, div_le_iff₀ hu]; linarith [hn ▸ nsl (z * u)]

lemma dec_le r (hr : 0 ≤ r) u : exp (-(exp (4 * u) / 2)) * exp (r * u) ≤ exp (CC r) * exp (-u) := by
  rw [← exp_add, ← exp_add]; refine exp_le_exp.2 ?_
  have ha : 0 < (r + 1) / 2 := by linarith
  have h := add_one_le_exp (4 * u - log ((r + 1) / 2)); rw [exp_sub, exp_log ha, le_div_iff₀ ha] at h
  unfold CC; nlinarith

lemma dec_int r (hr : 0 ≤ r) : IntegrableOn (fun u => exp (-(exp (4 * u) / 2)) * exp (r * u)) (Ioi 0) :=
  ((integrableOn_exp_neg_Ioi 0).const_mul _).mono' (by fun_prop : Continuous fun u => exp (-(exp (4 * u) / 2)) * exp (r * u)).aestronglyMeasurable
    (Eventually.of_forall fun u => by rw [norm_eq_abs, abs_of_pos (by positivity)]; exact dec_le r hr u)

lemma ff_bd lam z {u : ℝ} (hu : 0 < u) : ‖ff lam z u‖ ≤ BB lam * ‖z‖ * (exp (-(exp (4 * u) / 2)) * exp (‖z‖ * u)) := by
  unfold ff; rw [norm_mul]
  exact (mul_le_mul (gg_bd lam hu.le) (sin_div_bd z hu) (norm_nonneg _) (mul_nonneg (BB_nn lam) (exp_pos _).le)).trans_eq (by ring)

lemma ff_int lam z : IntegrableOn (ff lam z) (Ioi 0) := by
  have hc : ContinuousOn (ff lam z) (Ioi 0) :=
    (Complex.continuous_ofReal.comp_continuousOn (gg_cont lam)).mul <|
      (by fun_prop : Continuous fun u : ℝ => Complex.sin (z * u)).continuousOn.div Complex.continuous_ofReal.continuousOn fun u hu =>
        Complex.ofReal_ne_zero.2 (ne_of_gt hu)
  exact ((dec_int ‖z‖ (norm_nonneg z)).const_mul _).mono' (hc.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ff_bd lam z hu))

lemma diff (lam : ℝ) : Differentiable ℂ (XiInv lam) := fun z0 => by
  have hd : HasDerivAt (fun z => ∫ u in Ioi (0 : ℝ), ff lam z u) (∫ u in Ioi (0 : ℝ), (gg lam u : ℂ) * Complex.cos (z0 * u)) z0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball z0 1)
      (F' := fun z u => (gg lam u : ℂ) * Complex.cos (z * u))
      (bound := fun u => BB lam * (exp (-(exp (4 * u) / 2)) * exp ((‖z0‖ + 1) * u)))
      (Metric.ball_mem_nhds z0 one_pos)
      (Eventually.of_forall fun z => (ff_int lam z).aestronglyMeasurable) (ff_int lam z0)
      (((Complex.continuous_ofReal.comp_continuousOn (gg_cont lam)).mul
        (by fun_prop : Continuous fun u : ℝ => Complex.cos (z0 * u)).continuousOn).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu z hz => by
        rw [norm_mul]; have hz' : ‖z‖ ≤ ‖z0‖ + 1 := by rw [Metric.mem_ball, dist_eq_norm] at hz; linarith [norm_sub_norm_le z z0]
        have hcos : ‖Complex.cos (z * u)‖ ≤ exp ((‖z0‖ + 1) * u) :=
          (norm_cos_le _).trans (exp_le_exp.2 (by rw [norm_mul, Complex.norm_real, norm_eq_abs, abs_of_pos hu]; exact mul_le_mul_of_nonneg_right hz' (le_of_lt hu)))
        exact (mul_le_mul (gg_bd lam (le_of_lt hu)) hcos (norm_nonneg _) (mul_nonneg (BB_nn lam) (exp_pos _).le)).trans_eq (by ring)))
      ((dec_int (‖z0‖ + 1) (by positivity)).const_mul _)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu z _ => by
        have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hu)
        have h := ((hasDerivAt_mul_const (x := z) (u : ℂ)).csin.div_const (u : ℂ)).const_mul (gg lam u : ℂ)
        rwa [mul_div_assoc, div_self hu', mul_one] at h))).2
  exact (hd.const_mul 2).differentiableAt

lemma upper lam z : ‖XiInv lam z‖ ≤ 2 * (BB lam * ‖z‖) * exp (CC ‖z‖) := by
  change ‖(2 : ℂ) * ∫ u in Ioi (0 : ℝ), ff lam z u‖ ≤ _; rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hint := dec_int ‖z‖ (norm_nonneg z)
  have h1 := norm_integral_le_of_norm_le (hint.const_mul (BB lam * ‖z‖)) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ff_bd lam z hu))
  have h3 : ∫ u in Ioi (0 : ℝ), BB lam * ‖z‖ * (exp (-(exp (4 * u) / 2)) * exp (‖z‖ * u)) ≤ ∫ u in Ioi (0 : ℝ), BB lam * ‖z‖ * (exp (CC ‖z‖) * exp (-u)) :=
    setIntegral_mono_on (hint.const_mul _) (((integrableOn_exp_neg_Ioi 0).const_mul _).const_mul _) measurableSet_Ioi fun u _ =>
      mul_le_mul_of_nonneg_left (dec_le _ (norm_nonneg z) u) (mul_nonneg (BB_nn lam) (norm_nonneg z))
  rw [integral_const_mul] at h1
  rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_exp_neg_Ioi_zero, mul_one] at h3; linarith

lemma gg_c12 lam : ContinuousOn (gg lam) (uIcc 1 2) := by
  rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]; exact (gg_cont lam).mono fun _ hu => one_pos.trans_le hu.1

lemma lower lam {y : ℝ} (hy : 1 ≤ y) : (∫ u in (1 : ℝ)..2, gg lam u) * sinh y ≤ ‖XiInv lam ((y : ℂ) * Complex.I)‖ := by
  let hh u := gg lam u * (sinh (y * u) / u)
  have hpt u : ff lam ((y : ℂ) * Complex.I) u = (hh u : ℂ) * Complex.I := by
    unfold ff; dsimp [hh]; rw [show (y : ℂ) * Complex.I * u = ((y * u : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.sin_mul_I]; push_cast; ring
  have hint : IntegrableOn hh (Ioi 0) :=
    IntegrableOn.congr_fun (((ff_int lam ((y : ℂ) * Complex.I)).mul_const (-Complex.I)).re)
      (fun u _ => by change (ff lam _ u * (-Complex.I)).re = _; rw [hpt, mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one, Complex.ofReal_re]) measurableSet_Ioi
  have hI : ∫ u in Ioi (0 : ℝ), ff lam ((y : ℂ) * Complex.I) u = ((∫ u in Ioi (0 : ℝ), hh u : ℝ) : ℂ) * Complex.I := by
    rw [integral_congr_ae (Eventually.of_forall hpt), integral_mul_const, integral_complex_ofReal]
  change _ ≤ ‖(2 : ℂ) * ∫ u in Ioi (0 : ℝ), ff lam ((y : ℂ) * Complex.I) u‖
  rw [hI, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_eq_abs, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hsub : Ioc (1 : ℝ) 2 ⊆ Ioi 0 := Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one)
  have hmono : ∫ u in Ioc (1 : ℝ) 2, hh u ≤ ∫ u in Ioi (0 : ℝ), hh u :=
    setIntegral_mono_set hint (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      exact mul_nonneg (gg_pos lam hu.le).le (div_nonneg (sinh_nonneg_iff.2 (mul_nonneg (by linarith) hu.le)) hu.le)) hsub.eventuallyLE
  have hcmp : ∫ u in Ioc (1 : ℝ) 2, gg lam u * (sinh y / 2) ≤ ∫ u in Ioc (1 : ℝ) 2, hh u :=
    setIntegral_mono_on (((gg_c12 lam).intervalIntegrable.1).mul_const _) (hint.mono_set hsub) measurableSet_Ioc fun u hu => by
      refine mul_le_mul_of_nonneg_left ?_ (gg_pos lam (by linarith [hu.1])).le
      have hs : sinh y ≤ sinh (y * u) := sinh_le_sinh.2 (by nlinarith [hu.1])
      have hs0 : 0 ≤ sinh (y * u) := sinh_nonneg_iff.2 (by nlinarith [hu.1])
      have hs2 : sinh (y * u) / 2 ≤ sinh (y * u) / u := (div_le_div_iff₀ (by norm_num) (by linarith [hu.1])).2 (by nlinarith [mul_le_mul_of_nonneg_left hu.2 hs0])
      linarith
  rw [integral_mul_const, ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hcmp
  linarith [le_abs_self (∫ u in Ioi (0 : ℝ), hh u)]

end OMA.P_mo_466051

open OMA.P_mo_466051 Real in
theorem OMA.solution : type_of% @OMA.S_mo_466051.main := fun lam => ⟨diff lam, fun ε hε => by
  have hε2 : 0 < ε / 2 := half_pos hε; set q := 2 / ε; set M := 2 * BB lam + q + 1
  have hM0 : 0 ≤ M := by have := BB_nn lam; positivity
  refine ⟨max 1 (M ^ (2 / ε)), fun z hz => (upper lam z).trans ?_⟩
  set r := ‖z‖; have hr1 : 1 ≤ r := (le_max_left _ _).trans hz; have hr0 : 0 < r := by linarith
  set X := r ^ (ε / 2)
  have hXM : M ≤ X := by
    calc M = (M ^ (2 / ε)) ^ (ε / 2) := by rw [← rpow_mul hM0, show 2 / ε * (ε / 2) = 1 by field_simp, rpow_one]
      _ ≤ r ^ (ε / 2) := rpow_le_rpow (rpow_nonneg hM0 _) ((le_max_right _ _).trans hz) hε2.le
  have hX1 : 1 ≤ X := by have := BB_nn lam; linarith [show 0 ≤ q by positivity]
  have hlog : log r ≤ q * X := by have := log_le_rpow_div hr0.le hε2; rw [div_div_eq_mul_div] at this; exact this.trans_eq (by dsimp [q, X]; ring)
  have hpow : r ^ (1 + ε) = r * (X * X) := by rw [← rpow_add hr0, show ε / 2 + ε / 2 = ε by ring, rpow_add hr0, rpow_one]
  have hCC : CC r ≤ r * log r / 2 := by
    unfold CC; have hl := log_le_log (by linarith : 0 < (r + 1) / 2) (by linarith : (r + 1) / 2 ≤ r)
    nlinarith [mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ (r + 1) / 2), mul_le_mul_of_nonneg_right (by linarith : (r + 1) / 2 ≤ r) (log_nonneg hr1)]
  calc 2 * (BB lam * r) * exp (CC r) ≤ exp (2 * (BB lam * r)) * exp (CC r) :=
        mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (2 * (BB lam * r))]) (exp_pos _).le
    _ = exp (2 * (BB lam * r) + CC r) := (exp_add ..).symm
    _ ≤ exp (r ^ (1 + ε)) := exp_le_exp.2 <| by
        rw [hpow]
        nlinarith [mul_le_mul_of_nonneg_left hlog hr0.le, mul_le_mul_of_nonneg_left hXM (mul_nonneg hr0.le (by linarith : 0 ≤ X)),
          mul_nonneg (mul_nonneg (BB_nn lam) hr0.le) (by linarith : 0 ≤ X - 1), mul_nonneg hr0.le (by linarith : 0 ≤ X),
          mul_nonneg (mul_nonneg hr0.le (by positivity : 0 ≤ q)) (by linarith : 0 ≤ X)],
  fun ε hε R => by
  set c := ∫ u in (1 : ℝ)..2, gg lam u
  have hc : 0 < c := intervalIntegral.intervalIntegral_pos_of_pos_on (gg_c12 lam).intervalIntegrable (fun u hu => gg_pos lam (by linarith [hu.1])) (by norm_num)
  set y : ℝ := max (max R 1) (max (2 ^ (1 / ε)) (8 / c))
  have hy1 : 1 ≤ y := le_max_of_le_left (le_max_right _ _)
  have hyR : R ≤ y := le_max_of_le_left (le_max_left _ _)
  have hy2 : 2 ^ (1 / ε) ≤ y := le_max_of_le_right (le_max_left _ _)
  have hy8 : 8 / c ≤ y := le_max_of_le_right (le_max_right _ _)
  have hy0 : 0 < y := by linarith
  have hn : ‖(y : ℂ) * Complex.I‖ = y := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_eq_abs, abs_of_pos hy0]
  refine ⟨(y : ℂ) * Complex.I, by rw [hn]; exact hyR, lt_of_lt_of_le ?_ (lower lam hy1)⟩
  rw [hn]
  have hyeps : y ^ (1 - ε) ≤ y / 2 := by
    have h2 : (2 : ℝ) ≤ y ^ ε := (by rw [← rpow_mul (by norm_num), one_div_mul_cancel hε.ne', rpow_one] : (2 : ℝ) = (2 ^ (1 / ε)) ^ ε) ▸ rpow_le_rpow (by positivity) hy2 hε.le
    rw [rpow_sub hy0, rpow_one, div_le_div_iff₀ (rpow_pos_of_pos hy0 ε) (by norm_num)]; nlinarith [mul_le_mul_of_nonneg_left h2 hy0.le]
  have hsinh : exp y / 4 ≤ sinh y := by rw [sinh_eq]; linarith [exp_le_one_iff.2 (by linarith : -y ≤ 0), add_one_le_exp y]
  have h4 : 4 < c * exp (y / 2) := by
    have : 8 ≤ c * y := by have := mul_le_mul_of_nonneg_left hy8 hc.le; rwa [mul_div_cancel₀ _ hc.ne'] at this
    nlinarith [add_one_le_exp (y / 2)]
  calc exp (y ^ (1 - ε)) ≤ exp (y / 2) := exp_le_exp.2 hyeps
    _ < c * (exp y / 4) := by rw [show exp y = exp (y / 2) * exp (y / 2) by rw [← exp_add, add_halves]]; nlinarith [mul_lt_mul_of_pos_left h4 (exp_pos (y / 2))]
    _ ≤ c * sinh y := mul_le_mul_of_nonneg_left hsinh hc.le⟩
