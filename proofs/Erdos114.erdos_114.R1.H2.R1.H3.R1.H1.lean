import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H3_R1
import Mathlib

namespace Erdos114H1Proof

open Polynomial Complex MeasureTheory Filter Set Metric Finset
open scoped Topology ENNReal
open OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1

section RootEnergyFiniteness

noncomputable def rootDefect {m : ℕ} (ξ : Fin m → ℂ) (z : ℂ) : ℝ :=
  (∑ j : Fin m, ‖1 / (z - ξ j)‖) - ‖∑ j : Fin m, (1 / (z - ξ j))‖

lemma rootDefect_nonneg {m : ℕ} (ξ : Fin m → ℂ) (z : ℂ) : 0 ≤ rootDefect ξ z := by
  unfold rootDefect
  linarith [norm_sum_le (Finset.univ : Finset (Fin m)) (fun j => 1 / (z - ξ j))]

lemma measurable_rootDefect {m : ℕ} (ξ : Fin m → ℂ) :
    Measurable (fun z : ℂ => rootDefect ξ z) := by
  unfold rootDefect
  fun_prop

lemma rootDefect_eq_zero_of_all_zero {m : ℕ} (ξ : Fin m → ℂ) (hξ : ∀ j, ξ j = 0) (z : ℂ) :
    rootDefect ξ z = 0 := by
  unfold rootDefect
  simp_rw [hξ, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    norm_mul, Complex.norm_natCast]
  ring

private lemma L_bound (a : ℂ) (φ : ℝ) :
    (a.re * Real.cos φ + a.im * Real.sin φ) ^ 2 ≤ ‖a‖ ^ 2 := by
  have hsc := Real.sin_sq_add_cos_sq φ
  have hsq : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hsq]
  nlinarith [sq_nonneg (a.re * Real.sin φ - a.im * Real.cos φ)]

lemma lintegral_inv_sub_closedBall_le (a : ℂ) {S : ℝ} (ha : ‖a‖ ≤ S) :
    ∫⁻ z in closedBall (0 : ℂ) S, ENNReal.ofReal ‖1 / (z - a)‖ ≤ ENNReal.ofReal (2 * Real.pi * S) := by
  have hS0 : 0 ≤ S := (norm_nonneg a).trans ha
  rcases eq_or_lt_of_le hS0 with rfl | hSpos
  · have ha0 : a = 0 := norm_le_zero_iff.mp ha
    subst ha0
    have hcb : closedBall (0 : ℂ) 0 = {(0 : ℂ)} := closedBall_zero
    simp [hcb]
  · let B : Set ℂ := (fun u : ℂ => u + a) ⁻¹' closedBall (0 : ℂ) S
    have mp := measurePreserving_add_right (volume : Measure ℂ) a
    have emb := (MeasurableEquiv.addRight a).measurableEmbedding
    have hpre : ∫⁻ u in B, ENNReal.ofReal ‖1 / u‖ =
        ∫⁻ z in closedBall (0 : ℂ) S, ENNReal.ofReal ‖1 / (z - a)‖ := by
      have h1 := mp.setLIntegral_comp_preimage_emb emb (fun z => ENNReal.ofReal ‖1 / (z - a)‖)
        (closedBall (0 : ℂ) S)
      simp only [add_sub_cancel_right] at h1
      exact h1
    rw [← hpre]
    have hB_meas : MeasurableSet B := measurableSet_closedBall.preimage (by fun_prop)
    rw [← lintegral_indicator hB_meas]
    dsimp only [B]
    rw [← Complex.lintegral_comp_polarCoord_symm]
    let L : ℝ → ℝ := fun φ => a.re * Real.cos φ + a.im * Real.sin φ
    have hL_abs : ∀ φ : ℝ, |L φ| ≤ S := fun φ => by
      have h1 := L_bound a φ
      have h2 : (L φ) ^ 2 ≤ S ^ 2 := h1.trans (sq_le_sq' (by linarith [norm_nonneg a]) ha)
      exact abs_le.mpr (abs_le_of_sq_le_sq' h2 hS0)
    let G : ℝ × ℝ → ℝ≥0∞ := fun p =>
      (Set.Ioo (-Real.pi) Real.pi).indicator
        (fun φ => (Set.Ioc (0 : ℝ) (S - L φ)).indicator (fun _ => (1 : ℝ≥0∞)) p.1) p.2
    have hmono :
        ∫⁻ p in Complex.polarCoord.target,
            ENNReal.ofReal p.1 • B.indicator (fun u => ENNReal.ofReal ‖1 / u‖) (Complex.polarCoord.symm p) ≤
          ∫⁻ p in Complex.polarCoord.target, G p := by
      refine setLIntegral_mono' (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
      rcases hp with ⟨hp1, hp2⟩
      have hp1_pos : 0 < p.1 := hp1
      dsimp only [G]
      rw [indicator_of_mem hp2]
      by_cases hmem : Complex.polarCoord.symm p ∈ B
      · rw [indicator_of_mem hmem]
        have hnorm_u : ‖Complex.polarCoord.symm p‖ = p.1 := by
          rw [Complex.norm_polarCoord_symm, abs_of_pos hp1_pos]
        have h1div : ‖1 / Complex.polarCoord.symm p‖ = p.1⁻¹ := by
          rw [one_div, norm_inv, hnorm_u]
        rw [smul_eq_mul, h1div, ← ENNReal.ofReal_mul hp1_pos.le, mul_inv_cancel₀ hp1_pos.ne',
          ENNReal.ofReal_one]
        have hadd : ‖Complex.polarCoord.symm p + a‖ ≤ S := by
          rw [← dist_zero_right (Complex.polarCoord.symm p + a)]
          exact hmem
        have hexp : ‖Complex.polarCoord.symm p + a‖ ^ 2 = p.1 ^ 2 + 2 * p.1 * L p.2 + ‖a‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.add_im, Complex.polarCoord_symm_apply,
            Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul, mul_one]
          have hsc := Real.sin_sq_add_cos_sq p.2
          dsimp only [L]
          nlinarith
        have hsq_p : (p.1 + L p.2) ^ 2 ≤ S ^ 2 := by
          have hle2 : ‖Complex.polarCoord.symm p + a‖ ^ 2 ≤ S ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (Complex.polarCoord.symm p + a)]) hadd
          nlinarith [L_bound a p.2]
        have hp_le : p.1 + L p.2 ≤ S := (abs_le_of_sq_le_sq' hsq_p hS0).2
        rw [indicator_of_mem (show p.1 ∈ Set.Ioc (0 : ℝ) (S - L p.2) from ⟨hp1_pos, by linarith⟩)]
      · rw [indicator_of_notMem hmem, smul_eq_mul, mul_zero]
        exact zero_le
    refine hmono.trans ?_
    have htarget : Complex.polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
    rw [htarget, Measure.volume_eq_prod (α := ℝ) (β := ℝ), setLIntegral_prod_symm]
    · have hinner : ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi,
          ∫⁻ r in Set.Ioi (0 : ℝ), G (r, φ) =
          ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal (S - L φ) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
        have hg_eq : ∀ r ∈ Set.Ioi (0 : ℝ),
            G (r, φ) = (Set.Ioc (0 : ℝ) (S - L φ)).indicator (fun _ => (1 : ℝ≥0∞)) r := by
          intro r _
          dsimp only [G]
          rw [indicator_of_mem hφ]
        rw [setLIntegral_congr_fun measurableSet_Ioi hg_eq]
        have hsub_sub : Set.Ioc (0 : ℝ) (S - L φ) ⊆ Set.Ioi (0 : ℝ) := fun _ hx => hx.1
        rw [setLIntegral_indicator measurableSet_Ioc, setLIntegral_const,
          Set.inter_eq_left.mpr hsub_sub, Real.volume_Ioc, sub_zero, one_mul]
      rw [hinner]
      have hnn_L : ∀ φ : ℝ, 0 ≤ S - L φ := fun φ => by linarith [(abs_le.mp (hL_abs φ)).2]
      have hcont_L : Continuous (fun φ => S - L φ) := by dsimp [L]; fun_prop
      have hint_L : IntegrableOn (fun φ => S - L φ) (Set.Ioo (-Real.pi) Real.pi) :=
        hcont_L.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_L (ae_of_all _ hnn_L)]
      have hint_val : (∫ φ in Set.Ioo (-Real.pi) Real.pi, S - L φ) = 2 * Real.pi * S := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
        have h1 : IntervalIntegrable (fun _ : ℝ => S) volume (-Real.pi) Real.pi := intervalIntegrable_const
        have h2 : IntervalIntegrable (fun φ : ℝ => a.re * Real.cos φ) volume (-Real.pi) Real.pi :=
          (Real.continuous_cos.const_mul _).intervalIntegrable _ _
        have h3 : IntervalIntegrable (fun φ : ℝ => a.im * Real.sin φ) volume (-Real.pi) Real.pi :=
          (Real.continuous_sin.const_mul _).intervalIntegrable _ _
        have hL_eq : (fun φ => S - L φ) = fun φ => S - (a.re * Real.cos φ + a.im * Real.sin φ) := rfl
        rw [hL_eq, intervalIntegral.integral_sub h1 (h2.add h3), intervalIntegral.integral_add h2 h3,
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, integral_cos, integral_sin]
        simp only [Real.sin_neg, Real.cos_neg, Real.sin_pi, Real.cos_pi, neg_zero, sub_self,
          mul_zero, add_zero, sub_zero, smul_eq_mul]
        ring
      rw [hint_val]
    · have hGm : Measurable G := by
        refine Measurable.indicator ?_ (measurableSet_Ioo.preimage measurable_snd)
        have hset : {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) (S - L p.2)} =
            {p : ℝ × ℝ | 0 < p.1} ∩ {p : ℝ × ℝ | p.1 ≤ S - L p.2} := by
          ext p; rfl
        have hmset : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) (S - L p.2)} := by
          rw [hset]
          exact (measurableSet_lt measurable_const measurable_fst).inter
            (measurableSet_le measurable_fst (by dsimp [L]; fun_prop))
        exact Measurable.ite hmset measurable_const measurable_const
      exact hGm.aemeasurable

lemma integrableOn_inv_sub_closedBall (a : ℂ) {S : ℝ} (ha : ‖a‖ ≤ S) :
    IntegrableOn (fun z : ℂ => ‖1 / (z - a)‖) (closedBall (0 : ℂ) S) := by
  refine ⟨(by fun_prop : Measurable fun z : ℂ => ‖1 / (z - a)‖).aestronglyMeasurable, ?_⟩
  have hle := lintegral_inv_sub_closedBall_le a ha
  simpa [HasFiniteIntegral, one_div, Real.enorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)] using
    hle.trans_lt ENNReal.ofReal_lt_top

lemma rootDefect_exterior_bound {m : ℕ} {ξ : Fin m → ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hξ : ∀ j, ‖ξ j‖ ≤ R) {z : ℂ} (hz : max (2 * R) 1 < ‖z‖) :
    rootDefect ξ z ≤ 9 * (m : ℝ) * R ^ 2 / ‖z‖ ^ 3 := by
  have hz_pos : 0 < ‖z‖ := (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).trans hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp hz_pos
  have h2R_lt : 2 * R < ‖z‖ := (le_max_left _ _).trans_lt hz
  let u : Fin m → ℂ := fun j => (1 - ξ j / z)⁻¹
  have hterm : ∀ j, 1 / (z - ξ j) = z⁻¹ * u j := by
    intro j
    dsimp [u]
    have hnz : z - ξ j ≠ 0 := by
      intro h0
      have heq : z = ξ j := sub_eq_zero.mp h0
      have h1 := hξ j
      rw [← heq] at h1
      linarith
    have h1nz : 1 - ξ j / z ≠ 0 := by
      intro h0
      have heq : 1 = ξ j / z := sub_eq_zero.mp h0
      have hn : ‖ξ j / z‖ = 1 := by rw [← heq, norm_one]
      rw [norm_div] at hn
      have h1 := (div_eq_one_iff_eq hz_pos.ne').mp hn
      linarith [hξ j]
    field_simp [hz0, hnz, h1nz]
  have hsum_norm : ‖z‖⁻¹ * (∑ j : Fin m, (u j).re) ≤ ‖∑ j : Fin m, (1 / (z - ξ j))‖ := by
    simp_rw [hterm, ← Finset.mul_sum, norm_mul, norm_inv]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hz_pos.le)
    calc (∑ j : Fin m, (u j).re)
        = (∑ j : Fin m, u j).re := by simp [Complex.re_sum]
      _ ≤ ‖∑ j : Fin m, u j‖ := Complex.re_le_norm _
  have hlhs_eq : (∑ j : Fin m, ‖1 / (z - ξ j)‖) = ‖z‖⁻¹ * (∑ j : Fin m, ‖u j‖) := by
    simp_rw [hterm, norm_mul, norm_inv, ← Finset.mul_sum]
  have hu_bound : ∀ j : Fin m, ‖u j‖ - (u j).re ≤ 9 * R ^ 2 / ‖z‖ ^ 2 := by
    intro j
    let w : ℂ := ξ j / z
    have hw_norm : ‖w‖ ≤ R / ‖z‖ := by
      dsimp [w]; rw [norm_div]; exact div_le_div_of_nonneg_right (hξ j) hz_pos.le
    have hw_half : ‖w‖ ≤ 1 / 2 := hw_norm.trans ((div_le_iff₀ hz_pos).mpr (by linarith))
    have h1w_re : (1 / 2 : ℝ) ≤ (1 - w).re := by
      have hwre : w.re ≤ 1 / 2 := (Complex.re_le_norm w).trans hw_half
      simp [w] at hwre ⊢
      linarith [Complex.re_le_norm (ξ j / z)]
    have h1w_norm : ‖1 - w‖ ≤ 3 / 2 := by
      calc ‖1 - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
        _ ≤ 1 + 1 / 2 := by linarith [norm_one (α := ℂ)]
        _ = 3 / 2 := by norm_num
    have h1w_pos : 0 < ‖1 - w‖ := lt_of_lt_of_le (by norm_num) (h1w_re.trans (Complex.re_le_norm _))
    have h1w_sq : ‖1 - w‖ ^ 2 ≤ 9 / 4 := by
      nlinarith [norm_nonneg (1 - w)]
    have hu_re : (2 / 9 : ℝ) ≤ (u j).re := by
      dsimp [u]
      change (2 / 9 : ℝ) ≤ ((1 - w)⁻¹).re
      rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
      rw [le_div_iff₀ (sq_pos_of_pos h1w_pos)]
      nlinarith
    have hu_sum_pos : (4 / 9 : ℝ) ≤ ‖u j‖ + (u j).re := by
      linarith [Complex.re_le_norm (u j)]
    have hu_im : |(u j).im| ≤ 2 * R / ‖z‖ := by
      have hid : (u j).im = (w / (1 - w)).im := by
        dsimp [u]
        change ((1 - w)⁻¹).im = (w / (1 - w)).im
        have heq : (1 - w)⁻¹ - w / (1 - w) = 1 := by
          have h10 : 1 - w ≠ 0 := norm_pos_iff.mp h1w_pos
          field_simp [h10]
        have him := congrArg Complex.im heq
        simp only [Complex.sub_im, Complex.one_im] at him
        linarith
      rw [hid]
      calc |(w / (1 - w)).im|
          ≤ ‖w / (1 - w)‖ := Complex.abs_im_le_norm _
        _ = ‖w‖ / ‖1 - w‖ := norm_div _ _
        _ ≤ (R / ‖z‖) / (1 / 2) := div_le_div₀ (by positivity) hw_norm (by norm_num)
            (h1w_re.trans (Complex.re_le_norm _))
        _ = 2 * R / ‖z‖ := by ring
    have hdiff_id : (‖u j‖ - (u j).re) * (‖u j‖ + (u j).re) = (u j).im ^ 2 := by
      have hsq : ‖u j‖ ^ 2 = (u j).re ^ 2 + (u j).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      linarith
    have him_sq : (u j).im ^ 2 ≤ (2 * R / ‖z‖) ^ 2 := by
      rw [← sq_abs (u j).im]
      exact pow_le_pow_left₀ (abs_nonneg _) hu_im 2
    have hmul : (‖u j‖ - (u j).re) * (4 / 9) ≤ (2 * R / ‖z‖) ^ 2 := by
      have hdiff_nn : 0 ≤ ‖u j‖ - (u j).re := sub_nonneg.mpr (Complex.re_le_norm _)
      calc (‖u j‖ - (u j).re) * (4 / 9)
          ≤ (‖u j‖ - (u j).re) * (‖u j‖ + (u j).re) := mul_le_mul_of_nonneg_left hu_sum_pos hdiff_nn
        _ = (u j).im ^ 2 := hdiff_id
        _ ≤ (2 * R / ‖z‖) ^ 2 := him_sq
    rw [show (2 * R / ‖z‖) ^ 2 = 4 * R ^ 2 / ‖z‖ ^ 2 by ring] at hmul
    calc ‖u j‖ - (u j).re
        = ((‖u j‖ - (u j).re) * (4 / 9)) * (9 / 4) := by ring
      _ ≤ (4 * R ^ 2 / ‖z‖ ^ 2) * (9 / 4) := by gcongr
      _ = 9 * R ^ 2 / ‖z‖ ^ 2 := by ring
  unfold rootDefect
  calc (∑ j : Fin m, ‖1 / (z - ξ j)‖) - ‖∑ j : Fin m, 1 / (z - ξ j)‖
      ≤ ‖z‖⁻¹ * (∑ j : Fin m, ‖u j‖) - ‖z‖⁻¹ * (∑ j : Fin m, (u j).re) := by
        rw [hlhs_eq]; linarith
    _ = ‖z‖⁻¹ * (∑ j : Fin m, (‖u j‖ - (u j).re)) := by
        rw [Finset.sum_sub_distrib]; ring
    _ ≤ ‖z‖⁻¹ * (∑ _j : Fin m, 9 * R ^ 2 / ‖z‖ ^ 2) := by
        gcongr with j _; exact hu_bound j
    _ = 9 * (m : ℝ) * R ^ 2 / ‖z‖ ^ 3 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

lemma rootEnergy_lt_top {m : ℕ} (ξ : Fin m → ℂ) {R : ℝ} (hR : 0 ≤ R) (hξ : ∀ j, ‖ξ j‖ ≤ R) :
    ((ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal (rootDefect ξ z)) < ⊤ := by
  let S₀ : ℝ := max (2 * R) 1
  have hS₀_pos : 0 < S₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hRS₀ : R ≤ S₀ := (le_trans (by linarith) (le_max_left _ _))
  have hsplit : ∫⁻ z : ℂ, ENNReal.ofReal (rootDefect ξ z) =
      (∫⁻ z in closedBall (0 : ℂ) S₀, ENNReal.ofReal (rootDefect ξ z)) +
        ∫⁻ z in (closedBall (0 : ℂ) S₀)ᶜ, ENNReal.ofReal (rootDefect ξ z) := by
    rw [← lintegral_add_compl _ measurableSet_closedBall]
  have hin_lt : (∫⁻ z in closedBall (0 : ℂ) S₀, ENNReal.ofReal (rootDefect ξ z)) < ⊤ := by
    have hpt : ∀ z, ENNReal.ofReal (rootDefect ξ z) ≤
        ∑ j : Fin m, ENNReal.ofReal ‖1 / (z - ξ j)‖ := fun z => by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by unfold rootDefect; linarith [norm_nonneg (∑ j : Fin m, 1 / (z - ξ j))])
    have hint1 : (∫⁻ z in closedBall (0 : ℂ) S₀, ENNReal.ofReal (rootDefect ξ z)) ≤
        ∑ j : Fin m, ∫⁻ z in closedBall (0 : ℂ) S₀, ENNReal.ofReal ‖1 / (z - ξ j)‖ := by
      refine (lintegral_mono hpt).trans_eq ?_
      exact lintegral_finsetSum _ fun j _ => (by fun_prop : Measurable _).ennreal_ofReal
    refine hint1.trans_lt ?_
    refine ENNReal.sum_lt_top.mpr fun j _ => ?_
    exact (lintegral_inv_sub_closedBall_le (ξ j) ((hξ j).trans hRS₀)).trans_lt ENNReal.ofReal_lt_top
  have hout_lt : (∫⁻ z in (closedBall (0 : ℂ) S₀)ᶜ, ENNReal.ofReal (rootDefect ξ z)) < ⊤ := by
    let C : ℝ := 9 * (m : ℝ) * R ^ 2
    have hC0 : 0 ≤ C := by dsimp [C]; positivity
    have hcomp : ∫⁻ z in (closedBall (0 : ℂ) S₀)ᶜ, ENNReal.ofReal (rootDefect ξ z) ≤
        ∫⁻ p in Complex.polarCoord.target,
          (Set.Ioo (-Real.pi) Real.pi).indicator
            (fun _ => (Set.Ioi S₀).indicator (fun r => ENNReal.ofReal (C / r ^ 2)) p.1) p.2 := by
      rw [← lintegral_indicator measurableSet_closedBall.compl, ← Complex.lintegral_comp_polarCoord_symm]
      refine setLIntegral_mono' (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
      rcases hp with ⟨hp1, hp2⟩
      have hp1_pos : 0 < p.1 := hp1
      rw [indicator_of_mem hp2]
      by_cases hmem : Complex.polarCoord.symm p ∈ (closedBall (0 : ℂ) S₀)ᶜ
      · rw [indicator_of_mem hmem]
        have hgt : S₀ < ‖Complex.polarCoord.symm p‖ := by
          simpa [mem_compl_iff, mem_closedBall, dist_zero_right] using hmem
        have hp_gt : p.1 ∈ Set.Ioi S₀ := by
          rwa [Complex.norm_polarCoord_symm, abs_of_pos hp1_pos] at hgt
        rw [indicator_of_mem hp_gt, smul_eq_mul, ← ENNReal.ofReal_mul hp1_pos.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hbd := rootDefect_exterior_bound hR hξ hgt
        rw [Complex.norm_polarCoord_symm, abs_of_pos hp1_pos] at hbd
        calc p.1 * rootDefect ξ (Complex.polarCoord.symm p)
            ≤ p.1 * (C / p.1 ^ 3) := mul_le_mul_of_nonneg_left hbd hp1_pos.le
          _ = C / p.1 ^ 2 := by field_simp [hp1_pos.ne']
      · rw [indicator_of_notMem hmem, smul_zero]; exact bot_le
    have hpol_val :
        (∫⁻ p in Complex.polarCoord.target,
          (Set.Ioo (-Real.pi) Real.pi).indicator
            (fun _ => (Set.Ioi S₀).indicator (fun r => ENNReal.ofReal (C / r ^ 2)) p.1) p.2) < ⊤ := by
      have htarget : Complex.polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
      have hGm : Measurable (fun p : ℝ × ℝ =>
          (Set.Ioo (-Real.pi) Real.pi).indicator
            (fun _ => (Set.Ioi S₀).indicator (fun r => ENNReal.ofReal (C / r ^ 2)) p.1) p.2) := by
        refine Measurable.indicator ?_ (measurableSet_Ioo.preimage measurable_snd)
        exact Measurable.indicator (by fun_prop) (measurableSet_Ioi.preimage measurable_fst)
      rw [htarget, Measure.volume_eq_prod (α := ℝ) (β := ℝ),
        setLIntegral_prod_symm _ (by simpa [← Measure.volume_eq_prod] using hGm.aemeasurable)]
      have hint_r : IntegrableOn (fun r : ℝ => C / r ^ 2) (Set.Ioi S₀) := by
        have hbase : IntegrableOn (fun r : ℝ => C * r ^ (-2 : ℝ)) (Set.Ioi S₀) :=
          (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hS₀_pos).const_mul C
        refine hbase.congr_fun (fun r hr => ?_) measurableSet_Ioi
        have hr0 : r ≠ 0 := (hS₀_pos.trans hr).ne'
        calc C * r ^ (-2 : ℝ) = C * r ^ ((-2 : ℤ) : ℝ) := by norm_num
          _ = C * r ^ (-2 : ℤ) := by rw [Real.rpow_intCast]
          _ = C / r ^ 2 := by rw [zpow_neg, zpow_two, div_eq_mul_inv]; ring
      have hrad_fin : (∫⁻ r in Set.Ioi S₀, ENNReal.ofReal (C / r ^ 2)) < ⊤ := by
        have hhf := hint_r.hasFiniteIntegral
        refine lt_of_le_of_lt ?_ hhf
        refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
        have hnn : 0 ≤ C / r ^ 2 := div_nonneg hC0 (sq_nonneg r)
        simpa only [Real.enorm_eq_ofReal_abs, abs_of_nonneg hnn] using le_rfl
      have hinner : ∀ φ ∈ Set.Ioo (-Real.pi) Real.pi,
          ∫⁻ r in Set.Ioi (0 : ℝ),
            (Set.Ioo (-Real.pi) Real.pi).indicator
              (fun _ => (Set.Ioi S₀).indicator (fun r => ENNReal.ofReal (C / r ^ 2)) r) φ =
            ∫⁻ r in Set.Ioi S₀, ENNReal.ofReal (C / r ^ 2) := by
        intro φ hφ
        have hsub : Set.Ioi S₀ ⊆ Set.Ioi (0 : ℝ) := fun x hx => hS₀_pos.trans hx
        have hcongr : ∀ r ∈ Set.Ioi (0 : ℝ),
            (Set.Ioo (-Real.pi) Real.pi).indicator
              (fun _ => (Set.Ioi S₀).indicator (fun r => ENNReal.ofReal (C / r ^ 2)) r) φ =
            (Set.Ioi S₀).indicator (fun r => ENNReal.ofReal (C / r ^ 2)) r := by
          intro r _; exact indicator_of_mem hφ _
        rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, setLIntegral_indicator measurableSet_Ioi,
          Set.inter_eq_left.mpr hsub]
      rw [setLIntegral_congr_fun measurableSet_Ioo hinner, setLIntegral_const, Real.volume_Ioo]
      exact ENNReal.mul_lt_top hrad_fin ENNReal.ofReal_lt_top
    exact hcomp.trans_lt hpol_val
  rw [hsplit]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr Real.pi_pos))
    (ENNReal.add_lt_top.mpr ⟨hin_lt, hout_lt⟩)

end RootEnergyFiniteness

section SliceDeficitAndRolle

noncomputable def imPoly (R : ℂ[X]) : ℝ[X] :=
  ∑ j ∈ Finset.range (R.natDegree + 1), Polynomial.C ((R.coeff j).im) * X ^ j

lemma imPoly_coeff (R : ℂ[X]) (j : ℕ) : (imPoly R).coeff j = (R.coeff j).im := by
  unfold imPoly
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : j < R.natDegree + 1
  · simp_rw [eq_comm (a := j)]
    rw [Finset.sum_ite_eq' (Finset.range (R.natDegree + 1)) j, if_pos (Finset.mem_range.mpr hj)]
  · rw [Finset.sum_eq_zero (fun r hr => if_neg (by have := Finset.mem_range.mp hr; omega)),
      coeff_eq_zero_of_natDegree_lt (by omega), Complex.zero_im]

lemma imPoly_eval (R : ℂ[X]) (x : ℝ) : (imPoly R).eval x = (R.eval (x : ℂ)).im := by
  unfold imPoly
  rw [eval_finsetSum, R.eval_eq_sum_range, Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X, ← Complex.ofReal_pow]
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

lemma imPoly_natDegree_le (R : ℂ[X]) : (imPoly R).natDegree ≤ R.natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [imPoly_coeff, coeff_eq_zero_of_natDegree_lt hj, Complex.zero_im]

lemma imPoly_derivative (R : ℂ[X]) : (imPoly R).derivative = imPoly R.derivative := by
  ext j
  rw [coeff_derivative, imPoly_coeff, imPoly_coeff, coeff_derivative]
  simp only [Complex.mul_im, Complex.natCast_im, zero_mul, zero_add, Complex.natCast_re,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
  ring

lemma imPoly_iterate_derivative (R : ℂ[X]) (k : ℕ) :
    Polynomial.derivative^[k] (imPoly R) = imPoly (Polynomial.derivative^[k] R) := by
  induction k generalizing R with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [imPoly_derivative, ih]

lemma imPoly_C_ofReal_mul (r : ℝ) (R : ℂ[X]) :
    imPoly (Polynomial.C (r : ℂ) * R) = Polynomial.C r * imPoly R := by
  ext j
  simp only [imPoly_coeff, coeff_C_mul, Complex.im_ofReal_mul]

noncomputable def slicePoly (Q : ℂ[X]) (α θ h : ℝ) : ℝ[X] :=
  imPoly (Polynomial.C (Complex.exp ((α : ℂ) * Complex.I)) *
    Q.comp (Polynomial.C (Complex.exp ((θ : ℂ) * Complex.I)) * (X + Polynomial.C ((h : ℂ) * Complex.I))))

lemma slicePoly_eval (Q : ℂ[X]) (α θ h x : ℝ) :
    (slicePoly Q α θ h).eval x =
      (Complex.exp ((α : ℂ) * Complex.I) *
        Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  simp [slicePoly, imPoly_eval, eval_comp]

private lemma iterate_derivative_comp_linear (Q : ℂ[X]) (a b : ℂ) (k : ℕ) :
    Polynomial.derivative^[k] (Q.comp (Polynomial.C a * (X + Polynomial.C b))) =
      Polynomial.C (a ^ k) * (Polynomial.derivative^[k] Q).comp (Polynomial.C a * (X + Polynomial.C b)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    have hL : (Polynomial.C a * (X + Polynomial.C b)).derivative = Polynomial.C a := by
      simp [derivative_C_mul]
    rw [derivative_C_mul, derivative_comp, hL]
    rw [← mul_assoc, ← C_mul, ← pow_succ]

private lemma iterate_derivative_C_mul (c : ℂ) (Q : ℂ[X]) (k : ℕ) :
    Polynomial.derivative^[k] (Polynomial.C c * Q) = Polynomial.C c * Polynomial.derivative^[k] Q := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, derivative_C_mul]

lemma slicePoly_iterated_deriv_eq {n k : ℕ} (hk : k ≤ n) (G : ℂ[X]) (θ h : ℝ) :
    let P : ℂ[X] := Polynomial.C (n.descFactorial k : ℂ)⁻¹ * Polynomial.derivative^[k] G
    Polynomial.derivative^[k] (slicePoly G 0 θ h) =
      Polynomial.C (n.descFactorial k : ℝ) * slicePoly P ((k : ℝ) * θ) θ h := by
  intro P
  have hdf : (n.descFactorial k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hk).ne'
  dsimp only [slicePoly]
  rw [imPoly_iterate_derivative]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, Polynomial.C_1, one_mul]
  rw [iterate_derivative_comp_linear]
  rw [← imPoly_C_ofReal_mul, ← mul_assoc, ← C_mul]
  congr 1
  dsimp only [P]
  rw [← Complex.exp_nat_mul]
  have hcomp : (Polynomial.C (n.descFactorial k : ℂ)⁻¹ * Polynomial.derivative^[k] G).comp
      (Polynomial.C (Complex.exp ((θ : ℂ) * Complex.I)) * (X + Polynomial.C ((h : ℂ) * Complex.I))) =
      Polynomial.C (n.descFactorial k : ℂ)⁻¹ *
        (Polynomial.derivative^[k] G).comp
          (Polynomial.C (Complex.exp ((θ : ℂ) * Complex.I)) * (X + Polynomial.C ((h : ℂ) * Complex.I))) := by
    simp [mul_comp]
  rw [hcomp]
  have hexp : ((k : ℂ) * ((θ : ℂ) * Complex.I)) = (((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I)) := by
    push_cast; ring
  rw [hexp]
  have hscalar :
      Polynomial.C ((n.descFactorial k : ℂ) * Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I)) *
        (Polynomial.C (n.descFactorial k : ℂ)⁻¹ *
          (Polynomial.derivative^[k] G).comp
            (Polynomial.C (Complex.exp ((θ : ℂ) * Complex.I)) * (X + Polynomial.C ((h : ℂ) * Complex.I)))) =
      Polynomial.C (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I)) *
        (Polynomial.derivative^[k] G).comp
          (Polynomial.C (Complex.exp ((θ : ℂ) * Complex.I)) * (X + Polynomial.C ((h : ℂ) * Complex.I))) := by
    rw [C_mul, mul_assoc, mul_left_comm (Polynomial.C (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I))),
      ← mul_assoc (Polynomial.C (n.descFactorial k : ℂ)), ← C_mul]
    have hs2 : (n.descFactorial k : ℂ) * (n.descFactorial k : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hdf
    rw [hs2, Polynomial.C_1, one_mul]
  exact hscalar.symm

lemma slicePoly_natDegree_le_and_coeff {Q : ℂ[X]} {d : ℕ} (hQ : Q.Monic) (hd : Q.natDegree = d)
    (α θ h : ℝ) :
    (slicePoly Q α θ h).natDegree ≤ d ∧ (slicePoly Q α θ h).coeff d = Real.sin (α + (d : ℝ) * θ) := by
  let u : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  let v : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  let L : ℂ[X] := Polynomial.C v * (X + Polynomial.C ((h : ℂ) * Complex.I))
  let R : ℂ[X] := Polynomial.C u * Q.comp L
  have hu0 : u ≠ 0 := Complex.exp_ne_zero _
  have hv0 : v ≠ 0 := Complex.exp_ne_zero _
  have hL_eq : L = Polynomial.C v * X + Polynomial.C (v * ((h : ℂ) * Complex.I)) := by
    dsimp [L]; rw [mul_add, ← C_mul]
  have hL_deg : L.natDegree = 1 := by
    rw [hL_eq, natDegree_add_C, natDegree_C_mul_X v hv0]
  have hL_lc : L.leadingCoeff = v := by
    rw [← coeff_natDegree, hL_deg, hL_eq, coeff_add, coeff_C_mul_X, coeff_C]
    simp
  have hR_deg : R.natDegree = d := by
    dsimp [R]
    rw [natDegree_C_mul hu0, natDegree_comp, hd, hL_deg, mul_one]
  have hR_coeff : R.coeff d = Complex.exp (((α + (d : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    nth_rw 1 [← hR_deg]
    rw [coeff_natDegree]
    dsimp [R]
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by rw [hL_deg]; exact one_ne_zero),
      hQ.leadingCoeff, one_mul, hL_lc, hd]
    dsimp [u, v]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  refine ⟨(imPoly_natDegree_le R).trans hR_deg.le, ?_⟩
  change (imPoly R).coeff d = Real.sin (α + (d : ℝ) * θ)
  rw [imPoly_coeff, hR_coeff, Complex.exp_ofReal_mul_I_im]

lemma slicePoly_ncard_le {Q : ℂ[X]} {d : ℕ} (hQ : Q.Monic) (hd : Q.natDegree = d)
    {α θ h : ℝ} (hsin : Real.sin (α + (d : ℝ) * θ) ≠ 0) :
    (slicePoly Q α θ h ≠ 0) ∧
      {x : ℝ | (slicePoly Q α θ h).eval x = 0}.Finite ∧
      {x : ℝ | (slicePoly Q α θ h).eval x = 0}.ncard ≤ d := by
  obtain ⟨hdeg, hcoeff⟩ := slicePoly_natDegree_le_and_coeff hQ hd α θ h
  have hne : slicePoly Q α θ h ≠ 0 := by
    intro h0
    rw [h0, coeff_zero] at hcoeff
    exact hsin hcoeff.symm
  have hsub : {x : ℝ | (slicePoly Q α θ h).eval x = 0} ⊆ ((slicePoly Q α θ h).roots.toFinset : Set ℝ) := by
    intro x hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact hx
  have hfin : {x : ℝ | (slicePoly Q α θ h).eval x = 0}.Finite :=
    ((slicePoly Q α θ h).roots.toFinset.finite_toSet).subset hsub
  have hcard : {x : ℝ | (slicePoly Q α θ h).eval x = 0}.ncard ≤ d := by
    calc {x : ℝ | (slicePoly Q α θ h).eval x = 0}.ncard
        ≤ ((slicePoly Q α θ h).roots.toFinset : Set ℝ).ncard :=
          Set.ncard_le_ncard hsub (slicePoly Q α θ h).roots.toFinset.finite_toSet
      _ = (slicePoly Q α θ h).roots.toFinset.card := Set.ncard_coe_finset _
      _ ≤ (slicePoly Q α θ h).roots.card := Multiset.toFinset_card_le _
      _ ≤ (slicePoly Q α θ h).natDegree := Polynomial.card_roots' _
      _ ≤ d := hdeg
  exact ⟨hne, hfin, hcard⟩

private def QPair (r : ℕ) : Type :=
  {p : Fin r → ℚ × ℚ // (∀ i : Fin r, (p i).1 ≤ (p i).2) ∧
    (∀ i j : Fin r, i < j → (p i).2 < (p j).1)}

private lemma rat_separation {r : ℕ} (hr : 1 ≤ r) (x : Fin r → ℝ) (hx : StrictMono x) :
    ∃ p : QPair r, ∀ i : Fin r, x i ∈ Set.Icc ((p.1 i).1 : ℝ) ((p.1 i).2 : ℝ) := by
  have hstep : ∀ i : Fin r,
      ∃ a b : ℚ, (a : ℝ) < x i ∧ x i < (b : ℝ) ∧
        (∀ hlt : i.1 + 1 < r, (b : ℝ) < (x i + x ⟨i.1 + 1, hlt⟩) / 2) ∧
        (∀ hpos : 0 < i.1, (x ⟨i.1 - 1, by omega⟩ + x i) / 2 < (a : ℝ)) := by
    intro i
    have ha : ∃ a : ℚ,
        (if hpos : 0 < i.1 then (x ⟨i.1 - 1, by omega⟩ + x i) / 2 else x i - 1) < (a : ℝ) ∧
        (a : ℝ) < x i := by
      apply exists_rat_btwn
      split_ifs with hpos
      · have hlt := hx (show (⟨i.1 - 1, by omega⟩ : Fin r) < i by rw [Fin.lt_def]; dsimp only; omega)
        linarith
      · linarith
    have hb : ∃ b : ℚ, x i < (b : ℝ) ∧
        (b : ℝ) < (if hlt : i.1 + 1 < r then (x i + x ⟨i.1 + 1, hlt⟩) / 2 else x i + 1) := by
      apply exists_rat_btwn
      split_ifs with hlt
      · have hgt := hx (show i < ⟨i.1 + 1, hlt⟩ by rw [Fin.lt_def]; dsimp only; omega)
        linarith
      · linarith
    rcases ha with ⟨a, ha1, ha2⟩
    rcases hb with ⟨b, hb1, hb2⟩
    refine ⟨a, b, ha2, hb1, ?_, ?_⟩
    · intro hlt; simpa [hlt] using hb2
    · intro hpos; simpa [hpos] using ha1
  choose a b ha hb hbu hbl using hstep
  have hle : ∀ i : Fin r, a i ≤ b i := fun i => by
    exact_mod_cast ((ha i).trans (hb i)).le
  have hadj : ∀ k : ℕ, ∀ hk : k + 1 < r,
      b ⟨k, by omega⟩ < a ⟨k + 1, hk⟩ := by
    intro k hk
    have h1 := hbu ⟨k, by omega⟩ hk
    have h2 := hbl ⟨k + 1, hk⟩ (Nat.succ_pos k)
    dsimp only at h1 h2
    have hk_sub : (⟨k + 1 - 1, by omega⟩ : Fin r) = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hk_sub] at h2
    exact_mod_cast (h1.trans h2)
  have hsep : ∀ i j : Fin r, i < j → b i < a j := by
    intro i j hij
    have hd : ∀ d : ℕ, ∀ i j : Fin r, j.1 = i.1 + d → 0 < d → b i < a j := by
      intro d
      induction d with
      | zero => intro _ _ _ h0; omega
      | succ d ih =>
        intro i j hij' _
        by_cases hd0 : d = 0
        · subst hd0
          have heq1 : i = ⟨i.1, i.2⟩ := rfl
          have heq2 : j = ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [heq1, heq2]
          exact hadj i.1 (by omega)
        · have hprev := ih i ⟨i.1 + d, by omega⟩ rfl (by omega)
          have hcur0 := hadj (i.1 + d) (by omega)
          have hcur : b ⟨i.1 + d, by omega⟩ < a j := by
            convert hcur0 using 2
            exact (Fin.ext (by dsimp only; omega)).symm
          have hmid : a ⟨i.1 + d, by omega⟩ ≤ b ⟨i.1 + d, by omega⟩ := hle _
          exact hprev.trans (hmid.trans_lt hcur)
    exact hd (j.1 - i.1) i j (by rw [Fin.lt_def] at hij; omega)
      (by rw [Fin.lt_def] at hij; omega)
  exact ⟨⟨fun i => (a i, b i), hle, hsep⟩, fun i => ⟨(ha i).le, (hb i).le⟩⟩

lemma measurableSet_ncard_ge_of_continuous {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (F : Ω × ℝ → ℝ) (hF : Continuous F) (S : Set Ω)
    (hS : MeasurableSet S) (hfin : ∀ ω ∈ S, {x : ℝ | F (ω, x) = 0}.Finite) (r : ℕ) :
    MeasurableSet (S ∩ {ω : Ω | r ≤ ({x : ℝ | F (ω, x) = 0}).ncard}) := by
  by_cases hr : r = 0
  · subst hr; simp [hS]
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr
  let K : ℚ → ℚ → Set Ω := fun a b => {ω : Ω | ∃ x ∈ Set.Icc (a : ℝ) (b : ℝ), F (ω, x) = 0}
  have hK_closed : ∀ a b : ℚ, IsClosed (K a b) := by
    intro a b
    haveI : CompactSpace (Set.Icc (a : ℝ) (b : ℝ)) := isCompact_iff_compactSpace.mp isCompact_Icc
    let Cset : Set (Ω × Set.Icc (a : ℝ) (b : ℝ)) := {p | F (p.1, p.2.1) = 0}
    have hC_closed : IsClosed Cset := by
      have hcont : Continuous (fun p : Ω × Set.Icc (a : ℝ) (b : ℝ) => F (p.1, p.2.1)) :=
        hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      exact isClosed_singleton.preimage hcont
    have himg : K a b = Prod.fst '' Cset := by
      ext ω
      simp only [K, Cset, Set.mem_setOf_eq, Set.mem_image, Prod.exists, Subtype.exists]
      exact ⟨fun ⟨x, hx, h0⟩ => ⟨ω, x, hx, h0, rfl⟩,
        fun ⟨_, x, hx, h0, hω⟩ => ⟨x, hx, hω ▸ h0⟩⟩
    rw [himg]
    exact isClosedMap_fst_of_compactSpace _ hC_closed
  have heq : S ∩ {ω : Ω | r ≤ ({x : ℝ | F (ω, x) = 0}).ncard} =
      S ∩ ⋃ p : QPair r, ⋂ i : Fin r, K (p.1 i).1 (p.1 i).2 := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨hωS, hcard⟩
      refine ⟨hωS, ?_⟩
      have hω_fin := hfin ω hωS
      let T : Finset ℝ := hω_fin.toFinset
      have hT_card : r ≤ T.card := by
        rw [← Set.ncard_coe_finset T, Set.Finite.coe_toFinset hω_fin]
        exact hcard
      let e := T.orderEmbOfFin rfl
      let x : Fin r → ℝ := fun i => e ⟨i.1, lt_of_lt_of_le i.2 hT_card⟩
      have hx_strict : StrictMono x := fun i j hij =>
        e.strictMono (by rw [Fin.lt_def] at hij ⊢; exact hij)
      obtain ⟨p, hp⟩ := rat_separation hr_pos x hx_strict
      refine ⟨p, fun i => ⟨x i, hp i, ?_⟩⟩
      have hmem : x i ∈ T := Finset.orderEmbOfFin_mem T rfl ⟨i.1, lt_of_lt_of_le i.2 hT_card⟩
      exact (hω_fin.mem_toFinset).mp hmem
    · rintro ⟨hωS, p, hp⟩
      refine ⟨hωS, ?_⟩
      choose x hxi hx0 using hp
      have hx_strict : StrictMono x := fun i j hij => by
        have hb : (x i : ℝ) ≤ ((p.1 i).2 : ℝ) := (hxi i).2
        have hlt : ((p.1 i).2 : ℝ) < ((p.1 j).1 : ℝ) := by exact_mod_cast p.2.2 i j hij
        have ha : ((p.1 j).1 : ℝ) ≤ x j := (hxi j).1
        linarith
      have hx_inj : Function.Injective x := hx_strict.injective
      have hsub : (Finset.univ.image x : Set ℝ) ⊆ {x : ℝ | F (ω, x) = 0} := by
        rintro _ hmem
        rw [Finset.mem_coe, Finset.mem_image] at hmem
        obtain ⟨i, _, rfl⟩ := hmem
        exact hx0 i
      calc r = (Finset.univ.image x).card := by rw [Finset.card_image_of_injective _ hx_inj, Finset.card_fin]
        _ = ((Finset.univ.image x : Set ℝ)).ncard := (Set.ncard_coe_finset _).symm
        _ ≤ ({x : ℝ | F (ω, x) = 0}).ncard := Set.ncard_le_ncard hsub (hfin ω hωS)
  rw [heq]
  have : Countable (QPair r) := inferInstanceAs (Countable {p : Fin r → ℚ × ℚ // _})
  exact hS.inter (MeasurableSet.iUnion fun p => MeasurableSet.iInter fun i => (hK_closed _ _).measurableSet)

lemma aestronglyMeasurable_ncard_eq_zero {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (F : Ω × ℝ → ℝ) (hF : Continuous F) (S : Set Ω)
    (hS : MeasurableSet S) (d : ℕ)
    (hfin : ∀ ω ∈ S, {x : ℝ | F (ω, x) = 0}.Finite ∧ ({x : ℝ | F (ω, x) = 0}).ncard ≤ d) :
    ∀ k ≤ d, MeasurableSet (S ∩ {ω : Ω | ({x : ℝ | F (ω, x) = 0}).ncard = k}) := by
  intro k _
  have h1 := measurableSet_ncard_ge_of_continuous F hF S hS (fun ω hω => (hfin ω hω).1) k
  have h2 := measurableSet_ncard_ge_of_continuous F hF S hS (fun ω hω => (hfin ω hω).1) (k + 1)
  have heq : S ∩ {ω : Ω | ({x : ℝ | F (ω, x) = 0}).ncard = k} =
      (S ∩ {ω : Ω | k ≤ ({x : ℝ | F (ω, x) = 0}).ncard}) \
        (S ∩ {ω : Ω | k + 1 ≤ ({x : ℝ | F (ω, x) = 0}).ncard}) := by
    ext ω
    by_cases hω : ω ∈ S
    · simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, hω, true_and]; omega
    · simp [hω]
  rw [heq]
  exact h1.diff h2

private lemma slice_remainder_bound (Q : ℂ[X]) {d : ℕ} (hd : Q.natDegree = d)
    (u h : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) Real.pi) (hh : 1 ≤ |h|) :
    let v : ℂ := Complex.exp ((u : ℂ) * Complex.I)
    let x : ℝ := |h| * Real.cos u / Real.sin u
    let z : ℂ := (x : ℂ) + (h : ℂ) * Complex.I
    ‖∑ r ∈ Finset.range d, Q.coeff r * z ^ r‖ ≤
      (|h| / Real.sin u) ^ (d - 1) * ∑ r ∈ Finset.range d, ‖Q.coeff r‖ := by
  intro _ x z
  have hsu_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2
  have hsu_le1 : Real.sin u ≤ 1 := Real.sin_le_one u
  have hz_norm : ‖z‖ = |h| / Real.sin u := by
    have hz_sq : ‖z‖ ^ 2 = (|h| / Real.sin u) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp only [z, x]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, add_zero, zero_mul, mul_one]
      have hsc := Real.sin_sq_add_cos_sq u
      field_simp [hsu_pos.ne']
      nlinarith [sq_abs h, hsc]
    have hrhs_nn : 0 ≤ |h| / Real.sin u := div_nonneg (abs_nonneg h) hsu_pos.le
    nlinarith [norm_nonneg z]
  have hratio_ge1 : 1 ≤ |h| / Real.sin u := (one_le_div hsu_pos).mpr (hsu_le1.trans hh)
  calc ‖∑ r ∈ Finset.range d, Q.coeff r * z ^ r‖
      ≤ ∑ r ∈ Finset.range d, ‖Q.coeff r * z ^ r‖ := norm_sum_le _ _
    _ = ∑ r ∈ Finset.range d, ‖Q.coeff r‖ * (|h| / Real.sin u) ^ r := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [norm_mul, norm_pow, hz_norm]
    _ ≤ ∑ r ∈ Finset.range d, ‖Q.coeff r‖ * (|h| / Real.sin u) ^ (d - 1) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hrd : r ≤ d - 1 := by have := Finset.mem_range.mp hr; omega
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hratio_ge1 hrd) (norm_nonneg _)
    _ = (|h| / Real.sin u) ^ (d - 1) * ∑ r ∈ Finset.range d, ‖Q.coeff r‖ := by
        rw [← Finset.sum_mul, mul_comm]

private lemma slicePoly_xpt_alternating (Q : ℂ[X]) {d : ℕ} (hd2 : 2 ≤ d)
    (hQ : Q.Monic) (hd : Q.natDegree = d) (α θ : ℝ) (hsin : Real.sin (α + (d : ℝ) * θ) ≠ 0)
    (h : ℝ)
    (hh : 1 + 2 * (∑ r ∈ Finset.range d, ‖Q.coeff r‖) / Real.sin (Real.pi / (2 * (d : ℝ))) ≤ |h|) :
    ∃ xpt : ℕ → ℝ, StrictAntiOn xpt (Finset.range (d - 1)) ∧
      ∀ j < d - 1,
        0 < ((-1 : ℝ) ^ (⌊(α + (d : ℝ) * θ) / Real.pi⌋ + 1 + (j : ℤ))) *
          (slicePoly Q α θ h).eval (xpt j) := by
  let Hstar : ℝ := 1 + 2 * (∑ r ∈ Finset.range d, ‖Q.coeff r‖) / Real.sin (Real.pi / (2 * (d : ℝ)))
  have hd_pos : 1 ≤ d := by omega
  have hd_posR : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hpi2d_pos : 0 < Real.pi / (2 * (d : ℝ)) := by positivity
  have hpi2d_lt : Real.pi / (2 * (d : ℝ)) < Real.pi := by
    apply div_lt_self Real.pi_pos
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
    linarith
  have hsin_min_pos : 0 < Real.sin (Real.pi / (2 * (d : ℝ))) :=
    Real.sin_pos_of_pos_of_lt_pi hpi2d_pos hpi2d_lt
  have hHstar_ge1 : 1 ≤ Hstar := by
    dsimp [Hstar]
    have : 0 ≤ 2 * (∑ r ∈ Finset.range d, ‖Q.coeff r‖) / Real.sin (Real.pi / (2 * (d : ℝ))) :=
      div_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => norm_nonneg _)) hsin_min_pos.le
    linarith
  have hh1 : 1 ≤ |h| := hHstar_ge1.trans hh
  have hh_pos : 0 < |h| := zero_lt_one.trans_le hh1
  have hh_ne : h ≠ 0 := abs_pos.mp hh_pos
  let σ : ℝ := if 0 < h then 1 else -1
  have hh_eq : h = σ * |h| := by
    dsimp [σ]
    split_ifs with hp
    · rw [one_mul, abs_of_pos hp]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hh_ne)]; ring
  let φ₀ : ℝ := α + (d : ℝ) * θ
  let q : ℤ := ⌊φ₀ / Real.pi⌋
  let δ : ℝ := φ₀ - (q : ℝ) * Real.pi
  have hδ0 : 0 ≤ δ := by
    dsimp [δ, q]
    have hfl : (⌊φ₀ / Real.pi⌋ : ℝ) * Real.pi ≤ φ₀ := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le _)
    linarith
  have hδpi : δ < Real.pi := by
    dsimp [δ, q]
    have hfl : φ₀ < ((⌊φ₀ / Real.pi⌋ : ℝ) + 1) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one _)
    linarith
  let u : ℕ → ℝ := fun j =>
    if 0 < h then (((j : ℝ) + 1) * Real.pi + Real.pi / 2 - δ) / (d : ℝ)
    else (δ + (j : ℝ) * Real.pi + Real.pi / 2) / (d : ℝ)
  have hu_mem : ∀ j < d - 1, u j ∈ Set.Icc (Real.pi / (2 * (d : ℝ))) (Real.pi - Real.pi / (2 * (d : ℝ))) := by
    intro j hj
    have hjR : (j : ℝ) ≤ (d : ℝ) - 2 := by exact_mod_cast (show j ≤ d - 2 by omega)
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    dsimp only [u]
    split_ifs
    · constructor
      · rw [div_le_div_iff₀ (by positivity) hd_posR]
        have hnum : Real.pi / 2 ≤ ((j : ℝ) + 1) * Real.pi + Real.pi / 2 - δ := by
          nlinarith [Real.pi_pos, hδpi, hj0]
        nlinarith [hnum, hd_posR]
      · rw [le_sub_iff_add_le]
        calc (((j : ℝ) + 1) * Real.pi + Real.pi / 2 - δ) / (d : ℝ) + Real.pi / (2 * (d : ℝ))
            = (2 * (((j : ℝ) + 1) * Real.pi + Real.pi / 2 - δ) + Real.pi) / (2 * (d : ℝ)) := by
              ring
          _ ≤ (2 * (d : ℝ) * Real.pi) / (2 * (d : ℝ)) := by
              gcongr; nlinarith [Real.pi_pos, hδ0, hjR]
          _ = Real.pi := by field_simp [hd_posR.ne']
    · constructor
      · rw [div_le_div_iff₀ (by positivity) hd_posR]
        have hnum : Real.pi / 2 ≤ δ + (j : ℝ) * Real.pi + Real.pi / 2 := by
          nlinarith [Real.pi_pos, hδ0, hj0]
        nlinarith [hnum, hd_posR]
      · rw [le_sub_iff_add_le]
        calc (δ + (j : ℝ) * Real.pi + Real.pi / 2) / (d : ℝ) + Real.pi / (2 * (d : ℝ))
            = (2 * (δ + (j : ℝ) * Real.pi + Real.pi / 2) + Real.pi) / (2 * (d : ℝ)) := by
              ring
          _ ≤ (2 * (d : ℝ) * Real.pi) / (2 * (d : ℝ)) := by
              gcongr; nlinarith [Real.pi_pos, hδpi, hjR]
          _ = Real.pi := by field_simp [hd_posR.ne']
  have hu_strict : StrictMonoOn u (Finset.range (d - 1)) := by
    intro i hi j hj hij
    dsimp only [u]
    have hijR : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    split_ifs <;> exact div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) hd_posR
  have hu_Ioo : ∀ j < d - 1, u j ∈ Set.Ioo (0 : ℝ) Real.pi := fun j hj =>
    ⟨lt_of_lt_of_le hpi2d_pos (hu_mem j hj).1, lt_of_le_of_lt (hu_mem j hj).2 (by linarith)⟩
  have hsin_u_ge : ∀ j < d - 1, Real.sin (Real.pi / (2 * (d : ℝ))) ≤ Real.sin (u j) := by
    intro j hj
    have hm := hu_mem j hj
    rcases le_total (u j) (Real.pi / 2) with hle | hge
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hpi2d_pos]) hle hm.1
    · have heq : Real.sin (u j) = Real.sin (Real.pi - u j) := (Real.sin_pi_sub _).symm
      rw [heq]
      refine Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hpi2d_pos]) (by linarith) (by linarith [hm.2])
  let xpt : ℕ → ℝ := fun j => |h| * Real.cos (u j) / Real.sin (u j)
  have hxpt_anti : StrictAntiOn xpt (Finset.range (d - 1)) := by
    intro i hi j hj hij
    have hui := hu_Ioo i (Finset.mem_range.mp hi)
    have huj := hu_Ioo j (Finset.mem_range.mp hj)
    have hus := hu_strict hi hj hij
    have hsi := Real.sin_pos_of_pos_of_lt_pi hui.1 hui.2
    have hsj := Real.sin_pos_of_pos_of_lt_pi huj.1 huj.2
    dsimp only [xpt]
    rw [mul_div_assoc, mul_div_assoc]
    refine mul_lt_mul_of_pos_left ?_ hh_pos
    rw [div_lt_div_iff₀ hsj hsi]
    have hsub : Real.cos (u j) * Real.sin (u i) - Real.sin (u j) * Real.cos (u i) =
        -Real.sin (u j - u i) := by
      rw [Real.sin_sub]; ring
    have hsin_pos : 0 < Real.sin (u j - u i) :=
      Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hus) (by linarith [hui.1, huj.2])
    linarith
  have heval_sign : ∀ j < d - 1,
      0 < ((-1 : ℝ) ^ (q + 1 + (j : ℤ))) * (slicePoly Q α θ h).eval (xpt j) := by
    intro j hj
    have hj_Ioo := hu_Ioo j hj
    have hsu_pos := Real.sin_pos_of_pos_of_lt_pi hj_Ioo.1 hj_Ioo.2
    have harg_eq : Complex.exp ((θ : ℂ) * Complex.I) * ((xpt j : ℂ) + (h : ℂ) * Complex.I) =
        ((|h| / Real.sin (u j) : ℝ) : ℂ) *
          Complex.exp (((θ + σ * u j : ℝ) : ℂ) * Complex.I) := by
      have hdecomp : ((xpt j : ℂ) + (h : ℂ) * Complex.I) =
          ((|h| / Real.sin (u j) : ℝ) : ℂ) * Complex.exp (((σ * u j : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.exp_ofReal_mul_I]
        have hcos : Real.cos (σ * u j) = Real.cos (u j) := by
          dsimp [σ]; split_ifs <;> simp
        have hsin_s : Real.sin (σ * u j) = σ * Real.sin (u j) := by
          dsimp [σ]; split_ifs <;> simp
        rw [hcos, hsin_s]
        nth_rw 1 [hh_eq]
        dsimp [xpt]
        apply Complex.ext
        · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero]
          ring
        · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
            Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
          field_simp [hsu_pos.ne']
          ring
      rw [hdecomp, ← mul_assoc, mul_comm (Complex.exp ((θ : ℂ) * Complex.I)), mul_assoc]
      congr 1
      push_cast
      rw [← Complex.exp_add]
      congr 1
      ring
    have hQ_decomp : Q = X ^ d + ∑ r ∈ Finset.range d, Polynomial.C (Q.coeff r) * X ^ r := by
      have hs := Q.as_sum_range
      rw [hd, Finset.sum_range_succ] at hs
      have htop : (monomial d) (Q.coeff d) = X ^ d := by
        rw [← hd, hQ.coeff_natDegree, hd, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_1, one_mul]
      rw [htop] at hs
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_1, one_mul] at hs
      rw [add_comm] at hs
      exact hs
    rw [slicePoly_eval]
    have hpow_z : (Complex.exp ((θ : ℂ) * Complex.I) * ((xpt j : ℂ) + (h : ℂ) * Complex.I)) ^ d =
        (((|h| / Real.sin (u j)) ^ d : ℝ) : ℂ) *
          Complex.exp (((d : ℝ) * (θ + σ * u j) : ℝ) * Complex.I) := by
      rw [harg_eq, mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
      congr 2
      push_cast; ring
    let Z : ℂ := Complex.exp ((θ : ℂ) * Complex.I) * ((xpt j : ℂ) + (h : ℂ) * Complex.I)
    have hZ_norm : ‖Z‖ = |h| / Real.sin (u j) := by
      dsimp [Z]
      rw [harg_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hh_pos.le hsu_pos.le),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hmain_im : (Complex.exp ((α : ℂ) * Complex.I) * Z ^ d).im =
        (|h| / Real.sin (u j)) ^ d * Real.sin (φ₀ + σ * (d : ℝ) * u j) := by
      change (Complex.exp ((α : ℂ) * Complex.I) *
        (Complex.exp ((θ : ℂ) * Complex.I) * ((xpt j : ℂ) + (h : ℂ) * Complex.I)) ^ d).im = _
      rw [hpow_z, mul_left_comm, ← Complex.exp_add]
      have hexp : ((α : ℂ) * Complex.I + (((d : ℝ) * (θ + σ * u j) : ℝ) : ℂ) * Complex.I) =
          (((φ₀ + σ * (d : ℝ) * u j : ℝ) : ℂ) * Complex.I) := by
        dsimp [φ₀]; push_cast; ring
      rw [hexp, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    have hrem_bd : |(Complex.exp ((α : ℂ) * Complex.I) *
        (∑ r ∈ Finset.range d, Q.coeff r * Z ^ r)).im| ≤
        (|h| / Real.sin (u j)) ^ (d - 1) * ∑ r ∈ Finset.range d, ‖Q.coeff r‖ := by
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      calc ‖∑ r ∈ Finset.range d, Q.coeff r * Z ^ r‖
          ≤ ∑ r ∈ Finset.range d, ‖Q.coeff r * Z ^ r‖ := norm_sum_le _ _
        _ = ∑ r ∈ Finset.range d, ‖Q.coeff r‖ * (|h| / Real.sin (u j)) ^ r := by
            refine Finset.sum_congr rfl fun r _ => by rw [norm_mul, norm_pow, hZ_norm]
        _ ≤ ∑ r ∈ Finset.range d, ‖Q.coeff r‖ * (|h| / Real.sin (u j)) ^ (d - 1) := by
            have hge1 : 1 ≤ |h| / Real.sin (u j) :=
              (one_le_div hsu_pos).mpr ((Real.sin_le_one (u j)).trans hh1)
            refine Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hge1 (by have := Finset.mem_range.mp hr; omega)) (norm_nonneg _)
        _ = (|h| / Real.sin (u j)) ^ (d - 1) * ∑ r ∈ Finset.range d, ‖Q.coeff r‖ := by
            rw [← Finset.sum_mul, mul_comm]
    have heval_split : (Complex.exp ((α : ℂ) * Complex.I) * Q.eval Z).im =
        (Complex.exp ((α : ℂ) * Complex.I) * Z ^ d).im +
        (Complex.exp ((α : ℂ) * Complex.I) *
          (∑ r ∈ Finset.range d, Q.coeff r * Z ^ r)).im := by
      nth_rw 1 [hQ_decomp]
      simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C, mul_add, Complex.add_im]
    have hsin_u_exact : Real.sin (φ₀ + σ * (d : ℝ) * u j) = (-1 : ℝ) ^ (q + 1 + (j : ℤ)) := by
      dsimp only [σ, u, φ₀, δ]
      split_ifs with hp
      · have heq : α + (d : ℝ) * θ + 1 * (d : ℝ) * ((((j : ℝ) + 1) * Real.pi + Real.pi / 2 -
            (α + (d : ℝ) * θ - (q : ℝ) * Real.pi)) / (d : ℝ)) =
            Real.pi / 2 + ((q + 1 + (j : ℤ) : ℤ) : ℝ) * Real.pi := by
          push_cast; field_simp [hd_posR.ne']; ring
        rw [heq, Real.sin_add_int_mul_pi, Real.sin_pi_div_two, mul_one]
      · have heq : α + (d : ℝ) * θ + (-1) * (d : ℝ) *
            (((α + (d : ℝ) * θ - (q : ℝ) * Real.pi) + (j : ℝ) * Real.pi + Real.pi / 2) / (d : ℝ)) =
            Real.pi / 2 + ((q - (j : ℤ) - 1 : ℤ) : ℝ) * Real.pi := by
          push_cast; field_simp [hd_posR.ne']; ring
        rw [heq, Real.sin_add_int_mul_pi, Real.sin_pi_div_two, mul_one]
        have heqp : (-1 : ℝ) ^ (q - (j : ℤ) - 1) * (-1 : ℝ) ^ (2 * ((j : ℤ) + 1)) =
            (-1 : ℝ) ^ (q + 1 + (j : ℤ)) := by
          rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
            show q - (j : ℤ) - 1 + 2 * ((j : ℤ) + 1) = q + 1 + (j : ℤ) by ring]
        rw [zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, mul_one] at heqp
        exact heqp
    have hmag_dom : (|h| / Real.sin (u j)) ^ (d - 1) * ∑ r ∈ Finset.range d, ‖Q.coeff r‖ <
        (1 / 2 : ℝ) * (|h| / Real.sin (u j)) ^ d := by
      have hpow_d : (|h| / Real.sin (u j)) ^ d =
          (|h| / Real.sin (u j)) ^ (d - 1) * (|h| / Real.sin (u j)) := by
        rw [← pow_succ, Nat.sub_add_cancel hd_pos]
      rw [hpow_d]
      have hpos_p : 0 < (|h| / Real.sin (u j)) ^ (d - 1) := pow_pos (div_pos hh_pos hsu_pos) _
      have hsum_strict : ∑ r ∈ Finset.range d, ‖Q.coeff r‖ < (1 / 2 : ℝ) * (|h| / Real.sin (u j)) := by
        have hs_le := hsin_u_ge j hj
        have h1 : 2 * (∑ r ∈ Finset.range d, ‖Q.coeff r‖) / Real.sin (Real.pi / (2 * (d : ℝ))) < |h| := by
          linarith only [hh, hHstar_ge1, hd_posR]
        have h2 := (div_lt_iff₀ hsin_min_pos).mp h1
        have h4 : |h| * Real.sin (Real.pi / (2 * (d : ℝ))) ≤ |h| * Real.sin (u j) :=
          mul_le_mul_of_nonneg_left hs_le hh_pos.le
        have h5 : 2 * (∑ r ∈ Finset.range d, ‖Q.coeff r‖) < |h| * Real.sin (u j) := h2.trans_le h4
        have h6 : 2 * (∑ r ∈ Finset.range d, ‖Q.coeff r‖) < |h| / Real.sin (u j) := by
          have hle_div : |h| * Real.sin (u j) ≤ |h| / Real.sin (u j) := by
            rw [le_div_iff₀ hsu_pos, mul_assoc]
            have hsq1 : Real.sin (u j) * Real.sin (u j) ≤ 1 := by
              nlinarith [Real.sin_le_one (u j), hsu_pos]
            exact mul_le_of_le_one_right hh_pos.le hsq1
          exact h5.trans_le hle_div
        linarith only [h6]
      calc (|h| / Real.sin (u j)) ^ (d - 1) * ∑ r ∈ Finset.range d, ‖Q.coeff r‖
          < (|h| / Real.sin (u j)) ^ (d - 1) * ((1 / 2 : ℝ) * (|h| / Real.sin (u j))) :=
            mul_lt_mul_of_pos_left hsum_strict hpos_p
        _ = (1 / 2 : ℝ) * ((|h| / Real.sin (u j)) ^ (d - 1) * (|h| / Real.sin (u j))) := by ring
    change 0 < ((-1 : ℝ) ^ (q + 1 + (j : ℤ))) * (Complex.exp ((α : ℂ) * Complex.I) * Q.eval Z).im
    rw [heval_split, hmain_im, hsin_u_exact, mul_add]
    have hp1 : ((-1 : ℝ) ^ (q + 1 + (j : ℤ))) * (((|h| / Real.sin (u j)) ^ d) * ((-1 : ℝ) ^ (q + 1 + (j : ℤ)))) =
        (|h| / Real.sin (u j)) ^ d := by
      have hsq1 : ((-1 : ℝ) ^ (q + 1 + (j : ℤ))) * ((-1 : ℝ) ^ (q + 1 + (j : ℤ))) = 1 := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul,
          show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
      calc ((-1 : ℝ) ^ (q + 1 + (j : ℤ))) * ((|h| / Real.sin (u j)) ^ d * (-1 : ℝ) ^ (q + 1 + (j : ℤ)))
          = (((-1 : ℝ) ^ (q + 1 + (j : ℤ))) * (-1 : ℝ) ^ (q + 1 + (j : ℤ))) * (|h| / Real.sin (u j)) ^ d := by ring
        _ = (|h| / Real.sin (u j)) ^ d := by rw [hsq1, one_mul]
    rw [hp1]
    have habs_m : |(-1 : ℝ) ^ (q + 1 + (j : ℤ))| = 1 := by
      rw [abs_zpow, abs_neg, abs_one, one_zpow]
    have hneg_rem : |((-1 : ℝ) ^ (q + 1 + (j : ℤ))) *
        (Complex.exp ((α : ℂ) * Complex.I) *
          (∑ r ∈ Finset.range d, Q.coeff r * Z ^ r)).im| <
        (|h| / Real.sin (u j)) ^ d := by
      rw [abs_mul, habs_m, one_mul]
      have hpos_pow : 0 < (|h| / Real.sin (u j)) ^ d := pow_pos (div_pos hh_pos hsu_pos) d
      linarith only [hrem_bd, hmag_dom, hpos_pow]
    linarith only [(abs_lt.mp hneg_rem).1]
  exact ⟨xpt, hxpt_anti, heval_sign⟩

lemma slicePoly_ncard_eq_deg_of_abs_ge (Q : ℂ[X]) {d : ℕ} (hd_pos : 1 ≤ d)
    (hQ : Q.Monic) (hd : Q.natDegree = d) (α θ : ℝ) (hsin : Real.sin (α + (d : ℝ) * θ) ≠ 0) :
    let Hstar : ℝ := 1 + 2 * (∑ r ∈ Finset.range d, ‖Q.coeff r‖) / Real.sin (Real.pi / (2 * (d : ℝ)))
    ∀ h : ℝ, Hstar ≤ |h| →
      ({x : ℝ | (slicePoly Q α θ h).eval x = 0}).ncard = d := by
  intro Hstar h hh
  have hd_posR : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hpi2d_pos : 0 < Real.pi / (2 * (d : ℝ)) := by positivity
  have hpi2d_lt : Real.pi / (2 * (d : ℝ)) < Real.pi := by
    apply div_lt_self Real.pi_pos
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
    linarith
  have hsin_min_pos : 0 < Real.sin (Real.pi / (2 * (d : ℝ))) :=
    Real.sin_pos_of_pos_of_lt_pi hpi2d_pos hpi2d_lt
  have hHstar_ge1 : 1 ≤ Hstar := by
    dsimp [Hstar]
    have : 0 ≤ 2 * (∑ r ∈ Finset.range d, ‖Q.coeff r‖) / Real.sin (Real.pi / (2 * (d : ℝ))) :=
      div_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => norm_nonneg _)) hsin_min_pos.le
    linarith
  have hh1 : 1 ≤ |h| := hHstar_ge1.trans hh
  have hh_pos : 0 < |h| := zero_lt_one.trans_le hh1
  have hh_ne : h ≠ 0 := abs_pos.mp hh_pos
  obtain ⟨hne, hfin, hcard_le⟩ := slicePoly_ncard_le hQ hd hsin
  refine le_antisymm hcard_le ?_
  let σ : ℝ := if 0 < h then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hh_eq : h = σ * |h| := by
    dsimp [σ]
    split_ifs with hp
    · rw [one_mul, abs_of_pos hp]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hh_ne)]; ring
  let φ₀ : ℝ := α + (d : ℝ) * θ
  let q : ℤ := ⌊φ₀ / Real.pi⌋
  let δ : ℝ := φ₀ - (q : ℝ) * Real.pi
  have hδ0 : 0 ≤ δ := by
    dsimp [δ, q]
    have hfl : (⌊φ₀ / Real.pi⌋ : ℝ) * Real.pi ≤ φ₀ := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le _)
    linarith
  have hδpi : δ < Real.pi := by
    dsimp [δ, q]
    have hfl : φ₀ < ((⌊φ₀ / Real.pi⌋ : ℝ) + 1) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one _)
    linarith
  have hδ_pos : 0 < δ := by
    refine lt_of_le_of_ne hδ0 ?_
    intro h0
    apply hsin
    have heq : α + (d : ℝ) * θ = (q : ℝ) * Real.pi := by dsimp [φ₀, δ] at h0 ⊢; linarith
    rw [heq, Real.sin_int_mul_pi]
  let evalSign : ℤ := (-1 : ℤ) ^ q.natAbs
  have hsin_φ₀_sign : 0 < ((-1 : ℝ) ^ q) * Real.sin φ₀ := by
    have heq : φ₀ = δ + (q : ℝ) * Real.pi := by dsimp [δ]; ring
    rw [heq, Real.sin_add_int_mul_pi]
    have hp : ((-1 : ℝ) ^ q) * ((-1 : ℝ) ^ q) = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul,
        show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
    calc ((-1 : ℝ) ^ q) * (((-1 : ℝ) ^ q) * Real.sin δ)
        = (((-1 : ℝ) ^ q) * ((-1 : ℝ) ^ q)) * Real.sin δ := by ring
      _ = Real.sin δ := by rw [hp, one_mul]
      _ > 0 := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδpi
  by_cases hd1 : d = 1
  · subst hd1
    have hcoeff1 : (slicePoly Q α θ h).coeff 1 = Real.sin (α + (1 : ℕ) * θ) :=
      (slicePoly_natDegree_le_and_coeff hQ hd α θ h).2
    have hdeg1 : (slicePoly Q α θ h).natDegree = 1 :=
      le_antisymm (slicePoly_natDegree_le_and_coeff hQ hd α θ h).1
        (Polynomial.le_natDegree_of_ne_zero (by simpa [hcoeff1] using hsin))
    have hlin : slicePoly Q α θ h =
        Polynomial.C ((slicePoly Q α θ h).coeff 1) * X + Polynomial.C ((slicePoly Q α θ h).coeff 0) := by
      exact Polynomial.eq_X_add_C_of_natDegree_le_one hdeg1.le
    let x₀ : ℝ := -((slicePoly Q α θ h).coeff 0) / ((slicePoly Q α θ h).coeff 1)
    have hx₀ : (slicePoly Q α θ h).eval x₀ = 0 := by
      rw [hlin]
      simp only [eval_add, eval_mul, eval_C, eval_X, x₀]
      have hc1 : (slicePoly Q α θ h).coeff 1 ≠ 0 := by simpa [hcoeff1] using hsin
      field_simp [hc1]
      ring
    have h1le : 1 ≤ ({x : ℝ | (slicePoly Q α θ h).eval x = 0}).ncard :=
      Nat.succ_le_of_lt ((Set.ncard_pos hfin).mpr ⟨x₀, hx₀⟩)
    exact h1le
  · have hd2 : 2 ≤ d := by omega
    obtain ⟨xpt, hxpt_anti, heval_sign⟩ :=
      slicePoly_xpt_alternating Q hd2 hQ hd α θ hsin h hh
    -- Complete the d zeros from d - 1 alternating sign points plus +-infty limits
    let f : ℝ → ℝ := fun x => (slicePoly Q α θ h).eval x
    have hf_cont : Continuous f := (slicePoly Q α θ h).continuous
    have hf_deg : (slicePoly Q α θ h).natDegree = d :=
      le_antisymm (slicePoly_natDegree_le_and_coeff hQ hd α θ h).1
        (Polynomial.le_natDegree_of_ne_zero (by rw [(slicePoly_natDegree_le_and_coeff hQ hd α θ h).2]; exact hsin))
    have hf_lc : (slicePoly Q α θ h).leadingCoeff = Real.sin φ₀ := by
      rw [← coeff_natDegree, hf_deg, (slicePoly_natDegree_le_and_coeff hQ hd α θ h).2]
    have hpos_inf : ∀ M : ℝ, ∃ X : ℝ, M < X ∧ 0 < ((-1 : ℝ) ^ q) * f X := by
      intro M
      let S : ℝ[X] := Polynomial.C ((-1 : ℝ) ^ q) * slicePoly Q α θ h
      have hS_lc : S.leadingCoeff = ((-1 : ℝ) ^ q) * Real.sin φ₀ := by
        dsimp [S]
        rw [leadingCoeff_mul, leadingCoeff_C, hf_lc]
      have hS_pos : 0 < S.leadingCoeff := by rw [hS_lc]; exact hsin_φ₀_sign
      have hS_deg : 0 < S.degree := by
        have hS0 : (-1 : ℝ) ^ q ≠ 0 := zpow_ne_zero _ (by norm_num)
        dsimp [S]
        rw [degree_C_mul hS0, degree_eq_natDegree hne, hf_deg]
        exact_mod_cast hd_pos
      have htend := S.tendsto_atTop_of_leadingCoeff_nonneg hS_deg hS_pos.le
      obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp htend 1)
      refine ⟨max X₀ (M + 1), by linarith [le_max_right X₀ (M + 1)], ?_⟩
      have h1 : 1 ≤ S.eval (max X₀ (M + 1)) := hX₀ (max X₀ (M + 1)) (le_max_left _ _)
      have h2 : S.eval (max X₀ (M + 1)) = ((-1 : ℝ) ^ q) * f (max X₀ (M + 1)) := by simp [S, f]
      linarith
    have hneg_inf : ∀ M : ℝ, ∃ X₀ : ℝ, X₀ < M ∧ 0 < ((-1 : ℝ) ^ (q + (d : ℤ))) * f X₀ := by
      intro M
      let S : ℝ[X] := Polynomial.C ((-1 : ℝ) ^ (q + (d : ℤ))) * (slicePoly Q α θ h).comp (-X)
      have hS_eval : ∀ x : ℝ, S.eval x = ((-1 : ℝ) ^ (q + (d : ℤ))) * f (-x) := by
        intro x; simp [S, f, eval_comp]
      have hcomp_deg : ((slicePoly Q α θ h).comp (-X)).natDegree = d := by
        rw [natDegree_comp, hf_deg, natDegree_neg, natDegree_X, mul_one]
      have hcomp_lc : ((slicePoly Q α θ h).comp (-X)).leadingCoeff = (-1 : ℝ) ^ d * Real.sin φ₀ := by
        rw [leadingCoeff_comp (by simp), hf_lc, hf_deg]
        simp [mul_comm]
      have hS_lc : S.leadingCoeff = ((-1 : ℝ) ^ q) * Real.sin φ₀ := by
        dsimp [S]
        rw [leadingCoeff_mul, leadingCoeff_C, hcomp_lc]
        have h1 : ((-1 : ℝ) ^ (q + (d : ℤ))) * ((-1 : ℝ) ^ d) = (-1 : ℝ) ^ q := by
          rw [← zpow_natCast (-1 : ℝ) d, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
            show q + (d : ℤ) + (d : ℤ) = q + 2 * (d : ℤ) by ring,
            zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul,
            show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, mul_one]
        calc ((-1 : ℝ) ^ (q + (d : ℤ))) * ((-1 : ℝ) ^ d * Real.sin φ₀)
            = (((-1 : ℝ) ^ (q + (d : ℤ))) * (-1 : ℝ) ^ d) * Real.sin φ₀ := by ring
          _ = (-1 : ℝ) ^ q * Real.sin φ₀ := by rw [h1]
      have hS_pos : 0 < S.leadingCoeff := by rw [hS_lc]; exact hsin_φ₀_sign
      have hS_deg : 0 < S.degree := by
        have hS0 : (-1 : ℝ) ^ (q + (d : ℤ)) ≠ 0 := zpow_ne_zero _ (by norm_num)
        have hcomp_ne : (slicePoly Q α θ h).comp (-X) ≠ 0 := by
          intro h0; rw [h0, natDegree_zero] at hcomp_deg; omega
        dsimp [S]
        rw [degree_C_mul hS0, degree_eq_natDegree hcomp_ne, hcomp_deg]
        exact_mod_cast hd_pos
      have htend := S.tendsto_atTop_of_leadingCoeff_nonneg hS_deg hS_pos.le
      obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp htend 1)
      let X₁ := -(max Y₀ (-M + 1))
      refine ⟨X₁, ?_, ?_⟩
      · dsimp [X₁]; linarith [le_max_right Y₀ (-M + 1)]
      · have h1 : 1 ≤ S.eval (max Y₀ (-M + 1)) := hY₀ (max Y₀ (-M + 1)) (le_max_left _ _)
        rw [hS_eval] at h1
        simpa [X₁, neg_neg] using by linarith
    obtain ⟨Xhi, hXhi_gt, hXhi_pos⟩ := hpos_inf (xpt 0)
    obtain ⟨Xlo, hXlo_lt, hXlo_pos⟩ := hneg_inf (xpt (d - 2))
    let y : ℕ → ℝ := fun j => if j = 0 then Xlo else if j ≤ d - 1 then xpt (d - 1 - j) else Xhi
    have hy_strict : StrictMonoOn y (Finset.range (d + 1)) := by
      intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
      · have hj_pos : 1 ≤ j := hij
        dsimp [y]
        rw [if_neg (by omega : j ≠ 0)]
        split_ifs with hjd
        · rcases eq_or_lt_of_le (show d - 1 - j ≤ d - 2 by omega) with h_eq | h_lt
          · rw [h_eq]; exact hXlo_lt
          · exact hXlo_lt.trans (hxpt_anti (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
              (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) h_lt)
        · have hd0 : xpt (d - 2) ≤ xpt 0 := by
            by_cases h2 : d = 2
            · rw [show d - 2 = 0 by omega]
            · exact (hxpt_anti (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
                (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) (by omega)).le
          exact hXlo_lt.trans (hd0.trans_lt hXhi_gt)
      · have hj_pos : 1 ≤ j := hi_pos.trans hij
        dsimp [y]
        rw [if_neg hi_pos.ne', if_neg (by omega : j ≠ 0), if_pos (by omega)]
        split_ifs with hjd
        · exact hxpt_anti (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) (by omega)
        · have hj_eq : j = d := by omega
          by_cases hi1 : i = d - 1
          · subst hi1; simpa using hXhi_gt
          · have hlt := hxpt_anti (Finset.mem_coe.mpr (Finset.mem_range.mpr (show 0 < d - 1 by omega)))
              (Finset.mem_coe.mpr (Finset.mem_range.mpr (show d - 1 - i < d - 1 by omega)))
              (by omega : 0 < d - 1 - i)
            exact hlt.trans hXhi_gt
    have hy_sign : ∀ j ≤ d, 0 < ((-1 : ℝ) ^ (q + (d : ℤ) - (j : ℤ))) * f (y j) := by
      intro j hj
      dsimp only [y]
      by_cases hj0 : j = 0
      · subst hj0; simpa using hXlo_pos
      · rw [if_neg hj0]
        by_cases hjd : j ≤ d - 1
        · rw [if_pos hjd]
          have hsub : q + 1 + ((d - 1 - j : ℕ) : ℤ) = q + (d : ℤ) - (j : ℤ) := by omega
          have he := heval_sign (d - 1 - j) (by omega)
          rw [hsub] at he
          exact he
        · rw [if_neg hjd]
          have hjeq : j = d := by omega
          subst hjeq
          simpa using hXhi_pos
    have hroots_in : ∀ j < d, ∃ r ∈ Set.Ioo (y j) (y (j + 1)), f r = 0 := by
      intro j hj
      have hlt := hy_strict (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) (Nat.lt_succ_self j)
      have hs1 := hy_sign j hj.le
      have hs2 := hy_sign (j + 1) (by omega)
      have hneg_prod : f (y j) * f (y (j + 1)) < 0 := by
        let s1 : ℝ := (-1 : ℝ) ^ (q + (d : ℤ) - (j : ℤ))
        let s2 : ℝ := (-1 : ℝ) ^ (q + (d : ℤ) - ((j + 1 : ℕ) : ℤ))
        have hs12 : s1 * s2 = -1 := by
          dsimp [s1, s2]
          push_cast
          have hexp : q + (d : ℤ) - (j : ℤ) + (q + (d : ℤ) - ((j : ℤ) + 1)) =
              2 * (q + (d : ℤ) - (j : ℤ) - 1) + 1 := by ring
          rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), hexp,
            zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul,
            show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul, zpow_one]
        have hpos_m : 0 < (s1 * f (y j)) * (s2 * f (y (j + 1))) := mul_pos hs1 hs2
        have heq_m : (s1 * f (y j)) * (s2 * f (y (j + 1))) = -(f (y j) * f (y (j + 1))) := by
          calc (s1 * f (y j)) * (s2 * f (y (j + 1)))
              = (s1 * s2) * (f (y j) * f (y (j + 1))) := by ring
            _ = -(f (y j) * f (y (j + 1))) := by rw [hs12]; ring
        linarith only [hpos_m, heq_m]
      rcases lt_or_gt_of_ne (show f (y j) ≠ 0 from fun h0 => by
          rw [h0, zero_mul] at hneg_prod; exact lt_irrefl 0 hneg_prod) with hj_neg | hj_pos
      · have hj1_pos : 0 < f (y (j + 1)) :=
          (mul_neg_iff.mp hneg_prod).elim
            (fun ⟨hp, _⟩ => absurd (hp.trans hj_neg) (lt_irrefl 0)) (fun ⟨_, hp⟩ => hp)
        obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Ioo hlt.le hf_cont.continuousOn ⟨hj_neg, hj1_pos⟩
        exact ⟨r, hr_mem, hr0⟩
      · have hj1_neg : f (y (j + 1)) < 0 :=
          (mul_neg_iff.mp hneg_prod).elim
            (fun ⟨_, hn⟩ => hn) (fun ⟨hn, _⟩ => absurd (hj_pos.trans hn) (lt_irrefl 0))
        obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Ioo' hlt.le hf_cont.continuousOn ⟨hj1_neg, hj_pos⟩
        exact ⟨r, hr_mem, hr0⟩
    let z : ℕ → ℝ := fun j => if hj : j < d then Classical.choose (hroots_in j hj) else 0
    have hz_mem : ∀ j (hj : j < d), z j ∈ Set.Ioo (y j) (y (j + 1)) := fun j hj => by
      dsimp [z]; rw [dif_pos hj]; exact (Classical.choose_spec (hroots_in j hj)).1
    have hz0 : ∀ j (hj : j < d), f (z j) = 0 := fun j hj => by
      dsimp [z]; rw [dif_pos hj]; exact (Classical.choose_spec (hroots_in j hj)).2
    have hz_strict : StrictMonoOn z (Finset.range d : Set ℕ) := by
      intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      have h1 : z i < y (i + 1) := (hz_mem i hi).2
      have h2 : y (i + 1) ≤ y j := hy_strict.monotoneOn
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) (by omega)
      have h3 : y j < z j := (hz_mem j hj).1
      linarith
    have hsub_z : ((Finset.range d).image z : Set ℝ) ⊆ {x : ℝ | (slicePoly Q α θ h).eval x = 0} := by
      intro _ hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact hz0 i (Finset.mem_range.mp hi)
    calc d = (Finset.range d).card := (Finset.card_range d).symm
      _ = ((Finset.range d).image z).card := (Finset.card_image_of_injOn hz_strict.injOn).symm
      _ = ((Finset.range d).image z : Set ℝ).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ ({x : ℝ | (slicePoly Q α θ h).eval x = 0}).ncard := Set.ncard_le_ncard hsub_z hfin

lemma ncard_zeros_le_ncard_deriv_zeros_add_one (p : ℝ[X]) (hp : p ≠ 0) (hpd : p.derivative ≠ 0) :
    ({x : ℝ | p.eval x = 0}).ncard ≤ ({x : ℝ | p.derivative.eval x = 0}).ncard + 1 := by
  have hfin : {x : ℝ | p.eval x = 0}.Finite := by
    refine (p.roots.toFinset.finite_toSet).subset fun x hx => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hx
  have hfin_d : {x : ℝ | p.derivative.eval x = 0}.Finite := by
    refine (p.derivative.roots.toFinset.finite_toSet).subset fun x hx => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpd]
    exact hx
  by_cases hle1 : hfin.toFinset.card ≤ 1
  · have hnc : ({x : ℝ | p.eval x = 0}).ncard = hfin.toFinset.card := by
      rw [← Set.ncard_coe_finset hfin.toFinset, Set.Finite.coe_toFinset hfin]
    omega
  · have hge2 : 2 ≤ hfin.toFinset.card := by omega
    let T := hfin.toFinset
    let e := T.orderEmbOfFin rfl
    have hrolle : ∀ i : Fin (T.card - 1),
        ∃ c ∈ Set.Ioo (e ⟨i.1, by omega⟩) (e ⟨i.1 + 1, by omega⟩), p.derivative.eval c = 0 := by
      intro i
      have hlt : e ⟨i.1, by omega⟩ < e ⟨i.1 + 1, by omega⟩ :=
        e.strictMono (by rw [Fin.lt_def]; dsimp only; omega)
      have hx1 : p.eval (e ⟨i.1, by omega⟩) = 0 :=
        hfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem T rfl _)
      have hx2 : p.eval (e ⟨i.1 + 1, by omega⟩) = 0 :=
        hfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem T rfl _)
      obtain ⟨c, hc_mem, hcd⟩ := exists_deriv_eq_zero hlt p.continuous.continuousOn (hx1.trans hx2.symm)
      refine ⟨c, hc_mem, ?_⟩
      rwa [← (p.hasDerivAt c).deriv]
    choose c hc_mem hc0 using hrolle
    have hc_strict : StrictMono c := by
      intro i j hij
      have h1 : c i < e ⟨i.1 + 1, by omega⟩ := (hc_mem i).2
      have h2 : e ⟨i.1 + 1, by omega⟩ ≤ e ⟨j.1, by omega⟩ :=
        e.monotone (by rw [Fin.le_def]; exact hij)
      have h3 : e ⟨j.1, by omega⟩ < c j := (hc_mem j).1
      linarith
    have hsub : (Finset.univ.image c : Set ℝ) ⊆ {x : ℝ | p.derivative.eval x = 0} := by
      rintro _ hmem
      rw [Finset.mem_coe, Finset.mem_image] at hmem
      obtain ⟨i, _, rfl⟩ := hmem
      exact hc0 i
    have hcard_le : T.card - 1 ≤ ({x : ℝ | p.derivative.eval x = 0}).ncard := by
      calc T.card - 1 = (Finset.univ : Finset (Fin (T.card - 1))).card := (Fintype.card_fin _).symm
        _ = (Finset.univ.image c).card := (Finset.card_image_of_injective _ hc_strict.injective).symm
        _ = ((Finset.univ.image c : Set ℝ)).ncard := (Set.ncard_coe_finset _).symm
        _ ≤ ({x : ℝ | p.derivative.eval x = 0}).ncard := Set.ncard_le_ncard hsub hfin_d
    have hnc : ({x : ℝ | p.eval x = 0}).ncard = T.card := by
      rw [← Set.ncard_coe_finset T, Set.Finite.coe_toFinset hfin]
    omega

lemma slicePoly_ncard_iterated_deriv_le {n k : ℕ} (hk : k < n) {G : ℂ[X]} (hG : G.Monic)
    (hdG : G.natDegree = n) {θ h : ℝ} (hsin : Real.sin ((n : ℝ) * θ) ≠ 0) :
    let P : ℂ[X] := Polynomial.C (n.descFactorial k : ℂ)⁻¹ * Polynomial.derivative^[k] G
    ((n - k : ℕ) : ℝ) - ({x : ℝ | (slicePoly P ((k : ℝ) * θ) θ h).eval x = 0}).ncard ≤
      (n : ℝ) - ({x : ℝ | (slicePoly G 0 θ h).eval x = 0}).ncard := by
  intro P
  have htop_j : ∀ j ≤ k, (Polynomial.derivative^[j] (slicePoly G 0 θ h)) ≠ 0 := by
    intro j hj h0
    have hc : (Polynomial.derivative^[j] (slicePoly G 0 θ h)).coeff (n - j) =
        ((n.descFactorial j : ℕ) : ℝ) * Real.sin ((n : ℝ) * θ) := by
      rw [coeff_iterate_derivative, Nat.sub_add_cancel (by omega : j ≤ n),
        (slicePoly_natDegree_le_and_coeff hG hdG 0 θ h).2, zero_add, nsmul_eq_mul]
    rw [h0, coeff_zero] at hc
    have hdf : (n.descFactorial j : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
    rcases mul_eq_zero.mp hc.symm with h1 | h2
    · exact hdf h1
    · exact hsin h2
  have hrolle_ind : ∀ j ≤ k,
      ({x : ℝ | (slicePoly G 0 θ h).eval x = 0}).ncard ≤
        ({x : ℝ | (Polynomial.derivative^[j] (slicePoly G 0 θ h)).eval x = 0}).ncard + j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (Nat.le_of_succ_le hj)
      have h2 := ncard_zeros_le_ncard_deriv_zeros_add_one (Polynomial.derivative^[j] (slicePoly G 0 θ h))
        (htop_j j (Nat.le_of_succ_le hj))
        (by simpa [Function.iterate_succ_apply'] using htop_j (j + 1) hj)
      have h2' : ({x : ℝ | (Polynomial.derivative^[j] (slicePoly G 0 θ h)).eval x = 0}).ncard ≤
          ({x : ℝ | (Polynomial.derivative^[j + 1] (slicePoly G 0 θ h)).eval x = 0}).ncard + 1 := by
        simpa only [← Function.iterate_succ_apply'] using h2
      omega
  have hk_bd := hrolle_ind k le_rfl
  have heq_roots : {x : ℝ | (Polynomial.derivative^[k] (slicePoly G 0 θ h)).eval x = 0} =
      {x : ℝ | (slicePoly P ((k : ℝ) * θ) θ h).eval x = 0} := by
    ext x
    have hs : (Polynomial.derivative^[k] (slicePoly G 0 θ h)).eval x =
        (n.descFactorial k : ℝ) * (slicePoly P ((k : ℝ) * θ) θ h).eval x := by
      rw [slicePoly_iterated_deriv_eq hk.le G θ h, Polynomial.eval_mul, Polynomial.eval_C]
    have hdf : (n.descFactorial k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hk.le).ne'
    simp [Set.mem_setOf_eq, hs, hdf]
  rw [heq_roots] at hk_bd
  have hnc_R : (({x : ℝ | (slicePoly G 0 θ h).eval x = 0}).ncard : ℝ) ≤
      (({x : ℝ | (slicePoly P ((k : ℝ) * θ) θ h).eval x = 0}).ncard : ℝ) + (k : ℝ) := by
    exact_mod_cast hk_bd
  have hnkR : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by exact_mod_cast Nat.cast_sub hk.le
  linarith

lemma measurableSet_badAngles (d : ℕ) (_hd : 1 ≤ d) (α : ℝ) :
    MeasurableSet {θ ∈ Set.Ioo (0 : ℝ) Real.pi | Real.sin (α + (d : ℝ) * θ) = 0} := by
  have hcl : IsClosed {θ : ℝ | Real.sin (α + (d : ℝ) * θ) = 0} :=
    isClosed_singleton.preimage (by fun_prop)
  exact measurableSet_Ioo.inter hcl.measurableSet

lemma badAngles_volume_zero (d : ℕ) (hd : 1 ≤ d) (α : ℝ) :
    volume {θ ∈ Set.Ioo (0 : ℝ) Real.pi | Real.sin (α + (d : ℝ) * θ) = 0} = 0 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Z : ℝ → ℂ := fun θ => Complex.exp (((2 * (α + (d : ℝ) * θ) : ℝ) : ℂ) * Complex.I) - 1
  have hfin : {θ ∈ Set.Ioo (0 : ℝ) Real.pi | Real.sin (α + (d : ℝ) * θ) = 0}.Finite := by
    let f : ℤ → ℝ := fun k => ((k : ℝ) * Real.pi - α) / (d : ℝ)
    have hsub : {θ ∈ Set.Ioo (0 : ℝ) Real.pi | Real.sin (α + (d : ℝ) * θ) = 0} ⊆
        f '' (Finset.Icc ⌊α / Real.pi⌋ ⌈(α + (d : ℝ) * Real.pi) / Real.pi⌉ : Set ℤ) := by
      intro θ ⟨hθ, hsin⟩
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
      have hk_lo : ⌊α / Real.pi⌋ ≤ k := by
        have h1 : α / Real.pi < (k : ℝ) := (div_lt_iff₀ Real.pi_pos).mpr (by
          have := hθ.1
          have : (0 : ℝ) < (d : ℝ) * θ := by positivity
          linarith)
        have hfl : (⌊α / Real.pi⌋ : ℝ) ≤ α / Real.pi := Int.floor_le _
        exact_mod_cast (hfl.trans_lt h1).le
      have hk_hi : k ≤ ⌈(α + (d : ℝ) * Real.pi) / Real.pi⌉ := by
        have h1 : (k : ℝ) < (α + (d : ℝ) * Real.pi) / Real.pi := (lt_div_iff₀ Real.pi_pos).mpr (by
          have := hθ.2
          have : (d : ℝ) * θ < (d : ℝ) * Real.pi := by gcongr
          linarith)
        have hce : (k : ℝ) ≤ (⌈(α + (d : ℝ) * Real.pi) / Real.pi⌉ : ℝ) :=
          h1.le.trans (Int.le_ceil _)
        exact_mod_cast hce
      refine ⟨k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩), ?_⟩
      dsimp [f]
      field_simp [hd_ne]
      linarith
    exact ((Finset.Icc _ _).finite_toSet.image f).subset hsub
  exact hfin.measure_zero volume

lemma slice_integrable_and_rolle_le {n k : ℕ} (hk : k < n) (hk1 : 1 ≤ n - k) {G : ℂ[X]}
    (hG : G.Monic) (hdG : G.natDegree = n) :
    let P : ℂ[X] := Polynomial.C (n.descFactorial k : ℂ)⁻¹ * Polynomial.derivative^[k] G
    (∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      Integrable (fun h : ℝ => ((n - k : ℕ) : ℝ) -
        (({x : ℝ | (slicePoly P ((k : ℝ) * θ) θ h).eval x = 0}).ncard : ℝ))) ∧
    IntegrableOn (fun θ : ℝ => ∫ h : ℝ, ((n - k : ℕ) : ℝ) -
        (({x : ℝ | (slicePoly P ((k : ℝ) * θ) θ h).eval x = 0}).ncard : ℝ))
      (Set.Ioo (0 : ℝ) Real.pi) ∧
    (∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n - k : ℕ) : ℝ) -
        (({x : ℝ | (slicePoly P ((k : ℝ) * θ) θ h).eval x = 0}).ncard : ℝ)) ≤
      ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (slicePoly G 0 θ h).eval x = 0}).ncard : ℝ)) := by
  intro P
  have hm_eq : P.Monic ∧ P.natDegree = n - k := by
    have hdf : (n.descFactorial k : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hk.le).ne'
    have htop : (Polynomial.derivative^[k] G).coeff (n - k) = (n.descFactorial k : ℂ) := by
      rw [coeff_iterate_derivative, Nat.sub_add_cancel hk.le, ← hdG, hG.coeff_natDegree, nsmul_eq_mul, mul_one]
    have hdeg : P.natDegree = n - k := by
      dsimp [P]; rw [natDegree_C_mul (inv_ne_zero hdf)]
      exact natDegree_eq_of_le_of_coeff_ne_zero (by simpa [hdG] using natDegree_iterate_derivative G k)
        (by rw [htop]; exact hdf)
    have hmon : P.Monic := by
      change P.leadingCoeff = 1
      rw [← coeff_natDegree, hdeg]
      dsimp [P]; rw [coeff_C_mul, htop, inv_mul_cancel₀ hdf]
    exact ⟨hmon, hdeg⟩
  obtain ⟨hP_mon, hP_deg⟩ := hm_eq
  let H₀ : ℝ := 1 + 2 * (∑ r ∈ Finset.range n, ‖G.coeff r‖) / Real.sin (Real.pi / (2 * (n : ℝ)))
  let Hₖ : ℝ := 1 + 2 * (∑ r ∈ Finset.range (n - k), ‖P.coeff r‖) / Real.sin (Real.pi / (2 * ((n - k : ℕ) : ℝ)))
  let Bad := {θ ∈ Set.Ioo (0 : ℝ) Real.pi | Real.sin ((n : ℝ) * θ) = 0}
  have hBad_null : volume Bad = 0 := by
    simpa [Bad] using badAngles_volume_zero n (by omega) 0
  have hGood_ae : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      θ ∈ Set.Ioo (0 : ℝ) Real.pi ∧ Real.sin ((n : ℝ) * θ) ≠ 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [compl_mem_ae_iff.mpr hBad_null] with θ hθ hIoo
    refine ⟨hIoo, fun h0 => hθ ⟨hIoo, ?_⟩⟩
    simpa using h0
  let fg : ℝ × ℝ → ℝ := fun p =>
    (({x : ℝ | (slicePoly G 0 p.1 p.2).eval x = 0}).ncard : ℝ)
  let fp : ℝ × ℝ → ℝ := fun p =>
    (({x : ℝ | (slicePoly P ((k : ℝ) * p.1) p.1 p.2).eval x = 0}).ncard : ℝ)
  have hInt_slice : ∀ (Q : ℂ[X]) (d : ℕ) (hd1 : 1 ≤ d) (hQ : Q.Monic) (hdQ : Q.natDegree = d)
      (α : ℝ → ℝ) (hα_cont : Continuous α)
      (Hstar : ℝ) (hHstar : Hstar = 1 + 2 * (∑ r ∈ Finset.range d, ‖Q.coeff r‖) / Real.sin (Real.pi / (2 * (d : ℝ))))
      (hgood : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi \ Bad, Real.sin (α θ + (d : ℝ) * θ) ≠ 0),
      (∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi \ Bad,
        Integrable (fun h : ℝ => (d : ℝ) - (({x : ℝ | (slicePoly Q (α θ) θ h).eval x = 0}).ncard : ℝ))) ∧
      IntegrableOn (fun θ : ℝ => ∫ h : ℝ, (d : ℝ) -
        (({x : ℝ | (slicePoly Q (α θ) θ h).eval x = 0}).ncard : ℝ)) (Set.Ioo (0 : ℝ) Real.pi) := by
    intro Q d hd1 hQ hdQ α hα_cont Hstar hHstar hgood
    let Good := Set.Ioo (0 : ℝ) Real.pi \ Bad
    have hGood_meas : MeasurableSet Good :=
      measurableSet_Ioo.diff (by simpa [Bad] using measurableSet_badAngles n (by omega) 0)
    have hF_cont : Continuous (fun q : (ℝ × ℝ) × ℝ => (slicePoly Q (α q.1.1) q.1.1 q.1.2).eval q.2) := by
      have hev : (fun q : (ℝ × ℝ) × ℝ => (slicePoly Q (α q.1.1) q.1.1 q.1.2).eval q.2) =
          fun q => (Complex.exp ((α q.1.1 : ℂ) * Complex.I) *
            Q.eval (Complex.exp ((q.1.1 : ℂ) * Complex.I) * ((q.2 : ℂ) + (q.1.2 : ℂ) * Complex.I))).im := by
        ext q; exact slicePoly_eval Q (α q.1.1) q.1.1 q.1.2 q.2
      rw [hev]
      exact Complex.continuous_im.comp ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (hα_cont.comp continuous_fst.fst)).mul continuous_const)).mul
        (Q.continuous.comp ((Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp continuous_fst.fst).mul continuous_const)).mul
          ((Complex.continuous_ofReal.comp continuous_snd).add
            ((Complex.continuous_ofReal.comp continuous_fst.snd).mul continuous_const)))))
    have hfin_G : ∀ p ∈ Good ×ˢ (Set.univ : Set ℝ),
        {x : ℝ | (slicePoly Q (α p.1) p.1 p.2).eval x = 0}.Finite ∧
        ({x : ℝ | (slicePoly Q (α p.1) p.1 p.2).eval x = 0}).ncard ≤ d := by
      rintro ⟨θ, h⟩ ⟨hθ, _⟩
      exact ⟨(slicePoly_ncard_le hQ hdQ (hgood θ hθ)).2.1, (slicePoly_ncard_le hQ hdQ (hgood θ hθ)).2.2⟩
    have hjoint_meas : ∀ j ≤ d,
        MeasurableSet ((Good ×ˢ (Set.univ : Set ℝ)) ∩
          {p : ℝ × ℝ | ({x : ℝ | (slicePoly Q (α p.1) p.1 p.2).eval x = 0}).ncard = j}) :=
      aestronglyMeasurable_ncard_eq_zero _ hF_cont (Good ×ˢ Set.univ)
        (hGood_meas.prod MeasurableSet.univ) d hfin_G
    have hjoint_aem : AEStronglyMeasurable
        (fun p : ℝ × ℝ => (d : ℝ) - (({x : ℝ | (slicePoly Q (α p.1) p.1 p.2).eval x = 0}).ncard : ℝ))
        ((volume.restrict Good).prod volume) := by
      let S : Set (ℝ × ℝ) := Good ×ˢ (Set.univ : Set ℝ)
      let g : ℝ × ℝ → ℝ := fun p =>
        if p ∈ S then (d : ℝ) - ∑ j ∈ Finset.range (d + 1),
          (if p ∈ S ∩ {q | ({x : ℝ | (slicePoly Q (α q.1) q.1 q.2).eval x = 0}).ncard = j}
           then (j : ℝ) else 0) else 0
      have hg_meas : Measurable g := by
        refine Measurable.ite (hGood_meas.prod MeasurableSet.univ) ?_ measurable_const
        refine measurable_const.sub (Finset.measurable_sum _ fun j hj => ?_)
        exact Measurable.ite (hjoint_meas j (by have := Finset.mem_range.mp hj; omega))
          measurable_const measurable_const
      refine hg_meas.aestronglyMeasurable.congr ?_
      rw [Measure.restrict_prod_eq_prod_univ]
      rw [Filter.EventuallyEq, ae_restrict_iff' (hGood_meas.prod MeasurableSet.univ)]
      refine Filter.Eventually.of_forall fun p hp => ?_
      dsimp only [g]
      rw [if_pos hp]
      have hcard_le := (hfin_G p hp).2
      have hsum : ∑ j ∈ Finset.range (d + 1),
          (if p ∈ S ∩ {q | ({x : ℝ | (slicePoly Q (α q.1) q.1 q.2).eval x = 0}).ncard = j}
           then (j : ℝ) else 0) =
          (({x : ℝ | (slicePoly Q (α p.1) p.1 p.2).eval x = 0}).ncard : ℝ) := by
        rw [Finset.sum_eq_single ({x : ℝ | (slicePoly Q (α p.1) p.1 p.2).eval x = 0}).ncard]
        · rw [if_pos ⟨hp, rfl⟩]
        · intro j _ hjne; rw [if_neg (fun hm => hjne hm.2.symm)]
        · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hcard_le)) hmem
      rw [hsum]
    have hHstar_pos : 0 ≤ Hstar := by
      rw [hHstar]
      have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hpi_lt : Real.pi / (2 * (d : ℝ)) < Real.pi :=
        div_lt_self Real.pi_pos (by linarith)
      have hsp := Real.sin_pos_of_pos_of_lt_pi (by positivity) hpi_lt
      have : 0 ≤ 2 * (∑ r ∈ Finset.range d, ‖Q.coeff r‖) / Real.sin (Real.pi / (2 * (d : ℝ))) :=
        div_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => norm_nonneg _)) hsp.le
      linarith
    have hsupp : ∀ θ ∈ Good, ∀ h : ℝ, Hstar ≤ |h| →
        (d : ℝ) - (({x : ℝ | (slicePoly Q (α θ) θ h).eval x = 0}).ncard : ℝ) = 0 := by
      intro θ hθ h hh
      have hnc := slicePoly_ncard_eq_deg_of_abs_ge Q hd1 hQ hdQ (α θ) θ (hgood θ hθ) h (hHstar ▸ hh)
      rw [hnc, sub_self]
    have hnn_pt : ∀ θ ∈ Good, ∀ h : ℝ,
        0 ≤ (d : ℝ) - (({x : ℝ | (slicePoly Q (α θ) θ h).eval x = 0}).ncard : ℝ) ∧
        (d : ℝ) - (({x : ℝ | (slicePoly Q (α θ) θ h).eval x = 0}).ncard : ℝ) ≤ (d : ℝ) := by
      intro θ hθ h
      have hle := (slicePoly_ncard_le hQ hdQ (h := h) (hgood θ hθ)).2.2
      have hleR : (({x : ℝ | (slicePoly Q (α θ) θ h).eval x = 0}).ncard : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast hle
      exact ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) ({x : ℝ | (slicePoly Q (α θ) θ h).eval x = 0}).ncard]⟩
    have hjoint_int : Integrable
        (fun p : ℝ × ℝ => (d : ℝ) - (({x : ℝ | (slicePoly Q (α p.1) p.1 p.2).eval x = 0}).ncard : ℝ))
        ((volume.restrict Good).prod volume) := by
      have hdom : Integrable
          ((Set.univ ×ˢ Set.Icc (-Hstar) Hstar).indicator (fun _ : ℝ × ℝ => (d : ℝ)))
          ((volume.restrict Good).prod volume) := by
        have hmeas_p : (((volume.restrict Good).prod volume) (Set.univ ×ˢ Set.Icc (-Hstar) Hstar)) < ⊤ := by
          rw [Measure.prod_prod, Measure.restrict_apply_univ]
          exact ENNReal.mul_lt_top ((measure_mono Set.sdiff_subset).trans_lt measure_Ioo_lt_top)
            measure_Icc_lt_top
        exact (integrableOn_const (C := (d : ℝ)) (hs := hmeas_p.ne)).integrable_indicator
          (MeasurableSet.univ.prod measurableSet_Icc)
      refine hdom.mono hjoint_aem ?_
      rw [Measure.restrict_prod_eq_prod_univ, ae_restrict_iff' (hGood_meas.prod MeasurableSet.univ)]
      refine Filter.Eventually.of_forall fun p hp => ?_
      by_cases hh : p.2 ∈ Set.Icc (-Hstar) Hstar
      · rw [Set.indicator_of_mem (show p ∈ Set.univ ×ˢ Set.Icc (-Hstar) Hstar from ⟨Set.mem_univ p.1, hh⟩)]
        have hpt := hnn_pt p.1 hp.1 p.2
        rw [Real.norm_of_nonneg hpt.1, Real.norm_of_nonneg (Nat.cast_nonneg d)]
        exact hpt.2
      · rw [Set.indicator_of_notMem (fun hm => hh hm.2)]
        have hgt : Hstar ≤ |p.2| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hh
          rcases hh with hlt | hgt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; exact hgt.le
        rw [hsupp p.1 hp.1 p.2 hgt, norm_zero]
    have hslice_int : ∀ θ ∈ Good,
        Integrable (fun h : ℝ => (d : ℝ) - (({x : ℝ | (slicePoly Q (α θ) θ h).eval x = 0}).ncard : ℝ)) := by
      intro θ hθ
      have hsec_meas : Measurable (fun h : ℝ => (d : ℝ) -
          (({x : ℝ | (slicePoly Q (α θ) θ h).eval x = 0}).ncard : ℝ)) := by
        have hFθ : Continuous (fun p : ℝ × ℝ => (slicePoly Q (α θ) θ p.1).eval p.2) := by
          have hev : (fun p : ℝ × ℝ => (slicePoly Q (α θ) θ p.1).eval p.2) =
              fun p => (Complex.exp ((α θ : ℂ) * Complex.I) *
                Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((p.2 : ℂ) + (p.1 : ℂ) * Complex.I))).im := by
            ext p; exact slicePoly_eval Q (α θ) θ p.1 p.2
          rw [hev]; fun_prop
        have hm_j : ∀ j ≤ d,
            MeasurableSet (Set.univ ∩ {h : ℝ | ({x : ℝ | (slicePoly Q (α θ) θ h).eval x = 0}).ncard = j}) :=
          aestronglyMeasurable_ncard_eq_zero _ hFθ Set.univ MeasurableSet.univ d fun h _ =>
            ⟨(slicePoly_ncard_le hQ hdQ (hgood θ hθ)).2.1, (slicePoly_ncard_le hQ hdQ (hgood θ hθ)).2.2⟩
        let g : ℝ → ℝ := fun h => (d : ℝ) - ∑ j ∈ Finset.range (d + 1),
          (if ({x : ℝ | (slicePoly Q (α θ) θ h).eval x = 0}).ncard = j then (j : ℝ) else 0)
        have hg_meas : Measurable g := by
          refine measurable_const.sub (Finset.measurable_sum _ fun j hj => ?_)
          have hm0 := hm_j j (by have := Finset.mem_range.mp hj; omega)
          rw [Set.univ_inter] at hm0
          exact Measurable.ite hm0 measurable_const measurable_const
        have hg_eq : g = fun h : ℝ => (d : ℝ) -
            (({x : ℝ | (slicePoly Q (α θ) θ h).eval x = 0}).ncard : ℝ) := by
          ext h
          dsimp only [g]
          have hle := (slicePoly_ncard_le hQ hdQ (h := h) (hgood θ hθ)).2.2
          rw [Finset.sum_eq_single ({x : ℝ | (slicePoly Q (α θ) θ h).eval x = 0}).ncard]
          · rw [if_pos rfl]
          · intro j _ hjne; rw [if_neg hjne.symm]
          · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hmem
        rwa [← hg_eq]
      have hdom_h : Integrable ((Set.Icc (-Hstar) Hstar).indicator (fun _ : ℝ => (d : ℝ))) volume :=
        (integrableOn_const (C := (d : ℝ)) (hs := measure_Icc_lt_top.ne)).integrable_indicator
          measurableSet_Icc
      refine hdom_h.mono hsec_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun h => ?_)
      by_cases hh : h ∈ Set.Icc (-Hstar) Hstar
      · rw [Set.indicator_of_mem hh]
        have hpt := hnn_pt θ hθ h
        rw [Real.norm_of_nonneg hpt.1, Real.norm_of_nonneg (Nat.cast_nonneg d)]
        exact hpt.2
      · rw [Set.indicator_of_notMem hh]
        have hgt : Hstar ≤ |h| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hh
          rcases hh with hlt | hgt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; exact hgt.le
        rw [hsupp θ hθ h hgt, norm_zero]
    have houter_good : Integrable (fun θ : ℝ => ∫ h : ℝ, (d : ℝ) -
        (({x : ℝ | (slicePoly Q (α θ) θ h).eval x = 0}).ncard : ℝ)) (volume.restrict Good) :=
      hjoint_int.integral_prod_left
    have hcongr_set : (Good : Set ℝ) =ᵐ[volume] Set.Ioo (0 : ℝ) Real.pi := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨by simp [Good], ?_⟩
      refine measure_mono_null (fun θ hθ => ?_) hBad_null
      exact Classical.byContradiction fun hnB => hθ.2 ⟨hθ.1, hnB⟩
    exact ⟨hslice_int, (integrableOn_congr_set_ae hcongr_set).mp houter_good⟩
  obtain ⟨hP_slice, hP_outer⟩ := hInt_slice P (n - k) hk1 hP_mon hP_deg (fun θ => (k : ℝ) * θ)
    (continuous_const.mul continuous_id) Hₖ rfl (fun θ hθ => by
      have heq : (k : ℝ) * θ + ((n - k : ℕ) : ℝ) * θ = (n : ℝ) * θ := by
        have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by exact_mod_cast Nat.cast_sub hk.le
        rw [hnk]; ring
      rw [heq]
      exact fun h0 => hθ.2 ⟨hθ.1, by simpa using h0⟩)
  obtain ⟨hG_slice, hG_outer⟩ := hInt_slice G n (by omega) hG hdG (fun _ => 0) continuous_const
    H₀ rfl (fun θ hθ => by
      rw [zero_add]
      exact fun h0 => hθ.2 ⟨hθ.1, by simpa using h0⟩)
  refine ⟨?_, hP_outer, ?_⟩
  · filter_upwards [hGood_ae] with θ hθ
    exact hP_slice θ ⟨hθ.1, fun hb => hθ.2 (by simpa using hb.2)⟩
  · refine setIntegral_mono_ae_restrict hP_outer hG_outer ?_
    filter_upwards [hGood_ae] with θ hθ
    have hθG : θ ∈ Set.Ioo (0 : ℝ) Real.pi \ Bad := ⟨hθ.1, fun hb => hθ.2 (by simpa using hb.2)⟩
    refine integral_mono (hP_slice θ hθG) (hG_slice θ hθG) fun h => ?_
    exact slicePoly_ncard_iterated_deriv_le hk hG hdG hθ.2

end SliceDeficitAndRolle

end Erdos114H1Proof

namespace Erdos114Sec3

open Polynomial Complex MeasureTheory Filter Set Metric Finset
open scoped Topology ENNReal NNReal

section TrigonometricSampleIntegral

private lemma abs_sin_sum_periodic {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    (∑ r ∈ Finset.range m, |Real.sin (((r : ℝ) * Real.pi - (t + Real.pi)) / (m : ℝ))|) =
      ∑ r ∈ Finset.range m, |Real.sin (((r : ℝ) * Real.pi - t) / (m : ℝ))| := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hshift : ∀ r : ℕ, |Real.sin (((r : ℝ) * Real.pi - (t + Real.pi)) / ((p + 1 : ℕ) : ℝ))| =
      |Real.sin ((((r : ℝ) - 1) * Real.pi - t) / ((p + 1 : ℕ) : ℝ))| := fun r => by
    congr 2; ring
  rw [Finset.sum_congr rfl fun r _ => hshift r, Finset.sum_range_succ', Finset.sum_range_succ]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun j _ => ?_
    congr 2; push_cast; ring
  · rw [Nat.cast_zero]
    have heq : (((0 : ℝ) - 1) * Real.pi - t) / ((p + 1 : ℕ) : ℝ) =
        ((p : ℝ) * Real.pi - t) / ((p + 1 : ℕ) : ℝ) - Real.pi := by
      push_cast; field_simp [hm_pos.ne']; ring
    rw [heq, Real.sin_sub_pi, abs_neg]

lemma integral_abs_sin_sample_sum {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∫ θ in (0 : ℝ)..Real.pi,
      (∑ r ∈ Finset.range (2 * m), |Real.sin (((r : ℝ) * Real.pi - (n : ℝ) * θ) / (m : ℝ))|) =
      4 * (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let g : ℝ → ℝ := fun t =>
    ∑ r ∈ Finset.range m, |Real.sin (((r : ℝ) * Real.pi - t) / (m : ℝ))|
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg_per : Function.Periodic g Real.pi := fun t => abs_sin_sum_periodic hm t
  have hdouble : ∀ t : ℝ,
      (∑ r ∈ Finset.range (2 * m), |Real.sin (((r : ℝ) * Real.pi - t) / (m : ℝ))|) = 2 * g t := by
    intro t
    rw [two_mul, Finset.sum_range_add]
    have h2 : (∑ r ∈ Finset.range m,
        |Real.sin ((((m + r : ℕ) : ℝ) * Real.pi - t) / (m : ℝ))|) = g t := by
      refine Finset.sum_congr rfl fun r _ => ?_
      have heq : (((m + r : ℕ) : ℝ) * Real.pi - t) / (m : ℝ) =
          ((r : ℝ) * Real.pi - t) / (m : ℝ) + Real.pi := by
        push_cast; field_simp [hm_pos.ne']; ring
      rw [heq, Real.sin_add_pi, abs_neg]
    rw [h2]
    dsimp [g]; ring
  have hsub1 : ∫ θ in (0 : ℝ)..Real.pi, 2 * g ((n : ℝ) * θ) =
      2 * ((n : ℝ)⁻¹ * ∫ t in (0 : ℝ)..((n : ℝ) * Real.pi), g t) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (f := g) hn_pos.ne', mul_zero, smul_eq_mul]
  have hper_mul : ∀ q : ℕ, ∫ t in (0 : ℝ)..((q : ℝ) * Real.pi), g t =
      (q : ℝ) * ∫ t in (0 : ℝ)..Real.pi, g t := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) 0 ((q : ℝ) * Real.pi))
        (hg_cont.intervalIntegrable (μ := volume) ((q : ℝ) * Real.pi) (((q + 1 : ℕ) : ℝ) * Real.pi))
      have hpiece : ∫ t in ((q : ℝ) * Real.pi)..(((q + 1 : ℕ) : ℝ) * Real.pi), g t =
          ∫ t in (0 : ℝ)..Real.pi, g t := by
        have hstep := hg_per.intervalIntegral_add_eq ((q : ℝ) * Real.pi) 0
        rw [show (q : ℝ) * Real.pi + Real.pi = ((q + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
          zero_add] at hstep
        exact hstep
      rw [← hsplit, ih, hpiece]
      push_cast; ring
  have hcell : ∫ t in (0 : ℝ)..Real.pi, g t = 2 * (m : ℝ) := by
    dsimp [g]
    rw [intervalIntegral.integral_finset_sum fun r _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [Finset.sum_range_succ']
    have hr0 : ∫ t in (0 : ℝ)..Real.pi, |Real.sin ((((0 : ℕ) : ℝ) * Real.pi - t) / ((p + 1 : ℕ) : ℝ))| =
        ((p + 1 : ℕ) : ℝ) * (1 - Real.cos (Real.pi / ((p + 1 : ℕ) : ℝ))) := by
      have hcongr : ∀ t ∈ Set.uIcc 0 Real.pi,
          |Real.sin ((((0 : ℕ) : ℝ) * Real.pi - t) / ((p + 1 : ℕ) : ℝ))| =
            Real.sin (t / ((p + 1 : ℕ) : ℝ)) := by
        intro t ht
        rw [Set.uIcc_of_le Real.pi_pos.le] at ht
        rw [Nat.cast_zero, zero_mul, zero_sub, neg_div, Real.sin_neg, abs_neg,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg ht.1 hm_pos.le)
            ((div_le_iff₀ hm_pos).mpr (by
              have h1 : (1 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos p
              nlinarith [ht.2, Real.pi_pos, h1])))]
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_comp_div (f := Real.sin) hm_pos.ne', zero_div, integral_sin,
        Real.cos_zero, smul_eq_mul]
    have hr_pos : ∀ j ∈ Finset.range p,
        ∫ t in (0 : ℝ)..Real.pi, |Real.sin ((((j + 1 : ℕ) : ℝ) * Real.pi - t) / ((p + 1 : ℕ) : ℝ))| =
          ((p + 1 : ℕ) : ℝ) * (Real.cos ((j : ℝ) * Real.pi / ((p + 1 : ℕ) : ℝ)) -
            Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi / ((p + 1 : ℕ) : ℝ))) := by
      intro j hj
      have hj_le : j + 1 ≤ p := Finset.mem_range.mp hj
      have hcongr : ∀ t ∈ Set.uIcc 0 Real.pi,
          |Real.sin ((((j + 1 : ℕ) : ℝ) * Real.pi - t) / ((p + 1 : ℕ) : ℝ))| =
            Real.sin ((((j + 1 : ℕ) : ℝ) * Real.pi - t) / ((p + 1 : ℕ) : ℝ)) := by
        intro t ht
        rw [Set.uIcc_of_le Real.pi_pos.le] at ht
        refine abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
        · refine div_nonneg ?_ hm_pos.le
          have : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.succ_pos j
          nlinarith [ht.2, Real.pi_pos]
        · rw [div_le_iff₀ hm_pos]
          have : ((j + 1 : ℕ) : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ_of_le hj_le
          nlinarith [ht.1, Real.pi_pos]
      rw [intervalIntegral.integral_congr hcongr]
      have hcongr2 : (fun t : ℝ => Real.sin ((((j + 1 : ℕ) : ℝ) * Real.pi - t) / ((p + 1 : ℕ) : ℝ))) =
          fun t => (fun u => Real.sin (u / ((p + 1 : ℕ) : ℝ))) ((((j + 1 : ℕ) : ℝ) * Real.pi - t)) := rfl
      rw [hcongr2, intervalIntegral.integral_comp_sub_left
          (fun u => Real.sin (u / ((p + 1 : ℕ) : ℝ))) (((j + 1 : ℕ) : ℝ) * Real.pi),
        sub_zero, show (((j + 1 : ℕ) : ℝ) * Real.pi - Real.pi) = (j : ℝ) * Real.pi by push_cast; ring,
        intervalIntegral.integral_comp_div (f := Real.sin) hm_pos.ne', integral_sin, smul_eq_mul]
    rw [hr0, Finset.sum_congr rfl hr_pos, ← Finset.mul_sum]
    have htele := Finset.sum_range_sub' (fun j : ℕ => Real.cos ((j : ℝ) * Real.pi / ((p + 1 : ℕ) : ℝ))) p
    have htele2 : ∑ j ∈ Finset.range p,
        (Real.cos ((j : ℝ) * Real.pi / ((p + 1 : ℕ) : ℝ)) -
          Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi / ((p + 1 : ℕ) : ℝ))) =
        1 - Real.cos ((p : ℝ) * Real.pi / ((p + 1 : ℕ) : ℝ)) := by
      simpa using htele
    have hcos_p : Real.cos ((p : ℝ) * Real.pi / ((p + 1 : ℕ) : ℝ)) =
        -Real.cos (Real.pi / ((p + 1 : ℕ) : ℝ)) := by
      rw [← Real.cos_pi_sub]
      congr 1
      push_cast; field_simp [hm_pos.ne']; ring
    rw [htele2, hcos_p]
    ring
  simp_rw [hdouble]
  rw [hsub1, hper_mul n, hcell]
  field_simp [hn_pos.ne']
  ring

end TrigonometricSampleIntegral

section InteriorAreaFormula

noncomputable def PkKernelSec3 (k : ℕ) (v : ℝ) : ℝ :=
  (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, |Real.sin ((v + (j : ℝ) * Real.pi) / (k : ℝ))|

private noncomputable def evalProd {m : ℕ} (ξ : Fin m → ℂ) (z : ℂ) : ℂ :=
  ∏ j : Fin m, (z - ξ j)

private noncomputable def logDerivVec {m : ℕ} (ξ : Fin m → ℂ) (z : ℂ) : ℂ :=
  ∑ j : Fin m, 1 / (z - ξ j)

private lemma hasStrictDerivAt_evalProd {m : ℕ} (ξ : Fin m → ℂ) (z : ℂ)
    (hz : evalProd ξ z ≠ 0) :
    HasStrictDerivAt (evalProd ξ) (evalProd ξ z * logDerivVec ξ z) z := by
  have h1 := HasStrictDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin m)))
    fun j _ => (hasStrictDerivAt_id z).sub_const (ξ j)
  have hsub : ∀ j : Fin m, z - ξ j ≠ 0 := fun j h0 => hz (by
    unfold evalProd
    exact Finset.prod_eq_zero (Finset.mem_univ j) h0)
  refine h1.congr_deriv ?_
  simp only [id_eq, smul_eq_mul, mul_one]
  unfold evalProd logDerivVec
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpe : (∏ i ∈ Finset.univ.erase j, (z - ξ i)) * (z - ξ j) = ∏ i : Fin m, (z - ξ i) :=
    Finset.prod_erase_mul Finset.univ (fun i => z - ξ i) (Finset.mem_univ j)
  have hne := hsub j
  calc ∏ i ∈ Finset.univ.erase j, (z - ξ i)
      = (∏ i ∈ Finset.univ.erase j, (z - ξ i)) * (z - ξ j) * (1 / (z - ξ j)) := by
        field_simp [hne]
    _ = (∏ i : Fin m, (z - ξ i)) * (1 / (z - ξ j)) := by rw [hpe]

private noncomputable def thetaBranch {m : ℕ} (k : ℕ) (ξ : Fin m → ℂ) (j : ℤ) (z : ℂ) : ℝ :=
  ((j : ℝ) * Real.pi - (Complex.log (evalProd ξ z)).im) / (k : ℝ)

private noncomputable def phiMap {m : ℕ} (k : ℕ) (ξ : Fin m → ℂ) (j : ℤ) (z : ℂ) : ℂ :=
  (thetaBranch k ξ j z : ℂ) +
    (((Complex.exp (-((thetaBranch k ξ j z : ℂ) * Complex.I)) * z).im : ℝ) : ℂ) * Complex.I

private noncomputable def dphiLin (k : ℕ) (V_z : ℂ) (θ : ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  let ℓ : ℂ →L[ℝ] ℝ :=
    (-(k : ℝ)⁻¹) • (Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ V_z).restrictScalars ℝ))
  let c : ℝ := (-Complex.I * Complex.exp (-((θ : ℂ) * Complex.I)) * z).im
  let dh : ℂ →L[ℝ] ℝ :=
    (Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (Complex.exp (-((θ : ℂ) * Complex.I)))).restrictScalars ℝ)) +
      c • ℓ
  Complex.ofRealCLM.comp ℓ + (Complex.I • Complex.ofRealCLM).comp dh

private lemma continuous_dphiLin_det {m k : ℕ} (hk : 1 ≤ k) (ξ : Fin m → ℂ) (j : ℤ)
    {U : Set ℂ} (hU_slit : ∀ z ∈ U, evalProd ξ z ∈ Complex.slitPlane) :
    ContinuousOn (fun z : ℂ => (dphiLin k (logDerivVec ξ z) (thetaBranch k ξ j z) z).det) U ∧
    ∀ z ∈ U, (dphiLin k (logDerivVec ξ z) (thetaBranch k ξ j z) z).det =
      -(Complex.exp ((thetaBranch k ξ j z : ℂ) * Complex.I) * logDerivVec ξ z).im / (k : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdet : ∀ z : ℂ,
      (dphiLin k (logDerivVec ξ z) (thetaBranch k ξ j z) z).det =
        -(Complex.exp ((thetaBranch k ξ j z : ℂ) * Complex.I) * logDerivVec ξ z).im / (k : ℝ) := by
    intro z
    let L := dphiLin k (logDerivVec ξ z) (thetaBranch k ξ j z) z
    have hM : (L : ℂ →ₗ[ℝ] ℂ).det =
        (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re := by
      rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
      ring
    have hdet_eq : L.det = (L : ℂ →ₗ[ℝ] ℂ).det := rfl
    rw [hdet_eq, hM]
    dsimp [L, dphiLin]
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul,
      Complex.ofRealCLM_apply, ContinuousLinearMap.smulRight_apply,
      Complex.imCLM_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.mul_apply', mul_one,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, add_zero, zero_mul]
    rw [Complex.exp_ofReal_mul_I, show -((thetaBranch k ξ j z : ℂ) * Complex.I) =
        ((-thetaBranch k ξ j z : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, add_zero, zero_mul, mul_one]
    field_simp [hk_ne]
    ring
  refine ⟨?_, fun z _ => hdet z⟩
  have hcongr : Set.EqOn (fun z => (dphiLin k (logDerivVec ξ z) (thetaBranch k ξ j z) z).det)
      (fun z => -(Complex.exp ((thetaBranch k ξ j z : ℂ) * Complex.I) * logDerivVec ξ z).im / (k : ℝ)) U :=
    fun z _ => hdet z
  refine ContinuousOn.congr ?_ hcongr
  intro z hz
  have hne : ∀ i : Fin m, z - ξ i ≠ 0 := fun i h0 =>
    Complex.slitPlane_ne_zero (hU_slit z hz)
      (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have hlog : ContinuousAt (fun w => Complex.log (evalProd ξ w)) z :=
    (Complex.hasStrictDerivAt_log (hU_slit z hz)).hasDerivAt.continuousAt.comp
      (by unfold evalProd; fun_prop : Continuous (evalProd ξ)).continuousAt
  have hth : ContinuousAt (thetaBranch k ξ j) z :=
    ((continuousAt_const.sub (Complex.continuous_im.continuousAt.comp hlog)).div_const _)
  have hV : ContinuousAt (logDerivVec ξ) z := by
    have hterm : ∀ s : Finset (Fin m), ContinuousAt (fun w => ∑ i ∈ s, (1 : ℂ) / (w - ξ i)) z := fun s =>
      Finset.induction_on s (by simp [continuousAt_const]) fun i s hi ih => by
        have hadd : ContinuousAt (fun w : ℂ => (1 : ℂ) / (w - ξ i) + ∑ x ∈ s, (1 : ℂ) / (w - ξ x)) z :=
          ((continuousAt_const (y := (1 : ℂ))).div (continuousAt_id.sub continuousAt_const) (hne i)).add ih
        simpa only [Finset.sum_insert hi] using hadd
    exact hterm Finset.univ
  have hexp : ContinuousAt (fun w => Complex.exp ((thetaBranch k ξ j w : ℂ) * Complex.I)) z :=
    ((Complex.continuous_ofReal.continuousAt.comp hth).mul continuousAt_const).cexp
  exact ((((Complex.continuous_im.continuousAt.comp (hexp.mul hV)).neg).div_const _)).continuousWithinAt

private lemma hasStrictFDerivAt_phiMap {m : ℕ} (k : ℕ) (hk : 1 ≤ k) (ξ : Fin m → ℂ) (j : ℤ)
    {z : ℂ} (hz : evalProd ξ z ∈ Complex.slitPlane) :
    HasStrictFDerivAt (phiMap k ξ j) (dphiLin k (logDerivVec ξ z) (thetaBranch k ξ j z) z) z := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hP0 : evalProd ξ z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hP := hasStrictDerivAt_evalProd ξ z hP0
  have hlog : HasStrictDerivAt (fun w => Complex.log (evalProd ξ w)) (logDerivVec ξ z) z :=
    (hP.clog hz).congr_deriv (by field_simp [hP0])
  have hlogF : HasStrictFDerivAt (fun w => Complex.log (evalProd ξ w))
      ((ContinuousLinearMap.mul ℝ ℂ (logDerivVec ξ z)).restrictScalars ℝ) z := by
    have hs := hlog.hasStrictFDerivAt.restrictScalars ℝ
    refine hs.congr_fderiv ?_
    ext w
    simp [ContinuousLinearMap.mul_apply', mul_comm]
  have himF : HasStrictFDerivAt (fun w => (Complex.log (evalProd ξ w)).im)
      (Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (logDerivVec ξ z)).restrictScalars ℝ)) z :=
    Complex.imCLM.hasStrictFDerivAt.comp z hlogF
  have hthF : HasStrictFDerivAt (thetaBranch k ξ j)
      ((-(k : ℝ)⁻¹) • (Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (logDerivVec ξ z)).restrictScalars ℝ))) z := by
    have hs := ((hasStrictFDerivAt_const ((j : ℝ) * Real.pi) z).sub himF).const_smul (k : ℝ)⁻¹
    have hs' : HasStrictFDerivAt (thetaBranch k ξ j)
        ((k : ℝ)⁻¹ • (0 - Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (logDerivVec ξ z)).restrictScalars ℝ))) z :=
      hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by
        dsimp [thetaBranch, Pi.smul_apply, Pi.sub_apply]
        simp [smul_eq_mul, div_eq_inv_mul])
    refine hs'.congr_fderiv ?_
    ext w
    simp [div_eq_mul_inv, smul_eq_mul]
  let ℓ : ℂ →L[ℝ] ℝ :=
    (-(k : ℝ)⁻¹) • (Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (logDerivVec ξ z)).restrictScalars ℝ))
  have hthC : HasStrictFDerivAt (fun w : ℂ => -((thetaBranch k ξ j w : ℂ) * Complex.I))
      ((-Complex.I) • (Complex.ofRealCLM.comp ℓ)) z := by
    have hs := ((Complex.ofRealCLM.hasStrictFDerivAt.comp z hthF).smul_const Complex.I).neg
    refine hs.congr_fderiv ?_
    ext w
    simp [ℓ, smul_eq_mul]; ring
  have hexpF : HasStrictFDerivAt (fun w : ℂ => Complex.exp (-((thetaBranch k ξ j w : ℂ) * Complex.I)))
      ((Complex.exp (-((thetaBranch k ξ j z : ℂ) * Complex.I))) •
        ((-Complex.I) • (Complex.ofRealCLM.comp ℓ))) z := by
    have hcexp : HasStrictFDerivAt Complex.exp
        ((ContinuousLinearMap.mul ℝ ℂ (Complex.exp (-((thetaBranch k ξ j z : ℂ) * Complex.I)))).restrictScalars ℝ)
        (-((thetaBranch k ξ j z : ℂ) * Complex.I)) := by
      have hs := (Complex.hasStrictDerivAt_exp (-((thetaBranch k ξ j z : ℂ) * Complex.I))).hasStrictFDerivAt.restrictScalars ℝ
      refine hs.congr_fderiv ?_
      ext w
      simp [ContinuousLinearMap.mul_apply', mul_comm]
    refine (hcexp.comp z hthC).congr_fderiv ?_
    ext w
    simp [ContinuousLinearMap.mul_apply', mul_assoc]
  have hprodF := hexpF.mul (hasStrictFDerivAt_id z)
  have him_prod := Complex.imCLM.hasStrictFDerivAt.comp z hprodF
  have him_eq : HasStrictFDerivAt (fun w : ℂ => (Complex.exp (-((thetaBranch k ξ j w : ℂ) * Complex.I)) * w).im)
      ((Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ (Complex.exp (-((thetaBranch k ξ j z : ℂ) * Complex.I)))).restrictScalars ℝ)) +
        ((-Complex.I * Complex.exp (-((thetaBranch k ξ j z : ℂ) * Complex.I)) * z).im) • ℓ) z := by
    refine him_prod.congr_fderiv ?_
    ext w
    simp [ℓ, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm, Complex.add_im, Complex.smul_im]
    ring
  have hphiF := (Complex.ofRealCLM.hasStrictFDerivAt.comp z hthF).add
    (((Complex.I • Complex.ofRealCLM).hasStrictFDerivAt).comp z him_eq)
  have hphiF' : HasStrictFDerivAt (phiMap k ξ j)
      (Complex.ofRealCLM.comp ℓ +
        (Complex.I • Complex.ofRealCLM).comp
          (Complex.imCLM.comp
              ((ContinuousLinearMap.mul ℝ ℂ (Complex.exp (-((thetaBranch k ξ j z : ℂ) * Complex.I)))).restrictScalars ℝ) +
            (-Complex.I * Complex.exp (-((thetaBranch k ξ j z : ℂ) * Complex.I)) * z).im • ℓ))
      z :=
    hphiF.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by
      dsimp [phiMap]
      simp only [Pi.add_apply, Function.comp_apply, Complex.ofRealCLM_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm Complex.I])
  refine hphiF'.congr_fderiv ?_
  ext w
  dsimp [dphiLin]

private lemma sum_branches_le_PkKernel {m k : ℕ} (hk : 2 ≤ k) (ξ : Fin m → ℂ)
    {z : ℂ} (hz : evalProd ξ z ∈ Complex.slitPlane) :
    let P : ℂ[X] := ∏ j : Fin m, (X - Polynomial.C (ξ j))
    let V : ℂ → ℂ := logDerivVec ξ
    let S_z := (Finset.Icc (0 : ℤ) k).filter (fun j => thetaBranch k ξ j z ∈ Set.Ioo (0 : ℝ) Real.pi)
    (∑ j ∈ S_z,
        |(Complex.exp ((thetaBranch k ξ j z : ℂ) * Complex.I) * V z).im| / (k : ℝ)) ≤
      ‖V z‖ * PkKernelSec3 k ((k : ℝ) * Complex.arg (V z) - Complex.arg (P.eval z)) := by
  intro P V S_z
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hkZ_pos : (0 : ℤ) < k := by omega
  by_cases hV0 : V z = 0
  · simp [hV0]
  have hP_eq : P.eval z = evalProd ξ z := by
    dsimp [P, evalProd]; rw [eval_prod]; simp only [eval_sub, eval_X, eval_C]
  have harg_P : (Complex.log (evalProd ξ z)).im = Complex.arg (P.eval z) := by
    rw [Complex.log_im, hP_eq]
  let v : ℝ := (k : ℝ) * Complex.arg (V z) - Complex.arg (P.eval z)
  have hterm_eq : ∀ j : ℤ,
      |(Complex.exp ((thetaBranch k ξ j z : ℂ) * Complex.I) * V z).im| / (k : ℝ) =
        (‖V z‖ / (k : ℝ)) * |Real.sin ((v + (j : ℝ) * Real.pi) / (k : ℝ))| := by
    intro j
    have hV_polar := Complex.norm_mul_exp_arg_mul_I (V z)
    have hprod : Complex.exp ((thetaBranch k ξ j z : ℂ) * Complex.I) * V z =
        ((‖V z‖ : ℝ) : ℂ) *
          Complex.exp (((thetaBranch k ξ j z + Complex.arg (V z) : ℝ) : ℂ) * Complex.I) := by
      nth_rw 1 [← hV_polar]
      rw [← mul_assoc, mul_comm (Complex.exp ((thetaBranch k ξ j z : ℂ) * Complex.I)), mul_assoc,
        ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hprod, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, abs_mul,
      abs_of_nonneg (norm_nonneg _), div_eq_mul_inv, mul_comm _ (k : ℝ)⁻¹]
    have hang : thetaBranch k ξ j z + Complex.arg (V z) = (v + (j : ℝ) * Real.pi) / (k : ℝ) := by
      unfold thetaBranch
      rw [harg_P]
      dsimp [v]
      field_simp [hk_pos.ne']; ring
    rw [hang]
    ring
  let τ : ℤ → ℕ := fun j => (j % (k : ℤ)).toNat
  have hτ_mod : ∀ j : ℤ,
      |Real.sin ((v + (j : ℝ) * Real.pi) / (k : ℝ))| =
        |Real.sin ((v + ((τ j : ℕ) : ℝ) * Real.pi) / (k : ℝ))| := by
    intro j
    have hmod_nn : 0 ≤ j % (k : ℤ) := Int.emod_nonneg j hkZ_pos.ne'
    have hcoe_τ : ((τ j : ℕ) : ℤ) = j % (k : ℤ) := Int.toNat_of_nonneg hmod_nn
    have hdiv_id : j = (k : ℤ) * (j / (k : ℤ)) + ((τ j : ℕ) : ℤ) := by
      rw [hcoe_τ]; exact (Int.mul_ediv_add_emod j k).symm
    have heq : (v + (j : ℝ) * Real.pi) / (k : ℝ) =
        (v + ((τ j : ℕ) : ℝ) * Real.pi) / (k : ℝ) + ((j / (k : ℤ) : ℤ) : ℝ) * Real.pi := by
      have hdivR : (j : ℝ) = (k : ℝ) * ((j / (k : ℤ) : ℤ) : ℝ) + ((τ j : ℕ) : ℝ) := by
        exact_mod_cast hdiv_id
      rw [hdivR]
      field_simp [hk_pos.ne']; ring
    rw [heq, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hτ_mem : ∀ j ∈ S_z, τ j ∈ Finset.range k := by
    intro j _
    rw [Finset.mem_range]
    have hlt := Int.emod_lt_of_pos j hkZ_pos
    have hnn := Int.emod_nonneg j hkZ_pos.ne'
    dsimp [τ]
    omega
  have hτ_inj : Set.InjOn τ (S_z : Set ℤ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hj₁ hj₂
    have hm1 : 0 ≤ j₁ % (k : ℤ) := Int.emod_nonneg j₁ hkZ_pos.ne'
    have hm2 : 0 ≤ j₂ % (k : ℤ) := Int.emod_nonneg j₂ hkZ_pos.ne'
    have hmod_eq : j₁ % (k : ℤ) = j₂ % (k : ℤ) := by
      have h1 : ((τ j₁ : ℕ) : ℤ) = j₁ % (k : ℤ) := Int.toNat_of_nonneg hm1
      have h2 : ((τ j₂ : ℕ) : ℤ) = j₂ % (k : ℤ) := Int.toNat_of_nonneg hm2
      rw [← h1, ← h2, heq]
    have hdiv : (k : ℤ) ∣ (j₁ - j₂) := Int.dvd_iff_emod_eq_zero.mpr (by
      rw [Int.sub_emod, hmod_eq, sub_self, Int.zero_emod])
    rcases hdiv with ⟨q, hq⟩
    have hq_range : q = -1 ∨ q = 0 ∨ q = 1 := by
      have hk2 : (2 : ℤ) ≤ k := by exact_mod_cast hk
      rcases le_or_gt q (-2) with h1 | h1
      · exfalso; nlinarith
      · rcases le_or_gt 2 q with h2 | h2
        · exfalso; nlinarith
        · omega
    rcases hq_range with rfl | rfl | rfl
    · have hj10 : j₁ = 0 := by omega
      have hj2k : j₂ = k := by omega
      subst hj10 hj2k
      have hlt0 : (0 : ℝ) < thetaBranch k ξ 0 z := hj₁.2.1
      have hltk : thetaBranch k ξ k z < Real.pi := hj₂.2.2
      unfold thetaBranch at hlt0 hltk
      rw [Int.cast_zero, zero_mul, zero_sub, div_pos_iff_of_pos_right hk_pos] at hlt0
      rw [Int.cast_natCast, div_lt_iff₀ hk_pos] at hltk
      linarith
    · omega
    · have hj1k : j₁ = k := by omega
      have hj20 : j₂ = 0 := by omega
      subst hj1k hj20
      have hltk : thetaBranch k ξ k z < Real.pi := hj₁.2.2
      have hlt0 : (0 : ℝ) < thetaBranch k ξ 0 z := hj₂.2.1
      unfold thetaBranch at hlt0 hltk
      rw [Int.cast_zero, zero_mul, zero_sub, div_pos_iff_of_pos_right hk_pos] at hlt0
      rw [Int.cast_natCast, div_lt_iff₀ hk_pos] at hltk
      linarith
  calc ∑ j ∈ S_z, |(Complex.exp ((thetaBranch k ξ j z : ℂ) * Complex.I) * V z).im| / (k : ℝ)
      = (‖V z‖ / (k : ℝ)) * ∑ j ∈ S_z, |Real.sin ((v + ((τ j : ℕ) : ℝ) * Real.pi) / (k : ℝ))| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hterm_eq j, hτ_mod j]
    _ = (‖V z‖ / (k : ℝ)) * ∑ r ∈ S_z.image τ, |Real.sin ((v + (r : ℝ) * Real.pi) / (k : ℝ))| := by
        congr 1
        rw [Finset.sum_image (fun j₁ hj₁ j₂ hj₂ heq => hτ_inj hj₁ hj₂ heq)]
    _ ≤ (‖V z‖ / (k : ℝ)) * ∑ r ∈ Finset.range k, |Real.sin ((v + (r : ℝ) * Real.pi) / (k : ℝ))| := by
        have hsub : S_z.image τ ⊆ Finset.range k := fun r hr => by
          rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
          exact hτ_mem j hj
        refine mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (f := fun r : ℕ => |Real.sin ((v + (r : ℝ) * Real.pi) / (k : ℝ))|)
            hsub fun _ _ _ => abs_nonneg _)
          (div_nonneg (norm_nonneg _) hk_pos.le)
    _ = ‖V z‖ * PkKernelSec3 k ((k : ℝ) * Complex.arg (V z) - Complex.arg (P.eval z)) := by
        unfold PkKernelSec3; dsimp [v]; ring

lemma interior_area_bound {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) (ξ : Fin m → ℂ)
    {T : ℝ} (hT : 0 < T) :
    let P : ℂ[X] := ∏ j : Fin m, (X - Polynomial.C (ξ j))
    let V : ℂ → ℂ := logDerivVec ξ
    let U : Set ℂ := ball (0 : ℂ) T ∩ evalProd ξ ⁻¹' Complex.slitPlane
    let W : ℤ → Set ℂ := fun j =>
      U ∩ {z : ℂ | thetaBranch k ξ j z ∈ Set.Ioo (0 : ℝ) Real.pi ∧
        (dphiLin k (V z) (thetaBranch k ξ j z) z).det ≠ 0}
    ∃ (D : ℤ → ℕ → Set ℂ) (I_in : ℂ → ℝ≥0∞),
      Measurable I_in ∧
      (∀ j ∈ Finset.Icc (0 : ℤ) k, ∀ q : ℕ, D j q ⊆ W j ∧ Pairwise (fun a b => Disjoint (D j a) (D j b))) ∧
      (volume (⋃ j ∈ Finset.Icc (0 : ℤ) k,
          phiMap k ξ j '' {z ∈ U | (dphiLin k (V z) (thetaBranch k ξ j z) z).det = 0}) = 0) ∧
      (∀ w : ℂ, w.re ∈ Set.Ioo (0 : ℝ) Real.pi → Real.sin ((k : ℝ) * w.re) ≠ 0 →
        (∀ i : Fin m, w.im ≠ (Complex.exp (-((w.re : ℂ) * Complex.I)) * ξ i).im) →
        w ∉ (⋃ j ∈ Finset.Icc (0 : ℤ) k,
          phiMap k ξ j '' {z ∈ U | (dphiLin k (V z) (thetaBranch k ξ j z) z).det = 0}) →
        (({x : ℝ | (Complex.exp (((k : ℝ) * w.re : ℝ) * Complex.I) *
            P.eval (Complex.exp ((w.re : ℂ) * Complex.I) * ((x : ℂ) + (w.im : ℂ) * Complex.I))).im = 0 ∧
          ‖Complex.exp ((w.re : ℂ) * Complex.I) * ((x : ℂ) + (w.im : ℂ) * Complex.I)‖ < T}).ncard : ℝ≥0∞) ≤ I_in w) ∧
      (∫⁻ w in {w : ℂ | w.re ∈ Set.Ioo (0 : ℝ) Real.pi ∧ w.im ∈ Set.Ioo (-2 * T) (2 * T)}, I_in w ≤
        ∫⁻ z in ball (0 : ℂ) T,
          ENNReal.ofReal (‖V z‖ * PkKernelSec3 k ((k : ℝ) * Complex.arg (V z) - Complex.arg (P.eval z)))) := by
  intro P V U W
  have hk1 : 1 ≤ k := by omega
  have hP_eq : ∀ z : ℂ, P.eval z = evalProd ξ z := fun z => by
    dsimp [P, evalProd]; rw [eval_prod]; simp only [eval_sub, eval_X, eval_C]
  have hU_open : IsOpen U :=
    isOpen_ball.inter (Complex.isOpen_slitPlane.preimage (by unfold evalProd; fun_prop))
  have hW_open : ∀ j : ℤ, IsOpen (W j) := by
    intro j
    have hth_cont : ContinuousOn (thetaBranch k ξ j) U := fun z hz => by
      have hlog : ContinuousAt (fun w => Complex.log (evalProd ξ w)) z :=
        (Complex.hasStrictDerivAt_log hz.2).hasDerivAt.continuousAt.comp
          (by unfold evalProd; fun_prop : Continuous (evalProd ξ)).continuousAt
      exact ((continuousAt_const.sub (Complex.continuous_im.continuousAt.comp hlog)).div_const _).continuousWithinAt
    have hdet_cont : ContinuousOn (fun z : ℂ => (dphiLin k (V z) (thetaBranch k ξ j z) z).det) U :=
      (continuous_dphiLin_det hk1 ξ j (fun z hz => hz.2)).1
    have h1 : IsOpen (U ∩ thetaBranch k ξ j ⁻¹' Set.Ioo (0 : ℝ) Real.pi) :=
      hth_cont.isOpen_inter_preimage hU_open isOpen_Ioo
    have h2 : IsOpen (U ∩ (fun z => (dphiLin k (V z) (thetaBranch k ξ j z) z).det) ⁻¹' {x : ℝ | x ≠ 0}) :=
      hdet_cont.isOpen_inter_preimage hU_open isOpen_ne
    have heq : W j = (U ∩ thetaBranch k ξ j ⁻¹' Set.Ioo (0 : ℝ) Real.pi) ∩
        (U ∩ (fun z => (dphiLin k (V z) (thetaBranch k ξ j z) z).det) ⁻¹' {x : ℝ | x ≠ 0}) := by
      ext z; simp only [W, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage]; tauto
    rw [heq]
    exact h1.inter h2
  have hSard : volume (⋃ j ∈ Finset.Icc (0 : ℤ) k,
      phiMap k ξ j '' {z ∈ U | (dphiLin k (V z) (thetaBranch k ξ j z) z).det = 0}) = 0 := by
    rw [← nonpos_iff_eq_zero]
    refine (measure_biUnion_le volume (Finset.Icc (0 : ℤ) k).countable_toSet _).trans ?_
    refine le_of_eq (ENNReal.tsum_eq_zero.mpr fun ⟨j, _⟩ => ?_)
    exact MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun z hz => (hasStrictFDerivAt_phiMap k hk1 ξ j hz.1.2).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz => hz.2)
  have hcover : ∀ j : ℤ, ∃ A : ℕ → Set ℂ,
      (∀ q : ℕ, IsOpen (A q) ∧ A q ⊆ W j ∧ Set.InjOn (phiMap k ξ j) (A q)) ∧ (⋃ q : ℕ, A q) = W j := by
    intro j
    have hloc : ∀ z : W j, ∃ O : Set ℂ, IsOpen O ∧ (z : ℂ) ∈ O ∧ O ⊆ W j ∧ Set.InjOn (phiMap k ξ j) O := by
      rintro ⟨z, hz⟩
      have hhs := hasStrictFDerivAt_phiMap k hk1 ξ j hz.1.2
      let L := (dphiLin k (V z) (thetaBranch k ξ j z) z).toContinuousLinearEquivOfDetNeZero hz.2.2
      have hhs' : HasStrictFDerivAt (phiMap k ξ j) (L : ℂ →L[ℝ] ℂ) z := by
        simpa [L, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero] using hhs
      let e := hhs'.toOpenPartialHomeomorph (phiMap k ξ j)
      refine ⟨e.source ∩ W j, e.open_source.inter (hW_open j), ⟨hhs'.mem_toOpenPartialHomeomorph_source, hz⟩,
        Set.inter_subset_right, e.injOn.mono Set.inter_subset_left⟩
    choose O hO_open hO_mem hO_sub hO_inj using hloc
    have hunion : (⋃ z : W j, O z) = W j := by
      ext z
      simp only [Set.mem_iUnion, Subtype.exists]
      exact ⟨fun ⟨w, hw, hzw⟩ => hO_sub ⟨w, hw⟩ hzw, fun hz => ⟨z, hz, hO_mem ⟨z, hz⟩⟩⟩
    obtain ⟨S, hS_count, hS_cov⟩ := TopologicalSpace.isOpen_iUnion_countable O hO_open
    haveI : Encodable S := hS_count.toEncodable
    let A : ℕ → Set ℂ := fun q => match Encodable.decode (α := S) q with
      | some z => O z.1
      | none => ∅
    refine ⟨A, fun q => ?_, ?_⟩
    · dsimp [A]
      cases h : Encodable.decode (α := S) q with
      | none => exact ⟨isOpen_empty, Set.empty_subset _, Set.injOn_empty _⟩
      | some z => exact ⟨hO_open z.1, hO_sub z.1, hO_inj z.1⟩
    · ext z
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨q, hq⟩
        dsimp [A] at hq
        cases h : Encodable.decode (α := S) q with
        | none => simp [h] at hq
        | some y => rw [h] at hq; exact hO_sub y.1 hq
      · intro hz
        have hmem : z ∈ ⋃ y ∈ S, O y := by rw [hS_cov, hunion]; exact hz
        rcases Set.mem_iUnion₂.mp hmem with ⟨y, hyS, hzy⟩
        refine ⟨Encodable.encode (⟨y, hyS⟩ : S), ?_⟩
        dsimp [A]; rw [Encodable.encodek]; exact hzy
  choose A hA_prop hA_cov using hcover
  let D : ℤ → ℕ → Set ℂ := fun j => disjointed (A j)
  have hD_meas : ∀ j q, MeasurableSet (D j q) := fun j q =>
    MeasurableSet.disjointed (fun n => (hA_prop j n).1.measurableSet) q
  have hD_sub : ∀ j q, D j q ⊆ W j := fun j q =>
    (disjointed_subset (A j) q).trans (hA_prop j q).2.1
  have hD_inj : ∀ j q, Set.InjOn (phiMap k ξ j) (D j q) := fun j q =>
    (hA_prop j q).2.2.mono (disjointed_subset (A j) q)
  have hD_cov : ∀ j, (⋃ q : ℕ, D j q) = W j := fun j => by
    rw [iUnion_disjointed, hA_cov j]
  have hImg_meas : ∀ j q, MeasurableSet (phiMap k ξ j '' D j q) := fun j q =>
    MeasureTheory.measurable_image_of_fderivWithin (hD_meas j q)
      (fun z hz => (hasStrictFDerivAt_phiMap k hk1 ξ j (hD_sub j q hz).1.2).hasFDerivAt.hasFDerivWithinAt)
      (hD_inj j q)
  let I_in : ℂ → ℝ≥0∞ := fun w =>
    ∑ j ∈ Finset.Icc (0 : ℤ) k, ∑' q : ℕ, (phiMap k ξ j '' D j q).indicator (fun _ => (1 : ℝ≥0∞)) w
  have hI_meas : Measurable I_in := by
    refine Finset.measurable_sum _ fun j _ => ?_
    refine Measurable.ennreal_tsum fun q => ?_
    exact measurable_const.indicator (hImg_meas j q)
  refine ⟨D, I_in, hI_meas, fun j _ q => ⟨hD_sub j q, disjoint_disjointed (A j)⟩, hSard, ?_, ?_⟩
  · intro w hw_re hw_sin hw_lines hw_sard
    let θ := w.re
    let h := w.im
    let S := {x : ℝ | (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) *
        P.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0 ∧
      ‖Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)‖ < T}
    let zOf : ℝ → ℂ := fun x => Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)
    have hzOf_inj : Function.Injective zOf := fun x₁ x₂ heq => by
      have hexp0 : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      have h1 := mul_left_cancel₀ hexp0 heq
      have hre := congrArg Complex.re h1
      simpa using hre
    have hzOf_W : ∀ x ∈ S, ∃ j ∈ Finset.Icc (0 : ℤ) k, zOf x ∈ W j ∧ phiMap k ξ j (zOf x) = w := by
      intro x hx
      have hx0 : (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) * P.eval (zOf x)).im = 0 := hx.1
      have hball : zOf x ∈ ball (0 : ℂ) T := by
        rw [mem_ball, dist_zero_right]
        exact hx.2
      have hP0 : evalProd ξ (zOf x) ≠ 0 := by
        rw [← hP_eq]
        intro h0
        rw [hP_eq] at h0
        unfold evalProd at h0
        obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h0
        have heq_i : zOf x = ξ i := sub_eq_zero.mp hi
        have hrot : ((x : ℂ) + (h : ℂ) * Complex.I) =
            Complex.exp (-((θ : ℂ) * Complex.I)) * ξ i := by
          rw [← heq_i]
          dsimp [zOf]
          rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
        have him_i := congrArg Complex.im hrot
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add] at him_i
        exact hw_lines i him_i
      have hslit : evalProd ξ (zOf x) ∈ Complex.slitPlane := by
        by_contra hnslit
        rw [Complex.mem_slitPlane_iff_not_le_zero] at hnslit
        push_neg at hnslit
        have him0 : (evalProd ξ (zOf x)).im = 0 := hnslit.2
        have hre_neg : (evalProd ξ (zOf x)).re < 0 := lt_of_le_of_ne hnslit.1 (fun hre0 => hP0 (Complex.ext hre0 him0))
        have heval_real : P.eval (zOf x) = ((evalProd ξ (zOf x)).re : ℂ) := by
          rw [hP_eq]; exact Complex.ext rfl him0
        rw [heval_real] at hx0
        rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at hx0
        rcases mul_eq_zero.mp hx0 with hsin0 | hre0
        · exact hw_sin hsin0
        · exact hre_neg.ne hre0
      have hzU : zOf x ∈ U := ⟨hball, hslit⟩
      have harg_im : P.eval (zOf x) = ((‖P.eval (zOf x)‖ : ℝ) : ℂ) *
          Complex.exp (((Complex.log (evalProd ξ (zOf x))).im : ℝ) * Complex.I) := by
        rw [Complex.log_im, ← hP_eq]
        exact (Complex.norm_mul_exp_arg_mul_I _).symm
      rw [harg_im, ← mul_assoc, mul_comm (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I)), mul_assoc,
        ← Complex.exp_add, Complex.im_ofReal_mul] at hx0
      have hnormP : ‖P.eval (zOf x)‖ ≠ 0 := norm_ne_zero_iff.mpr (by rw [hP_eq]; exact hP0)
      have hexp_im : Real.sin ((k : ℝ) * θ + (Complex.log (evalProd ξ (zOf x))).im) = 0 := by
        rcases mul_eq_zero.mp hx0 with h0 | h0
        · exact absurd h0 hnormP
        · have heq : (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I +
              ((Complex.log (evalProd ξ (zOf x))).im : ℂ) * Complex.I)).im =
              Real.sin ((k : ℝ) * θ + (Complex.log (evalProd ξ (zOf x))).im) := by
            rw [← Complex.exp_ofReal_mul_I_im]
            congr 1; push_cast; ring
          rwa [heq] at h0
      obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.mp hexp_im
      have hj_mem : j ∈ Finset.Icc (0 : ℤ) k := by
        rw [Finset.mem_Icc]
        have him_b := Complex.neg_pi_lt_arg (evalProd ξ (zOf x))
        have him_u := Complex.arg_le_pi (evalProd ξ (zOf x))
        rw [← Complex.log_im] at him_b him_u
        have hlo : -Real.pi < (j : ℝ) * Real.pi := by
          have : (0 : ℝ) < (k : ℝ) * θ := mul_pos (Nat.cast_pos.mpr (by omega)) hw_re.1
          linarith
        have hhi : (j : ℝ) * Real.pi < ((k : ℝ) + 1) * Real.pi := by
          have : (k : ℝ) * θ < (k : ℝ) * Real.pi := by gcongr; exact hw_re.2
          linarith
        have hj_gt : (-1 : ℤ) < j := by
          exact_mod_cast (by nlinarith [Real.pi_pos] : (-1 : ℝ) < (j : ℝ))
        have hj_lt : j < (k : ℤ) + 1 := by
          have : (j : ℝ) < (k : ℝ) + 1 := by nlinarith [Real.pi_pos]
          exact_mod_cast this
        omega
      have hth_eq : thetaBranch k ξ j (zOf x) = θ := by
        unfold thetaBranch
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hk_ne]; linarith
      have hphi_eq : phiMap k ξ j (zOf x) = w := by
        unfold phiMap
        rw [hth_eq]
        dsimp [zOf]
        rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
        apply Complex.ext
        · simp [θ]
        · simp [h]
      have hdet_ne : (dphiLin k (V (zOf x)) (thetaBranch k ξ j (zOf x)) (zOf x)).det ≠ 0 := by
        intro hdet0
        apply hw_sard
        rw [Set.mem_iUnion₂]
        exact ⟨j, hj_mem, zOf x, ⟨hzU, hdet0⟩, hphi_eq⟩
      refine ⟨j, hj_mem, ⟨hzU, by rw [hth_eq]; exact hw_re, hdet_ne⟩, hphi_eq⟩
    have hpt_enc : ∀ x ∈ S, ∃ p : ℤ × ℕ,
        p.1 ∈ Finset.Icc (0 : ℤ) k ∧ zOf x ∈ D p.1 p.2 ∧ phiMap k ξ p.1 (zOf x) = w := by
      intro x hx
      obtain ⟨j, hj_mem, hzW, hphi⟩ := hzOf_W x hx
      have hmemU : zOf x ∈ ⋃ q : ℕ, D j q := by rw [hD_cov j]; exact hzW
      obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hmemU
      exact ⟨(j, q), hj_mem, hq, hphi⟩
    choose pFun hp_j hp_D hp_phi using hpt_enc
    by_cases hS_fin : S.Finite
    · have hpt_inj : Set.InjOn (fun x : ℝ => if hx : x ∈ S then pFun x hx else (0, 0)) S := by
        intro x₁ hx₁ x₂ hx₂ heq
        simp only [dif_pos hx₁, dif_pos hx₂] at heq
        have hj_eq : (pFun x₁ hx₁).1 = (pFun x₂ hx₂).1 := congrArg Prod.fst heq
        have hq_eq : (pFun x₁ hx₁).2 = (pFun x₂ hx₂).2 := congrArg Prod.snd heq
        have hz1 : zOf x₁ ∈ D (pFun x₁ hx₁).1 (pFun x₁ hx₁).2 := hp_D x₁ hx₁
        have hz2 : zOf x₂ ∈ D (pFun x₁ hx₁).1 (pFun x₁ hx₁).2 := by
          rw [hj_eq, hq_eq]; exact hp_D x₂ hx₂
        have hp1 : phiMap k ξ (pFun x₁ hx₁).1 (zOf x₁) = w := hp_phi x₁ hx₁
        have hp2 : phiMap k ξ (pFun x₁ hx₁).1 (zOf x₂) = w := by
          rw [hj_eq]; exact hp_phi x₂ hx₂
        exact hzOf_inj (hD_inj (pFun x₁ hx₁).1 (pFun x₁ hx₁).2 hz1 hz2 (hp1.trans hp2.symm))
      let fS : ℝ → ℤ × ℕ := fun x => if hx : x ∈ S then pFun x hx else (0, 0)
      let Pfin : Finset (ℤ × ℕ) := hS_fin.toFinset.image fS
      have hcard_eq : S.ncard = Pfin.card := by
        conv_lhs => rw [← Set.Finite.coe_toFinset hS_fin]
        rw [Set.ncard_coe_finset]
        exact (Finset.card_image_of_injOn (by simpa [hS_fin.coe_toFinset] using hpt_inj)).symm
      rw [hcard_eq]
      have hP_sub : ∀ p ∈ Pfin, p.1 ∈ Finset.Icc (0 : ℤ) k ∧ w ∈ phiMap k ξ p.1 '' D p.1 p.2 := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
        have hxS : x ∈ S := hS_fin.mem_toFinset.mp hx
        dsimp [fS]
        rw [dif_pos hxS]
        exact ⟨hp_j x hxS, zOf x, hp_D x hxS, hp_phi x hxS⟩
      let Qfin : ℤ → Finset ℕ := fun j => (Pfin.filter (fun p => p.1 = j)).image Prod.snd
      have hP_card : (Pfin.card : ℝ≥0∞) ≤
          ∑ j ∈ Finset.Icc (0 : ℤ) k, ((Qfin j).card : ℝ≥0∞) := by
        have hP_sub_bi : Pfin ⊆ (Finset.Icc (0 : ℤ) k).biUnion fun j =>
            (Qfin j).image (fun q => (j, q)) := by
          intro p hp
          refine Finset.mem_biUnion.mpr ⟨p.1, (hP_sub p hp).1, Finset.mem_image.mpr ?_⟩
          exact ⟨p.2, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩, Prod.eta p⟩
        have hnat_le : Pfin.card ≤ ∑ j ∈ Finset.Icc (0 : ℤ) k, (Qfin j).card := by
          calc Pfin.card ≤ ((Finset.Icc (0 : ℤ) k).biUnion fun j =>
                (Qfin j).image (fun q => (j, q))).card := Finset.card_le_card hP_sub_bi
            _ ≤ ∑ j ∈ Finset.Icc (0 : ℤ) k, ((Qfin j).image (fun q => (j, q))).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ j ∈ Finset.Icc (0 : ℤ) k, (Qfin j).card :=
                Finset.sum_le_sum fun j _ => Finset.card_image_le
        exact_mod_cast hnat_le
      refine hP_card.trans (Finset.sum_le_sum fun j _ => ?_)
      have hQ_eq : ((Qfin j).card : ℝ≥0∞) =
          ∑ q ∈ Qfin j, (phiMap k ξ j '' D j q).indicator (fun _ => (1 : ℝ≥0∞)) w := by
        rw [Finset.card_eq_sum_ones]
        push_cast
        refine Finset.sum_congr rfl fun q hq => ?_
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        rw [Finset.mem_filter] at hp
        have hw_in : w ∈ phiMap k ξ j '' D j p.2 := hp.2 ▸ (hP_sub p hp.1).2
        rw [Set.indicator_of_mem hw_in]
      rw [hQ_eq]
      exact ENNReal.sum_le_tsum (Qfin j)
    · rw [Set.Infinite.ncard hS_fin, Nat.cast_zero]
      exact zero_le
  · refine (setLIntegral_le_lintegral _ _).trans ?_
    dsimp only [I_in]
    rw [lintegral_finset_sum _ (fun j _ => Measurable.ennreal_tsum fun q =>
      measurable_const.indicator (hImg_meas j q))]
    have hj_eq : ∀ j : ℤ,
        ∫⁻ w : ℂ, (∑' q : ℕ, (phiMap k ξ j '' D j q).indicator (fun _ => (1 : ℝ≥0∞)) w) =
          ∫⁻ z in W j, ENNReal.ofReal |(dphiLin k (V z) (thetaBranch k ξ j z) z).det| := by
      intro j
      rw [lintegral_tsum (fun q => (measurable_const.indicator (hImg_meas j q)).aemeasurable)]
      have hq_eq : ∀ q : ℕ,
          ∫⁻ w : ℂ, (phiMap k ξ j '' D j q).indicator (fun _ => (1 : ℝ≥0∞)) w =
            ∫⁻ z in D j q, ENNReal.ofReal |(dphiLin k (V z) (thetaBranch k ξ j z) z).det| := by
        intro q
        rw [lintegral_indicator (hImg_meas j q)]
        simpa only [mul_one] using MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (hD_meas j q)
          (fun z hz => (hasStrictFDerivAt_phiMap k hk1 ξ j (hD_sub j q hz).1.2).hasFDerivAt.hasFDerivWithinAt)
          (hD_inj j q) (fun _ => 1)
      simp_rw [hq_eq]
      rw [← lintegral_iUnion (fun q => hD_meas j q) (disjoint_disjointed (A j)), hD_cov j]
    simp_rw [hj_eq]
    have hm_eval : Measurable (evalProd ξ) := by unfold evalProd; fun_prop
    have hm_V : Measurable V := by dsimp [V]; unfold logDerivVec; fun_prop
    have hm_th : ∀ j : ℤ, Measurable (thetaBranch k ξ j) := fun j => by
      unfold thetaBranch evalProd; fun_prop
    have hm_det : ∀ j : ℤ, Measurable (fun z : ℂ =>
        if thetaBranch k ξ j z ∈ Set.Ioo (0 : ℝ) Real.pi then
          ENNReal.ofReal (|(Complex.exp ((thetaBranch k ξ j z : ℂ) * Complex.I) * V z).im| / (k : ℝ))
        else 0) := fun j => by
      have hm_set : MeasurableSet {z : ℂ | thetaBranch k ξ j z ∈ Set.Ioo (0 : ℝ) Real.pi} :=
        measurableSet_Ioo.preimage (hm_th j)
      have hm_val : Measurable (fun z : ℂ =>
          ENNReal.ofReal (|(Complex.exp ((thetaBranch k ξ j z : ℂ) * Complex.I) * V z).im| / (k : ℝ))) :=
        ENNReal.measurable_ofReal.comp
          ((continuous_abs.measurable.comp
            (Complex.continuous_im.measurable.comp
              (((Complex.continuous_ofReal.measurable.comp (hm_th j)).mul
                (measurable_const (a := Complex.I))).cexp.mul hm_V))).div_const (k : ℝ))
      exact Measurable.ite hm_set hm_val measurable_const
    have hj_le_U : ∀ j : ℤ,
        ∫⁻ z in W j, ENNReal.ofReal |(dphiLin k (V z) (thetaBranch k ξ j z) z).det| ≤
          ∫⁻ z in U,
            if thetaBranch k ξ j z ∈ Set.Ioo (0 : ℝ) Real.pi then
              ENNReal.ofReal (|(Complex.exp ((thetaBranch k ξ j z : ℂ) * Complex.I) * V z).im| / (k : ℝ))
            else 0 := by
      intro j
      have hdet_eq := (continuous_dphiLin_det hk1 ξ j (U := U) (fun z hz => hz.2)).2
      rw [← lintegral_indicator (hW_open j).measurableSet, ← lintegral_indicator hU_open.measurableSet]
      refine lintegral_mono fun z => ?_
      by_cases hzm : z ∈ W j
      · rw [Set.indicator_of_mem hzm, Set.indicator_of_mem hzm.1, if_pos hzm.2.1,
          hdet_eq z hzm.1, neg_div, abs_neg, abs_div, abs_of_pos (Nat.cast_pos.mpr hk1 : (0 : ℝ) < k)]
      · rw [Set.indicator_of_notMem hzm]; exact zero_le
    refine (Finset.sum_le_sum fun j _ => hj_le_U j).trans ?_
    rw [← lintegral_finset_sum _ (fun j _ => hm_det j)]
    have hpt_U : ∀ z ∈ U,
        (∑ j ∈ Finset.Icc (0 : ℤ) k,
          if thetaBranch k ξ j z ∈ Set.Ioo (0 : ℝ) Real.pi then
            ENNReal.ofReal (|(Complex.exp ((thetaBranch k ξ j z : ℂ) * Complex.I) * V z).im| / (k : ℝ))
          else 0) ≤
        ENNReal.ofReal (‖V z‖ * PkKernelSec3 k ((k : ℝ) * Complex.arg (V z) - Complex.arg (P.eval z))) := by
      intro z hz
      rw [← Finset.sum_filter]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))]
      exact ENNReal.ofReal_le_ofReal (sum_branches_le_PkKernel hk ξ hz.2)
    exact (setLIntegral_mono' hU_open.measurableSet hpt_U).trans
      (lintegral_mono_set Set.inter_subset_left)

end InteriorAreaFormula

section ExteriorEndsAndLowerBound

private noncomputable def remPoly {m : ℕ} (ξ : Fin m → ℂ) : ℂ[X] :=
  let P : ℂ[X] := ∏ j : Fin m, (X - Polynomial.C (ξ j))
  ∑ d ∈ Finset.range (m - 1), Polynomial.C (P.coeff d) * X ^ d

private noncomputable def remConst {m : ℕ} (ξ : Fin m → ℂ) : ℝ :=
  let P : ℂ[X] := ∏ j : Fin m, (X - Polynomial.C (ξ j))
  1 + ∑ d ∈ Finset.range (m - 1), ‖P.coeff d‖

private lemma one_le_remConst {m : ℕ} (ξ : Fin m → ℂ) : 1 ≤ remConst ξ := by
  unfold remConst
  dsimp only
  have h0 : 0 ≤ ∑ d ∈ Finset.range (m - 1),
      ‖(∏ j : Fin m, (X - Polynomial.C (ξ j))).coeff d‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  linarith

private noncomputable def eRem {m : ℕ} (ξ : Fin m → ℂ) (z : ℂ) : ℂ :=
  (remPoly ξ).eval z / z ^ m

private noncomputable def eRemDeriv {m : ℕ} (ξ : Fin m → ℂ) (z : ℂ) : ℂ :=
  ((remPoly ξ).derivative.eval z * z - (m : ℂ) * (remPoly ξ).eval z) / z ^ (m + 1)

private lemma centered_poly_remainder {m : ℕ} (hm : 2 ≤ m) (ξ : Fin m → ℂ)
    (hcent : (∏ j : Fin m, (X - Polynomial.C (ξ j))).coeff (m - 1) = 0) :
    let P : ℂ[X] := ∏ j : Fin m, (X - Polynomial.C (ξ j))
    let A := remConst ξ
    (P = X ^ m + remPoly ξ) ∧
    (∀ z : ℂ, 1 ≤ ‖z‖ →
      P.eval z = z ^ m * (1 + eRem ξ z) ∧
      ‖eRem ξ z‖ ≤ A / ‖z‖ ^ 2 ∧
      HasStrictDerivAt (eRem ξ) (eRemDeriv ξ z) z ∧
      ‖eRemDeriv ξ z‖ ≤ 2 * (m : ℝ) * A / ‖z‖ ^ 3) := by
  intro P A
  have hP_mon : P.Monic := by
    dsimp [P]
    exact monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (ξ j)
  have hP_deg : P.natDegree = m := by
    dsimp [P]
    have hs : ∀ j ∈ (Finset.univ : Finset (Fin m)), (X - Polynomial.C (ξ j)).natDegree = 1 :=
      fun j _ => natDegree_X_sub_C (ξ j)
    rw [natDegree_prod _ _ (fun j _ => X_sub_C_ne_zero (ξ j)), Finset.sum_congr rfl hs]
    simp
  have hP_eq : P = X ^ m + remPoly ξ := by
    have hs := P.as_sum_range
    rw [hP_deg, Finset.sum_range_succ] at hs
    have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ m)).symm
    have htop : (monomial m) (P.coeff m) = X ^ m := by
      rw [← hP_deg, hP_mon.coeff_natDegree, hP_deg, ← Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.C_1, one_mul]
    rw [htop] at hs
    conv_rhs at hs =>
      arg 1; rw [hm1, Finset.sum_range_succ]
    have hzero : (monomial (m - 1)) (P.coeff (m - 1)) = 0 := by
      rw [hcent, monomial_zero_right]
    rw [hzero, add_zero] at hs
    have hQ : ∑ x ∈ Finset.range (m - 1), (monomial x) (P.coeff x) = remPoly ξ := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
    rw [hQ, add_comm] at hs
    exact hs
  refine ⟨hP_eq, fun z hz1 => ?_⟩
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz1
  have hz0 : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hpowm : z ^ m ≠ 0 := pow_ne_zero m hz0
  have hfactor : P.eval z = z ^ m * (1 + eRem ξ z) := by
    calc P.eval z = z ^ m + (remPoly ξ).eval z := by rw [hP_eq]; simp
      _ = z ^ m * (1 + (remPoly ξ).eval z / z ^ m) := by field_simp [hpowm]
  have hQ_bd : ‖(remPoly ξ).eval z‖ ≤ (∑ d ∈ Finset.range (m - 1), ‖P.coeff d‖) * ‖z‖ ^ (m - 2) := by
    have heval : (remPoly ξ).eval z = ∑ d ∈ Finset.range (m - 1), P.coeff d * z ^ d := by
      unfold remPoly; dsimp [P]; simp [eval_finsetSum]
    rw [heval]
    calc ‖∑ d ∈ Finset.range (m - 1), P.coeff d * z ^ d‖
        ≤ ∑ d ∈ Finset.range (m - 1), ‖P.coeff d * z ^ d‖ := norm_sum_le _ _
      _ = ∑ d ∈ Finset.range (m - 1), ‖P.coeff d‖ * ‖z‖ ^ d := by
          refine Finset.sum_congr rfl fun d _ => by rw [norm_mul, norm_pow]
      _ ≤ ∑ d ∈ Finset.range (m - 1), ‖P.coeff d‖ * ‖z‖ ^ (m - 2) := by
          refine Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact pow_le_pow_right₀ hz1 (by have := Finset.mem_range.mp hd; omega)
      _ = (∑ d ∈ Finset.range (m - 1), ‖P.coeff d‖) * ‖z‖ ^ (m - 2) := by
          rw [← Finset.sum_mul]
  have hS_le_A : (∑ d ∈ Finset.range (m - 1), ‖P.coeff d‖) ≤ A := by
    dsimp [A, remConst]; linarith
  have hE_bd : ‖eRem ξ z‖ ≤ A / ‖z‖ ^ 2 := by
    unfold eRem
    rw [norm_div, norm_pow]
    have hzm2 : ‖z‖ ^ m = ‖z‖ ^ (m - 2) * ‖z‖ ^ 2 := by
      rw [← pow_add]; congr 1; omega
    calc ‖(remPoly ξ).eval z‖ / ‖z‖ ^ m
        ≤ ((∑ d ∈ Finset.range (m - 1), ‖P.coeff d‖) * ‖z‖ ^ (m - 2)) / ‖z‖ ^ m := by
          gcongr
      _ ≤ (A * ‖z‖ ^ (m - 2)) / (‖z‖ ^ (m - 2) * ‖z‖ ^ 2) := by
          rw [hzm2]; gcongr
      _ = A / ‖z‖ ^ 2 := by
          have hnz : ‖z‖ ^ (m - 2) ≠ 0 := pow_ne_zero _ hz_pos.ne'
          field_simp [hnz]
  have hderiv : HasStrictDerivAt (eRem ξ) (eRemDeriv ξ z) z := by
    have hdiv := ((remPoly ξ).hasStrictDerivAt z).div (hasStrictDerivAt_pow m z) hpowm
    refine hdiv.congr_deriv ?_
    unfold eRemDeriv
    have hm_ne : 1 ≤ m := by omega
    have hzm : z ^ m = z ^ (m - 1) * z := by
      rw [← pow_succ, Nat.sub_add_cancel hm_ne]
    have hzmp : z ^ (m + 1) = z ^ 2 * z ^ (m - 1) := by
      rw [← pow_add]; congr 1; omega
    have hzpm1 : z ^ (m - 1) ≠ 0 := pow_ne_zero _ hz0
    calc ((remPoly ξ).derivative.eval z * z ^ m - (remPoly ξ).eval z * ((m : ℂ) * z ^ (m - 1))) / (z ^ m) ^ 2
        = ((remPoly ξ).derivative.eval z * (z ^ (m - 1) * z) -
            (remPoly ξ).eval z * ((m : ℂ) * z ^ (m - 1))) / ((z ^ 2 * z ^ (m - 1)) * z ^ (m - 1)) := by
          rw [hzm, sq]; congr 1; ring
      _ = ((remPoly ξ).derivative.eval z * z - (m : ℂ) * (remPoly ξ).eval z) / (z ^ 2 * z ^ (m - 1)) := by
          field_simp [hzpm1]
      _ = ((remPoly ξ).derivative.eval z * z - (m : ℂ) * (remPoly ξ).eval z) / z ^ (m + 1) := by
          rw [← hzmp]
  have hQp_bd : ‖(remPoly ξ).derivative.eval z * z‖ ≤
      (m : ℝ) * (∑ d ∈ Finset.range (m - 1), ‖P.coeff d‖) * ‖z‖ ^ (m - 2) := by
    have hder_eq : (remPoly ξ).derivative =
        ∑ d ∈ Finset.range (m - 1), Polynomial.C ((P.coeff d) * (d : ℂ)) * X ^ (d - 1) := by
      unfold remPoly
      rw [derivative_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [derivative_C_mul_X_pow]
    have heval : (remPoly ξ).derivative.eval z * z =
        ∑ d ∈ Finset.range (m - 1), (P.coeff d * (d : ℂ)) * z ^ (d - 1) * z := by
      rw [hder_eq, eval_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp
    rw [heval]
    calc ‖∑ d ∈ Finset.range (m - 1), (P.coeff d * (d : ℂ)) * z ^ (d - 1) * z‖
        ≤ ∑ d ∈ Finset.range (m - 1), ‖(P.coeff d * (d : ℂ)) * z ^ (d - 1) * z‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ Finset.range (m - 1), (m : ℝ) * ‖P.coeff d‖ * ‖z‖ ^ (m - 2) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd_lt : d < m - 1 := Finset.mem_range.mp hd
          by_cases hd0 : d = 0
          · subst hd0; simp; positivity
          · have hzd : z ^ (d - 1) * z = z ^ d := by
              rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hd0)]
            rw [mul_assoc ((P.coeff d * (d : ℂ))), hzd, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
            have hd_le : (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : d ≤ m)
            have hp_le : ‖z‖ ^ d ≤ ‖z‖ ^ (m - 2) := pow_le_pow_right₀ hz1 (by omega)
            calc ‖P.coeff d‖ * (d : ℝ) * ‖z‖ ^ d
                ≤ ‖P.coeff d‖ * (m : ℝ) * ‖z‖ ^ (m - 2) := by gcongr
              _ = (m : ℝ) * ‖P.coeff d‖ * ‖z‖ ^ (m - 2) := by ring
      _ = (m : ℝ) * (∑ d ∈ Finset.range (m - 1), ‖P.coeff d‖) * ‖z‖ ^ (m - 2) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hEp_bd : ‖eRemDeriv ξ z‖ ≤ 2 * (m : ℝ) * A / ‖z‖ ^ 3 := by
    unfold eRemDeriv
    rw [norm_div, norm_pow]
    have hnum_bd : ‖(remPoly ξ).derivative.eval z * z - (m : ℂ) * (remPoly ξ).eval z‖ ≤
        2 * (m : ℝ) * A * ‖z‖ ^ (m - 2) := by
      have hm_n : ‖(m : ℂ) * (remPoly ξ).eval z‖ ≤
          (m : ℝ) * (∑ d ∈ Finset.range (m - 1), ‖P.coeff d‖) * ‖z‖ ^ (m - 2) := by
        rw [norm_mul, Complex.norm_natCast, mul_assoc]
        exact mul_le_mul_of_nonneg_left hQ_bd (Nat.cast_nonneg m)
      have h1 : ‖(remPoly ξ).derivative.eval z * z - (m : ℂ) * (remPoly ξ).eval z‖ ≤
          ‖(remPoly ξ).derivative.eval z * z‖ + ‖(m : ℂ) * (remPoly ξ).eval z‖ := norm_sub_le _ _
      calc ‖(remPoly ξ).derivative.eval z * z - (m : ℂ) * (remPoly ξ).eval z‖
          ≤ 2 * (m : ℝ) * (∑ d ∈ Finset.range (m - 1), ‖P.coeff d‖) * ‖z‖ ^ (m - 2) := by
            linarith
        _ ≤ 2 * (m : ℝ) * A * ‖z‖ ^ (m - 2) := by gcongr
    have hzm3 : ‖z‖ ^ (m + 1) = ‖z‖ ^ (m - 2) * ‖z‖ ^ 3 := by
      rw [← pow_add]; congr 1; omega
    calc ‖(remPoly ξ).derivative.eval z * z - (m : ℂ) * (remPoly ξ).eval z‖ / ‖z‖ ^ (m + 1)
        ≤ (2 * (m : ℝ) * A * ‖z‖ ^ (m - 2)) / (‖z‖ ^ (m - 2) * ‖z‖ ^ 3) := by
          rw [hzm3]; gcongr
      _ = 2 * (m : ℝ) * A / ‖z‖ ^ 3 := by
          have hnz : ‖z‖ ^ (m - 2) ≠ 0 := pow_ne_zero _ hz_pos.ne'
          field_simp [hnz]
  exact ⟨hfactor, hE_bd, hderiv, hEp_bd⟩

private lemma norm_exp_sub_one_le_three {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖Complex.exp u - 1‖ ≤ 3 * ‖u‖ := by
  have h1 := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Complex.exp) (f' := Complex.exp) (C := 3)
    (fun x _ => (Complex.hasStrictDerivAt_exp x).hasDerivAt.hasDerivWithinAt)
    (fun x hx => by
      rw [mem_closedBall, dist_zero_right] at hx
      rw [Complex.norm_exp]
      exact (Real.exp_le_exp_of_le (by linarith [Complex.re_le_norm x])).trans Real.exp_one_lt_three.le)
    (mem_closedBall_self zero_le_one) (by simpa [mem_closedBall, dist_zero_right] using hu)
  simpa [Complex.exp_zero, sub_zero] using h1

private noncomputable def psiFun {m : ℕ} (ξ : Fin m → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.log (1 + eRem ξ z) / (m : ℂ)) - 1

private noncomputable def phiFun {m : ℕ} (ξ : Fin m → ℂ) (z : ℂ) : ℂ :=
  z * psiFun ξ z

private noncomputable def wMapFun {m : ℕ} (ξ : Fin m → ℂ) (z : ℂ) : ℂ :=
  z + phiFun ξ z

private noncomputable def phiDerivFun {m : ℕ} (ξ : Fin m → ℂ) (z : ℂ) : ℂ :=
  psiFun ξ z + z * (1 + psiFun ξ z) * (eRemDeriv ξ z / ((m : ℂ) * (1 + eRem ξ z)))

private lemma wMap_props {m : ℕ} (hm : 2 ≤ m) (ξ : Fin m → ℂ)
    (hcent : (∏ j : Fin m, (X - Polynomial.C (ξ j))).coeff (m - 1) = 0)
    {z : ℂ} (hz : 6 * (m : ℝ) * remConst ξ ≤ ‖z‖) :
    let P : ℂ[X] := ∏ j : Fin m, (X - Polynomial.C (ξ j))
    let A := remConst ξ
    1 + eRem ξ z ∈ Complex.slitPlane ∧
    ‖1 + eRem ξ z‖ ≥ 1 / 2 ∧
    (wMapFun ξ z) ^ m = P.eval z ∧
    ‖psiFun ξ z‖ ≤ 3 * A / ‖z‖ ^ 2 ∧
    ‖phiFun ξ z‖ ≤ 3 * A / ‖z‖ ∧
    HasStrictDerivAt (phiFun ξ) (phiDerivFun ξ z) z ∧
    HasStrictDerivAt (wMapFun ξ) (1 + phiDerivFun ξ z) z ∧
    ‖phiDerivFun ξ z‖ ≤ 11 * A / ‖z‖ ^ 2 ∧
    ‖phiDerivFun ξ z‖ ≤ 1 / 4 := by
  intro P A
  have hA1 : 1 ≤ A := one_le_remConst ξ
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hAz : 6 * (m : ℝ) * A ≤ ‖z‖ := hz
  have hz12 : 12 ≤ ‖z‖ := by nlinarith
  have hz4 : 4 ≤ ‖z‖ := by linarith
  have hz1 : 1 ≤ ‖z‖ := by linarith
  have hz_pos : 0 < ‖z‖ := by linarith
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  obtain ⟨_, hrem⟩ := centered_poly_remainder hm ξ hcent
  obtain ⟨hP_fac, hE_bd, hE_der, hEp_bd⟩ := hrem z hz1
  have hA_le_z : A ≤ ‖z‖ / 4 := by nlinarith
  have hAz2 : A / ‖z‖ ^ 2 ≤ 1 / 2 := by
    have h1 : A / ‖z‖ ^ 2 ≤ (‖z‖ / 4) / ‖z‖ ^ 2 := by gcongr
    have h2 : (‖z‖ / 4) / ‖z‖ ^ 2 = 1 / (4 * ‖z‖) := by field_simp [hz_pos.ne']
    have h3 : 1 / (4 * ‖z‖) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
    exact h1.trans (h2 ▸ h3)
  have hE_half : ‖eRem ξ z‖ ≤ 1 / 2 := hE_bd.trans hAz2
  have hE_lt1 : ‖eRem ξ z‖ < 1 := lt_of_le_of_lt hE_half (by norm_num)
  have hslit : 1 + eRem ξ z ∈ Complex.slitPlane := Complex.mem_slitPlane_of_norm_lt_one hE_lt1
  have h1E_ge : (1 / 2 : ℝ) ≤ ‖1 + eRem ξ z‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (-eRem ξ z)
    rw [sub_neg_eq_add, norm_one, norm_neg] at htri
    linarith
  have hlog_bd : ‖Complex.log (1 + eRem ξ z)‖ ≤ (3 / 2 : ℝ) * (A / ‖z‖ ^ 2) :=
    (Complex.norm_log_one_add_half_le_self hE_half).trans (by gcongr)
  let u : ℂ := Complex.log (1 + eRem ξ z) / (m : ℂ)
  have hu_bd : ‖u‖ ≤ (3 / 4 : ℝ) * (A / ‖z‖ ^ 2) := by
    dsimp [u]
    rw [norm_div, Complex.norm_natCast]
    calc ‖Complex.log (1 + eRem ξ z)‖ / (m : ℝ)
        ≤ ((3 / 2 : ℝ) * (A / ‖z‖ ^ 2)) / 2 := by gcongr
      _ = (3 / 4 : ℝ) * (A / ‖z‖ ^ 2) := by ring
  have hu_le1 : ‖u‖ ≤ 1 := hu_bd.trans (by linarith)
  have hpsi_bd : ‖psiFun ξ z‖ ≤ 3 * A / ‖z‖ ^ 2 := by
    unfold psiFun
    calc ‖Complex.exp u - 1‖ ≤ 3 * ‖u‖ := norm_exp_sub_one_le_three hu_le1
      _ ≤ 3 * ((3 / 4 : ℝ) * (A / ‖z‖ ^ 2)) := by gcongr
      _ = (9 / 4 : ℝ) * (A / ‖z‖ ^ 2) := by ring
      _ ≤ 3 * (A / ‖z‖ ^ 2) := by
          have : 0 ≤ A / ‖z‖ ^ 2 := div_nonneg (by positivity) (sq_nonneg _)
          linarith
      _ = 3 * A / ‖z‖ ^ 2 := by ring
  have hphi_bd : ‖phiFun ξ z‖ ≤ 3 * A / ‖z‖ := by
    unfold phiFun
    rw [norm_mul]
    calc ‖z‖ * ‖psiFun ξ z‖ ≤ ‖z‖ * (3 * A / ‖z‖ ^ 2) := by gcongr
      _ = 3 * A / ‖z‖ := by field_simp [hz_pos.ne']
  have hw_eq : wMapFun ξ z = z * Complex.exp u := by
    unfold wMapFun phiFun psiFun u
    ring
  have hw_pow : (wMapFun ξ z) ^ m = P.eval z := by
    rw [hw_eq, mul_pow, ← Complex.exp_nat_mul]
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmu : (m : ℂ) * u = Complex.log (1 + eRem ξ z) := by
      dsimp [u]; field_simp [hm0]
    rw [hmu, Complex.exp_log (Complex.slitPlane_ne_zero hslit), hP_fac]
  have hmC0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog_der : HasStrictDerivAt (fun w => Complex.log (1 + eRem ξ w) / (m : ℂ))
      (eRemDeriv ξ z / ((m : ℂ) * (1 + eRem ξ z))) z := by
    have h1 := ((hasStrictDerivAt_const z (1 : ℂ)).add hE_der).congr_deriv (by rw [zero_add])
    have h2 := (h1.clog hslit).div_const (m : ℂ)
    refine h2.congr_deriv ?_
    dsimp; rw [div_div, mul_comm]
  have hpsi_der : HasStrictDerivAt (psiFun ξ)
      ((1 + psiFun ξ z) * (eRemDeriv ξ z / ((m : ℂ) * (1 + eRem ξ z)))) z := by
    have h1 := ((Complex.hasStrictDerivAt_exp _).comp z hlog_der).sub (hasStrictDerivAt_const z (1 : ℂ))
    refine h1.congr_deriv ?_
    unfold psiFun; ring
  have hphi_der : HasStrictDerivAt (phiFun ξ) (phiDerivFun ξ z) z := by
    have h1 := (hasStrictDerivAt_id z).mul hpsi_der
    refine h1.congr_deriv ?_
    unfold phiDerivFun; dsimp [id]; ring
  have hw_der : HasStrictDerivAt (wMapFun ξ) (1 + phiDerivFun ξ z) z :=
    (hasStrictDerivAt_id z).add hphi_der
  have hpsi_le1 : ‖psiFun ξ z‖ ≤ 1 := by
    have : 3 * A / ‖z‖ ^ 2 ≤ 3 * (‖z‖ / 4) / ‖z‖ ^ 2 := by gcongr
    have : 3 * (‖z‖ / 4) / ‖z‖ ^ 2 = 3 / (4 * ‖z‖) := by field_simp [hz_pos.ne']
    have : 3 / (4 * ‖z‖) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have h1psi_le2 : ‖1 + psiFun ξ z‖ ≤ 2 :=
    (norm_add_le 1 (psiFun ξ z)).trans (by rw [norm_one]; linarith)
  have hterm2_bd : ‖z * (1 + psiFun ξ z) * (eRemDeriv ξ z / ((m : ℂ) * (1 + eRem ξ z)))‖ ≤
      8 * A / ‖z‖ ^ 2 := by
    rw [norm_mul, norm_mul, norm_div, norm_mul, Complex.norm_natCast]
    have hratio : ‖eRemDeriv ξ z‖ / ((m : ℝ) * ‖1 + eRem ξ z‖) ≤ 4 * A / ‖z‖ ^ 3 := by
      have hm_posR : (0 : ℝ) < m := by linarith
      have hden_ge : (m : ℝ) * (1 / 2) ≤ (m : ℝ) * ‖1 + eRem ξ z‖ := by gcongr
      calc ‖eRemDeriv ξ z‖ / ((m : ℝ) * ‖1 + eRem ξ z‖)
          ≤ (2 * (m : ℝ) * A / ‖z‖ ^ 3) / ((m : ℝ) * (1 / 2)) :=
            div_le_div₀ (by positivity) hEp_bd (by positivity) hden_ge
        _ = 4 * A / ‖z‖ ^ 3 := by field_simp [hm_posR.ne', hz_pos.ne']; ring
    calc ‖z‖ * ‖1 + psiFun ξ z‖ * (‖eRemDeriv ξ z‖ / ((m : ℝ) * ‖1 + eRem ξ z‖))
        ≤ ‖z‖ * 2 * (4 * A / ‖z‖ ^ 3) := by gcongr
      _ = 8 * A / ‖z‖ ^ 2 := by field_simp [hz_pos.ne']; ring
  have hphi_der_bd : ‖phiDerivFun ξ z‖ ≤ 11 * A / ‖z‖ ^ 2 := by
    unfold phiDerivFun
    have h1 := (norm_add_le (psiFun ξ z) _).trans (add_le_add hpsi_bd hterm2_bd)
    linarith [show (3 : ℝ) * A / ‖z‖ ^ 2 + 8 * A / ‖z‖ ^ 2 = 11 * A / ‖z‖ ^ 2 by ring]
  have hphi_der_q : ‖phiDerivFun ξ z‖ ≤ 1 / 4 := by
    have h1 : 11 * A / ‖z‖ ^ 2 ≤ 11 * (‖z‖ / 4) / ‖z‖ ^ 2 := by gcongr
    have h2 : 11 * (‖z‖ / 4) / ‖z‖ ^ 2 = 11 / (4 * ‖z‖) := by field_simp [hz_pos.ne']
    have h3 : 11 / (4 * ‖z‖) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact hphi_der_bd.trans (h1.trans (h2 ▸ h3))
  exact ⟨hslit, h1E_ge, hw_pow, hpsi_bd, hphi_bd, hphi_der, hw_der, hphi_der_bd, hphi_der_q⟩

private noncomputable def zInvBallMap {m : ℕ} (hm : 2 ≤ m) (ξ : Fin m → ℂ)
    (hcent : (∏ j : Fin m, (X - Polynomial.C (ξ j))).coeff (m - 1) = 0)
    (T : ℝ) (hT : 64 * (m : ℝ) * remConst ξ ≤ T) (w : ℂ) (hw : (2 / 3 : ℝ) * T ≤ ‖w‖) :
    {z : ℂ // z ∈ closedBall w (‖w‖ / 3) ∧ wMapFun ξ z = w} := by
  classical
  have hA1 : 1 ≤ remConst ξ := one_le_remConst ξ
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hT_pos : 0 < T := by nlinarith
  have hw_pos : 0 < ‖w‖ := by linarith
  let D : Set ℂ := closedBall w (‖w‖ / 3)
  let Φ : ℂ → ℂ := fun z => w - phiFun ξ z
  have hz_min : ∀ z ∈ D, 6 * (m : ℝ) * remConst ξ ≤ ‖z‖ ∧ (2 / 3 : ℝ) * ‖w‖ ≤ ‖z‖ := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hzw : (2 / 3 : ℝ) * ‖w‖ ≤ ‖z‖ := by
      have htri := norm_sub_norm_le w z
      rw [norm_sub_rev] at htri
      linarith
    have h6m : 6 * (m : ℝ) * remConst ξ ≤ (2 / 3 : ℝ) * ‖w‖ := by nlinarith
    exact ⟨h6m.trans hzw, hzw⟩
  have hmaps : MapsTo Φ D D := by
    intro z hz
    obtain ⟨hz6m, hz23⟩ := hz_min z hz
    have hzp := wMap_props hm ξ hcent hz6m
    have hphi := hzp.2.2.2.2.1
    have hphi_le : ‖phiFun ξ z‖ ≤ ‖w‖ / 3 := by
      have h1 : 3 * remConst ξ / ‖z‖ ≤ 3 * remConst ξ / (6 * (m : ℝ) * remConst ξ) := by gcongr
      have h2 : 3 * remConst ξ / (6 * (m : ℝ) * remConst ξ) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      have h3 : 1 ≤ ‖w‖ / 3 := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      exact hphi.trans (h1.trans (h2.trans h3))
    dsimp [D, Φ]
    simpa [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg] using hphi_le
  have hlip : LipschitzOnWith (1 / 4 : ℝ≥0) Φ D := by
    refine (convex_closedBall w (‖w‖ / 3)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := fun z => -phiDerivFun ξ z) ?_ ?_
    · intro z hz
      obtain ⟨hz6m, _⟩ := hz_min z hz
      have hzp := wMap_props hm ξ hcent hz6m
      exact ((hasStrictDerivAt_const z w).sub hzp.2.2.2.2.2.1).congr_deriv
        (by rw [zero_sub]) |>.hasDerivAt.hasDerivWithinAt
    · intro z hz
      obtain ⟨hz6m, _⟩ := hz_min z hz
      have hzp := wMap_props hm ξ hcent hz6m
      change ‖-phiDerivFun ξ z‖₊ ≤ (1 / 4 : ℝ≥0)
      rw [← NNReal.coe_le_coe, coe_nnnorm, norm_neg]
      exact_mod_cast hzp.2.2.2.2.2.2.2.2
  have hcontr : ContractingWith (1 / 4 : ℝ≥0) (hmaps.restrict Φ D D) :=
    ⟨by norm_num, (lipschitzOnWith_iff_restrict.mp hlip)⟩
  let z0 := ContractingWith.efixedPoint' Φ isClosed_closedBall.isComplete hmaps hcontr w
    (mem_closedBall_self (by positivity)) (edist_ne_top _ _)
  have hz0_mem : z0 ∈ D :=
    hcontr.efixedPoint_mem' isClosed_closedBall.isComplete hmaps (mem_closedBall_self (by positivity)) (edist_ne_top _ _)
  have hz0_fix : Φ z0 = z0 :=
    hcontr.efixedPoint_isFixedPt' isClosed_closedBall.isComplete hmaps (mem_closedBall_self (by positivity)) (edist_ne_top _ _)
  have hw_eq : wMapFun ξ z0 = w := by
    dsimp [Φ] at hz0_fix
    unfold wMapFun
    calc z0 + phiFun ξ z0
        = (w - phiFun ξ z0) + phiFun ξ z0 := by conv_lhs => arg 1; rw [← hz0_fix]
      _ = w := by ring
  exact ⟨z0, hz0_mem, hw_eq⟩

private noncomputable def zInvFun {m : ℕ} (hm : 2 ≤ m) (ξ : Fin m → ℂ)
    (hcent : (∏ j : Fin m, (X - Polynomial.C (ξ j))).coeff (m - 1) = 0)
    (T : ℝ) (hT : 64 * (m : ℝ) * remConst ξ ≤ T) (w : ℂ) : ℂ :=
  if hw : (2 / 3 : ℝ) * T ≤ ‖w‖ then (zInvBallMap hm ξ hcent T hT w hw).1 else 0

private lemma zInv_props {m : ℕ} (hm : 2 ≤ m) (ξ : Fin m → ℂ)
    (hcent : (∏ j : Fin m, (X - Polynomial.C (ξ j))).coeff (m - 1) = 0)
    {T : ℝ} (hT : 64 * (m : ℝ) * remConst ξ ≤ T) :
    let A := remConst ξ
    let s0 := T - 3 * A / T
    (∀ w : ℂ, (2 / 3 : ℝ) * T ≤ ‖w‖ →
      zInvFun hm ξ hcent T hT w ∈ closedBall w (‖w‖ / 3) ∧
      wMapFun ξ (zInvFun hm ξ hcent T hT w) = w ∧
      ‖zInvFun hm ξ hcent T hT w - w‖ ≤ (9 / 2 : ℝ) * A / ‖w‖) ∧
    (∀ z : ℂ, (3 / 4 : ℝ) * T ≤ ‖z‖ → (2 / 3 : ℝ) * T ≤ ‖wMapFun ξ z‖ →
      zInvFun hm ξ hcent T hT (wMapFun ξ z) = z) ∧
    (∀ w : ℂ, s0 ≤ ‖w‖ →
      HasStrictDerivAt (zInvFun hm ξ hcent T hT)
        (1 + phiDerivFun ξ (zInvFun hm ξ hcent T hT w))⁻¹ w ∧
      ‖(1 + phiDerivFun ξ (zInvFun hm ξ hcent T hT w))⁻¹ - 1‖ ≤ 34 * A / ‖w‖ ^ 2) := by
  intro A s0
  have hA1 : 1 ≤ A := one_le_remConst ξ
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hT_pos : 0 < T := by nlinarith
  have hright : ∀ w : ℂ, (2 / 3 : ℝ) * T ≤ ‖w‖ →
      zInvFun hm ξ hcent T hT w ∈ closedBall w (‖w‖ / 3) ∧
      wMapFun ξ (zInvFun hm ξ hcent T hT w) = w ∧
      ‖zInvFun hm ξ hcent T hT w - w‖ ≤ (9 / 2 : ℝ) * A / ‖w‖ := by
    intro w hw
    have hw_pos : 0 < ‖w‖ := by nlinarith
    have hz_mem : zInvFun hm ξ hcent T hT w ∈ closedBall w (‖w‖ / 3) := by
      unfold zInvFun; rw [dif_pos hw]; exact (zInvBallMap hm ξ hcent T hT w hw).2.1
    have hw_eq : wMapFun ξ (zInvFun hm ξ hcent T hT w) = w := by
      unfold zInvFun; rw [dif_pos hw]; exact (zInvBallMap hm ξ hcent T hT w hw).2.2
    have hzw : (2 / 3 : ℝ) * ‖w‖ ≤ ‖zInvFun hm ξ hcent T hT w‖ := by
      have hm1 := hz_mem
      rw [mem_closedBall, dist_eq_norm] at hm1
      have := norm_sub_norm_le w (zInvFun hm ξ hcent T hT w)
      rw [norm_sub_rev] at this
      linarith
    have hzp := wMap_props hm ξ hcent (by dsimp [A] at *; nlinarith : 6 * (m : ℝ) * remConst ξ ≤ ‖zInvFun hm ξ hcent T hT w‖)
    have hdiff_eq : zInvFun hm ξ hcent T hT w - w = -phiFun ξ (zInvFun hm ξ hcent T hT w) := by
      have := hw_eq
      unfold wMapFun at this
      calc zInvFun hm ξ hcent T hT w - w
          = zInvFun hm ξ hcent T hT w - (zInvFun hm ξ hcent T hT w + phiFun ξ (zInvFun hm ξ hcent T hT w)) := by
            rw [this]
        _ = -phiFun ξ (zInvFun hm ξ hcent T hT w) := by ring
    have hdiff_bd : ‖zInvFun hm ξ hcent T hT w - w‖ ≤ (9 / 2 : ℝ) * A / ‖w‖ := by
      rw [hdiff_eq, norm_neg]
      calc ‖phiFun ξ (zInvFun hm ξ hcent T hT w)‖
          ≤ 3 * A / ‖zInvFun hm ξ hcent T hT w‖ := hzp.2.2.2.2.1
        _ ≤ 3 * A / ((2 / 3 : ℝ) * ‖w‖) := by gcongr
        _ = (9 / 2 : ℝ) * A / ‖w‖ := by field_simp [hw_pos.ne']; ring
    exact ⟨hz_mem, hw_eq, hdiff_bd⟩
  have hleft : ∀ z : ℂ, (3 / 4 : ℝ) * T ≤ ‖z‖ → (2 / 3 : ℝ) * T ≤ ‖wMapFun ξ z‖ →
      zInvFun hm ξ hcent T hT (wMapFun ξ z) = z := by
    intro z hz34 hw23
    set w := wMapFun ξ z
    have hzp := wMap_props hm ξ hcent (by dsimp [A] at *; nlinarith : 6 * (m : ℝ) * remConst ξ ≤ ‖z‖)
    have hdist_z : ‖z - w‖ ≤ ‖w‖ / 3 := by
      have heq : z - w = -phiFun ξ z := by dsimp [w]; unfold wMapFun; ring
      rw [heq, norm_neg]
      have h1 : 3 * A / ‖z‖ ≤ 3 * A / (6 * (m : ℝ) * A) := by gcongr; dsimp [A] at *; nlinarith
      have h2 : 3 * A / (6 * (m : ℝ) * A) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      have h3 : 1 ≤ ‖w‖ / 3 := by rw [le_div_iff₀ (by positivity)]; nlinarith
      exact hzp.2.2.2.2.1.trans (h1.trans (h2.trans h3))
    have hzD : z ∈ closedBall w (‖w‖ / 3) := by simpa [mem_closedBall, dist_eq_norm] using hdist_z
    let D : Set ℂ := closedBall w (‖w‖ / 3)
    let Φ : ℂ → ℂ := fun u => w - phiFun ξ u
    have hmaps : MapsTo Φ D D := by
      intro u hu
      rw [mem_closedBall, dist_eq_norm] at hu
      have huw : (2 / 3 : ℝ) * ‖w‖ ≤ ‖u‖ := by
        have := norm_sub_norm_le w u; rw [norm_sub_rev] at this; linarith
      have hup := wMap_props hm ξ hcent (by dsimp [A] at *; nlinarith : 6 * (m : ℝ) * remConst ξ ≤ ‖u‖)
      have h1 : 3 * A / ‖u‖ ≤ 1 := by
        have h1' : 3 * A / ‖u‖ ≤ 3 * A / (6 * (m : ℝ) * A) := by gcongr; dsimp [A] at *; nlinarith
        have h2' : 3 * A / (6 * (m : ℝ) * A) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
        exact h1'.trans h2'
      have h3 : 1 ≤ ‖w‖ / 3 := by rw [le_div_iff₀ (by positivity)]; nlinarith
      simpa [D, Φ, mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg] using
        hup.2.2.2.2.1.trans (h1.trans h3)
    have hlip : LipschitzOnWith (1 / 4 : ℝ≥0) Φ D := by
      refine (convex_closedBall w (‖w‖ / 3)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (f' := fun u => -phiDerivFun ξ u) ?_ ?_
      · intro u hu
        rw [mem_closedBall, dist_eq_norm] at hu
        have huw : (2 / 3 : ℝ) * ‖w‖ ≤ ‖u‖ := by
          have := norm_sub_norm_le w u; rw [norm_sub_rev] at this; linarith
        have hup := wMap_props hm ξ hcent (by dsimp [A] at *; nlinarith : 6 * (m : ℝ) * remConst ξ ≤ ‖u‖)
        exact ((hasStrictDerivAt_const u w).sub hup.2.2.2.2.2.1).congr_deriv
          (by rw [zero_sub]) |>.hasDerivAt.hasDerivWithinAt
      · intro u hu
        rw [mem_closedBall, dist_eq_norm] at hu
        have huw : (2 / 3 : ℝ) * ‖w‖ ≤ ‖u‖ := by
          have := norm_sub_norm_le w u; rw [norm_sub_rev] at this; linarith
        have hup := wMap_props hm ξ hcent (by dsimp [A] at *; nlinarith : 6 * (m : ℝ) * remConst ξ ≤ ‖u‖)
        change ‖-phiDerivFun ξ u‖₊ ≤ (1 / 4 : ℝ≥0)
        rw [← NNReal.coe_le_coe, coe_nnnorm, norm_neg]
        exact_mod_cast hup.2.2.2.2.2.2.2.2
    have hcontr : ContractingWith (1 / 4 : ℝ≥0) (hmaps.restrict Φ D D) :=
      ⟨by norm_num, (lipschitzOnWith_iff_restrict.mp hlip)⟩
    have hfix1 : Φ (zInvFun hm ξ hcent T hT w) = zInvFun hm ξ hcent T hT w := by
      have hw_eq := (hright w hw23).2.1
      dsimp [Φ]
      unfold wMapFun at hw_eq
      calc w - phiFun ξ (zInvFun hm ξ hcent T hT w)
          = (zInvFun hm ξ hcent T hT w + phiFun ξ (zInvFun hm ξ hcent T hT w)) -
              phiFun ξ (zInvFun hm ξ hcent T hT w) := by conv_lhs => arg 1; rw [← hw_eq]
        _ = zInvFun hm ξ hcent T hT w := by ring
    have hfix2 : Φ z = z := by dsimp [Φ, w]; unfold wMapFun; ring
    have hdist_le := hcontr.dist_inequality ⟨zInvFun hm ξ hcent T hT w, (hright w hw23).1⟩ ⟨z, hzD⟩
    have hdist0 : dist (⟨zInvFun hm ξ hcent T hT w, (hright w hw23).1⟩ : D) ⟨z, hzD⟩ ≤ 0 := by
      have hf1 : (hmaps.restrict Φ D D) ⟨zInvFun hm ξ hcent T hT w, (hright w hw23).1⟩ =
          ⟨zInvFun hm ξ hcent T hT w, (hright w hw23).1⟩ := Subtype.ext hfix1
      have hf2 : (hmaps.restrict Φ D D) ⟨z, hzD⟩ = ⟨z, hzD⟩ := Subtype.ext hfix2
      simpa [hf1, hf2] using hdist_le
    exact congrArg Subtype.val (dist_le_zero.mp hdist0)
  refine ⟨hright, hleft, fun w hw => ?_⟩
  have hs0_ge : (7 / 8 : ℝ) * T ≤ s0 := by
    dsimp [s0]
    have : 3 * A / T ≤ 3 * A / (128 * A) := by gcongr; dsimp [A] at *; nlinarith
    have : 3 * A / (128 * A) = 3 / 128 := by
      have hAne : A ≠ 0 := by positivity
      field_simp [hAne]
    have : (3 / 128 : ℝ) ≤ T / 8 := by nlinarith
    linarith
  have hw23 : (2 / 3 : ℝ) * T ≤ ‖w‖ := by nlinarith
  obtain ⟨hzD, hw_eq, hdiff_bd⟩ := hright w hw23
  let z := zInvFun hm ξ hcent T hT w
  have hz_gt34 : (3 / 4 : ℝ) * T < ‖z‖ := by
    have htri := norm_sub_norm_le w z
    rw [norm_sub_rev] at htri
    have hle1 : ‖z - w‖ ≤ 1 := by
      have hstep1 : (9 / 2 : ℝ) * A / ‖w‖ ≤ (9 / 2 : ℝ) * A / (64 * A) := by gcongr; nlinarith
      have hstep2 : (9 / 2 : ℝ) * A / (64 * A) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      exact hdiff_bd.trans (hstep1.trans hstep2)
    nlinarith
  have hzp := wMap_props hm ξ hcent (by dsimp [A] at *; nlinarith : 6 * (m : ℝ) * remConst ξ ≤ ‖z‖)
  have hder_w := hzp.2.2.2.2.2.2.1
  have hder_ne : 1 + phiDerivFun ξ z ≠ 0 := by
    intro h0
    have : ‖phiDerivFun ξ z‖ = 1 := by
      have : phiDerivFun ξ z = -1 := eq_neg_of_add_eq_zero_right h0
      rw [this, norm_neg, norm_one]
    linarith [hzp.2.2.2.2.2.2.2.2]
  have hnhds : ∀ᶠ z' in 𝓝 z, zInvFun hm ξ hcent T hT (wMapFun ξ z') = z' := by
    have h1 : ∀ᶠ z' in 𝓝 z, (3 / 4 : ℝ) * T < ‖z'‖ :=
      continuous_norm.continuousAt.eventually (lt_mem_nhds hz_gt34)
    have h2 : ∀ᶠ z' in 𝓝 z, (2 / 3 : ℝ) * T < ‖wMapFun ξ z'‖ :=
      (continuous_norm.continuousAt.comp hder_w.hasDerivAt.continuousAt).eventually
        (lt_mem_nhds (by dsimp [Function.comp, z]; rw [hw_eq]; nlinarith))
    filter_upwards [h1, h2] with z' hz1' hz2'
    exact hleft z' hz1'.le hz2'.le
  have hinv : HasStrictDerivAt (zInvFun hm ξ hcent T hT) (1 + phiDerivFun ξ z)⁻¹ w := by
    have h0 := hder_w.to_local_left_inverse hder_ne hnhds
    rwa [hw_eq] at h0
  have h1p_ge : (3 / 4 : ℝ) ≤ ‖1 + phiDerivFun ξ z‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (-phiDerivFun ξ z)
    rw [sub_neg_eq_add, norm_one, norm_neg] at htri
    linarith [hzp.2.2.2.2.2.2.2.2]
  have hzw23 : (2 / 3 : ℝ) * ‖w‖ ≤ ‖z‖ := by
    have hm1 := hzD
    rw [mem_closedBall, dist_eq_norm] at hm1
    have htri := norm_sub_norm_le w z
    rw [norm_sub_rev] at htri
    linarith
  have hw_pos : 0 < ‖w‖ := by nlinarith
  have hder_diff : ‖(1 + phiDerivFun ξ z)⁻¹ - 1‖ ≤ 34 * A / ‖w‖ ^ 2 := by
    have heq : (1 + phiDerivFun ξ z)⁻¹ - 1 = -(phiDerivFun ξ z) / (1 + phiDerivFun ξ z) := by
      field_simp [hder_ne]; ring
    rw [heq, norm_div, norm_neg]
    have hnum : ‖phiDerivFun ξ z‖ ≤ (99 / 4 : ℝ) * A / ‖w‖ ^ 2 := by
      calc ‖phiDerivFun ξ z‖ ≤ 11 * A / ‖z‖ ^ 2 := hzp.2.2.2.2.2.2.2.1
        _ ≤ 11 * A / ((2 / 3 : ℝ) * ‖w‖) ^ 2 := by gcongr
        _ = (99 / 4 : ℝ) * A / ‖w‖ ^ 2 := by field_simp [hw_pos.ne']; ring
    calc ‖phiDerivFun ξ z‖ / ‖1 + phiDerivFun ξ z‖
        ≤ ((99 / 4 : ℝ) * A / ‖w‖ ^ 2) / (3 / 4 : ℝ) := by gcongr
      _ = 33 * A / ‖w‖ ^ 2 := by ring
      _ ≤ 34 * A / ‖w‖ ^ 2 := by gcongr; norm_num
  exact ⟨hinv, hder_diff⟩

private noncomputable def ω_ray (m k : ℕ) (θ : ℝ) (r : ℕ) : ℂ :=
  Complex.exp ((((r : ℝ) * Real.pi - (k : ℝ) * θ) / (m : ℝ) : ℝ) * Complex.I)

private noncomputable def a_ray (m k : ℕ) (θ : ℝ) (r : ℕ) : ℝ :=
  Real.sin (((r : ℝ) * Real.pi - ((m + k : ℕ) : ℝ) * θ) / (m : ℝ))

private noncomputable def H_ray {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (ξ : Fin m → ℂ)
    (hcent : (∏ j : Fin m, (X - Polynomial.C (ξ j))).coeff (m - 1) = 0)
    (T : ℝ) (hT : 64 * (m : ℝ) * remConst ξ ≤ T) (θ : ℝ) (r : ℕ) (s : ℝ) : ℝ :=
  (Complex.exp (-((θ : ℂ) * Complex.I)) * zInvFun hm ξ hcent T hT ((s : ℂ) * ω_ray m k θ r)).im

private noncomputable def x_ray {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (ξ : Fin m → ℂ)
    (hcent : (∏ j : Fin m, (X - Polynomial.C (ξ j))).coeff (m - 1) = 0)
    (T : ℝ) (hT : 64 * (m : ℝ) * remConst ξ ≤ T) (θ : ℝ) (r : ℕ) (s : ℝ) : ℝ :=
  (Complex.exp (-((θ : ℂ) * Complex.I)) * zInvFun hm ξ hcent T hT ((s : ℂ) * ω_ray m k θ r)).re

private lemma norm_ω_ray (m k : ℕ) (θ : ℝ) (r : ℕ) : ‖ω_ray m k θ r‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma exp_neg_mul_ω_ray_im {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (θ : ℝ) (r : ℕ) (s : ℝ) :
    (Complex.exp (-((θ : ℂ) * Complex.I)) * ((s : ℂ) * ω_ray m k θ r)).im = s * a_ray m k θ r := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : Complex.exp (-((θ : ℂ) * Complex.I)) * ((s : ℂ) * ω_ray m k θ r) =
      (s : ℂ) * Complex.exp (((((r : ℝ) * Real.pi - ((m + k : ℕ) : ℝ) * θ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) := by
    unfold ω_ray
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    have hexp : -((θ : ℂ) * Complex.I) + (((r : ℂ) * ↑Real.pi - (k : ℂ) * (θ : ℂ)) / (m : ℂ)) * Complex.I =
        (((r : ℂ) * ↑Real.pi - ((m : ℂ) + (k : ℂ)) * (θ : ℂ)) / (m : ℂ)) * Complex.I := by
      have hmC0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hmC0]; ring
    exact hexp
  rw [heq, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  rfl

private lemma ray_height_props {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) (ξ : Fin m → ℂ)
    (hcent : (∏ j : Fin m, (X - Polynomial.C (ξ j))).coeff (m - 1) = 0)
    {T : ℝ} (hT : 64 * (m : ℝ) * remConst ξ ≤ T) :
    let P : ℂ[X] := ∏ j : Fin m, (X - Polynomial.C (ξ j))
    let A := remConst ξ
    let s0 := T - 3 * A / T
    let ε_T := 68 * A / s0 ^ 2
    (0 < s0 ∧ (7 / 8 : ℝ) * T ≤ s0 ∧ s0 ≤ T ∧ ε_T < 1 / 4) ∧
    (∀ θ r : ℕ → ℝ, True) ∧
    (∀ θ : ℝ, ∀ r : ℕ, ∀ s : ℝ, s0 ≤ s →
      |H_ray hm k ξ hcent T hT θ r s - s * a_ray m k θ r| ≤ 5 * A / s0 ∧
      ∃ d : ℝ, HasDerivAt (H_ray hm k ξ hcent T hT θ r) d s ∧
        |d - a_ray m k θ r| ≤ 34 * A / s0 ^ 2) ∧
    (∀ θ h x : ℝ,
      (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) *
        P.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0 →
      T ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)‖ →
      ∃ r ∈ Finset.range (2 * m), ∃ s ∈ Set.Ici s0,
        H_ray hm k ξ hcent T hT θ r s = h ∧ x_ray hm k ξ hcent T hT θ r s = x) ∧
    (∀ θ : ℝ, ∀ r : ℕ, ε_T < |a_ray m k θ r| →
      ∀ L : ℝ, T + 5 * A / s0 + 1 ≤ L →
      (∀ h : ℝ, ({s ∈ Set.Ici s0 | H_ray hm k ξ hcent T hT θ r s = h}).Finite ∧
        ({s ∈ Set.Ici s0 | H_ray hm k ξ hcent T hT θ r s = h}).ncard ≤ 1) ∧
      ∫⁻ h in Set.Ioo (-L) L,
        (({s ∈ Set.Ici s0 | H_ray hm k ξ hcent T hT θ r s = h}).ncard : ℝ≥0∞) ≤
        ENNReal.ofReal (L - s0 * |a_ray m k θ r| + 5 * A / s0)) := by
  intro P A s0 ε_T
  have hA1 : 1 ≤ A := one_le_remConst ξ
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hT_pos : 0 < T := by nlinarith
  have hs0_le_T : s0 ≤ T := by
    dsimp [s0]
    have : 0 ≤ 3 * A / T := by positivity
    linarith
  have hs0_ge : (7 / 8 : ℝ) * T ≤ s0 := by
    dsimp [s0]
    have h1 : 3 * A / T ≤ 3 * A / (128 * A) := by gcongr; dsimp [A] at *; nlinarith
    have hAne : A ≠ 0 := by positivity
    have h2 : 3 * A / (128 * A) = 3 / 128 := by field_simp [hAne]
    have h3 : (3 / 128 : ℝ) ≤ T / 8 := by nlinarith
    linarith
  have hs0_pos : 0 < s0 := by linarith
  have hs0_gt56 : 56 * A ≤ s0 := by dsimp [A] at *; nlinarith
  have hε_lt : ε_T < 1 / 4 := by
    dsimp [ε_T]
    have hs0_sq : (56 * A) ^ 2 ≤ s0 ^ 2 := by nlinarith
    have hA_sq : 1 ≤ A ^ 2 := by nlinarith
    rw [div_lt_div_iff₀ (sq_pos_of_pos hs0_pos) (by norm_num)]
    nlinarith
  obtain ⟨hzInv_right, hzInv_left, hzInv_deriv⟩ := zInv_props hm ξ hcent hT
  have hray_est : ∀ θ : ℝ, ∀ r : ℕ, ∀ s : ℝ, s0 ≤ s →
      |H_ray hm k ξ hcent T hT θ r s - s * a_ray m k θ r| ≤ 5 * A / s0 ∧
      ∃ d : ℝ, HasDerivAt (H_ray hm k ξ hcent T hT θ r) d s ∧
        |d - a_ray m k θ r| ≤ 34 * A / s0 ^ 2 := by
    intro θ r s hs
    have hs_pos : 0 < s := hs0_pos.trans_le hs
    let u : ℂ := Complex.exp (-((θ : ℂ) * Complex.I))
    let w₀ : ℂ := ω_ray m k θ r
    let ws : ℂ := (s : ℂ) * w₀
    have hw_norm : ‖ws‖ = s := by
      dsimp [ws, w₀]
      rw [norm_mul, norm_ω_ray, mul_one, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    have hws_s0 : s0 ≤ ‖ws‖ := hw_norm ▸ hs
    have hws_23 : (2 / 3 : ℝ) * T ≤ ‖ws‖ := by linarith
    obtain ⟨_, _, hdiff⟩ := hzInv_right ws hws_23
    have hH_sub : H_ray hm k ξ hcent T hT θ r s - s * a_ray m k θ r =
        (u * (zInvFun hm ξ hcent T hT ws - ws)).im := by
      unfold H_ray
      rw [mul_sub, Complex.sub_im, exp_neg_mul_ω_ray_im hm k θ r s]
    have hnorm_u : ‖u‖ = 1 := by
      dsimp [u]
      rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I (-θ)
    have hH_bd : |H_ray hm k ξ hcent T hT θ r s - s * a_ray m k θ r| ≤ 5 * A / s0 := by
      rw [hH_sub]
      calc |(u * (zInvFun hm ξ hcent T hT ws - ws)).im|
          ≤ ‖u * (zInvFun hm ξ hcent T hT ws - ws)‖ := Complex.abs_im_le_norm _
        _ = ‖u‖ * ‖zInvFun hm ξ hcent T hT ws - ws‖ := norm_mul _ _
        _ = ‖zInvFun hm ξ hcent T hT ws - ws‖ := by rw [hnorm_u, one_mul]
        _ ≤ (9 / 2 : ℝ) * A / ‖ws‖ := hdiff
        _ ≤ (9 / 2 : ℝ) * A / s0 := by gcongr
        _ ≤ 5 * A / s0 := by gcongr; norm_num
    obtain ⟨hinv, hder_diff⟩ := hzInv_deriv ws hws_s0
    let invF : ℂ := (1 + phiDerivFun ξ (zInvFun hm ξ hcent T hT ws))⁻¹
    let fw : ℝ → ℂ := fun t => (t : ℂ) * w₀
    have hfw : HasDerivAt fw w₀ s := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s := Complex.ofRealCLM.hasDerivAt
      simpa [fw, one_mul] using h1.mul_const w₀
    have hcomp1 : HasDerivAt (fun t : ℝ => zInvFun hm ξ hcent T hT (fw t)) (w₀ * invF) s := by
      have h1 := ((hinv.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp s hfw.hasFDerivAt).hasDerivAt
      refine h1.congr_deriv ?_
      simp [invF, smul_eq_mul, mul_comm]
    have hcomp2 : HasDerivAt (H_ray hm k ξ hcent T hT θ r) (u * (w₀ * invF)).im s := by
      have h1 := hcomp1.const_mul u
      have h2 := (Complex.imCLM.hasFDerivAt.comp s h1.hasFDerivAt).hasDerivAt
      exact h2.congr_deriv (by simp [smul_eq_mul])
    have hderiv_sub : (u * (w₀ * invF)).im - a_ray m k θ r = (u * w₀ * (invF - 1)).im := by
      have huw : (u * w₀).im = a_ray m k θ r := by
        simpa [one_mul] using exp_neg_mul_ω_ray_im hm k θ r 1
      rw [← huw, ← Complex.sub_im]
      congr 1; ring
    have hder_bd : |(u * (w₀ * invF)).im - a_ray m k θ r| ≤ 34 * A / s0 ^ 2 := by
      rw [hderiv_sub]
      calc |(u * w₀ * (invF - 1)).im|
          ≤ ‖u * w₀ * (invF - 1)‖ := Complex.abs_im_le_norm _
        _ = ‖u‖ * ‖w₀‖ * ‖invF - 1‖ := by rw [norm_mul, norm_mul]
        _ = ‖invF - 1‖ := by rw [hnorm_u, norm_ω_ray, one_mul, one_mul]
        _ ≤ 34 * A / ‖ws‖ ^ 2 := hder_diff
        _ ≤ 34 * A / s0 ^ 2 := by gcongr
    exact ⟨hH_bd, _, hcomp2, hder_bd⟩
  have hsurj : ∀ θ h x : ℝ,
      (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) *
        P.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0 →
      T ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)‖ →
      ∃ r ∈ Finset.range (2 * m), ∃ s ∈ Set.Ici s0,
        H_ray hm k ξ hcent T hT θ r s = h ∧ x_ray hm k ξ hcent T hT θ r s = x := by
    intro θ h x hx0 hzT
    let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)
    let w : ℂ := wMapFun ξ z
    let s : ℝ := ‖w‖
    have hzp := wMap_props hm ξ hcent (by dsimp [A] at *; nlinarith : 6 * (m : ℝ) * remConst ξ ≤ ‖z‖)
    have hw_pow : w ^ m = P.eval z := hzp.2.2.1
    have hphi_le : ‖w - z‖ ≤ 3 * A / T := by
      have heq : w - z = phiFun ξ z := by dsimp [w]; unfold wMapFun; ring
      rw [heq]
      exact hzp.2.2.2.2.1.trans (by gcongr)
    have hs_ge : s0 ≤ s := by
      dsimp [s, s0]
      have htri := norm_sub_norm_le z w
      rw [norm_sub_rev] at htri
      linarith
    have hs23 : (2 / 3 : ℝ) * T ≤ ‖w‖ := by linarith
    have hzInv_eq : zInvFun hm ξ hcent T hT w = z :=
      hzInv_left z (by linarith) hs23
    have hs_pos : 0 < s := hs0_pos.trans_le hs_ge
    have hm_pos : (0 : ℝ) < m := by linarith
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hw_polar : w = (s : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I w).symm
    have hpow_im : (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) * w ^ m).im = 0 := by
      rwa [hw_pow]
    have hw_pow_eq : Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) * w ^ m =
        ((s ^ m : ℝ) : ℂ) * Complex.exp ((((k : ℝ) * θ + (m : ℝ) * Complex.arg w : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [hw_polar, mul_pow, ← Complex.exp_nat_mul]
      rw [mul_left_comm, ← Complex.exp_add]
      push_cast; ring_nf
    rw [hw_pow_eq, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at hpow_im
    have hsin0 : Real.sin ((k : ℝ) * θ + (m : ℝ) * Complex.arg w) = 0 := by
      rcases mul_eq_zero.mp hpow_im with hsp | hsin
      · exact absurd hsp (pow_ne_zero m hs_pos.ne')
      · exact hsin
    obtain ⟨q, hq⟩ := Real.sin_eq_zero_iff.mp hsin0
    let twoM : ℤ := 2 * (m : ℤ)
    have htwoM_pos : (0 : ℤ) < twoM := by dsimp [twoM]; omega
    let b : ℤ := q / twoM
    let r0 : ℤ := q % twoM
    have hr0_nn : 0 ≤ r0 := Int.emod_nonneg q htwoM_pos.ne'
    have hr0_lt : r0 < twoM := Int.emod_lt_of_pos q htwoM_pos
    let r : ℕ := r0.toNat
    have hr_mem : r ∈ Finset.range (2 * m) := by
      rw [Finset.mem_range]; dsimp [r, twoM] at *; omega
    have hq_eq : (q : ℝ) = (twoM : ℝ) * (b : ℝ) + (r : ℝ) := by
      have hdiv : twoM * b + r0 = q := Int.mul_ediv_add_emod q twoM
      have hr_cast : (r : ℤ) = r0 := Int.toNat_of_nonneg hr0_nn
      exact_mod_cast (by linarith [hdiv, hr_cast] : q = twoM * b + (r : ℤ))
    have harg_eq : Complex.arg w = ((r : ℝ) * Real.pi - (k : ℝ) * θ) / (m : ℝ) + (b : ℝ) * (2 * Real.pi) := by
      have hm_eq : (m : ℝ) * Complex.arg w = (r : ℝ) * Real.pi - (k : ℝ) * θ + (b : ℝ) * (2 * (m : ℝ) * Real.pi) := by
        have h1 : (q : ℝ) * Real.pi = (twoM : ℝ) * (b : ℝ) * Real.pi + (r : ℝ) * Real.pi := by
          rw [hq_eq]; ring
        have h2 : (twoM : ℝ) = 2 * (m : ℝ) := by dsimp [twoM]; push_cast; ring
        rw [h2] at h1
        linarith
      field_simp [hm_ne]
      linarith
    have hw_ray_eq : w = (s : ℂ) * ω_ray m k θ r := by
      conv_lhs => rw [hw_polar]
      congr 1
      unfold ω_ray
      have hper : Complex.exp (((b : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) = 1 := by
        rw [show (((b : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I = (b : ℤ) * (2 * Real.pi * Complex.I) by
          push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
      have hsum_arg : (Complex.arg w : ℂ) * Complex.I =
          ((((r : ℝ) * Real.pi - (k : ℝ) * θ) / (m : ℝ) : ℝ) : ℂ) * Complex.I +
          (((b : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        rw [harg_eq]; push_cast; ring
      rw [hsum_arg, Complex.exp_add, hper, mul_one]
    have hrot : Complex.exp (-((θ : ℂ) * Complex.I)) * z = (x : ℂ) + (h : ℂ) * Complex.I := by
      dsimp [z]
      rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    refine ⟨r, hr_mem, s, hs_ge, ?_, ?_⟩
    · unfold H_ray; rw [← hw_ray_eq, hzInv_eq, hrot]; simp
    · unfold x_ray; rw [← hw_ray_eq, hzInv_eq, hrot]; simp
  refine ⟨⟨hs0_pos, hs0_ge, hs0_le_T, hε_lt⟩, fun _ _ => trivial, hray_est, hsurj, ?_⟩
  intro θ r ha_gt L hL
  have h5As0 : 0 ≤ 5 * A / s0 := by positivity
  have hL_pos : 0 < L := by linarith
  have hε_eq : 34 * A / s0 ^ 2 = ε_T / 2 := by dsimp [ε_T]; ring
  have hε_pos_rp : 0 < ε_T := by dsimp [ε_T]; positivity
  have hmono_or_anti : StrictMonoOn (H_ray hm k ξ hcent T hT θ r) (Set.Ici s0) ∨
      StrictAntiOn (H_ray hm k ξ hcent T hT θ r) (Set.Ici s0) := by
    have hcont : ContinuousOn (H_ray hm k ξ hcent T hT θ r) (Set.Ici s0) := fun s hs =>
      (hray_est θ r s hs).2.choose_spec.1.continuousAt.continuousWithinAt
    rcases lt_or_gt_of_ne (show a_ray m k θ r ≠ 0 from fun h0 => by rw [h0, abs_zero] at ha_gt; linarith [hε_pos_rp]) with hneg | hpos
    · right
      rw [abs_of_neg hneg] at ha_gt
      refine strictAntiOn_of_deriv_neg (convex_Ici s0) hcont fun s hs => ?_
      have hs_ge : s0 ≤ s := (interior_Ici.subset hs).le
      obtain ⟨d, hd_der, hd_bd⟩ := (hray_est θ r s hs_ge).2
      rw [hd_der.deriv]
      have h1 : d - a_ray m k θ r ≤ |d - a_ray m k θ r| := le_abs_self _
      have h2 : |d - a_ray m k θ r| ≤ ε_T / 2 := hd_bd.trans_eq hε_eq
      linarith
    · left
      rw [abs_of_pos hpos] at ha_gt
      refine strictMonoOn_of_deriv_pos (convex_Ici s0) hcont fun s hs => ?_
      have hs_ge : s0 ≤ s := (interior_Ici.subset hs).le
      obtain ⟨d, hd_der, hd_bd⟩ := (hray_est θ r s hs_ge).2
      rw [hd_der.deriv]
      have h1 : -(d - a_ray m k θ r) ≤ |d - a_ray m k θ r| := neg_le_abs _
      have h2 : |d - a_ray m k θ r| ≤ ε_T / 2 := hd_bd.trans_eq hε_eq
      linarith
  have hfib_sub : ∀ h : ℝ, {s ∈ Set.Ici s0 | H_ray hm k ξ hcent T hT θ r s = h}.Subsingleton := by
    intro h s₁ hs₁ s₂ hs₂
    rcases hmono_or_anti with hmono | hanti
    · exact hmono.injOn hs₁.1 hs₂.1 (hs₁.2.trans hs₂.2.symm)
    · exact hanti.injOn hs₁.1 hs₂.1 (hs₁.2.trans hs₂.2.symm)
  have hfib_card : ∀ h : ℝ, {s ∈ Set.Ici s0 | H_ray hm k ξ hcent T hT θ r s = h}.Finite ∧
      {s ∈ Set.Ici s0 | H_ray hm k ξ hcent T hT θ r s = h}.ncard ≤ 1 := fun h => by
    refine ⟨(hfib_sub h).finite, ?_⟩
    by_cases hne : ({s ∈ Set.Ici s0 | H_ray hm k ξ hcent T hT θ r s = h} : Set ℝ).Nonempty
    · obtain ⟨a, ha⟩ := hne
      rw [(hfib_sub h).eq_singleton_of_mem ha, Set.ncard_singleton]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
      norm_num
  refine ⟨hfib_card, ?_⟩
  let S_supp : Set ℝ :=
    if 0 < a_ray m k θ r then Set.Icc (s0 * |a_ray m k θ r| - 5 * A / s0) L
    else Set.Icc (-L) (-s0 * |a_ray m k θ r| + 5 * A / s0)
  have hsupp_meas : MeasurableSet S_supp := by
    dsimp [S_supp]; split_ifs <;> exact measurableSet_Icc
  have hsupp_pt : ∀ h ∈ Set.Ioo (-L) L,
      (({s ∈ Set.Ici s0 | H_ray hm k ξ hcent T hT θ r s = h}).ncard : ℝ≥0∞) ≤
        S_supp.indicator (fun _ => (1 : ℝ≥0∞)) h := by
    intro h hh
    by_cases hmem : h ∈ S_supp
    · rw [Set.indicator_of_mem hmem]
      exact_mod_cast (hfib_card h).2
    · rw [Set.indicator_of_notMem hmem]
      have hemp : {s ∈ Set.Ici s0 | H_ray hm k ξ hcent T hT θ r s = h} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro s ⟨hs_ge, hs_eq⟩
        apply hmem
        have hH := (hray_est θ r s hs_ge).1
        rw [hs_eq, abs_le] at hH
        dsimp [S_supp]
        split_ifs with ha_pos
        · rw [abs_of_pos ha_pos]
          have hsa : s0 * a_ray m k θ r ≤ s * a_ray m k θ r :=
            mul_le_mul_of_nonneg_right hs_ge ha_pos.le
          exact ⟨by linarith [hH.1], hh.2.le⟩
        · have ha_neg : a_ray m k θ r < 0 := by
            rcases lt_or_gt_of_ne (show a_ray m k θ r ≠ 0 from fun h0 => by rw [h0, abs_zero] at ha_gt; linarith [hε_pos_rp]) with h1 | h1
            · exact h1
            · exact absurd h1 ha_pos
          rw [abs_of_neg ha_neg]
          have hsa : s * a_ray m k θ r ≤ s0 * a_ray m k θ r :=
            mul_le_mul_of_nonpos_right hs_ge ha_neg.le
          exact ⟨hh.1.le, by linarith [hH.2]⟩
      rw [hemp, Set.ncard_empty, Nat.cast_zero]
  have hlen : volume S_supp ≤ ENNReal.ofReal (L - s0 * |a_ray m k θ r| + 5 * A / s0) := by
    dsimp [S_supp]
    split_ifs <;> rw [Real.volume_Icc]
    · exact ENNReal.ofReal_le_ofReal (by linarith)
    · exact ENNReal.ofReal_le_ofReal (by linarith)
  refine (setLIntegral_mono' measurableSet_Ioo hsupp_pt).trans ?_
  calc ∫⁻ h in Set.Ioo (-L) L, S_supp.indicator (fun _ => (1 : ℝ≥0∞)) h
      ≤ ∫⁻ h in Set.univ, S_supp.indicator (fun _ => (1 : ℝ≥0∞)) h := lintegral_mono_set (Set.subset_univ _)
    _ = ∫⁻ h, S_supp.indicator (fun _ => (1 : ℝ≥0∞)) h := setLIntegral_univ _
    _ = volume S_supp := by rw [lintegral_indicator hsupp_meas, setLIntegral_const, one_mul]
    _ ≤ ENNReal.ofReal (L - s0 * |a_ray m k θ r| + 5 * A / s0) := hlen

private noncomputable def GoodAngleSet {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (ξ : Fin m → ℂ)
    (T : ℝ) : Set ℝ :=
  let A := remConst ξ
  let s0 := T - 3 * A / T
  let ε_T := 68 * A / s0 ^ 2
  {θ ∈ Set.Ioo (0 : ℝ) Real.pi |
    Real.sin (((m + k : ℕ) : ℝ) * θ) ≠ 0 ∧ Real.sin ((k : ℝ) * θ) ≠ 0 ∧
    ∀ r ∈ Finset.range (2 * m), ε_T < |a_ray m k θ r|}

private lemma good_T_compl_integral_le {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) (ξ : Fin m → ℂ)
    {T : ℝ} (hT : 64 * (m : ℝ) * remConst ξ ≤ T) :
    let A := remConst ξ
    let s0 := T - 3 * A / T
    let ε_T := 68 * A / s0 ^ 2
    MeasurableSet (GoodAngleSet hm k ξ T) ∧
    volume (Set.Ioo (0 : ℝ) Real.pi \ GoodAngleSet hm k ξ T) ≤
      ENNReal.ofReal (16 * (m : ℝ) ^ 2 * ε_T) := by
  intro A s0 ε_T
  let n : ℕ := m + k
  have hA1 : 1 ≤ A := one_le_remConst ξ
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hn4 : 4 ≤ n := by dsimp [n]; omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hT_pos : 0 < T := by nlinarith
  have hs0_ge : (7 / 8 : ℝ) * T ≤ s0 := by
    dsimp [s0]
    have h1 : 3 * A / T ≤ 3 * A / (128 * A) := by gcongr; dsimp [A] at *; nlinarith
    have hAne : A ≠ 0 := by positivity
    have h2 : 3 * A / (128 * A) = 3 / 128 := by field_simp [hAne]
    have h3 : (3 / 128 : ℝ) ≤ T / 8 := by nlinarith
    linarith
  have hs0_pos : 0 < s0 := by linarith
  have hs0_gt56 : 56 * A ≤ s0 := by dsimp [A] at *; nlinarith
  have hε_nn : 0 ≤ ε_T := by dsimp [ε_T]; positivity
  have hε_lt : ε_T < 1 / 4 := by
    dsimp [ε_T]
    have hs0_sq : (56 * A) ^ 2 ≤ s0 ^ 2 := by nlinarith
    have hA_sq : 1 ≤ A ^ 2 := by nlinarith
    rw [div_lt_div_iff₀ (sq_pos_of_pos hs0_pos) (by norm_num)]
    nlinarith
  have hGood_meas : MeasurableSet (GoodAngleSet hm k ξ T) := by
    unfold GoodAngleSet
    have h1 : MeasurableSet {θ : ℝ | Real.sin (((m + k : ℕ) : ℝ) * θ) ≠ 0} :=
      (isClosed_singleton.preimage (by fun_prop : Continuous fun θ : ℝ => Real.sin (((m + k : ℕ) : ℝ) * θ))).isOpen_compl.measurableSet
    have h2 : MeasurableSet {θ : ℝ | Real.sin ((k : ℝ) * θ) ≠ 0} :=
      (isClosed_singleton.preimage (by fun_prop : Continuous fun θ : ℝ => Real.sin ((k : ℝ) * θ))).isOpen_compl.measurableSet
    have h3 : MeasurableSet {θ : ℝ | ∀ r ∈ Finset.range (2 * m), 68 * remConst ξ / (T - 3 * remConst ξ / T) ^ 2 < |a_ray m k θ r|} := by
      have heq : {θ : ℝ | ∀ r ∈ Finset.range (2 * m), 68 * remConst ξ / (T - 3 * remConst ξ / T) ^ 2 < |a_ray m k θ r|} =
          ⋂ r ∈ Finset.range (2 * m), {θ : ℝ | 68 * remConst ξ / (T - 3 * remConst ξ / T) ^ 2 < |a_ray m k θ r|} := by
        ext θ; simp
      rw [heq]
      refine MeasurableSet.biInter (Finset.countable_toSet _) fun r _ => ?_
      have hc : Continuous (fun θ : ℝ => |a_ray m k θ r|) := by unfold a_ray; fun_prop
      exact (isOpen_Ioi.preimage hc).measurableSet
    exact measurableSet_Ioo.inter (h1.inter (h2.inter h3))
  refine ⟨hGood_meas, ?_⟩
  let S_n : Set ℝ := {θ ∈ Set.Ioo (0 : ℝ) Real.pi | Real.sin ((n : ℝ) * θ) = 0}
  let S_k : Set ℝ := {θ ∈ Set.Ioo (0 : ℝ) Real.pi | Real.sin ((k : ℝ) * θ) = 0}
  have hSn_zero : volume S_n = 0 := by
    have hfin : S_n.Finite := by
      let f : ℤ → ℝ := fun q => (q : ℝ) * Real.pi / (n : ℝ)
      have hsub : S_n ⊆ f '' (Finset.Icc 0 (n : ℤ) : Set ℤ) := by
        intro θ ⟨hθ, hsin⟩
        obtain ⟨q, hq⟩ := Real.sin_eq_zero_iff.mp hsin
        have hq0 : (0 : ℤ) ≤ q := by
          have : (0 : ℝ) < (q : ℝ) * Real.pi := by rw [hq]; exact mul_pos hn_pos hθ.1
          exact_mod_cast (mul_pos_iff.mp this |>.elim (fun h => h.1.le) (fun h => absurd Real.pi_pos h.2.not_gt))
        have hqn : q ≤ (n : ℤ) := by
          have : (q : ℝ) * Real.pi < (n : ℝ) * Real.pi := by rw [hq]; exact mul_lt_mul_of_pos_left hθ.2 hn_pos
          have : (q : ℝ) < (n : ℝ) := lt_of_mul_lt_mul_right this Real.pi_pos.le
          exact_mod_cast this.le
        refine ⟨q, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hq0, hqn⟩), ?_⟩
        dsimp [f]; rw [hq]; field_simp [hn_pos.ne']
      exact ((Finset.Icc _ _).finite_toSet.image f).subset hsub
    exact hfin.measure_zero volume
  have hSk_zero : volume S_k = 0 := by
    have hfin : S_k.Finite := by
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      let f : ℤ → ℝ := fun q => (q : ℝ) * Real.pi / (k : ℝ)
      have hsub : S_k ⊆ f '' (Finset.Icc 0 (k : ℤ) : Set ℤ) := by
        intro θ ⟨hθ, hsin⟩
        obtain ⟨q, hq⟩ := Real.sin_eq_zero_iff.mp hsin
        have hq0 : (0 : ℤ) ≤ q := by
          have : (0 : ℝ) < (q : ℝ) * Real.pi := by rw [hq]; exact mul_pos hk_pos hθ.1
          exact_mod_cast (mul_pos_iff.mp this |>.elim (fun h => h.1.le) (fun h => absurd Real.pi_pos h.2.not_gt))
        have hqk : q ≤ (k : ℤ) := by
          have : (q : ℝ) * Real.pi < (k : ℝ) * Real.pi := by rw [hq]; exact mul_lt_mul_of_pos_left hθ.2 hk_pos
          have : (q : ℝ) < (k : ℝ) := lt_of_mul_lt_mul_right this Real.pi_pos.le
          exact_mod_cast this.le
        refine ⟨q, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hq0, hqk⟩), ?_⟩
        dsimp [f]; rw [hq]; field_simp [hk_pos.ne']
      exact ((Finset.Icc _ _).finite_toSet.image f).subset hsub
    exact hfin.measure_zero volume
  let QIdx : Finset ℤ := Finset.Icc (-(n : ℤ) - 1) 2
  let center : ℕ → ℤ → ℝ := fun r q => ((r : ℝ) - (q : ℝ) * (m : ℝ)) * Real.pi / (n : ℝ)
  let δ_w : ℝ := 2 * (m : ℝ) * ε_T / (n : ℝ)
  let BadI : ℕ → ℤ → Set ℝ := fun r q => Set.Icc (center r q - δ_w) (center r q + δ_w)
  have hcov : Set.Ioo (0 : ℝ) Real.pi \ GoodAngleSet hm k ξ T ⊆
      S_n ∪ S_k ∪ ⋃ r ∈ Finset.range (2 * m), ⋃ q ∈ QIdx, BadI r q := by
    intro θ ⟨hθ, hnGood⟩
    by_cases hsn : Real.sin ((n : ℝ) * θ) = 0
    · left; left; exact ⟨hθ, hsn⟩
    by_cases hsk : Real.sin ((k : ℝ) * θ) = 0
    · left; right; exact ⟨hθ, hsk⟩
    right
    have hnot_all : ¬ ∀ r ∈ Finset.range (2 * m), ε_T < |a_ray m k θ r| := by
      intro hall
      apply hnGood
      exact ⟨hθ, hsn, hsk, hall⟩
    push Not at hnot_all
    rcases hnot_all with ⟨r, hr_mem, hr_le⟩
    have hr_lt : r < 2 * m := Finset.mem_range.mp hr_mem
    let y : ℝ := ((r : ℝ) * Real.pi - (n : ℝ) * θ) / (m : ℝ)
    let q : ℤ := ⌊y / Real.pi + 1 / 2⌋
    have hq_mem : q ∈ QIdx := by
      rw [Finset.mem_Icc]
      have hy_lo : -((n : ℝ) * Real.pi) ≤ y := by
        dsimp [y]
        have hnum : -((n : ℝ) * Real.pi * (m : ℝ)) ≤ (r : ℝ) * Real.pi - (n : ℝ) * θ := by
          have : (n : ℝ) * θ ≤ (n : ℝ) * Real.pi := by nlinarith [hθ.2]
          have : (n : ℝ) * Real.pi ≤ (n : ℝ) * Real.pi * (m : ℝ) :=
            le_mul_of_one_le_right (mul_nonneg hn_pos.le Real.pi_pos.le) (by linarith)
          nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) r]
        exact (le_div_iff₀ hm_pos).mpr (by linarith)
      have hy_hi : y < 2 * Real.pi := by
        dsimp [y]
        rw [div_lt_iff₀ hm_pos]
        have hrR : (r : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hr_lt
        have hnθ : 0 < (n : ℝ) * θ := mul_pos hn_pos hθ.1
        nlinarith [Real.pi_pos]
      have hlo : (-(n : ℤ) - 1 : ℤ) ≤ q := by
        have h1 : (-(n : ℝ) : ℝ) < y / Real.pi + 1 / 2 := by
          have : -(n : ℝ) ≤ y / Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by linarith)
          linarith
        have hlt : (-(n : ℝ) - 1 : ℝ) < (q : ℝ) := by
          have := Int.lt_floor_add_one (y / Real.pi + 1 / 2)
          change y / Real.pi + 1 / 2 < (q : ℝ) + 1 at this
          linarith
        exact_mod_cast hlt.le
      have hhi : q ≤ 2 := by
        have h1 : y / Real.pi + 1 / 2 < 3 := by
          have : y / Real.pi < 2 := (div_lt_iff₀ Real.pi_pos).mpr hy_hi
          linarith
        have hle : (q : ℝ) < 3 := (Int.floor_le (y / Real.pi + 1 / 2)).trans_lt h1
        have hq_lt : q < 3 := by exact_mod_cast hle
        omega
      exact ⟨hlo, hhi⟩
    refine Set.mem_iUnion₂.mpr ⟨r, hr_mem, Set.mem_iUnion₂.mpr ⟨q, hq_mem, ?_⟩⟩
    have hdiff_bd : |y - (q : ℝ) * Real.pi| ≤ Real.pi / 2 := by
      have hfl := Int.floor_le (y / Real.pi + 1 / 2)
      have hlt := Int.lt_floor_add_one (y / Real.pi + 1 / 2)
      change (q : ℝ) ≤ y / Real.pi + 1 / 2 at hfl
      change y / Real.pi + 1 / 2 < (q : ℝ) + 1 at hlt
      rw [abs_le]
      constructor
      · have : ((q : ℝ) - 1 / 2) * Real.pi ≤ y := (le_div_iff₀ Real.pi_pos).mp (by linarith)
        linarith
      · have : y ≤ ((q : ℝ) + 1 / 2) * Real.pi := (div_le_iff₀ Real.pi_pos).mp (by linarith)
        linarith
    let d : ℝ := |y - (q : ℝ) * Real.pi|
    have hd_sin : Real.sin d ≤ ε_T := by
      have hsin_eq : Real.sin d = |Real.sin y| := by
        have h1 := congrArg abs (Real.sin_sub_int_mul_pi y q)
        rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul] at h1
        rcases le_or_gt 0 (y - (q : ℝ) * Real.pi) with hnn | hneg
        · rw [show d = y - (q : ℝ) * Real.pi from abs_of_nonneg hnn]
          rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn (by linarith [abs_le.mp hdiff_bd]))] at h1
          exact h1
        · rw [show d = -(y - (q : ℝ) * Real.pi) from abs_of_neg hneg]
          have hneg_pos : 0 ≤ -(y - (q : ℝ) * Real.pi) := by linarith
          have h1' : |Real.sin (-(y - (q : ℝ) * Real.pi))| = |Real.sin y| := by
            rwa [Real.sin_neg, abs_neg]
          rw [← abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hneg_pos (by linarith [abs_le.mp hdiff_bd]))]
          exact h1'
      rw [hsin_eq]
      exact hr_le
    have hd_pi6 : d ≤ Real.pi / 6 := by
      by_contra hgt
      rw [not_le] at hgt
      have hmono := Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [abs_nonneg (y - (q : ℝ) * Real.pi), Real.pi_pos], hdiff_bd⟩
        hgt
      rw [Real.sin_pi_div_six] at hmono
      linarith
    have hd_2eps : d ≤ 2 * ε_T := by
      rcases eq_or_lt_of_le (abs_nonneg (y - (q : ℝ) * Real.pi)) with hd0 | hd_pos
      · change 0 = d at hd0; rw [← hd0]; linarith
      · have hcub := Real.sin_gt_sub_cube hd_pos
        have hd_lt1 : d ≤ 1 := hd_pi6.trans (by linarith [Real.pi_lt_d4])
        have hsub_le : d ^ 2 / 6 ≤ 1 / 2 := by nlinarith [hd_pos.le]
        have hlow : d / 2 ≤ d - d ^ 3 / 6 := by
          have : d * (1 / 2) ≤ d * (1 - d ^ 2 / 6) := by gcongr; linarith
          linarith
        linarith
    have hy_id : y - (q : ℝ) * Real.pi = (n : ℝ) * (center r q - θ) / (m : ℝ) := by
      dsimp [y, center]
      field_simp [hm_pos.ne', hn_pos.ne']
      ring
    change |y - (q : ℝ) * Real.pi| ≤ 2 * ε_T at hd_2eps
    rw [hy_id, abs_div, abs_mul, abs_of_pos hn_pos, abs_of_pos hm_pos] at hd_2eps
    have hθ_bd : |θ - center r q| ≤ δ_w := by
      rw [abs_sub_comm]
      dsimp [δ_w]
      rw [le_div_iff₀ hn_pos]
      have := (div_le_iff₀ hm_pos).mp hd_2eps
      linarith
    rw [Set.mem_Icc]
    exact ⟨by linarith [(abs_le.mp hθ_bd).1], by linarith [(abs_le.mp hθ_bd).2]⟩
  calc volume (Set.Ioo (0 : ℝ) Real.pi \ GoodAngleSet hm k ξ T)
      ≤ volume (S_n ∪ S_k ∪ ⋃ r ∈ Finset.range (2 * m), ⋃ q ∈ QIdx, BadI r q) :=
        measure_mono hcov
    _ ≤ volume S_n + volume S_k + volume (⋃ r ∈ Finset.range (2 * m), ⋃ q ∈ QIdx, BadI r q) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ = volume (⋃ r ∈ Finset.range (2 * m), ⋃ q ∈ QIdx, BadI r q) := by
        rw [hSn_zero, hSk_zero, zero_add, zero_add]
    _ ≤ ∑ r ∈ Finset.range (2 * m), volume (⋃ q ∈ QIdx, BadI r q) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ r ∈ Finset.range (2 * m), ∑ q ∈ QIdx, volume (BadI r q) :=
        Finset.sum_le_sum fun _ _ => measure_biUnion_finset_le _ _
    _ = ∑ _r ∈ Finset.range (2 * m), ∑ _q ∈ QIdx, ENNReal.ofReal (2 * δ_w) := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => ?_
        dsimp [BadI]; rw [Real.volume_Icc]; congr 1; ring
    _ = ENNReal.ofReal ((((2 * m : ℕ) : ℝ) * (QIdx.card : ℝ)) * (2 * δ_w)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [Finset.card_range, ← ENNReal.ofReal_natCast QIdx.card, ← ENNReal.ofReal_natCast (2 * m),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (16 * (m : ℝ) ^ 2 * ε_T) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hQcard : QIdx.card = n + 4 := by
          dsimp [QIdx]
          rw [Int.card_Icc]
          omega
        rw [hQcard]
        have hn_ratio : ((n + 4 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
          exact_mod_cast (by omega : n + 4 ≤ 2 * n)
        have hδ_nn : 0 ≤ 2 * δ_w := by dsimp [δ_w]; positivity
        calc (((2 * m : ℕ) : ℝ) * ((n + 4 : ℕ) : ℝ)) * (2 * δ_w)
            ≤ (2 * (m : ℝ) * (2 * (n : ℝ))) * (2 * δ_w) := by
              have h2m : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
              rw [h2m]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn_ratio (by positivity)) hδ_nn
          _ = 16 * (m : ℝ) ^ 2 * ε_T := by dsimp [δ_w]; field_simp [hn_pos.ne']; ring

private lemma ncard_finset_biUnion_le {α ι : Type*} [DecidableEq ι] (s : Finset ι) (F : ι → Set α)
    (hF : ∀ i ∈ s, (F i).Finite) :
    (⋃ i ∈ s, F i).ncard ≤ ∑ i ∈ s, (F i).ncard := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha : (F a).Finite := hF a (Finset.mem_insert_self a s)
    have hs : (⋃ i ∈ s, F i).Finite := s.finite_toSet.biUnion fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have heq : (⋃ i ∈ insert a s, F i) = F a ∪ ⋃ i ∈ s, F i := by ext x; simp
    rw [heq, Finset.sum_insert has]
    exact (Set.ncard_union_le _ _).trans (add_le_add le_rfl (ih fun i hi => hF i (Finset.mem_insert_of_mem hi)))

lemma sampling_area_lower_bound {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) (ξ : Fin m → ℂ)
    (hcent : (∏ j : Fin m, (X - Polynomial.C (ξ j))).coeff (m - 1) = 0)
    (hslice_int : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      Integrable (fun h : ℝ => (m : ℝ) -
        (({x : ℝ | (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) *
          (∏ j : Fin m, (X - Polynomial.C (ξ j))).eval
            (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)))
    (houter_int : IntegrableOn (fun θ : ℝ => ∫ h : ℝ, ((m : ℝ) -
        (({x : ℝ | (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) *
          (∏ j : Fin m, (X - Polynomial.C (ξ j))).eval
            (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)))
      (Set.Ioo (0 : ℝ) Real.pi))
    (hslice_card : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, Real.sin (((m + k : ℕ) : ℝ) * θ) ≠ 0 →
      ∀ h : ℝ,
        ({x : ℝ | (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) *
          (∏ j : Fin m, (X - Polynomial.C (ξ j))).eval
            (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).Finite ∧
        ({x : ℝ | (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) *
          (∏ j : Fin m, (X - Polynomial.C (ξ j))).eval
            (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard ≤ m)
    (hslice_supp : ∃ H_P : ℝ, ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, Real.sin (((m + k : ℕ) : ℝ) * θ) ≠ 0 →
      ∀ h : ℝ, H_P ≤ |h| →
        ({x : ℝ | (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) *
          (∏ j : Fin m, (X - Polynomial.C (ξ j))).eval
            (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard = m)
    (hV_int_lt_top : ∀ T : ℝ, 0 < T →
      (∫⁻ z in ball (0 : ℂ) T, ENNReal.ofReal (‖logDerivVec ξ z‖ *
        PkKernelSec3 k ((k : ℝ) * Complex.arg (logDerivVec ξ z) -
          Complex.arg ((∏ j : Fin m, (X - Polynomial.C (ξ j))).eval z)))) < ⊤) :
    ∃ C_err : ℝ, 0 ≤ C_err ∧
      ∀ T : ℝ, 64 * (m : ℝ) * remConst ξ ≤ T →
        2 * (m : ℝ) * T -
          (1 / 2 : ℝ) * ∫ z in ball (0 : ℂ) T,
            ‖logDerivVec ξ z‖ *
              PkKernelSec3 k ((k : ℝ) * Complex.arg (logDerivVec ξ z) -
                Complex.arg ((∏ j : Fin m, (X - Polynomial.C (ξ j))).eval z)) ≤
          (1 / 2 : ℝ) * (∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((m : ℝ) -
            (({x : ℝ | (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) *
              (∏ j : Fin m, (X - Polynomial.C (ξ j))).eval
                (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) +
            C_err / T := by
  let P : ℂ[X] := ∏ j : Fin m, (X - Polynomial.C (ξ j))
  let A : ℝ := remConst ξ
  let V : ℂ → ℂ := logDerivVec ξ
  let fInt : ℂ → ℝ := fun z =>
    ‖V z‖ * PkKernelSec3 k ((k : ℝ) * Complex.arg (V z) - Complex.arg (P.eval z))
  let N : ℝ → ℝ → ℕ := fun θ h =>
    ({x : ℝ | (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) *
      P.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard
  let C_err : ℝ := (6 * Real.pi * (m : ℝ) + 1600 * (m : ℝ) ^ 3 + 6 * (m : ℝ)) * A
  have hA1 : 1 ≤ A := one_le_remConst ξ
  have hA_pos : 0 < A := by linarith
  have hA_nn : 0 ≤ A := hA_pos.le
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨C_err, by dsimp [C_err]; positivity, fun T hT => ?_⟩
  let s0 : ℝ := T - 3 * A / T
  let ε_T : ℝ := 68 * A / s0 ^ 2
  obtain ⟨H_P, hH_P⟩ := hslice_supp
  obtain ⟨⟨hs0_pos, hs0_ge, hs0_le_T, hε_lt⟩, _, _, hsurj, hray_mono⟩ :=
    ray_height_props hm hk ξ hcent hT
  have hT_pos : 0 < T := by nlinarith
  have hε_pos : 0 < ε_T := by dsimp [ε_T]; positivity
  obtain ⟨hGood_meas, hBad_vol⟩ := good_T_compl_integral_le hm hk ξ hT
  let Good : Set ℝ := GoodAngleSet hm k ξ T
  have hGood_sub : Good ⊆ Set.Ioo (0 : ℝ) Real.pi := fun _ h => h.1
  let L : ℝ := max (2 * T) (max (T + 5 * A / s0 + 1) (max (H_P + 1) 1))
  have hL_2T : 2 * T ≤ L := le_max_left _ _
  have hL_ray : T + 5 * A / s0 + 1 ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
  have hL_HP : H_P ≤ L := by
    have h1 : H_P + 1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
    linarith
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_2T
  obtain ⟨D, I_in, hI_meas, _, hSard_zero, hI_pt, hI_bd⟩ := interior_area_bound hm hk ξ hT_pos
  let NullSet : Set ℂ := ⋃ j ∈ Finset.Icc (0 : ℤ) k,
    phiMap k ξ j '' {z ∈ (ball (0 : ℂ) T ∩ evalProd ξ ⁻¹' Complex.slitPlane) |
      (dphiLin k (logDerivVec ξ z) (thetaBranch k ξ j z) z).det = 0}
  have hNull_zero : volume NullSet = 0 := hSard_zero
  let NullMeas : Set ℂ := toMeasurable volume NullSet
  have hNullMeas_m : MeasurableSet NullMeas := measurableSet_toMeasurable volume NullSet
  have hNullMeas_sub : NullSet ⊆ NullMeas := subset_toMeasurable volume NullSet
  have hNullMeas_zero : volume NullMeas = 0 := by rw [measure_toMeasurable, hNull_zero]
  have hf_meas : Measurable fInt := by dsimp [fInt, V, PkKernelSec3, P]; unfold logDerivVec; fun_prop
  have hf_nn : ∀ z : ℂ, 0 ≤ fInt z := fun z => by
    dsimp [fInt, PkKernelSec3]
    exact mul_nonneg (norm_nonneg _) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have hf_lt_top : (∫⁻ z in ball (0 : ℂ) T, ENNReal.ofReal (fInt z)) < ⊤ := hV_int_lt_top T hT_pos
  have hf_intOn : IntegrableOn fInt (ball (0 : ℂ) T) := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    simpa [HasFiniteIntegral, Real.enorm_eq_ofReal_abs, abs_of_nonneg (hf_nn _)] using hf_lt_top
  have hf_lint : ENNReal.ofReal (∫ z in ball (0 : ℂ) T, fInt z) =
      ∫⁻ z in ball (0 : ℂ) T, ENNReal.ofReal (fInt z) :=
    ofReal_integral_eq_lintegral_ofReal hf_intOn (ae_of_all _ fun z => hf_nn z)
  let NullCritInd : ℝ → ℝ → ℝ≥0∞ := fun θ h =>
    NullMeas.indicator (fun _ => (m : ℝ≥0∞)) ((θ : ℂ) + (h : ℂ) * Complex.I)
  let N_in_set : ℝ → ℝ → Set ℝ := fun θ h =>
    {x : ℝ | (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) *
        P.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0 ∧
      ‖Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)‖ < T}
  let N_out_set : ℝ → ℝ → Set ℝ := fun θ h =>
    {x : ℝ | (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) *
        P.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0 ∧
      T ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)‖}
  have hθ_slice : ∀ θ ∈ Good,
      (∫⁻ h in Set.Ioo (-L) L, (N θ h : ℝ≥0∞)) +
        ENNReal.ofReal (s0 * ∑ r ∈ Finset.range (2 * m), |a_ray m k θ r|) ≤
      (∫⁻ h in Set.Ioo (-2 * T) (2 * T), I_in ((θ : ℂ) + (h : ℂ) * Complex.I)) +
        (∫⁻ h in Set.Ioo (-2 * T) (2 * T), NullCritInd θ h) +
        ENNReal.ofReal (2 * (m : ℝ) * L + 10 * (m : ℝ) * A / s0) := by
    intro θ hθ
    have hθ_Ioo : θ ∈ Set.Ioo (0 : ℝ) Real.pi := hθ.1
    have hsin_n : Real.sin (((m + k : ℕ) : ℝ) * θ) ≠ 0 := hθ.2.1
    have hsin_k : Real.sin ((k : ℝ) * θ) ≠ 0 := hθ.2.2.1
    have ha_gt : ∀ r ∈ Finset.range (2 * m), ε_T < |a_ray m k θ r| := hθ.2.2.2
    let badFin : Set ℝ := Set.range (fun i : Fin m => (Complex.exp (-((θ : ℂ) * Complex.I)) * ξ i).im)
    have hbadFin_zero : volume badFin = 0 := (Set.finite_range _).measure_zero volume
    let S_supp : ℕ → Set ℝ := fun r =>
      if 0 < a_ray m k θ r then Set.Icc (s0 * |a_ray m k θ r| - 5 * A / s0) L
      else Set.Icc (-L) (-s0 * |a_ray m k θ r| + 5 * A / s0)
    have hS_meas : ∀ r : ℕ, MeasurableSet (S_supp r) := fun r => by
      dsimp [S_supp]; split_ifs <;> exact measurableSet_Icc
    have hpt_h : ∀ h ∈ Set.Ioo (-L) L \ badFin,
        (N θ h : ℝ≥0∞) ≤
          (Set.Ioo (-2 * T) (2 * T)).indicator (fun t => I_in ((θ : ℂ) + (t : ℂ) * Complex.I) + NullCritInd θ t) h +
          ∑ r ∈ Finset.range (2 * m), (S_supp r).indicator (fun _ => (1 : ℝ≥0∞)) h := by
      intro h ⟨hh_L, hh_fin⟩
      have hfin_all := (hslice_card θ hθ_Ioo hsin_n h).1
      have hsub_u : {x : ℝ | (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) *
          P.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0} ⊆
          N_in_set θ h ∪ N_out_set θ h := fun x hx => by
        rcases lt_or_ge ‖Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)‖ T with hlt | hge
        · left; exact ⟨hx, hlt⟩
        · right; exact ⟨hx, hge⟩
      have hfin_in : (N_in_set θ h).Finite := hfin_all.subset fun _ hx => hx.1
      have hfin_out : (N_out_set θ h).Finite := hfin_all.subset fun _ hx => hx.1
      have hnc_split : N θ h ≤ (N_in_set θ h).ncard + (N_out_set θ h).ncard :=
        (Set.ncard_le_ncard hsub_u (hfin_in.union hfin_out)).trans (Set.ncard_union_le _ _)
      have hin_le : ((N_in_set θ h).ncard : ℝ≥0∞) ≤
          (Set.Ioo (-2 * T) (2 * T)).indicator
            (fun t => I_in ((θ : ℂ) + (t : ℂ) * Complex.I) + NullCritInd θ t) h := by
        by_cases hh2T : h ∈ Set.Ioo (-2 * T) (2 * T)
        · rw [Set.indicator_of_mem hh2T]
          let w : ℂ := (θ : ℂ) + (h : ℂ) * Complex.I
          have hw_re : w.re = θ := by simp [w]
          have hw_im : w.im = h := by simp [w]
          have hw_lines : ∀ i : Fin m, w.im ≠ (Complex.exp (-((w.re : ℂ) * Complex.I)) * ξ i).im := by
            intro i heq; apply hh_fin; exact ⟨i, by rw [← hw_re, ← hw_im, heq]⟩
          by_cases hw_sard : w ∈ NullSet
          · have hle_m : (N_in_set θ h).ncard ≤ m :=
              (Set.ncard_le_ncard (fun _ hx => hx.1) hfin_all).trans (hslice_card θ hθ_Ioo hsin_n h).2
            have hNC : NullCritInd θ h = (m : ℝ≥0∞) := by
              dsimp [NullCritInd]; rw [Set.indicator_of_mem (hNullMeas_sub hw_sard)]
            rw [hNC]
            exact le_add_left (by exact_mod_cast hle_m)
          · have hI := hI_pt w (by rwa [hw_re]) (by rwa [hw_re]) hw_lines hw_sard
            exact le_trans (by simpa [w, hw_re, hw_im, N_in_set] using hI) le_self_add
        · rw [Set.indicator_of_notMem hh2T]
          have hemp : N_in_set θ h = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            intro x ⟨_, hlt⟩
            have hnorm_ge : ‖Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I)‖ ≥ |h| := by
              rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
              simpa using Complex.abs_im_le_norm ((x : ℂ) + (h : ℂ) * Complex.I)
            have hh_abs : 2 * T ≤ |h| := by
              rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hh2T
              rcases hh2T with hlo | hhi
              · rw [abs_of_nonpos (by linarith)]; linarith
              · rw [abs_of_nonneg (by linarith)]; exact hhi
            linarith
          simp [hemp]
      have hout_sub : N_out_set θ h ⊆ ⋃ r ∈ Finset.range (2 * m),
          (x_ray hm k ξ hcent T hT θ r) '' {s ∈ Set.Ici s0 | H_ray hm k ξ hcent T hT θ r s = h} := by
        intro x ⟨hx0, hxT⟩
        rcases hsurj θ h x hx0 hxT with ⟨r, hr_mem, s, hs_mem, hH, hx_eq⟩
        exact Set.mem_iUnion₂.mpr ⟨r, hr_mem, s, ⟨hs_mem, hH⟩, hx_eq⟩
      have hfib_ind : ∀ r ∈ Finset.range (2 * m),
          (({s ∈ Set.Ici s0 | H_ray hm k ξ hcent T hT θ r s = h}).ncard : ℝ≥0∞) ≤
            (S_supp r).indicator (fun _ => (1 : ℝ≥0∞)) h := by
        intro r hr
        by_cases hmem : h ∈ S_supp r
        · rw [Set.indicator_of_mem hmem]
          exact_mod_cast ((hray_mono θ r (ha_gt r hr) L hL_ray).1 h).2
        · rw [Set.indicator_of_notMem hmem]
          have hemp : {s ∈ Set.Ici s0 | H_ray hm k ξ hcent T hT θ r s = h} = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            rintro s ⟨hs_ge, hs_eq⟩
            apply hmem
            have hH := ((ray_height_props hm hk ξ hcent hT).2.2.1 θ r s hs_ge).1
            rw [hs_eq, abs_le] at hH
            dsimp [S_supp]
            split_ifs with ha_pos
            · rw [abs_of_pos ha_pos]
              have hsa : s0 * a_ray m k θ r ≤ s * a_ray m k θ r :=
                mul_le_mul_of_nonneg_right hs_ge ha_pos.le
              exact ⟨by linarith [hH.1], hh_L.2.le⟩
            · have ha_neg : a_ray m k θ r < 0 := by
                rcases lt_or_gt_of_ne (show a_ray m k θ r ≠ 0 from fun h0 => by
                    have := ha_gt r hr; rw [h0, abs_zero] at this; linarith [hε_pos]) with h1 | h1
                · exact h1
                · exact absurd h1 ha_pos
              rw [abs_of_neg ha_neg]
              have hsa : s * a_ray m k θ r ≤ s0 * a_ray m k θ r :=
                mul_le_mul_of_nonpos_right hs_ge ha_neg.le
              exact ⟨hh_L.1.le, by linarith [hH.2]⟩
          rw [hemp, Set.ncard_empty, Nat.cast_zero]
      have hout_le : ((N_out_set θ h).ncard : ℝ≥0∞) ≤
          ∑ r ∈ Finset.range (2 * m), (S_supp r).indicator (fun _ => (1 : ℝ≥0∞)) h := by
        have hfin_uni : (⋃ r ∈ Finset.range (2 * m),
            (x_ray hm k ξ hcent T hT θ r) '' {s ∈ Set.Ici s0 | H_ray hm k ξ hcent T hT θ r s = h}).Finite :=
          (Finset.range (2 * m)).finite_toSet.biUnion fun r hr =>
            ((hray_mono θ r (ha_gt r hr) L hL_ray).1 h).1.image _
        have hnc : (N_out_set θ h).ncard ≤ ∑ r ∈ Finset.range (2 * m),
            ({s ∈ Set.Ici s0 | H_ray hm k ξ hcent T hT θ r s = h}).ncard :=
          calc (N_out_set θ h).ncard
              ≤ (⋃ r ∈ Finset.range (2 * m),
                  (x_ray hm k ξ hcent T hT θ r) '' {s ∈ Set.Ici s0 | H_ray hm k ξ hcent T hT θ r s = h}).ncard :=
                Set.ncard_le_ncard hout_sub hfin_uni
            _ ≤ ∑ r ∈ Finset.range (2 * m),
                  ((x_ray hm k ξ hcent T hT θ r) '' {s ∈ Set.Ici s0 | H_ray hm k ξ hcent T hT θ r s = h}).ncard :=
                ncard_finset_biUnion_le _ _ fun r hr => ((hray_mono θ r (ha_gt r hr) L hL_ray).1 h).1.image _
            _ ≤ ∑ r ∈ Finset.range (2 * m),
                  ({s ∈ Set.Ici s0 | H_ray hm k ξ hcent T hT θ r s = h}).ncard :=
                Finset.sum_le_sum fun r hr => by
                  haveI : Finite {s ∈ Set.Ici s0 | H_ray hm k ξ hcent T hT θ r s = h} :=
                    ((hray_mono θ r (ha_gt r hr) L hL_ray).1 h).1
                  exact Set.ncard_image_le
        refine (Nat.cast_le.mpr hnc).trans ?_
        rw [Nat.cast_sum]
        exact Finset.sum_le_sum fun r hr => hfib_ind r hr
      calc (N θ h : ℝ≥0∞)
          ≤ ((N_in_set θ h).ncard : ℝ≥0∞) + ((N_out_set θ h).ncard : ℝ≥0∞) := by
            exact_mod_cast hnc_split
        _ ≤ _ := add_le_add hin_le hout_le
    have hcongr_L : volume.restrict (Set.Ioo (-L) L \ badFin) = volume.restrict (Set.Ioo (-L) L) := by
      refine Measure.restrict_congr_set ?_
      rw [ae_eq_set]
      exact ⟨by rw [Set.diff_eq_empty.mpr Set.diff_subset, measure_empty], measure_mono_null (fun _ hx => Classical.byContradiction fun hnb => hx.2 ⟨hx.1, hnb⟩) hbadFin_zero⟩
    have hm_ind_in : Measurable (fun h : ℝ =>
        (Set.Ioo (-2 * T) (2 * T)).indicator
          (fun t => I_in ((θ : ℂ) + (t : ℂ) * Complex.I) + NullCritInd θ t) h) := by
      refine Measurable.indicator ?_ measurableSet_Ioo
      refine (hI_meas.comp (by fun_prop)).add ?_
      dsimp [NullCritInd]
      exact (measurable_const.indicator hNullMeas_m).comp (by fun_prop)
    have hint_in_le : ∫⁻ h in Set.Ioo (-L) L, (Set.Ioo (-2 * T) (2 * T)).indicator
          (fun t => I_in ((θ : ℂ) + (t : ℂ) * Complex.I) + NullCritInd θ t) h ≤
        (∫⁻ h in Set.Ioo (-2 * T) (2 * T), I_in ((θ : ℂ) + (h : ℂ) * Complex.I)) +
          ∫⁻ h in Set.Ioo (-2 * T) (2 * T), NullCritInd θ h := by
      have hm_rot : Measurable (fun t : ℝ => I_in ((θ : ℂ) + (t : ℂ) * Complex.I)) :=
        hI_meas.comp (by fun_prop : Continuous fun t : ℝ => (θ : ℂ) + (t : ℂ) * Complex.I).measurable
      calc ∫⁻ h in Set.Ioo (-L) L, (Set.Ioo (-2 * T) (2 * T)).indicator
            (fun t => I_in ((θ : ℂ) + (t : ℂ) * Complex.I) + NullCritInd θ t) h
          ≤ ∫⁻ h in Set.univ, (Set.Ioo (-2 * T) (2 * T)).indicator
              (fun t => I_in ((θ : ℂ) + (t : ℂ) * Complex.I) + NullCritInd θ t) h :=
            lintegral_mono_set (Set.subset_univ _)
        _ = ∫⁻ h, (Set.Ioo (-2 * T) (2 * T)).indicator
              (fun t => I_in ((θ : ℂ) + (t : ℂ) * Complex.I) + NullCritInd θ t) h :=
            setLIntegral_univ _
        _ = ∫⁻ h in Set.Ioo (-2 * T) (2 * T),
              (I_in ((θ : ℂ) + (h : ℂ) * Complex.I) + NullCritInd θ h) :=
            lintegral_indicator measurableSet_Ioo _
        _ = (∫⁻ h in Set.Ioo (-2 * T) (2 * T), I_in ((θ : ℂ) + (h : ℂ) * Complex.I)) +
              ∫⁻ h in Set.Ioo (-2 * T) (2 * T), NullCritInd θ h := by
            exact lintegral_add_left hm_rot _
    have hint_S_le : ∀ r ∈ Finset.range (2 * m),
        ∫⁻ h in Set.Ioo (-L) L, (S_supp r).indicator (fun _ => (1 : ℝ≥0∞)) h ≤
          ENNReal.ofReal (L - s0 * |a_ray m k θ r| + 5 * A / s0) := by
      intro r _
      calc ∫⁻ h in Set.Ioo (-L) L, (S_supp r).indicator (fun _ => (1 : ℝ≥0∞)) h
          ≤ ∫⁻ h in Set.univ, (S_supp r).indicator (fun _ => (1 : ℝ≥0∞)) h :=
            lintegral_mono_set (Set.subset_univ _)
        _ = ∫⁻ h, (S_supp r).indicator (fun _ => (1 : ℝ≥0∞)) h := setLIntegral_univ _
        _ = volume (S_supp r) := by rw [lintegral_indicator (hS_meas r), setLIntegral_const, one_mul]
        _ ≤ ENNReal.ofReal (L - s0 * |a_ray m k θ r| + 5 * A / s0) := by
            dsimp [S_supp]
            split_ifs <;> rw [Real.volume_Icc] <;> exact ENNReal.ofReal_le_ofReal (by linarith)
    have hint_L : ∫⁻ h in Set.Ioo (-L) L, (N θ h : ℝ≥0∞) ≤
        (∫⁻ h in Set.Ioo (-2 * T) (2 * T), I_in ((θ : ℂ) + (h : ℂ) * Complex.I)) +
          (∫⁻ h in Set.Ioo (-2 * T) (2 * T), NullCritInd θ h) +
          ∑ r ∈ Finset.range (2 * m), ENNReal.ofReal (L - s0 * |a_ray m k θ r| + 5 * A / s0) := by
      have h1 : ∫⁻ h in Set.Ioo (-L) L, (N θ h : ℝ≥0∞) ≤
          ∫⁻ h in Set.Ioo (-L) L,
            ((Set.Ioo (-2 * T) (2 * T)).indicator
              (fun t => I_in ((θ : ℂ) + (t : ℂ) * Complex.I) + NullCritInd θ t) h +
            ∑ r ∈ Finset.range (2 * m), (S_supp r).indicator (fun _ => (1 : ℝ≥0∞)) h) := by
        rw [← hcongr_L]
        refine (setLIntegral_mono' (measurableSet_Ioo.diff (Set.finite_range _).measurableSet) hpt_h).trans ?_
        rw [hcongr_L]
      refine h1.trans ?_
      rw [lintegral_add_left hm_ind_in,
        lintegral_finsetSum _ (fun r _ => measurable_const.indicator (hS_meas r))]
      exact add_le_add hint_in_le (Finset.sum_le_sum hint_S_le)
    have hsum_id : (∑ r ∈ Finset.range (2 * m), ENNReal.ofReal (L - s0 * |a_ray m k θ r| + 5 * A / s0)) +
        ENNReal.ofReal (s0 * ∑ r ∈ Finset.range (2 * m), |a_ray m k θ r|) =
        ENNReal.ofReal (2 * (m : ℝ) * L + 10 * (m : ℝ) * A / s0) := by
      have hterm_nn : ∀ r ∈ Finset.range (2 * m), 0 ≤ L - s0 * |a_ray m k θ r| + 5 * A / s0 := by
        intro r _; have := Real.abs_sin_le_one (((r : ℝ) * Real.pi - ((m + k : ℕ) : ℝ) * θ) / (m : ℝ))
        change |a_ray m k θ r| ≤ 1 at this
        have : s0 * |a_ray m k θ r| ≤ s0 * 1 := mul_le_mul_of_nonneg_left this hs0_pos.le
        have h5A_nn : 0 ≤ 5 * A / s0 := by positivity
        linarith [hs0_le_T, hL_2T, hT_pos, h5A_nn]
      rw [← ENNReal.ofReal_sum_of_nonneg hterm_nn, ← ENNReal.ofReal_add
        (Finset.sum_nonneg hterm_nn) (mul_nonneg hs0_pos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _))]
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      calc ∑ r ∈ Finset.range (2 * m), (L - s0 * |a_ray m k θ r| + 5 * A / s0 + s0 * |a_ray m k θ r|)
          = ∑ _r ∈ Finset.range (2 * m), (L + 5 * A / s0) := by
            refine Finset.sum_congr rfl fun r _ => ?_; ring
        _ = ((2 * m : ℕ) : ℝ) * (L + 5 * A / s0) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = 2 * (m : ℝ) * L + 10 * (m : ℝ) * A / s0 := by push_cast; ring
    calc (∫⁻ h in Set.Ioo (-L) L, (N θ h : ℝ≥0∞)) +
          ENNReal.ofReal (s0 * ∑ r ∈ Finset.range (2 * m), |a_ray m k θ r|)
        ≤ ((∫⁻ h in Set.Ioo (-2 * T) (2 * T), I_in ((θ : ℂ) + (h : ℂ) * Complex.I)) +
            (∫⁻ h in Set.Ioo (-2 * T) (2 * T), NullCritInd θ h) +
            ∑ r ∈ Finset.range (2 * m), ENNReal.ofReal (L - s0 * |a_ray m k θ r| + 5 * A / s0)) +
            ENNReal.ofReal (s0 * ∑ r ∈ Finset.range (2 * m), |a_ray m k θ r|) :=
          add_le_add hint_L le_rfl
      _ = (∫⁻ h in Set.Ioo (-2 * T) (2 * T), I_in ((θ : ℂ) + (h : ℂ) * Complex.I)) +
            (∫⁻ h in Set.Ioo (-2 * T) (2 * T), NullCritInd θ h) +
            ((∑ r ∈ Finset.range (2 * m), ENNReal.ofReal (L - s0 * |a_ray m k θ r| + 5 * A / s0)) +
              ENNReal.ofReal (s0 * ∑ r ∈ Finset.range (2 * m), |a_ray m k θ r|)) := by ring
      _ = (∫⁻ h in Set.Ioo (-2 * T) (2 * T), I_in ((θ : ℂ) + (h : ℂ) * Complex.I)) +
            (∫⁻ h in Set.Ioo (-2 * T) (2 * T), NullCritInd θ h) +
            ENNReal.ofReal (2 * (m : ℝ) * L + 10 * (m : ℝ) * A / s0) := by rw [hsum_id]
  let defFun : ℝ → ℝ → ℝ := fun θ h => (m : ℝ) - (N θ h : ℝ)
  have hθ_int_good : ∀ᵐ θ ∂(volume.restrict Good), Integrable (defFun θ) :=
    ae_restrict_of_ae_restrict_of_subset hGood_sub hslice_int
  have hGood_pt_ae : ∀ᵐ θ ∂(volume.restrict Good),
      ENNReal.ofReal (s0 * ∑ r ∈ Finset.range (2 * m), |a_ray m k θ r|) ≤
        ENNReal.ofReal (∫ h : ℝ, defFun θ h) +
        (∫⁻ h in Set.Ioo (-2 * T) (2 * T), I_in ((θ : ℂ) + (h : ℂ) * Complex.I)) +
        (∫⁻ h in Set.Ioo (-2 * T) (2 * T), NullCritInd θ h) +
        ENNReal.ofReal (10 * (m : ℝ) * A / s0) := by
    rw [ae_restrict_iff' hGood_meas]
    filter_upwards [ae_restrict_iff' hGood_meas |>.mp hθ_int_good] with θ hθ_imp
    intro hθ
    have hθ_int : Integrable (defFun θ) := hθ_imp hθ
    have hdef_nn : ∀ h : ℝ, 0 ≤ defFun θ h := fun h => by
      dsimp [defFun]; exact sub_nonneg.mpr (by exact_mod_cast (hslice_card θ hθ.1 hθ.2.1 h).2)
    have hdef_lint : ∫⁻ h in Set.Ioo (-L) L, ENNReal.ofReal (defFun θ h) ≤
        ENNReal.ofReal (∫ h : ℝ, defFun θ h) := by
      calc ∫⁻ h in Set.Ioo (-L) L, ENNReal.ofReal (defFun θ h)
          ≤ ∫⁻ h in Set.univ, ENNReal.ofReal (defFun θ h) := lintegral_mono_set (Set.subset_univ _)
        _ = ∫⁻ h : ℝ, ENNReal.ofReal (defFun θ h) := setLIntegral_univ _
        _ = ENNReal.ofReal (∫ h : ℝ, defFun θ h) :=
            (ofReal_integral_eq_lintegral_ofReal hθ_int (ae_of_all _ hdef_nn)).symm
    have hN_ae : AEMeasurable (fun h : ℝ => (N θ h : ℝ≥0∞)) (volume.restrict (Set.Ioo (-L) L)) := by
      have heq : (fun h : ℝ => (N θ h : ℝ≥0∞)) = fun h => ENNReal.ofReal ((m : ℝ) - defFun θ h) := by
        ext h; dsimp [defFun]; simp [ENNReal.ofReal_natCast]
      rw [heq]
      exact (aestronglyMeasurable_const.sub hθ_int.aestronglyMeasurable).aemeasurable.ennreal_ofReal.restrict
    have hadd_m : ∫⁻ h in Set.Ioo (-L) L, ((N θ h : ℝ≥0∞) + ENNReal.ofReal (defFun θ h)) =
        ENNReal.ofReal (2 * (m : ℝ) * L) := by
      have hcongr : ∀ h : ℝ, (N θ h : ℝ≥0∞) + ENNReal.ofReal (defFun θ h) = (m : ℝ≥0∞) := fun h => by
        dsimp [defFun]
        have hle : (N θ h : ℝ) ≤ m := by exact_mod_cast (hslice_card θ hθ.1 hθ.2.1 h).2
        rw [← ENNReal.ofReal_natCast (N θ h), ← ENNReal.ofReal_add (Nat.cast_nonneg _) (sub_nonneg.mpr hle)]
        simp [ENNReal.ofReal_natCast]
      simp_rw [hcongr, setLIntegral_const, Real.volume_Ioo]
      rw [show L - -L = 2 * L by ring, mul_comm (m : ℝ≥0∞), ← ENNReal.ofReal_natCast m,
        ← ENNReal.ofReal_mul (by linarith)]
      congr 1; ring
    have hsum_L : ENNReal.ofReal (2 * (m : ℝ) * L) +
          ENNReal.ofReal (s0 * ∑ r ∈ Finset.range (2 * m), |a_ray m k θ r|) ≤
        ENNReal.ofReal (2 * (m : ℝ) * L) +
          (ENNReal.ofReal (∫ h : ℝ, defFun θ h) +
          (∫⁻ h in Set.Ioo (-2 * T) (2 * T), I_in ((θ : ℂ) + (h : ℂ) * Complex.I)) +
          (∫⁻ h in Set.Ioo (-2 * T) (2 * T), NullCritInd θ h) +
          ENNReal.ofReal (10 * (m : ℝ) * A / s0)) := by
      have hs1 : (∫⁻ h in Set.Ioo (-L) L, (N θ h : ℝ≥0∞)) +
            (∫⁻ h in Set.Ioo (-L) L, ENNReal.ofReal (defFun θ h)) =
          ENNReal.ofReal (2 * (m : ℝ) * L) := by
        rw [← lintegral_add_left' hN_ae, hadd_m]
      have hsplit_2mL : ENNReal.ofReal (2 * (m : ℝ) * L + 10 * (m : ℝ) * A / s0) =
          ENNReal.ofReal (2 * (m : ℝ) * L) + ENNReal.ofReal (10 * (m : ℝ) * A / s0) :=
        ENNReal.ofReal_add (by positivity) (by positivity)
      calc ENNReal.ofReal (2 * (m : ℝ) * L) +
            ENNReal.ofReal (s0 * ∑ r ∈ Finset.range (2 * m), |a_ray m k θ r|)
          = ((∫⁻ h in Set.Ioo (-L) L, (N θ h : ℝ≥0∞)) +
              ENNReal.ofReal (s0 * ∑ r ∈ Finset.range (2 * m), |a_ray m k θ r|)) +
              (∫⁻ h in Set.Ioo (-L) L, ENNReal.ofReal (defFun θ h)) := by rw [← hs1]; ring
        _ ≤ ((∫⁻ h in Set.Ioo (-2 * T) (2 * T), I_in ((θ : ℂ) + (h : ℂ) * Complex.I)) +
              (∫⁻ h in Set.Ioo (-2 * T) (2 * T), NullCritInd θ h) +
              ENNReal.ofReal (2 * (m : ℝ) * L + 10 * (m : ℝ) * A / s0)) +
              ENNReal.ofReal (∫ h : ℝ, defFun θ h) :=
            add_le_add (hθ_slice θ hθ) hdef_lint
        _ = _ := by rw [hsplit_2mL]; ring
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hsum_L
  have hIin_outer : ∫⁻ θ in Good, ∫⁻ h in Set.Ioo (-2 * T) (2 * T), I_in ((θ : ℂ) + (h : ℂ) * Complex.I) ≤
      ∫⁻ z in ball (0 : ℂ) T, ENNReal.ofReal (fInt z) := by
    let BoxC : Set ℂ := {w : ℂ | w.re ∈ Set.Ioo (0 : ℝ) Real.pi ∧ w.im ∈ Set.Ioo (-2 * T) (2 * T)}
    have hBoxC_meas : MeasurableSet BoxC :=
      (measurableSet_Ioo.preimage Complex.continuous_re.measurable).inter
        (measurableSet_Ioo.preimage Complex.continuous_im.measurable)
    have hcomp_prod : ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
          ∫⁻ h in Set.Ioo (-2 * T) (2 * T), I_in ((θ : ℂ) + (h : ℂ) * Complex.I) =
        ∫⁻ w in BoxC, I_in w := by
      have hmp := Complex.volume_preserving_equiv_real_prod.symm
      have heq_f : (fun p : ℝ × ℝ => BoxC.indicator I_in (Complex.measurableEquivRealProd.symm p)) =
          (Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (-2 * T) (2 * T)).indicator
            (fun p => I_in ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) := by
        ext p
        have hp_c : Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
          apply Complex.ext <;> simp
        have hp_re : (Complex.measurableEquivRealProd.symm p).re = p.1 := by rw [hp_c]; simp
        have hp_im : (Complex.measurableEquivRealProd.symm p).im = p.2 := by rw [hp_c]; simp
        by_cases hp : p ∈ Set.Ioo (0 : ℝ) Real.pi ×ˢ Set.Ioo (-2 * T) (2 * T)
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show Complex.measurableEquivRealProd.symm p ∈ BoxC from
            ⟨by rw [hp_re]; exact hp.1, by rw [hp_im]; exact hp.2⟩), hp_c]
        · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (fun hB => hp
            ⟨by rw [← hp_re]; exact hB.1, by rw [← hp_im]; exact hB.2⟩)]
      have hm_prod_Iin : Measurable (fun p : ℝ × ℝ => I_in ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) :=
        hI_meas.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I).measurable
      rw [← lintegral_indicator hBoxC_meas,
        ← hmp.lintegral_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding (BoxC.indicator I_in),
        heq_f, lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
        Measure.volume_eq_prod (α := ℝ) (β := ℝ),
        setLIntegral_prod _ hm_prod_Iin.aemeasurable]
    refine (lintegral_mono_set hGood_sub).trans ?_
    rw [hcomp_prod]
    exact hI_bd
  have hNull_outer : ∫⁻ θ in Good, ∫⁻ h in Set.Ioo (-2 * T) (2 * T), NullCritInd θ h = 0 := by
    rw [← nonpos_iff_eq_zero]
    have hmN : Measurable (fun p : ℝ × ℝ => NullMeas.indicator (fun _ => (m : ℝ≥0∞)) (Complex.measurableEquivRealProd.symm p)) :=
      (measurable_const.indicator hNullMeas_m).comp Complex.measurableEquivRealProd.symm.measurable
    calc ∫⁻ θ in Good, ∫⁻ h in Set.Ioo (-2 * T) (2 * T), NullCritInd θ h
        ≤ ∫⁻ θ in Set.univ, ∫⁻ h in Set.Ioo (-2 * T) (2 * T), NullCritInd θ h :=
          lintegral_mono_set (Set.subset_univ _)
      _ = ∫⁻ θ : ℝ, ∫⁻ h in Set.Ioo (-2 * T) (2 * T), NullCritInd θ h := setLIntegral_univ _
      _ ≤ ∫⁻ θ : ℝ, ∫⁻ h : ℝ, NullCritInd θ h :=
          lintegral_mono fun _ => (lintegral_mono_set (Set.subset_univ _)).trans_eq (setLIntegral_univ _)
      _ = ∫⁻ p : ℝ × ℝ, NullMeas.indicator (fun _ => (m : ℝ≥0∞)) (Complex.measurableEquivRealProd.symm p) := by
          rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ), lintegral_prod _ hmN.aemeasurable]
          refine lintegral_congr fun θ => lintegral_congr fun h => ?_
          have hp_c : Complex.measurableEquivRealProd.symm (θ, h) = (θ : ℂ) + (h : ℂ) * Complex.I := by
            apply Complex.ext <;> simp
          dsimp [NullCritInd]; congr 1; exact hp_c.symm
      _ = ∫⁻ w : ℂ, NullMeas.indicator (fun _ => (m : ℝ≥0∞)) w :=
          Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp_emb
            Complex.measurableEquivRealProd.symm.measurableEmbedding _
      _ = (m : ℝ≥0∞) * volume NullMeas := by rw [lintegral_indicator hNullMeas_m, setLIntegral_const]
      _ = 0 := by rw [hNullMeas_zero, mul_zero]
  let J : ℝ := ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, defFun θ h
  have hSn_zero : volume {θ ∈ Set.Ioo (0 : ℝ) Real.pi | Real.sin (((m + k : ℕ) : ℝ) * θ) = 0} = 0 := by
    have hfin : {θ ∈ Set.Ioo (0 : ℝ) Real.pi | Real.sin (((m + k : ℕ) : ℝ) * θ) = 0}.Finite := by
      let n : ℕ := m + k
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      let f : ℤ → ℝ := fun q => (q : ℝ) * Real.pi / (n : ℝ)
      refine ((Finset.Icc 0 (n : ℤ)).finite_toSet.image f).subset fun θ ⟨hθ, hsin⟩ => ?_
      obtain ⟨q, hq⟩ := Real.sin_eq_zero_iff.mp hsin
      have hq0 : (0 : ℤ) ≤ q := by
        have : (0 : ℝ) < (q : ℝ) * Real.pi := by rw [hq]; exact mul_pos hn_pos hθ.1
        have hqR : (0 : ℝ) < (q : ℝ) := pos_of_mul_pos_left this Real.pi_pos.le
        exact_mod_cast hqR.le
      have hqn : q ≤ (n : ℤ) := by
        have : (q : ℝ) * Real.pi < (n : ℝ) * Real.pi := by rw [hq]; exact mul_lt_mul_of_pos_left hθ.2 hn_pos
        exact_mod_cast (lt_of_mul_lt_mul_right this Real.pi_pos.le).le
      exact ⟨q, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hq0, hqn⟩), by dsimp [f]; rw [hq]; dsimp [n]; field_simp [hn_pos.ne']⟩
    exact hfin.measure_zero volume
  have hinner_nn_ae : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)), 0 ≤ ∫ h : ℝ, defFun θ h := by
    have hcompl_ae : ∀ᵐ θ : ℝ, θ ∉ {θ ∈ Set.Ioo (0 : ℝ) Real.pi | Real.sin (((m + k : ℕ) : ℝ) * θ) = 0} :=
      compl_mem_ae_iff.mpr (by simpa using hSn_zero)
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hcompl_ae] with θ hnθ hθ
    have hsn : Real.sin (((m + k : ℕ) : ℝ) * θ) ≠ 0 := fun h0 => hnθ ⟨hθ, h0⟩
    dsimp [defFun, N, P]
    exact integral_nonneg fun h => sub_nonneg.mpr (Nat.cast_le.mpr (hslice_card θ hθ hsn h).2)
  have hJ_lint : ∫⁻ θ in Good, ENNReal.ofReal (∫ h : ℝ, defFun θ h) ≤ ENNReal.ofReal J := by
    calc ∫⁻ θ in Good, ENNReal.ofReal (∫ h : ℝ, defFun θ h)
        ≤ ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (∫ h : ℝ, defFun θ h) :=
          lintegral_mono_set hGood_sub
      _ = ENNReal.ofReal J := (ofReal_integral_eq_lintegral_ofReal houter_int hinner_nn_ae).symm
  have hGood_int : ∫⁻ θ in Good, ENNReal.ofReal (s0 * ∑ r ∈ Finset.range (2 * m), |a_ray m k θ r|) ≤
      ENNReal.ofReal J + (∫⁻ z in ball (0 : ℂ) T, ENNReal.ofReal (fInt z)) +
        ENNReal.ofReal (Real.pi * (10 * (m : ℝ) * A / s0)) := by
    have houter_def_ae : AEMeasurable (fun θ : ℝ => ENNReal.ofReal (∫ h : ℝ, defFun θ h)) (volume.restrict Good) :=
      (houter_int.aestronglyMeasurable.mono_measure (Measure.restrict_mono hGood_sub le_rfl)).aemeasurable.ennreal_ofReal
    have hIin_meas : Measurable (fun θ : ℝ => ∫⁻ h in Set.Ioo (-2 * T) (2 * T), I_in ((θ : ℂ) + (h : ℂ) * Complex.I)) :=
      (hI_meas.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I).measurable).lintegral_prod_right'
    have hNull_meas : Measurable (fun θ : ℝ => ∫⁻ h in Set.Ioo (-2 * T) (2 * T), NullCritInd θ h) :=
      ((measurable_const.indicator hNullMeas_m).comp
        (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I).measurable).lintegral_prod_right'
    calc ∫⁻ θ in Good, ENNReal.ofReal (s0 * ∑ r ∈ Finset.range (2 * m), |a_ray m k θ r|)
        ≤ ∫⁻ θ in Good,
            (ENNReal.ofReal (∫ h : ℝ, defFun θ h) +
              (∫⁻ h in Set.Ioo (-2 * T) (2 * T), I_in ((θ : ℂ) + (h : ℂ) * Complex.I)) +
              (∫⁻ h in Set.Ioo (-2 * T) (2 * T), NullCritInd θ h) +
              ENNReal.ofReal (10 * (m : ℝ) * A / s0)) := lintegral_mono_ae hGood_pt_ae
      _ = (∫⁻ θ in Good, ENNReal.ofReal (∫ h : ℝ, defFun θ h)) +
            (∫⁻ θ in Good, ∫⁻ h in Set.Ioo (-2 * T) (2 * T), I_in ((θ : ℂ) + (h : ℂ) * Complex.I)) +
            (∫⁻ θ in Good, ∫⁻ h in Set.Ioo (-2 * T) (2 * T), NullCritInd θ h) +
            ∫⁻ _θ in Good, ENNReal.ofReal (10 * (m : ℝ) * A / s0) := by
          rw [lintegral_add_right _ (measurable_const (a := ENNReal.ofReal (10 * (m : ℝ) * A / s0))),
            lintegral_add_right _ hNull_meas,
            lintegral_add_left' houter_def_ae]
      _ ≤ ENNReal.ofReal J + (∫⁻ z in ball (0 : ℂ) T, ENNReal.ofReal (fInt z)) + 0 +
            ENNReal.ofReal (Real.pi * (10 * (m : ℝ) * A / s0)) := by
          refine add_le_add (add_le_add (add_le_add hJ_lint hIin_outer) hNull_outer.le) ?_
          rw [setLIntegral_const]
          calc ENNReal.ofReal (10 * (m : ℝ) * A / s0) * volume Good
              ≤ ENNReal.ofReal (10 * (m : ℝ) * A / s0) * volume (Set.Ioo (0 : ℝ) Real.pi) := by
                gcongr
            _ = ENNReal.ofReal (10 * (m : ℝ) * A / s0) * ENNReal.ofReal Real.pi := by
                rw [Real.volume_Ioo, sub_zero]
            _ = ENNReal.ofReal (Real.pi * (10 * (m : ℝ) * A / s0)) := by
                rw [mul_comm, ← ENNReal.ofReal_mul Real.pi_pos.le]
      _ = _ := by rw [add_zero]
  have hBad_int : ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi \ Good,
        ENNReal.ofReal (s0 * ∑ r ∈ Finset.range (2 * m), |a_ray m k θ r|) ≤
      ENNReal.ofReal (3200 * (m : ℝ) ^ 3 * A / T) := by
    have hpt_bad : ∀ θ : ℝ, ENNReal.ofReal (s0 * ∑ r ∈ Finset.range (2 * m), |a_ray m k θ r|) ≤
        ENNReal.ofReal (2 * (m : ℝ) * T) := fun θ => by
      refine ENNReal.ofReal_le_ofReal ?_
      have hsum_bd : ∑ r ∈ Finset.range (2 * m), |a_ray m k θ r| ≤ 2 * (m : ℝ) := by
        calc ∑ r ∈ Finset.range (2 * m), |a_ray m k θ r|
            ≤ ∑ _r ∈ Finset.range (2 * m), (1 : ℝ) := Finset.sum_le_sum fun r _ => Real.abs_sin_le_one _
          _ = 2 * (m : ℝ) := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      nlinarith [hs0_pos, hs0_le_T]
    calc ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi \ Good,
          ENNReal.ofReal (s0 * ∑ r ∈ Finset.range (2 * m), |a_ray m k θ r|)
        ≤ ∫⁻ _θ in Set.Ioo (0 : ℝ) Real.pi \ Good, ENNReal.ofReal (2 * (m : ℝ) * T) :=
          setLIntegral_mono' (measurableSet_Ioo.diff hGood_meas) fun θ _ => hpt_bad θ
      _ = ENNReal.ofReal (2 * (m : ℝ) * T) * volume (Set.Ioo (0 : ℝ) Real.pi \ Good) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (2 * (m : ℝ) * T) * ENNReal.ofReal (16 * (m : ℝ) ^ 2 * ε_T) := by
          gcongr
      _ = ENNReal.ofReal (2 * (m : ℝ) * T * (16 * (m : ℝ) ^ 2 * ε_T)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (3200 * (m : ℝ) ^ 3 * A / T) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hTε : T * ε_T ≤ 100 * A / T := by
            dsimp [ε_T]
            have hsq : (49 / 64 : ℝ) * T ^ 2 ≤ s0 ^ 2 := by nlinarith [hs0_ge, hs0_pos]
            calc T * (68 * A / s0 ^ 2)
                ≤ T * (68 * A / ((49 / 64 : ℝ) * T ^ 2)) := by gcongr
              _ = (68 * 64 / 49 : ℝ) * A / T := by field_simp [hT_pos.ne']
              _ ≤ 100 * A / T := by gcongr; norm_num
          calc 2 * (m : ℝ) * T * (16 * (m : ℝ) ^ 2 * ε_T)
              = 32 * (m : ℝ) ^ 3 * (T * ε_T) := by ring
            _ ≤ 32 * (m : ℝ) ^ 3 * (100 * A / T) := by gcongr
            _ = 3200 * (m : ℝ) ^ 3 * A / T := by ring
  have hfull_eq : ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (s0 * ∑ r ∈ Finset.range (2 * m), |a_ray m k θ r|) =
      ENNReal.ofReal (4 * (m : ℝ) * s0) := by
    have hcont : Continuous (fun θ : ℝ => s0 * ∑ r ∈ Finset.range (2 * m), |a_ray m k θ r|) := by
      unfold a_ray; fun_prop
    have hint_on : IntegrableOn (fun θ : ℝ => s0 * ∑ r ∈ Finset.range (2 * m), |a_ray m k θ r|)
        (Set.Ioo (0 : ℝ) Real.pi) :=
      hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hnn : ∀ θ : ℝ, 0 ≤ s0 * ∑ r ∈ Finset.range (2 * m), |a_ray m k θ r| := fun θ =>
      mul_nonneg hs0_pos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on (ae_of_all _ hnn),
      MeasureTheory.integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le Real.pi_pos.le]
    have hper := integral_abs_sin_sample_sum (m := m) (n := m + k) (by omega) (by omega)
    have heq_f : (fun θ : ℝ => ∑ r ∈ Finset.range (2 * m), |a_ray m k θ r|) =
        fun θ => ∑ r ∈ Finset.range (2 * m), |Real.sin (((r : ℝ) * Real.pi - ((m + k : ℕ) : ℝ) * θ) / (m : ℝ))| := rfl
    rw [heq_f, hper]
    congr 1; ring
  have hpi10 : Real.pi * (10 * (m : ℝ) * A / s0) ≤ 12 * Real.pi * (m : ℝ) * A / T := by
    have h1 : 10 * (m : ℝ) * A / s0 ≤ 10 * (m : ℝ) * A / ((7 / 8 : ℝ) * T) := by gcongr
    have h2 : 10 * (m : ℝ) * A / ((7 / 8 : ℝ) * T) = (80 / 7 : ℝ) * (m : ℝ) * A / T := by
      field_simp [hT_pos.ne']; ring
    have h3 : (80 / 7 : ℝ) * (m : ℝ) * A / T ≤ 12 * (m : ℝ) * A / T := by gcongr; norm_num
    have h4 : 10 * (m : ℝ) * A / s0 ≤ 12 * (m : ℝ) * A / T := h1.trans (h2 ▸ h3)
    calc Real.pi * (10 * (m : ℝ) * A / s0)
        ≤ Real.pi * (12 * (m : ℝ) * A / T) := mul_le_mul_of_nonneg_left h4 Real.pi_pos.le
      _ = 12 * Real.pi * (m : ℝ) * A / T := by ring
  have h4ms_eq : 4 * (m : ℝ) * T = 4 * (m : ℝ) * s0 + 12 * (m : ℝ) * A / T := by
    dsimp [s0]; field_simp [hT_pos.ne']; ring
  have hCerr_nn : 0 ≤ C_err := by dsimp [C_err]; positivity
  have hs0_p : 0 < s0 := hs0_pos
  have hmain_enn : ENNReal.ofReal (4 * (m : ℝ) * T) ≤
      ENNReal.ofReal J + ENNReal.ofReal (∫ z in ball (0 : ℂ) T, fInt z) + ENNReal.ofReal (2 * C_err / T) := by
    have hsplit_union : ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (s0 * ∑ r ∈ Finset.range (2 * m), |a_ray m k θ r|) =
        (∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi \ Good,
          ENNReal.ofReal (s0 * ∑ r ∈ Finset.range (2 * m), |a_ray m k θ r|)) +
        (∫⁻ θ in Good,
          ENNReal.ofReal (s0 * ∑ r ∈ Finset.range (2 * m), |a_ray m k θ r|)) := by
      rw [← lintegral_union hGood_meas disjoint_sdiff_self_left, Set.diff_union_of_subset hGood_sub]
    have htot_bd : ENNReal.ofReal (4 * (m : ℝ) * s0) ≤
        ENNReal.ofReal J + ENNReal.ofReal (∫ z in ball (0 : ℂ) T, fInt z) +
          ENNReal.ofReal (3200 * (m : ℝ) ^ 3 * A / T + 12 * Real.pi * (m : ℝ) * A / T) := by
      calc ENNReal.ofReal (4 * (m : ℝ) * s0)
          = (∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi \ Good,
              ENNReal.ofReal (s0 * ∑ r ∈ Finset.range (2 * m), |a_ray m k θ r|)) +
            (∫⁻ θ in Good,
              ENNReal.ofReal (s0 * ∑ r ∈ Finset.range (2 * m), |a_ray m k θ r|)) := by
            rw [← hsplit_union, hfull_eq]
        _ ≤ ENNReal.ofReal (3200 * (m : ℝ) ^ 3 * A / T) +
              (ENNReal.ofReal J + ENNReal.ofReal (∫ z in ball (0 : ℂ) T, fInt z) +
                ENNReal.ofReal (12 * Real.pi * (m : ℝ) * A / T)) := by
            rw [hf_lint]
            exact add_le_add hBad_int (hGood_int.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hpi10)))
        _ = ENNReal.ofReal J + ENNReal.ofReal (∫ z in ball (0 : ℂ) T, fInt z) +
              (ENNReal.ofReal (3200 * (m : ℝ) ^ 3 * A / T) +
                ENNReal.ofReal (12 * Real.pi * (m : ℝ) * A / T)) := by ring
        _ = ENNReal.ofReal J + ENNReal.ofReal (∫ z in ball (0 : ℂ) T, fInt z) +
              ENNReal.ofReal (3200 * (m : ℝ) ^ 3 * A / T + 12 * Real.pi * (m : ℝ) * A / T) := by
            congr 1
            exact (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    have hadd_12_raw := add_le_add htot_bd (le_refl (ENNReal.ofReal (12 * (m : ℝ) * A / T)))
    have h4ms_nn : 0 ≤ 4 * (m : ℝ) * s0 := mul_nonneg (by positivity) hs0_p.le
    have h12_nn : 0 ≤ 12 * (m : ℝ) * A / T := div_nonneg (mul_nonneg (by positivity) hA_nn) hT_pos.le
    have hlhs_12 : ENNReal.ofReal (4 * (m : ℝ) * s0) + ENNReal.ofReal (12 * (m : ℝ) * A / T) =
        ENNReal.ofReal (4 * (m : ℝ) * T) := by
      rw [← ENNReal.ofReal_add h4ms_nn h12_nn, ← h4ms_eq]
    have hadd_12 : ENNReal.ofReal (4 * (m : ℝ) * T) ≤
        (ENNReal.ofReal J + ENNReal.ofReal (∫ z in ball (0 : ℂ) T, fInt z) +
          ENNReal.ofReal (3200 * (m : ℝ) ^ 3 * A / T + 12 * Real.pi * (m : ℝ) * A / T)) +
          ENNReal.ofReal (12 * (m : ℝ) * A / T) := hlhs_12.symm.trans_le hadd_12_raw
    have heq_err : 3200 * (m : ℝ) ^ 3 * A / T + 12 * Real.pi * (m : ℝ) * A / T + 12 * (m : ℝ) * A / T =
        2 * C_err / T := by
      dsimp [C_err]; ring
    have h3200_nn : 0 ≤ 3200 * (m : ℝ) ^ 3 * A / T + 12 * Real.pi * (m : ℝ) * A / T :=
      add_nonneg (div_nonneg (mul_nonneg (by positivity) hA_nn) hT_pos.le)
        (div_nonneg (mul_nonneg (by positivity) hA_nn) hT_pos.le)
    exact hadd_12.trans_eq (by
      rw [add_assoc]
      congr 1
      rw [← ENNReal.ofReal_add h3200_nn h12_nn, heq_err])
  let IZ : ℝ := ∫ z in ball (0 : ℂ) T, fInt z
  have hrhs_nn : 0 ≤ J + IZ + 2 * C_err / T := by
    have h1 : 0 ≤ J := integral_nonneg_of_ae hinner_nn_ae
    have h2 : 0 ≤ IZ := setIntegral_nonneg measurableSet_ball fun z _ => hf_nn z
    have h3 : 0 ≤ 2 * C_err / T := div_nonneg (mul_nonneg (by norm_num) hCerr_nn) hT_pos.le
    exact add_nonneg (add_nonneg h1 h2) h3
  have hrhs_eq : ENNReal.ofReal J + ENNReal.ofReal IZ + ENNReal.ofReal (2 * C_err / T) =
      ENNReal.ofReal (J + IZ + 2 * C_err / T) := by
    have h1 : 0 ≤ J := integral_nonneg_of_ae hinner_nn_ae
    have h2 : 0 ≤ IZ := setIntegral_nonneg measurableSet_ball fun z _ => hf_nn z
    have h3 : 0 ≤ 2 * C_err / T := div_nonneg (mul_nonneg (by norm_num) hCerr_nn) hT_pos.le
    rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2) h3]
  change ENNReal.ofReal (4 * (m : ℝ) * T) ≤
      ENNReal.ofReal J + ENNReal.ofReal IZ + ENNReal.ofReal (2 * C_err / T) at hmain_enn
  rw [hrhs_eq] at hmain_enn
  have hreal : 4 * (m : ℝ) * T ≤ J + IZ + 2 * C_err / T :=
    (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hmain_enn
  have hhalf : 2 * (m : ℝ) * T ≤ (1 / 2 : ℝ) * J + (1 / 2 : ℝ) * IZ + C_err / T := by
    calc 2 * (m : ℝ) * T = (1 / 2 : ℝ) * (4 * (m : ℝ) * T) := by ring
      _ ≤ (1 / 2 : ℝ) * (J + IZ + 2 * C_err / T) :=
          mul_le_mul_of_nonneg_left hreal (by norm_num)
      _ = (1 / 2 : ℝ) * J + (1 / 2 : ℝ) * IZ + C_err / T := by ring
  have hgoal_le : 2 * (m : ℝ) * T - (1 / 2 : ℝ) * IZ ≤ (1 / 2 : ℝ) * J + C_err / T := by
    linarith [hhalf]
  change 2 * (m : ℝ) * T - (1 / 2 : ℝ) * IZ ≤ (1 / 2 : ℝ) * J + C_err / T
  exact hgoal_le

end ExteriorEndsAndLowerBound

end Erdos114Sec3


namespace Erdos114Sec4

open Polynomial Complex MeasureTheory Filter Set Metric Finset
open scoped Topology ENNReal

section TrigKernelAndFourier

noncomputable def PkKernel (k : ℕ) (v : ℝ) : ℝ :=
  (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, |Real.sin ((v + (j : ℝ) * Real.pi) / (k : ℝ))|

noncomputable def alphaK (k : ℕ) : ℝ :=
  1 / ((k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ)))) - 2 / Real.pi

noncomputable def betaK (k : ℕ) : ℝ :=
  2 / Real.pi - Real.cos (Real.pi / (2 * (k : ℝ))) / ((k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ))))

lemma PkKernel_periodic {k : ℕ} (hk : 1 ≤ k) (v : ℝ) :
    PkKernel k (v + Real.pi) = PkKernel k v := by
  unfold PkKernel
  congr 1
  have hre : ∑ j ∈ Finset.range k, |Real.sin ((v + Real.pi + (j : ℝ) * Real.pi) / (k : ℝ))| =
      ∑ j ∈ Finset.range k, |Real.sin ((v + ((j + 1 : ℕ) : ℝ) * Real.pi) / (k : ℝ))| := by
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2; push_cast; ring
  rw [hre]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
  · simp only [Nat.cast_succ, Nat.cast_zero, zero_mul, add_zero]
    have hpi : (v + ((m : ℝ) + 1) * Real.pi) / ((m : ℝ) + 1) =
        v / ((m : ℝ) + 1) + Real.pi := by
      have hm : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm]
    rw [hpi, Real.sin_add_pi, abs_neg]

lemma PkKernel_Icc {k : ℕ} (hk : 2 ≤ k) {v : ℝ} (hv : v ∈ Set.Icc 0 Real.pi) :
    PkKernel k v =
      Real.cos ((v - Real.pi / 2) / (k : ℝ)) / ((k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ)))) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk2R : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hu0_pos : 0 < Real.pi / (2 * (k : ℝ)) := by positivity
  have hu0_lt : Real.pi / (2 * (k : ℝ)) < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos zero_lt_two (by linarith)
  have hs0_pos : 0 < Real.sin (Real.pi / (2 * (k : ℝ))) :=
    Real.sin_pos_of_pos_of_lt_pi hu0_pos (hu0_lt.trans (by linarith [Real.pi_pos]))
  have hnn : ∀ j ∈ Finset.range k,
      0 ≤ Real.sin ((v + (j : ℝ) * Real.pi) / (k : ℝ)) := by
    intro j hj
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hjR : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hj_lt
    refine Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (by nlinarith [hv.1, Real.pi_pos]) hk_pos.le) ?_
    rw [div_le_iff₀ hk_pos]
    nlinarith [hv.2, Real.pi_pos]
  have hsum_abs : ∑ j ∈ Finset.range k, |Real.sin ((v + (j : ℝ) * Real.pi) / (k : ℝ))| =
      ∑ j ∈ Finset.range k, Real.sin ((v + (j : ℝ) * Real.pi) / (k : ℝ)) :=
    Finset.sum_congr rfl fun j hj => abs_of_nonneg (hnn j hj)
  have htel : 2 * Real.sin (Real.pi / (2 * (k : ℝ))) *
      ∑ j ∈ Finset.range k, Real.sin ((v + (j : ℝ) * Real.pi) / (k : ℝ)) =
      2 * Real.cos ((v - Real.pi / 2) / (k : ℝ)) := by
    rw [Finset.mul_sum]
    let f : ℕ → ℝ := fun j => -Real.cos ((v + ((j : ℝ) - 1 / 2) * Real.pi) / (k : ℝ))
    have hterm : ∀ j : ℕ, 2 * Real.sin (Real.pi / (2 * (k : ℝ))) *
        Real.sin ((v + (j : ℝ) * Real.pi) / (k : ℝ)) = f (j + 1) - f j := by
      intro j
      dsimp only [f]
      have h1 : (v + (((j + 1 : ℕ) : ℝ) - 1 / 2) * Real.pi) / (k : ℝ) =
          (v + (j : ℝ) * Real.pi) / (k : ℝ) + Real.pi / (2 * (k : ℝ)) := by
        push_cast; field_simp [hk_pos.ne']; ring
      have h2 : (v + ((j : ℝ) - 1 / 2) * Real.pi) / (k : ℝ) =
          (v + (j : ℝ) * Real.pi) / (k : ℝ) - Real.pi / (2 * (k : ℝ)) := by
        field_simp [hk_pos.ne']; ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]
      ring
    simp_rw [hterm, Finset.sum_range_sub f k]
    dsimp only [f]
    have htop : (v + ((k : ℝ) - 1 / 2) * Real.pi) / (k : ℝ) =
        (v - Real.pi / 2) / (k : ℝ) + Real.pi := by
      field_simp [hk_pos.ne']; ring
    have hbot : (v + ((0 : ℕ) - 1 / 2) * Real.pi) / (k : ℝ) = (v - Real.pi / 2) / (k : ℝ) := by
      simp only [Nat.cast_zero, zero_sub]; ring_nf
    rw [htop, hbot, Real.cos_add_pi]
    ring
  unfold PkKernel
  rw [hsum_abs]
  have hdiv : ∑ j ∈ Finset.range k, Real.sin ((v + (j : ℝ) * Real.pi) / (k : ℝ)) =
      Real.cos ((v - Real.pi / 2) / (k : ℝ)) / Real.sin (Real.pi / (2 * (k : ℝ))) := by
    have h2s : 2 * Real.sin (Real.pi / (2 * (k : ℝ))) ≠ 0 := by positivity
    apply mul_left_cancel₀ h2s
    rw [htel]
    field_simp [hs0_pos.ne']
  rw [hdiv]
  field_simp [hk_pos.ne', hs0_pos.ne']

lemma PkKernel_sub_two_div_pi_le {k : ℕ} (hk : 2 ≤ k) (v : ℝ) :
    PkKernel k v - 2 / Real.pi ≤ alphaK k := by
  let n0 : ℤ := ⌊v / Real.pi⌋
  let v0 : ℝ := v - (n0 : ℝ) * Real.pi
  have hv0_mem : v0 ∈ Set.Icc 0 Real.pi := by
    dsimp [v0, n0]
    have h1 := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le (v / Real.pi))
    have h2 := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (v / Real.pi))
    exact ⟨by linarith, by linarith⟩
  have hper : Function.Periodic (PkKernel k) Real.pi := fun x => PkKernel_periodic (by omega) x
  have heq : PkKernel k v = PkKernel k v0 := by
    have hp := hper.int_mul n0 v0
    have hv_eq : v0 + (n0 : ℝ) * Real.pi = v := by dsimp [v0]; ring
    rwa [hv_eq] at hp
  rw [heq, PkKernel_Icc hk hv0_mem]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk2R : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hu0_pos : 0 < Real.pi / (2 * (k : ℝ)) := by positivity
  have hu0_lt : Real.pi / (2 * (k : ℝ)) < Real.pi := div_lt_self Real.pi_pos (by linarith)
  have hs0_pos : 0 < (k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ))) :=
    mul_pos hk_pos (Real.sin_pos_of_pos_of_lt_pi hu0_pos hu0_lt)
  have hcos_le : Real.cos ((v0 - Real.pi / 2) / (k : ℝ)) ≤ 1 := Real.cos_le_one _
  unfold alphaK
  have := div_le_div_of_nonneg_right hcos_le hs0_pos.le
  linarith

lemma hasSum_PkKernel_fourier {k : ℕ} (hk : 2 ≤ k) (v : ℝ) :
    HasSum (fun q : ℕ =>
        (4 / Real.pi) * Real.cos (2 * ((q : ℝ) + 1) * v) /
          (4 * (k : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2 - 1))
      (2 / Real.pi - PkKernel k v) := by
  have : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk2R : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hu0_pos : 0 < Real.pi / (2 * (k : ℝ)) := by positivity
  have hu0_lt : Real.pi / (2 * (k : ℝ)) < Real.pi := div_lt_self Real.pi_pos (by linarith)
  have hs0_pos : 0 < (k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ))) :=
    mul_pos hk_pos (Real.sin_pos_of_pos_of_lt_pi hu0_pos hu0_lt)
  let hfun : ℝ → ℂ := fun t => ((2 / Real.pi - PkKernel k t : ℝ) : ℂ)
  have hper : Function.Periodic hfun Real.pi := fun t => by
    dsimp [hfun]; rw [PkKernel_periodic (by omega)]
  have hcont : Continuous hfun := by
    dsimp [hfun, PkKernel]; fun_prop
  have hcomp : (fun x : ℝ => hper.lift (x : AddCircle Real.pi)) = hfun :=
    funext fun x => hper.lift_coe x
  let g : C(AddCircle Real.pi, ℂ) := ⟨hper.lift, continuous_coinduced_dom.mpr (by
    change Continuous (fun x : ℝ => hper.lift (x : AddCircle Real.pi))
    rw [hcomp]
    exact hcont)⟩
  have hg_coe : ∀ t : ℝ, g (t : AddCircle Real.pi) = hfun t := fun t => hper.lift_coe t
  have hcoeff : ∀ m : ℤ, fourierCoeff g m =
      if m = 0 then (0 : ℂ)
      else (((2 / Real.pi) / (4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1) : ℝ) : ℂ) := by
    intro m
    rw [fourierCoeff_eq_intervalIntegral g m 0, zero_add]
    have hcongr : ∀ t ∈ Set.uIcc 0 Real.pi,
        (fourier (-m) (t : AddCircle Real.pi)) • g (t : AddCircle Real.pi) =
          hfun t * Complex.exp (-2 * (m : ℂ) * Complex.I * (t : ℂ)) := by
      intro t _
      rw [hg_coe, smul_eq_mul, mul_comm, fourier_coe_apply]
      congr 1; push_cast; congr 1; field_simp [Real.pi_ne_zero]
    rw [intervalIntegral.integral_congr hcongr]
    have hcongr2 : ∀ t ∈ Set.uIcc 0 Real.pi,
        hfun t * Complex.exp (-2 * (m : ℂ) * Complex.I * (t : ℂ)) =
          ((2 / Real.pi : ℝ) : ℂ) * Complex.exp (-2 * (m : ℂ) * Complex.I * (t : ℂ)) -
          ((Real.cos ((t - Real.pi / 2) / (k : ℝ)) / ((k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ)))) : ℝ) : ℂ) *
            Complex.exp (-2 * (m : ℂ) * Complex.I * (t : ℂ)) := by
      intro t ht
      rw [Set.uIcc_of_le Real.pi_pos.le] at ht
      dsimp [hfun]
      rw [PkKernel_Icc hk ht]
      push_cast; ring
    rw [intervalIntegral.integral_congr hcongr2]
    have hint1 : IntervalIntegrable (fun t : ℝ =>
        ((2 / Real.pi : ℝ) : ℂ) * Complex.exp (-2 * (m : ℂ) * Complex.I * (t : ℂ))) volume 0 Real.pi :=
      (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
    have hint2 : IntervalIntegrable (fun t : ℝ =>
        ((Real.cos ((t - Real.pi / 2) / (k : ℝ)) / ((k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ)))) : ℝ) : ℂ) *
          Complex.exp (-2 * (m : ℂ) * Complex.I * (t : ℂ))) volume 0 Real.pi :=
      (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
    rw [intervalIntegral.integral_sub hint1 hint2]
    have hterm1 : (∫ t in (0 : ℝ)..Real.pi,
        ((2 / Real.pi : ℝ) : ℂ) * Complex.exp (-2 * (m : ℂ) * Complex.I * (t : ℂ))) =
        if m = 0 then 2 else 0 := by
      rw [intervalIntegral.integral_const_mul]
      by_cases hm : m = 0
      · subst hm
        simp only [↓reduceIte, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
          intervalIntegral.integral_const, sub_zero, Complex.real_smul]
        push_cast; field_simp [Real.pi_ne_zero]
      · rw [if_neg hm]
        have hc : (-2 * (m : ℂ) * Complex.I) ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hm)) Complex.I_ne_zero
        rw [integral_exp_mul_complex hc]
        have hexp_pi : Complex.exp ((-2 * (m : ℂ) * Complex.I) * (Real.pi : ℂ)) = 1 := by
          rw [show (-2 * (m : ℂ) * Complex.I) * (Real.pi : ℂ) =
              ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
            Complex.exp_int_mul_two_pi_mul_I]
        rw [hexp_pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div, mul_zero]
    have hterm2 : (∫ t in (0 : ℝ)..Real.pi,
        ((Real.cos ((t - Real.pi / 2) / (k : ℝ)) / ((k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ)))) : ℝ) : ℂ) *
          Complex.exp (-2 * (m : ℂ) * Complex.I * (t : ℂ))) =
        ((1 / ((k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ)))) : ℝ) : ℂ) *
          (∫ t in (0 : ℝ)..Real.pi,
            ((Real.cos ((t - Real.pi / 2) / (k : ℝ)) : ℝ) : ℂ) *
              Complex.exp (-2 * (m : ℂ) * Complex.I * (t : ℂ))) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext t; push_cast; ring
    have hcos_int : (∫ t in (0 : ℝ)..Real.pi,
        ((Real.cos ((t - Real.pi / 2) / (k : ℝ)) : ℝ) : ℂ) *
          Complex.exp (-2 * (m : ℂ) * Complex.I * (t : ℂ))) =
        ((2 * (k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ))) /
            (1 - 4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2) : ℝ) : ℂ) := by
      let c1 : ℂ := ((1 / (k : ℝ) - 2 * (m : ℝ) : ℝ) : ℂ) * Complex.I
      let c2 : ℂ := ((-1 / (k : ℝ) - 2 * (m : ℝ) : ℝ) : ℂ) * Complex.I
      have hk2Z : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
      have hc1_ne : c1 ≠ 0 := by
        dsimp [c1]
        refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) Complex.I_ne_zero
        intro h0
        have h1 : (2 * (k : ℝ) * (m : ℝ)) = 1 := by
          have := sub_eq_zero.mp h0
          field_simp [hk_pos.ne'] at this
          linarith
        have hZ : (2 * (k : ℤ) * m) = 1 := by exact_mod_cast h1
        have hdiv : (2 : ℤ) ∣ 1 := ⟨(k : ℤ) * m, by linarith⟩
        omega
      have hc2_ne : c2 ≠ 0 := by
        dsimp [c2]
        refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) Complex.I_ne_zero
        intro h0
        have h1 : (2 * (k : ℝ) * (m : ℝ)) = -1 := by
          field_simp [hk_pos.ne'] at h0
          linarith
        have hZ : (2 * (k : ℤ) * m) = -1 := by exact_mod_cast h1
        have hdiv : (2 : ℤ) ∣ (-1 : ℤ) := ⟨(k : ℤ) * m, by linarith⟩
        omega
      have hsplit_exp : ∀ t : ℝ,
          ((Real.cos ((t - Real.pi / 2) / (k : ℝ)) : ℝ) : ℂ) *
            Complex.exp (-2 * (m : ℂ) * Complex.I * (t : ℂ)) =
          ((1 / 2 : ℂ) * Complex.exp (-((Real.pi / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (c1 * (t : ℂ)) +
          ((1 / 2 : ℂ) * Complex.exp (((Real.pi / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (c2 * (t : ℂ)) := by
        intro t
        have hcos_e : ∀ y : ℝ, ((Real.cos y : ℝ) : ℂ) =
            (Complex.exp ((y : ℂ) * Complex.I) + Complex.exp (-((y : ℂ) * Complex.I))) / 2 := by
          intro y
          rw [Complex.exp_ofReal_mul_I,
            show -((y : ℂ) * Complex.I) = ((-y : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
          push_cast; ring
        rw [hcos_e]
        have ha1 : (((t - Real.pi / 2) / (k : ℝ) : ℝ) : ℂ) * Complex.I + (-2 * (m : ℂ) * Complex.I * (t : ℂ)) =
            (-((Real.pi / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I) + c1 * (t : ℂ) := by
          dsimp [c1]; push_cast; field_simp [hk_pos.ne']; ring
        have ha2 : -((((t - Real.pi / 2) / (k : ℝ) : ℝ) : ℂ) * Complex.I) + (-2 * (m : ℂ) * Complex.I * (t : ℂ)) =
            (((Real.pi / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I) + c2 * (t : ℂ) := by
          dsimp [c2]; push_cast; field_simp [hk_pos.ne']; ring
        have hr1 : (Complex.exp ((((t - Real.pi / 2) / (k : ℝ) : ℝ) : ℂ) * Complex.I) +
            Complex.exp (-((((t - Real.pi / 2) / (k : ℝ) : ℝ) : ℂ) * Complex.I))) / 2 *
            Complex.exp (-2 * (m : ℂ) * Complex.I * (t : ℂ)) =
            (1 / 2 : ℂ) * (Complex.exp ((((t - Real.pi / 2) / (k : ℝ) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-2 * (m : ℂ) * Complex.I * (t : ℂ))) +
            (1 / 2 : ℂ) * (Complex.exp (-((((t - Real.pi / 2) / (k : ℝ) : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (-2 * (m : ℂ) * Complex.I * (t : ℂ))) := by ring
        rw [hr1, ← Complex.exp_add, ← Complex.exp_add, ha1, ha2, Complex.exp_add, Complex.exp_add]
        ring
      rw [intervalIntegral.integral_congr (fun t _ => hsplit_exp t)]
      have hi1 : IntervalIntegrable (fun t : ℝ =>
          ((1 / 2 : ℂ) * Complex.exp (-((Real.pi / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (c1 * (t : ℂ))) volume 0 Real.pi :=
        Continuous.intervalIntegrable (by fun_prop) 0 Real.pi
      have hi2 : IntervalIntegrable (fun t : ℝ =>
          ((1 / 2 : ℂ) * Complex.exp (((Real.pi / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (c2 * (t : ℂ))) volume 0 Real.pi :=
        Continuous.intervalIntegrable (by fun_prop) 0 Real.pi
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_exp_mul_complex hc1_ne,
        integral_exp_mul_complex hc2_ne]
      have he1 : Complex.exp (-((Real.pi / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (c1 * (Real.pi : ℂ)) =
          Complex.exp (((Real.pi / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        have hstep : -((Real.pi / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I + c1 * (Real.pi : ℂ) =
            ((Real.pi / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I +
            ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          dsimp [c1]; push_cast; field_simp [hk_pos.ne']; ring
        rw [hstep, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have he2 : Complex.exp (((Real.pi / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (c2 * (Real.pi : ℂ)) =
          Complex.exp (-((Real.pi / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        have hstep : ((Real.pi / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I + c2 * (Real.pi : ℂ) =
            -((Real.pi / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I +
            ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          dsimp [c2]; push_cast; field_simp [hk_pos.ne']; ring
        rw [hstep, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have hden1 : (1 - 4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2) ≠ 0 := by
        intro h0
        by_cases hm : m = 0
        · subst hm; simp at h0
        · have hm1 : m ≤ -1 ∨ 1 ≤ m := by omega
          have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
            rcases hm1 with hle | hge
            · have : (m : ℝ) ≤ -1 := by exact_mod_cast hle
              nlinarith
            · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
              nlinarith
          have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
          nlinarith
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      let α : ℂ := ((Real.pi / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I
      have hc1_eq : c1 = (((1 - 2 * (k : ℝ) * (m : ℝ)) / (k : ℝ) : ℝ) * Complex.I) := by
        dsimp [c1]
        have hre : 1 / (k : ℝ) - 2 * (m : ℝ) = (1 - 2 * (k : ℝ) * (m : ℝ)) / (k : ℝ) := by
          field_simp [hk_pos.ne']
        rw [hre]
      have hc2_eq : c2 = -(((1 + 2 * (k : ℝ) * (m : ℝ)) / (k : ℝ) : ℝ) * Complex.I) := by
        dsimp [c2]
        have hre : -1 / (k : ℝ) - 2 * (m : ℝ) = -((1 + 2 * (k : ℝ) * (m : ℝ)) / (k : ℝ)) := by
          field_simp [hk_pos.ne']; ring
        rw [hre, Complex.ofReal_neg, neg_mul]
      have he1' : Complex.exp (-α) * (Complex.exp (c1 * ↑Real.pi) - 1) =
          Complex.exp α - Complex.exp (-α) := by
        rw [mul_sub, mul_one]; congr 1
        simpa [α] using he1
      have he2' : Complex.exp α * (Complex.exp (c2 * ↑Real.pi) - 1) =
          -(Complex.exp α - Complex.exp (-α)) := by
        rw [mul_sub, mul_one]
        have h2' : Complex.exp α * Complex.exp (c2 * ↑Real.pi) = Complex.exp (-α) := by
          simpa [α] using he2
        rw [h2']; ring
      have hsin_diff : Complex.exp α - Complex.exp (-α) =
          2 * Complex.I * (Real.sin (Real.pi / (2 * (k : ℝ))) : ℂ) := by
        dsimp [α]
        rw [Complex.exp_ofReal_mul_I, show -(((Real.pi / (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I) =
            ((-(Real.pi / (2 * (k : ℝ))) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      have hcalc : (1 / 2 : ℂ) * Complex.exp (-α) * ((Complex.exp (c1 * ↑Real.pi) - 1) / c1) +
            (1 / 2 : ℂ) * Complex.exp α * ((Complex.exp (c2 * ↑Real.pi) - 1) / c2) =
          ((2 * (k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ))) /
              (1 - 4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2) : ℝ) : ℂ) := by
        calc (1 / 2 : ℂ) * Complex.exp (-α) * ((Complex.exp (c1 * ↑Real.pi) - 1) / c1) +
              (1 / 2 : ℂ) * Complex.exp α * ((Complex.exp (c2 * ↑Real.pi) - 1) / c2)
            = (1 / 2 : ℂ) * ((Complex.exp (-α) * (Complex.exp (c1 * ↑Real.pi) - 1)) / c1 +
                (Complex.exp α * (Complex.exp (c2 * ↑Real.pi) - 1)) / c2) := by ring
          _ = (1 / 2 : ℂ) * ((Complex.exp α - Complex.exp (-α)) / c1 -
                (Complex.exp α - Complex.exp (-α)) / c2) := by rw [he1', he2']; ring
          _ = (Complex.I * (Real.sin (Real.pi / (2 * (k : ℝ))) : ℂ)) * (c1⁻¹ - c2⁻¹) := by
                rw [hsin_diff]; ring
          _ = ((2 * (k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ))) /
                (1 - 4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2) : ℝ) : ℂ) := by
                have h1m : (1 - 2 * (k : ℝ) * (m : ℝ)) ≠ 0 := fun h0 => hden1 (by nlinarith)
                have h2m : (1 + 2 * (k : ℝ) * (m : ℝ)) ≠ 0 := fun h0 => hden1 (by nlinarith)
                have h1mC : (1 - 2 * (k : ℂ) * (m : ℂ)) ≠ 0 := by exact_mod_cast h1m
                have h2mC : (1 + 2 * (k : ℂ) * (m : ℂ)) ≠ 0 := by exact_mod_cast h2m
                have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk_pos.ne'
                have hdenC : (1 - 4 * (k : ℂ) ^ 2 * (m : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hden1
                have hc1_inv : c1⁻¹ = -Complex.I * (k : ℂ) / (1 - 2 * (k : ℂ) * (m : ℂ)) := by
                  rw [hc1_eq]; push_cast
                  apply inv_eq_of_mul_eq_one_right
                  field_simp [hkC, h1mC]
                  linear_combination -Complex.I_sq
                have hc2_inv : c2⁻¹ = Complex.I * (k : ℂ) / (1 + 2 * (k : ℂ) * (m : ℂ)) := by
                  rw [hc2_eq]; push_cast
                  apply inv_eq_of_mul_eq_one_right
                  field_simp [hkC, h2mC]
                  linear_combination -Complex.I_sq
                set s : ℂ := (Real.sin (Real.pi / (2 * (k : ℝ))) : ℂ)
                rw [hc1_inv, hc2_inv]
                simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
                  Complex.ofReal_natCast, Complex.ofReal_sub, Complex.ofReal_one,
                  Complex.ofReal_pow, Complex.ofReal_intCast]
                rw [div_sub_div _ _ h1mC h2mC, mul_div_assoc',
                  div_eq_div_iff (mul_ne_zero h1mC h2mC) hdenC]
                linear_combination
                  (-(2 * (k : ℂ) * s * (1 - 4 * (k : ℂ) ^ 2 * (m : ℂ) ^ 2))) * Complex.I_sq
      simpa [α] using hcalc
    rw [hterm1, hterm2, hcos_int, Complex.real_smul, one_div]
    have hs_ne : Real.sin (Real.pi / (2 * (k : ℝ))) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hu0_pos hu0_lt).ne'
    by_cases hm : m = 0
    · subst hm
      simp only [↓reduceIte, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, sub_zero, div_one]
      have hreal : Real.pi⁻¹ * ((2 : ℝ) -
          (1 / ((k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ)))) *
            (2 * (k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ)))))) = 0 := by
        field_simp [hk_pos.ne', hs_ne, Real.pi_ne_zero]; ring
      simpa [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv,
        Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_zero] using
        congrArg (Complex.ofReal : ℝ → ℂ) hreal
    · simp only [if_neg hm]
      have hm_abs : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
      have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith [sq_abs (m : ℝ)]
      have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      have hden_ne : (1 - 4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2) ≠ 0 := by nlinarith
      have hden_ne2 : (4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1) ≠ 0 := by nlinarith
      set sR : ℝ := Real.sin (Real.pi / (2 * (k : ℝ)))
      have hks_ne : (k : ℝ) * sR ≠ 0 := mul_ne_zero hk_pos.ne' hs_ne
      have hreal : Real.pi⁻¹ * ((0 : ℝ) -
          (1 / ((k : ℝ) * sR) * (2 * (k : ℝ) * sR / (1 - 4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2)))) =
          (2 / Real.pi) / (4 * (k : ℝ) ^ 2 * (m : ℝ) ^ 2 - 1) := by
        field_simp [Real.pi_ne_zero, hks_ne, hden_ne, hden_ne2]
        rw [zero_sub, ← div_neg]
        congr 1
        ring
      have hc := congrArg (Complex.ofReal : ℝ → ℂ) hreal
      push_cast at hc ⊢
      exact hc
  have hsum_coeff : Summable (fourierCoeff g) := by
    have hnat : Summable (fun q : ℕ =>
        ‖(((2 / Real.pi) / (4 * (k : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2 - 1) : ℝ) : ℂ)‖) := by
      have hbase : Summable (fun q : ℕ => (1 : ℝ) / ((q : ℝ) + 1) ^ 2) := by
        refine ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective).congr
          fun q => by simp [Nat.cast_succ, one_div]
      have hdom : Summable (fun q : ℕ => (2 / Real.pi) * (1 / ((q : ℝ) + 1) ^ 2)) :=
        hbase.mul_left (2 / Real.pi)
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_) hdom
      rw [Complex.norm_real, Real.norm_of_nonneg]
      · have hq1 : (1 : ℝ) ≤ ((q : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) q]
        have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        have hden : ((q : ℝ) + 1) ^ 2 ≤ 4 * (k : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2 - 1 := by nlinarith
        rw [div_eq_mul_inv, one_div]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hden) (by positivity)
      · have hq1 : (1 : ℝ) ≤ ((q : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) q]
        have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        have hpos : 0 < 4 * (k : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2 - 1 := by nlinarith
        positivity
    change Summable (fun m : ℤ => fourierCoeff g m)
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · rw [← summable_nat_add_iff 1]
      refine Summable.of_norm (hnat.congr fun q => ?_)
      have hq0 : ((q + 1 : ℕ) : ℤ) ≠ 0 := by positivity
      rw [hcoeff _, if_neg hq0]
      simp [Nat.cast_add, Nat.cast_one]
    · rw [← summable_nat_add_iff 1]
      refine Summable.of_norm (hnat.congr fun q => ?_)
      have hq0 : -((q + 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [hcoeff _, if_neg hq0]
      simp [Nat.cast_add, Nat.cast_one, Int.cast_neg]
      ring_nf
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum_coeff (v : AddCircle Real.pi)
  rw [hg_coe] at hpt
  have hsum_terms : Summable (fun i : ℤ => fourierCoeff g i • fourier i (v : AddCircle Real.pi)) :=
    hpt.summable
  have htsum_eq : (∑' i : ℤ, fourierCoeff g i • fourier i (v : AddCircle Real.pi)) = hfun v := hpt.tsum_eq
  rw [tsum_int_eq_zero_add_tsum_pnat hsum_terms] at htsum_eq
  let F : ℕ → ℂ := fun q =>
    (((4 / Real.pi) * Real.cos (2 * (q : ℝ) * v) / (4 * (k : ℝ) ^ 2 * (q : ℝ) ^ 2 - 1) : ℝ) : ℂ)
  have hpnat_add : (∑' q : ℕ+, fourierCoeff g q • fourier q (v : AddCircle Real.pi)) +
      (∑' q : ℕ+, fourierCoeff g (-q) • fourier (-q) (v : AddCircle Real.pi)) =
      ∑' q : ℕ+, F (q : ℕ) := by
    have hp1 : Summable (fun q : ℕ+ => fourierCoeff g q • fourier q (v : AddCircle Real.pi)) :=
      hsum_terms.comp_injective (fun a b h => Subtype.ext (by omega : (a : ℕ) = (b : ℕ)))
    have hp2 : Summable (fun q : ℕ+ => fourierCoeff g (-q) • fourier (-q) (v : AddCircle Real.pi)) :=
      hsum_terms.comp_injective (fun a b h => Subtype.ext (by omega : (a : ℕ) = (b : ℕ)))
    rw [← hp1.tsum_add hp2]
    refine tsum_congr fun q => ?_
    have hq_pos : (q : ℤ) ≠ 0 := by positivity
    have hqn_ne : -(q : ℤ) ≠ 0 := by omega
    rw [hcoeff q, if_neg hq_pos, hcoeff (-q), if_neg hqn_ne]
    simp only [smul_eq_mul, fourier_coe_apply, Int.cast_neg]
    have ha1 : 2 * (Real.pi : ℂ) * Complex.I * ((q : ℤ) : ℂ) * (v : ℂ) / (Real.pi : ℂ) =
        (((2 * ((q : ℕ) : ℝ) * v : ℝ) : ℂ) * Complex.I) := by
      push_cast; field_simp [Real.pi_ne_zero]
    have ha2 : 2 * (Real.pi : ℂ) * Complex.I * (-((q : ℤ) : ℂ)) * (v : ℂ) / (Real.pi : ℂ) =
        (-(((2 * ((q : ℕ) : ℝ) * v : ℝ) : ℂ) * Complex.I)) := by
      push_cast; field_simp [Real.pi_ne_zero]
    have hcos_e : Complex.exp (((2 * ((q : ℕ) : ℝ) * v : ℝ) : ℂ) * Complex.I) +
        Complex.exp (-(((2 * ((q : ℕ) : ℝ) * v : ℝ) : ℂ) * Complex.I)) =
        2 * ((Real.cos (2 * ((q : ℕ) : ℝ) * v) : ℝ) : ℂ) := by
      rw [Complex.exp_ofReal_mul_I,
        show -(((2 * ((q : ℕ) : ℝ) * v : ℝ) : ℂ) * Complex.I) =
          ((-(2 * ((q : ℕ) : ℝ) * v) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have hneg_sq : (-(q : ℤ) : ℝ) ^ 2 = ((q : ℕ) : ℝ) ^ 2 := by push_cast; ring
    have hpos_sq : ((q : ℤ) : ℝ) = ((q : ℕ) : ℝ) := rfl
    rw [ha1, ha2, hneg_sq, hpos_sq, ← mul_add, hcos_e]
    dsimp [F]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_natCast]
    ring
  rw [hcoeff 0, if_pos rfl, zero_smul, zero_add, hpnat_add] at htsum_eq
  rw [tsum_pnat_eq_tsum_succ (f := F)] at htsum_eq
  have hsum_real : Summable (fun q : ℕ =>
      (4 / Real.pi) * Real.cos (2 * ((q : ℝ) + 1) * v) /
        (4 * (k : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2 - 1)) := by
    have hbase : Summable (fun q : ℕ => (1 : ℝ) / ((q : ℝ) + 1) ^ 2) := by
      refine ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective).congr
        fun q => by simp [Nat.cast_succ, one_div]
    refine Summable.of_norm_bounded (hbase.mul_left (4 / Real.pi)) fun q => ?_
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 4 / Real.pi)]
    have hq1 : (1 : ℝ) ≤ ((q : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) q]
    have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hden_pos : 0 < 4 * (k : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2 - 1 := by nlinarith
    have hden_ge : ((q : ℝ) + 1) ^ 2 ≤ 4 * (k : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2 - 1 := by nlinarith
    rw [abs_of_pos hden_pos, mul_div_assoc]
    calc (4 / Real.pi) * (|Real.cos (2 * ((q : ℝ) + 1) * v)| / (4 * (k : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2 - 1))
        ≤ (4 / Real.pi) * (1 / ((q : ℝ) + 1) ^ 2) := by
          gcongr
          exact Real.abs_cos_le_one _
      _ = (4 / Real.pi) * (1 / ((q : ℝ) + 1) ^ 2) := rfl
  have hhasC : HasSum (fun q : ℕ => F (q + 1)) (hfun v) := by
    rw [← htsum_eq]
    have hsumC : Summable (fun q : ℕ => F (q + 1)) := by
      have hsc := Complex.ofRealCLM.summable hsum_real
      refine hsc.congr fun q => ?_
      dsimp [F]; norm_cast
    exact hsumC.hasSum
  have hre0 := Complex.reCLM.hasSum hhasC
  simp only [hfun, Complex.reCLM_apply, Complex.ofReal_re] at hre0
  refine hre0.congr_fun fun q => ?_
  dsimp [F]
  push_cast
  rfl

lemma hasSum_PkKernel_fourier_zero {k : ℕ} (hk : 2 ≤ k) :
    HasSum (fun q : ℕ => (4 / Real.pi) / (4 * (k : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2 - 1)) (betaK k) := by
  have h0 := hasSum_PkKernel_fourier hk 0
  have hpk0 : PkKernel k 0 = Real.cos (Real.pi / (2 * (k : ℝ))) /
      ((k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ)))) := by
    rw [PkKernel_Icc hk ⟨le_rfl, Real.pi_pos.le⟩, zero_sub, neg_div, Real.cos_neg,
      div_div, mul_comm (2 : ℝ) (k : ℝ)]
  simpa [betaK, hpk0, mul_zero, Real.cos_zero, mul_one] using h0

lemma sampling_error_constant_le {n k : ℕ} (hn : 256 ≤ n) (hk2 : 2 ≤ k) (hk2n : k + 2 ≤ n)
    (hksq : 4 * n ≤ k ^ 2) :
    2 * Real.pi * ((n - k : ℕ) : ℝ) * alphaK k +
      8 * Real.pi * ((n - k : ℕ) : ℝ) * betaK k * (95 / 117 : ℝ) ^ n / (2 * (n : ℝ) - 1) ≤
      (423 / 1000 : ℝ) := by
  have hnR : (256 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hk32 : 32 ≤ k := by nlinarith
  have hk32R : (32 : ℝ) ≤ k := Nat.cast_le.mpr hk32
  have hk_pos : (0 : ℝ) < k := by linarith
  have hm_pos : 0 < n - k := by omega
  have hm_le : ((n - k : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le n k)
  have hm_sq : ((n - k : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 / 4 := by
    have h4n : 4 * (n : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hksq
    linarith
  let u : ℝ := Real.pi / (2 * (k : ℝ))
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hu_hi : u < (31416 / 640000 : ℝ) := by
    dsimp [u]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hu_pi2 : u < Real.pi / 2 := by
    dsimp [u]
    exact div_lt_div_of_pos_left Real.pi_pos zero_lt_two (by linarith)
  have hsin_gt : u - u ^ 3 / 6 < Real.sin u := Real.sin_gt_sub_cube hu_pos
  have hsin_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu_pos (hu_pi2.trans (by linarith))
  have hu2_eq : u ^ 2 = Real.pi ^ 2 / (4 * (k : ℝ) ^ 2) := by
    dsimp [u]; field_simp [hk_pos.ne']; ring
  have hu2_le : u ^ 2 ≤ (1 / 400 : ℝ) := by
    rw [hu2_eq]
    have hk2 : (1024 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hpi2 : Real.pi ^ 2 < 10 := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h1mu : (1 - u ^ 2 / 6) ≥ (2399 / 2400 : ℝ) := by linarith
  have htermA : 2 * Real.pi * ((n - k : ℕ) : ℝ) * alphaK k ≤ (415 / 1000 : ℝ) := by
    unfold alphaK
    change 2 * Real.pi * ((n - k : ℕ) : ℝ) * (1 / ((k : ℝ) * Real.sin u) - 2 / Real.pi) ≤ 415 / 1000
    have hk_u : (k : ℝ) * u = Real.pi / 2 := by dsimp [u]; field_simp [hk_pos.ne']
    have hsin_gt2 : u * (1 - u ^ 2 / 6) < Real.sin u := by linarith
    have hdiff_le : 1 / ((k : ℝ) * Real.sin u) - 2 / Real.pi ≤
        (2 / Real.pi) * (u ^ 2 / 6) / (1 - u ^ 2 / 6) := by
      have h1 : 1 / ((k : ℝ) * Real.sin u) - 2 / Real.pi =
          (2 / Real.pi) * (u - Real.sin u) / Real.sin u := by
        have hku2 : Real.pi = 2 * ((k : ℝ) * u) := by linarith
        field_simp [Real.pi_ne_zero, hk_pos.ne', hsin_pos.ne']
        nlinarith [hk_u]
      rw [h1]
      have hnum : u - Real.sin u < u ^ 3 / 6 := by linarith
      have hden_pos : 0 < u * (1 - u ^ 2 / 6) := by nlinarith
      calc (2 / Real.pi) * (u - Real.sin u) / Real.sin u
          ≤ (2 / Real.pi) * (u ^ 3 / 6) / (u * (1 - u ^ 2 / 6)) := by
            refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum.le (by positivity))
              hden_pos hsin_gt2.le
        _ = (2 / Real.pi) * (u ^ 2 / 6) / (1 - u ^ 2 / 6) := by
            field_simp [hu_pos.ne', (show 1 - u ^ 2 / 6 ≠ 0 by linarith)]
    have hmult : 2 * Real.pi * ((n - k : ℕ) : ℝ) * (1 / ((k : ℝ) * Real.sin u) - 2 / Real.pi) ≤
        ((n - k : ℕ) : ℝ) * (Real.pi ^ 2 / (6 * (k : ℝ) ^ 2)) / (2399 / 2400) := by
      have hstep1 := mul_le_mul_of_nonneg_left hdiff_le (by positivity : 0 ≤ 2 * Real.pi * ((n - k : ℕ) : ℝ))
      refine hstep1.trans ?_
      have hu2_div : u ^ 2 / 6 = Real.pi ^ 2 / (24 * (k : ℝ) ^ 2) := by rw [hu2_eq]; ring
      have hden1mu : 1 - u ^ 2 / 6 ≠ 0 := by linarith
      have hid : 2 * Real.pi * ((n - k : ℕ) : ℝ) * ((2 / Real.pi) * (u ^ 2 / 6) / (1 - u ^ 2 / 6)) =
          ((n - k : ℕ) : ℝ) * (Real.pi ^ 2 / (6 * (k : ℝ) ^ 2)) / (1 - u ^ 2 / 6) := by
        rw [hu2_div]
        field_simp [Real.pi_ne_zero, hk_pos.ne', hden1mu]
        ring
      rw [hid]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) h1mu
    have hprod_le : ((n - k : ℕ) : ℝ) * (Real.pi ^ 2 / (6 * (k : ℝ) ^ 2)) ≤ Real.pi ^ 2 / 24 := by
      have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
      calc ((n - k : ℕ) : ℝ) * (Real.pi ^ 2 / (6 * (k : ℝ) ^ 2))
          ≤ ((k : ℝ) ^ 2 / 4) * (Real.pi ^ 2 / (6 * (k : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hm_sq (by positivity)
        _ = Real.pi ^ 2 / 24 := by field_simp [hk_pos.ne']; ring
    have hpi2_hi : Real.pi ^ 2 ≤ (987 / 100 : ℝ) := by nlinarith
    calc 2 * Real.pi * ((n - k : ℕ) : ℝ) * (1 / ((k : ℝ) * Real.sin u) - 2 / Real.pi)
        ≤ ((n - k : ℕ) : ℝ) * (Real.pi ^ 2 / (6 * (k : ℝ) ^ 2)) / (2399 / 2400) := hmult
      _ ≤ (Real.pi ^ 2 / 24) / (2399 / 2400) := div_le_div_of_nonneg_right hprod_le (by norm_num)
      _ ≤ (987 / 100 / 24) / (2399 / 2400) := div_le_div_of_nonneg_right (by linarith) (by norm_num)
      _ ≤ 415 / 1000 := by norm_num
  have hbeta_lt : betaK k ≤ 2 / Real.pi := by
    unfold betaK
    have hcos_pos : 0 ≤ Real.cos (Real.pi / (2 * (k : ℝ))) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu_pos], hu_pi2.le⟩
    have hdiv_nn : 0 ≤ Real.cos (Real.pi / (2 * (k : ℝ))) / ((k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ)))) :=
      div_nonneg hcos_pos (mul_nonneg hk_pos.le hsin_pos.le)
    linarith
  have hbeta_nn : 0 ≤ betaK k := by
    refine (hasSum_PkKernel_fourier_zero hk2).nonneg fun q => ?_
    have hq1 : (1 : ℝ) ≤ ((q : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) q]
    have hk2sq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hden_pos : 0 < 4 * (k : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2 - 1 := by nlinarith
    positivity
  have hpow_le : (95 / 117 : ℝ) ^ n ≤ (1 / 10000 : ℝ) := by
    have h56 : (95 / 117 : ℝ) ≤ 5 / 6 := by norm_num
    have h2 : (5 / 6 : ℝ) ^ 2 ≤ 7 / 10 := by norm_num
    have h4 : (7 / 10 : ℝ) ^ 4 ≤ 1 / 4 := by norm_num
    have h7 : (1 / 4 : ℝ) ^ 7 ≤ 1 / 10000 := by norm_num
    have hsq : (95 / 117 : ℝ) ^ 2 ≤ 7 / 10 := (pow_le_pow_left₀ (by norm_num) h56 2).trans h2
    have h8 : ((95 / 117 : ℝ) ^ 2) ^ 4 ≤ 1 / 4 := (pow_le_pow_left₀ (by positivity) hsq 4).trans h4
    have h56_le : (95 / 117 : ℝ) ^ 56 ≤ 1 / 10000 := by
      calc (95 / 117 : ℝ) ^ 56 = (((95 / 117 : ℝ) ^ 2) ^ 4) ^ 7 := by rw [← pow_mul, ← pow_mul]
        _ ≤ (1 / 4 : ℝ) ^ 7 := pow_le_pow_left₀ (by positivity) h8 7
        _ ≤ 1 / 10000 := h7
    have h56_n : 56 ≤ n := by omega
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) h56_n).trans h56_le
  have htermB : 8 * Real.pi * ((n - k : ℕ) : ℝ) * betaK k * (95 / 117 : ℝ) ^ n / (2 * (n : ℝ) - 1) ≤
      (8 / 1000 : ℝ) := by
    have h1 : 8 * Real.pi * ((n - k : ℕ) : ℝ) * betaK k ≤ 16 * (n : ℝ) := by
      calc 8 * Real.pi * ((n - k : ℕ) : ℝ) * betaK k
          ≤ 8 * Real.pi * (n : ℝ) * (2 / Real.pi) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hm_le (by positivity)) hbeta_lt hbeta_nn (by positivity)
        _ = 16 * (n : ℝ) := by field_simp [Real.pi_ne_zero]; ring
    have hden_pos : 0 < 2 * (n : ℝ) - 1 := by linarith
    have h2 : 8 * Real.pi * ((n - k : ℕ) : ℝ) * betaK k * (95 / 117 : ℝ) ^ n ≤
        (16 * (n : ℝ)) * (1 / 10000 : ℝ) :=
      mul_le_mul h1 hpow_le (by positivity) (by positivity)
    have hnR : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    calc 8 * Real.pi * ((n - k : ℕ) : ℝ) * betaK k * (95 / 117 : ℝ) ^ n / (2 * (n : ℝ) - 1)
        ≤ (16 * (n : ℝ) * (1 / 10000 : ℝ)) / (2 * (n : ℝ) - 1) := div_le_div_of_nonneg_right h2 hden_pos.le
      _ ≤ 8 / 1000 := by
          rw [div_le_iff₀ hden_pos]
          linarith only [hnR]
  linarith only [htermA, htermB]

end TrigKernelAndFourier

section ExteriorContourShift

noncomputable def sqrtHol (w : ℂ) : ℂ := Complex.exp (Complex.log w / 2)

lemma sqrtHol_sq {w : ℂ} (hw : w ≠ 0) : sqrtHol w ^ 2 = w := by
  unfold sqrtHol
  rw [← Complex.exp_nat_mul]
  have heq : ((2 : ℕ) : ℂ) * (Complex.log w / 2) = Complex.log w := by push_cast; ring
  rw [heq, Complex.exp_log hw]

lemma sqrtHol_norm {w : ℂ} (hw : w ≠ 0) : ‖sqrtHol w‖ = Real.sqrt ‖w‖ := by
  unfold sqrtHol
  rw [Complex.norm_exp, Complex.div_ofNat_re, Complex.log_re,
    Real.sqrt_eq_rpow, Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]
  congr 1; ring

lemma sqrtHol_conj {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    starRingEnd ℂ (sqrtHol w) = sqrtHol (starRingEnd ℂ w) := by
  unfold sqrtHol
  rw [← Complex.exp_conj, map_div₀, map_ofNat, Complex.log_conj w (Complex.slitPlane_arg_ne_pi hw)]

lemma differentiableAt_sqrtHol {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    DifferentiableAt ℂ sqrtHol w :=
  ((Complex.hasDerivAt_log hw).div_const 2).cexp.differentiableAt

lemma inv_one_sub_disk {v : ℂ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hv : ‖v‖ ≤ p) :
    ‖(1 - v)⁻¹ - ((1 - p ^ 2)⁻¹ : ℂ)‖ ≤ p / (1 - p ^ 2) := by
  have h1p2 : 0 < 1 - p ^ 2 := by nlinarith
  have hv_lt1 : ‖v‖ < 1 := hv.trans_lt hp1
  have h1v_ne : 1 - v ≠ 0 := by
    intro h0
    have heq : v = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at hv_lt1
    exact lt_irrefl _ hv_lt1
  have h1v_pos : 0 < ‖1 - v‖ := norm_pos_iff.mpr h1v_ne
  have hsub : (1 - v)⁻¹ - ((1 - p ^ 2 : ℝ)⁻¹ : ℂ) =
      (v - ((p ^ 2 : ℝ) : ℂ)) / ((1 - v) * ((1 - p ^ 2 : ℝ) : ℂ)) := by
    have h1pC : ((1 - p ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1p2.ne'
    field_simp [h1v_ne, h1pC]
    push_cast; ring
  have hnorm_sub : (1 - v)⁻¹ - ((1 - p ^ 2)⁻¹ : ℂ) =
      (v - ((p ^ 2 : ℝ) : ℂ)) / ((1 - v) * ((1 - p ^ 2 : ℝ) : ℂ)) := by
    simpa using hsub
  rw [hnorm_sub, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1p2.le]
  rw [div_le_div_iff₀ (mul_pos h1v_pos h1p2) h1p2]
  have hsq : ‖v - ((p ^ 2 : ℝ) : ℂ)‖ ^ 2 ≤ (p * ‖1 - v‖) ^ 2 := by
    have h1 : ‖v - ((p ^ 2 : ℝ) : ℂ)‖ ^ 2 = ‖v‖ ^ 2 - 2 * p ^ 2 * v.re + p ^ 4 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have h2 : ‖1 - v‖ ^ 2 = 1 - 2 * v.re + ‖v‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub]
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hv_sq : ‖v‖ ^ 2 ≤ p ^ 2 := by nlinarith [norm_nonneg v]
    nlinarith [sq_nonneg p]
  have hle : ‖v - ((p ^ 2 : ℝ) : ℂ)‖ ≤ p * ‖1 - v‖ := by
    nlinarith [norm_nonneg (v - ((p ^ 2 : ℝ) : ℂ)), mul_nonneg hp0 (norm_nonneg (1 - v))]
  nlinarith

lemma A_disk_bounds {m : ℕ} (hm : 1 ≤ m) (η : Fin m → ℂ) (hη : ∀ j, ‖η j‖ ≤ 1)
    {t : ℂ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (ht : ‖t‖ ≤ p) :
    let A : ℂ := (m : ℂ)⁻¹ * ∑ j : Fin m, (1 - η j * t)⁻¹
    (1 + p)⁻¹ ≤ A.re ∧ (1 + p)⁻¹ ≤ ‖A‖ ∧ ‖A‖ ≤ (1 - p)⁻¹ ∧ A ∈ Complex.slitPlane := by
  intro A
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1p2 : 0 < 1 - p ^ 2 := by nlinarith
  have hball : ‖A - ((1 - p ^ 2)⁻¹ : ℂ)‖ ≤ p / (1 - p ^ 2) := by
    have hdiff : A - ((1 - p ^ 2)⁻¹ : ℂ) =
        (m : ℂ)⁻¹ * ∑ j : Fin m, ((1 - η j * t)⁻¹ - ((1 - p ^ 2)⁻¹ : ℂ)) := by
      dsimp [A]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_sub, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
    rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
    calc (m : ℝ)⁻¹ * ‖∑ j : Fin m, ((1 - η j * t)⁻¹ - ((1 - p ^ 2)⁻¹ : ℂ))‖
        ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, ‖(1 - η j * t)⁻¹ - ((1 - p ^ 2)⁻¹ : ℂ)‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (m : ℝ)⁻¹ * ∑ _j : Fin m, (p / (1 - p ^ 2)) := by
          gcongr with j _
          refine inv_one_sub_disk hp0 hp1 ?_
          calc ‖η j * t‖ = ‖η j‖ * ‖t‖ := norm_mul _ _
            _ ≤ 1 * p := mul_le_mul (hη j) ht (norm_nonneg t) zero_le_one
            _ = p := one_mul p
      _ = p / (1 - p ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hm_pos.ne']
  have hre_sub : |(A - ((1 - p ^ 2)⁻¹ : ℂ)).re| ≤ p / (1 - p ^ 2) :=
    (Complex.abs_re_le_norm _).trans hball
  have hre : (1 + p)⁻¹ ≤ A.re := by
    have hre1 := (abs_le.mp hre_sub).1
    have hc : (((1 - p ^ 2)⁻¹ : ℂ)).re = (1 - p ^ 2)⁻¹ := by norm_cast
    rw [Complex.sub_re, hc] at hre1
    have hid : (1 - p ^ 2)⁻¹ - p / (1 - p ^ 2) = (1 + p)⁻¹ := by
      have hp10 : 1 + p ≠ 0 := by linarith
      field_simp [h1p2.ne', hp10]; ring
    linarith
  have hnorm_lo : (1 + p)⁻¹ ≤ ‖A‖ := hre.trans (Complex.re_le_norm A)
  have hnorm_hi : ‖A‖ ≤ (1 - p)⁻¹ := by
    have htri : ‖A‖ ≤ ‖((1 - p ^ 2)⁻¹ : ℂ)‖ + ‖A - ((1 - p ^ 2)⁻¹ : ℂ)‖ := by
      calc ‖A‖ = ‖((1 - p ^ 2)⁻¹ : ℂ) + (A - ((1 - p ^ 2)⁻¹ : ℂ))‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    have hc : ‖((1 - p ^ 2)⁻¹ : ℂ)‖ = (1 - p ^ 2)⁻¹ := by
      norm_cast; exact abs_of_pos (inv_pos.mpr h1p2)
    have hid : (1 - p ^ 2)⁻¹ + p / (1 - p ^ 2) = (1 - p)⁻¹ := by
      have hm1 : 1 - p ≠ 0 := by linarith
      field_simp [h1p2.ne', hm1]; ring
    linarith
  have hslit : A ∈ Complex.slitPlane :=
    Or.inl (lt_of_lt_of_le (inv_pos.mpr (by linarith)) hre)
  exact ⟨hre, hnorm_lo, hnorm_hi, hslit⟩

lemma B_disk_bounds {m : ℕ} (η : Fin m → ℂ) (hη : ∀ j, ‖η j‖ ≤ 1)
    {t : ℂ} {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p < 1) (ht : ‖t‖ ≤ p) :
    let B : ℂ := ∏ j : Fin m, (1 - η j * t)
    (1 - p) ^ m ≤ ‖B‖ ∧ ‖B‖ ≤ (1 + p) ^ m ∧ B ≠ 0 := by
  intro B
  have hfac : ∀ j : Fin m, 1 - p ≤ ‖1 - η j * t‖ ∧ ‖1 - η j * t‖ ≤ 1 + p := by
    intro j
    have hpt : ‖η j * t‖ ≤ p := by
      calc ‖η j * t‖ = ‖η j‖ * ‖t‖ := norm_mul _ _
        _ ≤ 1 * p := mul_le_mul (hη j) ht (norm_nonneg t) zero_le_one
        _ = p := one_mul p
    refine ⟨?_, ?_⟩
    · have h1 : ‖(1 : ℂ)‖ - ‖η j * t‖ ≤ ‖1 - η j * t‖ := norm_sub_norm_le _ _
      rw [norm_one] at h1; linarith
    · calc ‖1 - η j * t‖ ≤ ‖(1 : ℂ)‖ + ‖η j * t‖ := norm_sub_le _ _
        _ ≤ 1 + p := by rw [norm_one]; linarith
  have hlo : (1 - p) ^ m ≤ ‖B‖ := by
    dsimp [B]
    rw [norm_prod]
    calc (1 - p) ^ m = ∏ _j : Fin m, (1 - p) := by simp
      _ ≤ ∏ j : Fin m, ‖1 - η j * t‖ :=
          Finset.prod_le_prod (fun _ _ => by linarith) (fun j _ => (hfac j).1)
  have hhi : ‖B‖ ≤ (1 + p) ^ m := by
    dsimp [B]
    rw [norm_prod]
    calc ∏ j : Fin m, ‖1 - η j * t‖
        ≤ ∏ _j : Fin m, (1 + p) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => (hfac j).2)
      _ = (1 + p) ^ m := by simp
  have hne : B ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (pow_pos (by linarith) m) hlo)
  exact ⟨hlo, hhi, hne⟩

noncomputable def B_fun {m : ℕ} (η : Fin m → ℂ) (t : ℂ) : ℂ := ∏ j : Fin m, (1 - η j * t)

noncomputable def A_fun {m : ℕ} (η : Fin m → ℂ) (t : ℂ) : ℂ :=
  (m : ℂ)⁻¹ * ∑ j : Fin m, (1 - η j * t)⁻¹

lemma differentiableAt_B_fun {m : ℕ} (η : Fin m → ℂ) (t : ℂ) :
    DifferentiableAt ℂ (B_fun η) t := by
  unfold B_fun
  fun_prop

lemma differentiableAt_A_fun {m : ℕ} (η : Fin m → ℂ) (hη : ∀ j, ‖η j‖ ≤ 1)
    {t : ℂ} (ht : ‖t‖ < 1) :
    DifferentiableAt ℂ (A_fun η) t := by
  unfold A_fun
  refine DifferentiableAt.const_mul ?_ _
  refine DifferentiableAt.fun_sum fun j _ => ?_
  refine ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)).inv ?_
  intro h0
  have h1 : η j * t = 1 := (sub_eq_zero.mp h0).symm
  have hn : ‖η j * t‖ = 1 := by rw [h1, norm_one]
  rw [norm_mul] at hn
  have hlt : ‖η j‖ * ‖t‖ < 1 := by
    calc ‖η j‖ * ‖t‖ ≤ 1 * ‖t‖ := mul_le_mul_of_nonneg_right (hη j) (norm_nonneg t)
      _ = ‖t‖ := one_mul _
      _ < 1 := ht
  linarith

lemma prod_linear_eval_scale {m : ℕ} (η : Fin m → ℂ) {z : ℂ} (hz : z ≠ 0) :
    (∏ j : Fin m, (z - η j)) = z ^ m * B_fun η (z⁻¹) := by
  unfold B_fun
  have hpow : z ^ m = ∏ _j : Fin m, z := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  field_simp [hz]

lemma sum_inv_sub_scale {m : ℕ} (η : Fin m → ℂ) {z : ℂ} (hz : z ≠ 0) :
    (∑ j : Fin m, 1 / (z - η j)) = (m : ℂ) / z * A_fun η (z⁻¹) := by
  unfold A_fun
  by_cases hm : m = 0
  · subst hm; simp
  · have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    rw [← mul_assoc, div_mul_eq_mul_div, mul_comm (m : ℂ) _, inv_mul_cancel₀ hmC,
      one_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hzj : z - η j = 0
    · have heq : z = η j := sub_eq_zero.mp hzj
      have h1 : 1 - η j * z⁻¹ = 0 := by rw [← heq, mul_inv_cancel₀ hz, sub_self]
      simp [hzj, h1]
    · have h1 : 1 - η j * z⁻¹ ≠ 0 := by
        intro h0
        apply hzj
        have : η j * z⁻¹ = 1 := (sub_eq_zero.mp h0).symm
        calc z - η j = z * (1 - η j * z⁻¹) := by field_simp [hz]
          _ = 0 := by rw [this, sub_self, mul_zero]
      field_simp [hz, hzj, h1]

private lemma differentiableAt_modeHol {m k q : ℕ} (hm1 : 1 ≤ m) (η ηs : Fin m → ℂ)
    (hη : ∀ j, ‖η j‖ ≤ 1) (hηs : ∀ j, ‖ηs j‖ ≤ 1) {r : ℝ} (hr_pos : 0 < r) (hrC_ne : (r : ℂ) ≠ 0)
    {n : ℕ} {ω : ℂ} (hω0 : ω ≠ 0)
    (ht1_le : ‖((r : ℂ) * ω)⁻¹‖ ≤ 1 / r) (ht1_lt1 : 1 / r < 1)
    (ht2_le : ‖ω / (r : ℂ)‖ ≤ 9 / 10) :
    DifferentiableAt ℂ (fun ω : ℂ =>
      ω ^ (-(2 * (n : ℤ) * (q : ℤ)) - 1) *
        A_fun η (((r : ℂ) * ω)⁻¹) ^ (k * q) *
        sqrtHol (A_fun η (((r : ℂ) * ω)⁻¹)) *
        B_fun η (((r : ℂ) * ω)⁻¹) ^ (-(q : ℤ)) *
        A_fun ηs (ω / (r : ℂ)) ^ (-(k * (q : ℤ))) *
        sqrtHol (A_fun ηs (ω / (r : ℂ))) *
        B_fun ηs (ω / (r : ℂ)) ^ q) ω := by
  have ht1_lt : ‖((r : ℂ) * ω)⁻¹‖ < 1 := ht1_le.trans_lt ht1_lt1
  have ht2_lt : ‖ω / (r : ℂ)‖ < 1 := ht2_le.trans_lt (by norm_num)
  have hA1 := A_disk_bounds hm1 η hη (by positivity : 0 ≤ 1 / r) ht1_lt1 ht1_le
  have hA2 := A_disk_bounds hm1 ηs hηs (by norm_num : (0 : ℝ) ≤ 9 / 10) (by norm_num) ht2_le
  have hB1 := B_disk_bounds η hη (by positivity : 0 ≤ 1 / r) ht1_lt1 ht1_le
  have hA2_ne : A_fun ηs (ω / (r : ℂ)) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (inv_pos.mpr (by positivity)) hA2.2.1)
  have ht1_diff : DifferentiableAt ℂ (fun x : ℂ => ((r : ℂ) * x)⁻¹) ω :=
    ((differentiableAt_const _).mul differentiableAt_id).inv (mul_ne_zero hrC_ne hω0)
  have ht2_diff : DifferentiableAt ℂ (fun x : ℂ => x / (r : ℂ)) ω :=
    differentiableAt_id.div_const _
  have hdA1 : DifferentiableAt ℂ (fun x : ℂ => A_fun η (((r : ℂ) * x)⁻¹)) ω :=
    DifferentiableAt.comp (g := A_fun η) ω (differentiableAt_A_fun η hη ht1_lt) ht1_diff
  have hdA2 : DifferentiableAt ℂ (fun x : ℂ => A_fun ηs (x / (r : ℂ))) ω :=
    DifferentiableAt.comp (g := A_fun ηs) ω (differentiableAt_A_fun ηs hηs ht2_lt) ht2_diff
  have hdB1 : DifferentiableAt ℂ (fun x : ℂ => B_fun η (((r : ℂ) * x)⁻¹)) ω :=
    DifferentiableAt.comp (g := B_fun η) ω (differentiableAt_B_fun η (((r : ℂ) * ω)⁻¹)) ht1_diff
  have hdB2 : DifferentiableAt ℂ (fun x : ℂ => B_fun ηs (x / (r : ℂ))) ω :=
    DifferentiableAt.comp (g := B_fun ηs) ω (differentiableAt_B_fun ηs (ω / (r : ℂ))) ht2_diff
  have hd1 : DifferentiableAt ℂ (fun x : ℂ => x ^ (-(2 * (n : ℤ) * (q : ℤ)) - 1)) ω :=
    (differentiableAt_id (𝕜 := ℂ)).zpow (Or.inl hω0)
  have hd2 : DifferentiableAt ℂ (fun x : ℂ => A_fun η (((r : ℂ) * x)⁻¹) ^ (k * q)) ω :=
    hdA1.pow _
  have hd3 : DifferentiableAt ℂ (fun x : ℂ => sqrtHol (A_fun η (((r : ℂ) * x)⁻¹))) ω :=
    DifferentiableAt.comp (g := sqrtHol) ω (differentiableAt_sqrtHol hA1.2.2.2) hdA1
  have hd4 : DifferentiableAt ℂ (fun x : ℂ => B_fun η (((r : ℂ) * x)⁻¹) ^ (-(q : ℤ))) ω :=
    hdB1.zpow (Or.inl hB1.2.2)
  have hd5 : DifferentiableAt ℂ (fun x : ℂ => A_fun ηs (x / (r : ℂ)) ^ (-(k * (q : ℤ)))) ω :=
    hdA2.zpow (Or.inl hA2_ne)
  have hd6 : DifferentiableAt ℂ (fun x : ℂ => sqrtHol (A_fun ηs (x / (r : ℂ)))) ω :=
    DifferentiableAt.comp (g := sqrtHol) ω (differentiableAt_sqrtHol hA2.2.2.2) hdA2
  have hd7 : DifferentiableAt ℂ (fun x : ℂ => B_fun ηs (x / (r : ℂ)) ^ q) ω :=
    hdB2.pow _
  exact (((((hd1.mul hd2).mul hd3).mul hd4).mul hd5).mul hd6).mul hd7

private lemma exterior_contour_mode_le {m k : ℕ} (hm : 2 ≤ m) (_hk : 2 ≤ k)
    (η : Fin m → ℂ) (hη : ∀ j, ‖η j‖ ≤ 1) {q : ℕ} (_hq : 1 ≤ q) {r : ℝ} (hr : 2 ≤ r) :
    let n : ℕ := m + k
    let P_tilde : ℂ[X] := ∏ j : Fin m, (X - Polynomial.C (η j))
    let V_tilde : ℂ → ℂ := fun z => ∑ j : Fin m, 1 / (z - η j)
    ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((‖V_tilde ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ : ℝ) : ℂ) *
        Complex.exp (((2 * (q : ℝ) *
          ((k : ℝ) * Complex.arg (V_tilde ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) -
            Complex.arg (P_tilde.eval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))) : ℝ) * Complex.I)‖ ≤
      2 * Real.pi * (4 * (m : ℝ) / r) * ((95 / 117 : ℝ) * (2 / r) ^ 2) ^ (n * q) := by
  intro n P_tilde V_tilde
  have hm1 : 1 ≤ m := by omega
  have hr_pos : 0 < r := by linarith
  have hrC_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  let ηs : Fin m → ℂ := fun j => starRingEnd ℂ (η j)
  have hηs : ∀ j, ‖ηs j‖ ≤ 1 := fun j => by simpa [ηs] using hη j
  let modeHol : ℂ → ℂ := fun ω =>
    ω ^ (-(2 * (n : ℤ) * (q : ℤ)) - 1) *
      A_fun η (((r : ℂ) * ω)⁻¹) ^ (k * q) *
      sqrtHol (A_fun η (((r : ℂ) * ω)⁻¹)) *
      B_fun η (((r : ℂ) * ω)⁻¹) ^ (-(q : ℤ)) *
      A_fun ηs (ω / (r : ℂ)) ^ (-(k * (q : ℤ))) *
      sqrtHol (A_fun ηs (ω / (r : ℂ))) *
      B_fun ηs (ω / (r : ℂ)) ^ q
  let c : ℝ := 9 / 10
  let r₂ : ℝ := c * r
  have hr₂_ge : 1 ≤ r₂ := by dsimp [r₂, c]; nlinarith
  have hr₂_lt : r₂ < r := by dsimp [r₂, c]; nlinarith
  have hc_pos : 0 < c := by dsimp [c]; norm_num
  have h_inv_norm : ∀ ω : ℂ, 1 ≤ ‖ω‖ → ‖((r : ℂ) * ω)⁻¹‖ ≤ 1 / r := fun ω hω => by
    rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, one_div]
    exact inv_anti₀ hr_pos (le_mul_of_one_le_right hr_pos.le hω)
  have h_div_norm : ∀ ω : ℂ, ‖ω‖ ≤ r₂ → ‖ω / (r : ℂ)‖ ≤ c := fun ω hω => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_le_iff₀ hr_pos]
    simpa [r₂] using hω
  have hcont_ann : ContinuousOn modeHol (closedBall (0 : ℂ) r₂ \ ball (0 : ℂ) 1) := by
    intro ω hω
    have hω_hi : ‖ω‖ ≤ r₂ := by simpa [mem_closedBall, dist_zero_right] using hω.1
    have hω_lo : 1 ≤ ‖ω‖ := by simpa [mem_ball, dist_zero_right] using hω.2
    have hω0 : ω ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hω_lo)
    exact (differentiableAt_modeHol hm1 η ηs hη hηs hr_pos hrC_ne hω0
      (h_inv_norm ω hω_lo) (by rw [div_lt_one hr_pos]; linarith)
      (h_div_norm ω hω_hi)).continuousAt.continuousWithinAt
  have hdiff_ann : ∀ ω ∈ (ball (0 : ℂ) r₂ \ closedBall (0 : ℂ) 1), DifferentiableAt ℂ modeHol ω := by
    intro ω hω
    have hω_hi : ‖ω‖ ≤ r₂ := (by simpa [mem_ball, dist_zero_right] using hω.1 : ‖ω‖ < r₂).le
    have hω_lo : 1 ≤ ‖ω‖ := (not_le.mp (by simpa [mem_closedBall, dist_zero_right] using hω.2)).le
    have hω0 : ω ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hω_lo)
    exact differentiableAt_modeHol hm1 η ηs hη hηs hr_pos hrC_ne hω0
      (h_inv_norm ω hω_lo) (by rw [div_lt_one hr_pos]; linarith) (h_div_norm ω hω_hi)
  have hcauchy : (∮ ω in C(0, 1), modeHol ω) = ∮ ω in C(0, r₂), modeHol ω :=
    (Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable (c := (0 : ℂ))
      zero_lt_one hr₂_ge Set.countable_empty hcont_ann (fun ω hω => hdiff_ann ω hω.1)).symm
  -- Rewrite the LHS integral in terms of ∮ ω in C(0, 1), modeHol ω:
  have hpt_mode : ∀ θ : ℝ,
      ((‖V_tilde ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ : ℝ) : ℂ) *
        Complex.exp (((2 * (q : ℝ) *
          ((k : ℝ) * Complex.arg (V_tilde ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) -
            Complex.arg (P_tilde.eval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))) : ℝ) * Complex.I) =
      (-Complex.I * ((m : ℂ) / (r : ℂ))) *
        (deriv (circleMap 0 1) θ * modeHol (circleMap 0 1 θ)) := by
    intro θ
    let ω : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    let z : ℂ := (r : ℂ) * ω
    have hω_norm : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
    have hz0 : z ≠ 0 := mul_ne_zero hrC_ne hω0
    have hω_conj : starRingEnd ℂ ω = ω⁻¹ := by
      refine eq_inv_of_mul_eq_one_right ?_
      rw [Complex.mul_conj', hω_norm, Complex.ofReal_one, one_pow]
    have hderiv_cm : deriv (circleMap 0 1) θ = Complex.I * ω := by
      rw [(hasDerivAt_circleMap 0 1 θ).deriv]
      simp [ω, circleMap]; ring
    have hcm_eq : circleMap 0 1 θ = ω := by simp [ω, circleMap]
    rw [hcm_eq, hderiv_cm]
    have hVz : V_tilde z = ((m : ℂ) / z) * A_fun η (z⁻¹) := sum_inv_sub_scale η hz0
    have hPz : P_tilde.eval z = z ^ m * B_fun η (z⁻¹) := by
      dsimp [P_tilde]
      rw [eval_prod]
      simp only [eval_sub, eval_X, eval_C]
      exact prod_linear_eval_scale η hz0
    have h_z_inv : ‖z⁻¹‖ ≤ 1 / r := by
      rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hω_norm, mul_one, one_div]
    have hA1 := A_disk_bounds hm1 η hη (by positivity : 0 ≤ 1 / r) (by rw [div_lt_one hr_pos]; linarith) h_z_inv
    have hB1 := B_disk_bounds η hη (by positivity : 0 ≤ 1 / r) (by rw [div_lt_one hr_pos]; linarith) h_z_inv
    have hA1_ne : A_fun η (z⁻¹) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (inv_pos.mpr (by positivity)) hA1.2.1)
    have hVz_ne : V_tilde z ≠ 0 := by
      rw [hVz]; exact mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hz0) hA1_ne
    have hPz_ne : P_tilde.eval z ≠ 0 := by
      rw [hPz]; exact mul_ne_zero (pow_ne_zero m hz0) hB1.2.2
    have hV_phase : (Complex.exp (((2 * (k : ℝ) * (q : ℝ) * Complex.arg (V_tilde z) : ℝ) : ℂ) * Complex.I)) =
        (V_tilde z / starRingEnd ℂ (V_tilde z)) ^ (k * q) := by
      have harg := Complex.norm_mul_exp_arg_mul_I (V_tilde z)
      have hnV : ((‖V_tilde z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hVz_ne)
      have hcarg : starRingEnd ℂ (V_tilde z) =
          ((‖V_tilde z‖ : ℝ) : ℂ) * Complex.exp (-((Complex.arg (V_tilde z) : ℝ) : ℂ) * Complex.I) := by
        nth_rw 1 [← harg]
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
        ring_nf
      have hrat : V_tilde z / starRingEnd ℂ (V_tilde z) =
          Complex.exp (((2 * Complex.arg (V_tilde z) : ℝ) : ℂ) * Complex.I) := by
        nth_rw 1 [← harg]
        rw [hcarg, mul_div_mul_left _ _ hnV, ← Complex.exp_sub]
        congr 1; push_cast; ring
      rw [hrat, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hP_phase : (Complex.exp (((-(2 : ℝ) * (q : ℝ) * Complex.arg (P_tilde.eval z) : ℝ) : ℂ) * Complex.I)) =
        (starRingEnd ℂ (P_tilde.eval z) / P_tilde.eval z) ^ q := by
      have harg := Complex.norm_mul_exp_arg_mul_I (P_tilde.eval z)
      have hnP : ((‖P_tilde.eval z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hPz_ne)
      have hcarg : starRingEnd ℂ (P_tilde.eval z) =
          ((‖P_tilde.eval z‖ : ℝ) : ℂ) * Complex.exp (-((Complex.arg (P_tilde.eval z) : ℝ) : ℂ) * Complex.I) := by
        nth_rw 1 [← harg]
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
        ring_nf
      have hrat : starRingEnd ℂ (P_tilde.eval z) / P_tilde.eval z =
          Complex.exp (((-(2 : ℝ) * Complex.arg (P_tilde.eval z) : ℝ) : ℂ) * Complex.I) := by
        nth_rw 2 [← harg]
        rw [hcarg, mul_div_mul_left _ _ hnP, ← Complex.exp_sub]
        congr 1; push_cast; ring
      rw [hrat, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hinv_z : starRingEnd ℂ (z⁻¹) = ω / (r : ℂ) := by
      rw [map_inv₀, map_mul, Complex.conj_ofReal, hω_conj]; field_simp [hrC_ne, hω0]
    have hA_conj : starRingEnd ℂ (A_fun η (z⁻¹)) = A_fun ηs (ω / (r : ℂ)) := by
      unfold A_fun
      rw [map_mul, map_inv₀, map_natCast, map_sum, ← hinv_z]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_inv₀, map_sub, map_one, map_mul]
    have hB_conj : starRingEnd ℂ (B_fun η (z⁻¹)) = B_fun ηs (ω / (r : ℂ)) := by
      unfold B_fun
      rw [map_prod, ← hinv_z]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_sub, map_one, map_mul]
    have hV_norm : ((‖V_tilde z‖ : ℝ) : ℂ) =
        ((m : ℂ) / (r : ℂ)) * sqrtHol (A_fun η (z⁻¹)) * sqrtHol (A_fun ηs (ω / (r : ℂ))) := by
      have hn_eq : ‖V_tilde z‖ = (m : ℝ) / r * ‖A_fun η (z⁻¹)‖ := by
        rw [hVz, norm_mul, norm_div, Complex.norm_natCast, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le, hω_norm, mul_one]
      rw [hn_eq]
      have hs_eq : sqrtHol (A_fun η (z⁻¹)) * sqrtHol (A_fun ηs (ω / (r : ℂ))) =
          ((‖A_fun η (z⁻¹)‖ : ℝ) : ℂ) := by
        have hslit : A_fun η (z⁻¹) ∈ Complex.slitPlane := hA1.2.2.2
        rw [← hA_conj, ← sqrtHol_conj hslit, Complex.mul_conj']
        rw [sqrtHol_norm hA1_ne]; norm_cast; rw [Real.sq_sqrt (norm_nonneg _)]
      push_cast; rw [mul_assoc, hs_eq]
    have hV_conj : starRingEnd ℂ (V_tilde z) = ((m : ℂ) * ω / (r : ℂ)) * A_fun ηs (ω / (r : ℂ)) := by
      rw [hVz, map_mul, map_div₀, map_natCast, map_mul, Complex.conj_ofReal, hω_conj, hA_conj]
      field_simp [hrC_ne, hω0]
    have hP_conj : starRingEnd ℂ (P_tilde.eval z) = ((r : ℂ) ^ m * ω ^ (-(m : ℤ))) * B_fun ηs (ω / (r : ℂ)) := by
      rw [hPz, map_mul, map_pow, map_mul, Complex.conj_ofReal, hω_conj, hB_conj,
        mul_pow, inv_pow, ← zpow_natCast ω m, ← zpow_neg]
    have hexp_split : Complex.exp (((2 * (q : ℝ) *
          ((k : ℝ) * Complex.arg (V_tilde z) - Complex.arg (P_tilde.eval z))) : ℝ) * Complex.I) =
        (V_tilde z / starRingEnd ℂ (V_tilde z)) ^ (k * q) *
          (starRingEnd ℂ (P_tilde.eval z) / P_tilde.eval z) ^ q := by
      rw [← hV_phase, ← hP_phase, ← Complex.exp_add]
      congr 1; push_cast; ring
    change ((‖V_tilde z‖ : ℝ) : ℂ) *
        Complex.exp (((2 * (q : ℝ) * ((k : ℝ) * Complex.arg (V_tilde z) - Complex.arg (P_tilde.eval z))) : ℝ) * Complex.I) =
      (-Complex.I * ((m : ℂ) / (r : ℂ))) * ((Complex.I * ω) * modeHol ω)
    rw [hexp_split, hV_norm, hV_conj, hVz, hP_conj, hPz]
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hω_m_ne : ω ^ m ≠ 0 := pow_ne_zero m hω0
    have hz_rew : z = (r : ℂ) * ω := rfl
    have hA2_ne : A_fun ηs (ω / (r : ℂ)) ≠ 0 := by
      rw [← hA_conj]; exact (map_ne_zero (starRingEnd ℂ)).mpr hA1_ne
    have hVR : ((m : ℂ) / z * A_fun η (z⁻¹)) / (((m : ℂ) * ω / (r : ℂ)) * A_fun ηs (ω / (r : ℂ))) =
        ω ^ (-2 : ℤ) * (A_fun η (((r : ℂ) * ω)⁻¹) / A_fun ηs (ω / (r : ℂ))) := by
      rw [hz_rew, zpow_neg, zpow_two]
      field_simp [hmC, hrC_ne, hω0, hA2_ne]
    have hPR : ((r : ℂ) ^ m * ω ^ (-(m : ℤ))) * B_fun ηs (ω / (r : ℂ)) / (z ^ m * B_fun η (z⁻¹)) =
        ω ^ (-(2 * (m : ℤ))) * (B_fun ηs (ω / (r : ℂ)) / B_fun η (((r : ℂ) * ω)⁻¹)) := by
      rw [hz_rew, mul_pow]
      have hr_m_ne : (r : ℂ) ^ m ≠ 0 := pow_ne_zero m hrC_ne
      field_simp [hr_m_ne, hω_m_ne, hB1.2.2]
      rw [show (-(2 * (m : ℤ))) = -(m : ℤ) + -(m : ℤ) by ring, zpow_add₀ hω0, zpow_neg, zpow_natCast]
      field_simp [hω_m_ne]
    rw [hVR, show (r : ℂ) ^ m * ω ^ (-(m : ℤ)) * B_fun ηs (ω / (r : ℂ)) / (z ^ m * B_fun η (z⁻¹)) =
        ω ^ (-(2 * (m : ℤ))) * (B_fun ηs (ω / (r : ℂ)) / B_fun η (((r : ℂ) * ω)⁻¹)) from hPR]
    dsimp only [modeHol]
    have hII : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    have hω_pow_comb : ω * ω ^ (-(2 * (n : ℤ) * (q : ℤ)) - 1) =
        (ω ^ (-2 : ℤ)) ^ (k * q) * (ω ^ (-(2 * (m : ℤ)))) ^ q := by
      have hn_eq : (n : ℤ) = (m : ℤ) + (k : ℤ) := Nat.cast_add m k
      rw [← zpow_one_add₀ hω0, ← zpow_natCast (ω ^ (-2 : ℤ)), ← zpow_mul,
        ← zpow_natCast (ω ^ (-(2 * (m : ℤ)))), ← zpow_mul, ← zpow_add₀ hω0]
      congr 1; rw [hn_eq]; push_cast; ring
    have hA_pow_comb : (A_fun η (((r : ℂ) * ω)⁻¹) / A_fun ηs (ω / (r : ℂ))) ^ (k * q) =
        A_fun η (((r : ℂ) * ω)⁻¹) ^ (k * q) * A_fun ηs (ω / (r : ℂ)) ^ (-(k * (q : ℤ))) := by
      rw [div_eq_mul_inv, mul_pow, inv_pow, ← zpow_natCast (A_fun ηs _), ← zpow_neg]
      congr 1
    have hB_pow_comb : (B_fun ηs (ω / (r : ℂ)) / B_fun η (((r : ℂ) * ω)⁻¹)) ^ q =
        B_fun η (((r : ℂ) * ω)⁻¹) ^ (-(q : ℤ)) * B_fun ηs (ω / (r : ℂ)) ^ q := by
      rw [div_eq_mul_inv, mul_pow, inv_pow, ← zpow_natCast (B_fun η _), ← zpow_neg, mul_comm]
    rw [mul_pow, mul_pow, hA_pow_comb, hB_pow_comb]
    calc ((m : ℂ) / (r : ℂ) * sqrtHol (A_fun η (z⁻¹)) * sqrtHol (A_fun ηs (ω / (r : ℂ)))) *
          ((ω ^ (-2 : ℤ)) ^ (k * q) * (A_fun η (((r : ℂ) * ω)⁻¹) ^ (k * q) * A_fun ηs (ω / (r : ℂ)) ^ (-(k * (q : ℤ)))) *
          ((ω ^ (-(2 * (m : ℤ)))) ^ q * (B_fun η (((r : ℂ) * ω)⁻¹) ^ (-(q : ℤ)) * B_fun ηs (ω / (r : ℂ)) ^ q)))
        = ((m : ℂ) / (r : ℂ)) *
          ((ω ^ (-2 : ℤ)) ^ (k * q) * (ω ^ (-(2 * (m : ℤ)))) ^ q) *
          A_fun η (((r : ℂ) * ω)⁻¹) ^ (k * q) * sqrtHol (A_fun η (((r : ℂ) * ω)⁻¹)) *
          B_fun η (((r : ℂ) * ω)⁻¹) ^ (-(q : ℤ)) * A_fun ηs (ω / (r : ℂ)) ^ (-(k * (q : ℤ))) *
          sqrtHol (A_fun ηs (ω / (r : ℂ))) * B_fun ηs (ω / (r : ℂ)) ^ q := by
            rw [show z⁻¹ = ((r : ℂ) * ω)⁻¹ from rfl]; ring
      _ = (-Complex.I * ((m : ℂ) / (r : ℂ))) * (Complex.I * ω *
          (ω ^ (-(2 * (n : ℤ) * (q : ℤ)) - 1) * A_fun η (((r : ℂ) * ω)⁻¹) ^ (k * q) *
          sqrtHol (A_fun η (((r : ℂ) * ω)⁻¹)) * B_fun η (((r : ℂ) * ω)⁻¹) ^ (-(q : ℤ)) *
          A_fun ηs (ω / (r : ℂ)) ^ (-(k * (q : ℤ))) * sqrtHol (A_fun ηs (ω / (r : ℂ))) *
          B_fun ηs (ω / (r : ℂ)) ^ q)) := by
            rw [← hω_pow_comb]
            calc ((m : ℂ) / (r : ℂ)) * (ω * ω ^ (-(2 * (n : ℤ) * (q : ℤ)) - 1)) *
                  A_fun η (((r : ℂ) * ω)⁻¹) ^ (k * q) * sqrtHol (A_fun η (((r : ℂ) * ω)⁻¹)) *
                  B_fun η (((r : ℂ) * ω)⁻¹) ^ (-(q : ℤ)) * A_fun ηs (ω / (r : ℂ)) ^ (-(k * (q : ℤ))) *
                  sqrtHol (A_fun ηs (ω / (r : ℂ))) * B_fun ηs (ω / (r : ℂ)) ^ q
                = ((-Complex.I) * Complex.I) * ((m : ℂ) / (r : ℂ)) *
                  (ω * ω ^ (-(2 * (n : ℤ) * (q : ℤ)) - 1)) *
                  A_fun η (((r : ℂ) * ω)⁻¹) ^ (k * q) * sqrtHol (A_fun η (((r : ℂ) * ω)⁻¹)) *
                  B_fun η (((r : ℂ) * ω)⁻¹) ^ (-(q : ℤ)) * A_fun ηs (ω / (r : ℂ)) ^ (-(k * (q : ℤ))) *
                  sqrtHol (A_fun ηs (ω / (r : ℂ))) * B_fun ηs (ω / (r : ℂ)) ^ q := by rw [hII, one_mul]
              _ = _ := by ring
  have hint_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((‖V_tilde ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ : ℝ) : ℂ) *
        Complex.exp (((2 * (q : ℝ) *
          ((k : ℝ) * Complex.arg (V_tilde ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) -
            Complex.arg (P_tilde.eval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))) : ℝ) * Complex.I)) =
      (-Complex.I * ((m : ℂ) / (r : ℂ))) * (∮ ω in C(0, 1), modeHol ω) := by
    simp_rw [hpt_mode, intervalIntegral.integral_const_mul]
    rfl
  rw [hint_eq, hcauchy, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div,
    Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hr₂_pos : 0 < r₂ := by dsimp [r₂]; positivity
  let M : ℝ := r₂⁻¹ * (4 * ((95 / 117 : ℝ) * (2 / r) ^ 2) ^ (n * q))
  have hbound_r₂ : ∀ ω ∈ Metric.sphere (0 : ℂ) r₂, ‖modeHol ω‖ ≤ M := by
    intro ω hω
    have hωn : ‖ω‖ = r₂ := by simpa [mem_sphere_zero_iff_norm] using hω
    have hω0 : ω ≠ 0 := norm_pos_iff.mp (hωn.symm ▸ hr₂_pos)
    let p₁ : ℝ := 1 / (c * r ^ 2)
    have hp₁0 : 0 ≤ p₁ := by dsimp [p₁]; positivity
    have hp₁_lt : p₁ < 1 := by
      dsimp [p₁, c]; rw [div_lt_one (by positivity)]; nlinarith
    have ht1_norm : ‖((r : ℂ) * ω)⁻¹‖ ≤ p₁ := by
      rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hωn]
      dsimp [p₁, r₂]; rw [one_div]; ring_nf; rfl
    have ht2_norm : ‖ω / (r : ℂ)‖ ≤ c := h_div_norm ω hωn.le
    have hA1 := A_disk_bounds hm1 η hη hp₁0 hp₁_lt ht1_norm
    have hA2 := A_disk_bounds hm1 ηs hηs hc_pos.le (by dsimp [c]; norm_num) ht2_norm
    have hB1 := B_disk_bounds η hη hp₁0 hp₁_lt ht1_norm
    have hB2 := B_disk_bounds ηs hηs hc_pos.le (by dsimp [c]; norm_num) ht2_norm
    have hA1_ne : A_fun η (((r : ℂ) * ω)⁻¹) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (inv_pos.mpr (by positivity)) hA1.2.1)
    have hA2_ne : A_fun ηs (ω / (r : ℂ)) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (inv_pos.mpr (by positivity)) hA2.2.1)
    have hsqrt_bd : ‖sqrtHol (A_fun η (((r : ℂ) * ω)⁻¹))‖ * ‖sqrtHol (A_fun ηs (ω / (r : ℂ)))‖ ≤ 4 := by
      rw [sqrtHol_norm hA1_ne, sqrtHol_norm hA2_ne, ← Real.sqrt_mul (norm_nonneg _)]
      refine (Real.sqrt_le_sqrt (mul_le_mul hA1.2.2.1 hA2.2.2.1 (norm_nonneg _) (by positivity))).trans ?_
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      have hp₁_le : p₁ ≤ 1 / (4 * c) := by
        dsimp [p₁]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
      have h1mc : (1 - c) = (1 / 10 : ℝ) := by dsimp [c]; norm_num
      have h1mp : 1 - p₁ ≥ (13 / 18 : ℝ) := by
        have h1 : 1 / (4 * c) = 5 / 18 := by dsimp [c]; norm_num
        linarith
      rw [← mul_inv, inv_le_comm₀ (mul_pos (by linarith only [h1mp]) (by dsimp [c]; norm_num)) (by positivity), h1mc]
      nlinarith only [h1mp]
    have hmain_bd : ‖ω ^ (-(2 * (n : ℤ) * (q : ℤ)) - 1)‖ *
        ‖A_fun η (((r : ℂ) * ω)⁻¹) ^ (k * q)‖ *
        ‖B_fun η (((r : ℂ) * ω)⁻¹) ^ (-(q : ℤ))‖ *
        ‖A_fun ηs (ω / (r : ℂ)) ^ (-(k * (q : ℤ)))‖ *
        ‖B_fun ηs (ω / (r : ℂ)) ^ q‖ ≤
        r₂⁻¹ * ((95 / 117 : ℝ) * (2 / r) ^ 2) ^ (n * q) := by
      rw [norm_zpow, norm_pow, norm_zpow, norm_zpow, norm_pow, hωn]
      have hω_split : r₂ ^ (-(2 * (n : ℤ) * (q : ℤ)) - 1) =
          r₂⁻¹ * (r₂ ^ (-2 : ℤ)) ^ (n * q) := by
        rw [sub_eq_add_neg, zpow_add₀ hr₂_pos.ne', zpow_neg_one, mul_comm _ r₂⁻¹,
          ← zpow_natCast (r₂ ^ (-2 : ℤ)), ← zpow_mul]
        congr 2; push_cast; ring
      rw [hω_split]
      have hA1_pow : ‖A_fun η (((r : ℂ) * ω)⁻¹)‖ ^ (k * q) ≤ ((1 - p₁)⁻¹) ^ (k * q) :=
        pow_le_pow_left₀ (norm_nonneg _) hA1.2.2.1 _
      have hB1_pow : ‖B_fun η (((r : ℂ) * ω)⁻¹)‖ ^ (-(q : ℤ)) ≤ ((1 - p₁)⁻¹) ^ (m * q) := by
        rw [zpow_neg, zpow_natCast, inv_pow, mul_comm m q]
        exact inv_anti₀ (pow_pos (by linarith only [hp₁_lt]) _)
          (calc (1 - p₁) ^ (q * m) = ((1 - p₁) ^ m) ^ q := by rw [← pow_mul, mul_comm]
            _ ≤ ‖B_fun η (((r : ℂ) * ω)⁻¹)‖ ^ q := pow_le_pow_left₀ (pow_nonneg (by linarith only [hp₁_lt]) _) hB1.1 q)
      have hA2_pow : ‖A_fun ηs (ω / (r : ℂ))‖ ^ (-(k * (q : ℤ))) ≤ (1 + c) ^ (k * q) := by
        rw [zpow_neg, ← inv_zpow, zpow_mul, zpow_natCast, zpow_natCast]
        have hinv : ‖A_fun ηs (ω / (r : ℂ))‖⁻¹ ≤ 1 + c :=
          (inv_anti₀ (inv_pos.mpr (by linarith)) hA2.2.1).trans_eq (inv_inv _)
        rw [← pow_mul]
        exact pow_le_pow_left₀ (by positivity) hinv _
      have hB2_pow : ‖B_fun ηs (ω / (r : ℂ))‖ ^ q ≤ (1 + c) ^ (m * q) := by
        calc ‖B_fun ηs (ω / (r : ℂ))‖ ^ q ≤ ((1 + c) ^ m) ^ q := pow_le_pow_left₀ (norm_nonneg _) hB2.2.1 q
          _ = (1 + c) ^ (m * q) := by rw [← pow_mul]
      have hbase_le : (1 - p₁)⁻¹ * (1 + c) * r₂ ^ (-2 : ℤ) ≤ (95 / 117 : ℝ) * (2 / r) ^ 2 := by
        rw [zpow_neg, show r₂ ^ (2 : ℤ) = r₂ ^ 2 by norm_cast, ← inv_pow]
        dsimp [r₂, p₁]
        have hcr : c * r ^ 2 - 1 > 0 := by dsimp [c]; nlinarith
        have hdens : 0 < c ^ 2 * r ^ 2 - c := by dsimp [c]; nlinarith
        have hid : (1 - 1 / (c * r ^ 2))⁻¹ * (1 + c) * (c * r)⁻¹ ^ 2 = (1 + c) / (c ^ 2 * r ^ 2 - c) := by
          field_simp [hc_pos.ne', hr_pos.ne', hcr.ne', hdens.ne']
        rw [hid, div_le_iff₀ hdens]
        dsimp [c]
        have hr2_pos : 0 < r ^ 2 := by positivity
        have hr2_ge : 4 ≤ r ^ 2 := by nlinarith only [hr]
        rw [div_pow, show (95 / 117 : ℝ) * (2 ^ 2 / r ^ 2) * ((9 / 10) ^ 2 * r ^ 2 - 9 / 10) =
            ((95 / 117 : ℝ) * 4 * ((9 / 10) ^ 2 * r ^ 2 - 9 / 10)) / r ^ 2 by ring,
          le_div_iff₀ hr2_pos]
        linarith only [hr2_ge]
      calc r₂⁻¹ * (r₂ ^ (-2 : ℤ)) ^ (n * q) * ‖A_fun η (((r : ℂ) * ω)⁻¹)‖ ^ (k * q) *
            ‖B_fun η (((r : ℂ) * ω)⁻¹)‖ ^ (-(q : ℤ)) * ‖A_fun ηs (ω / (r : ℂ))‖ ^ (-(k * (q : ℤ))) *
            ‖B_fun ηs (ω / (r : ℂ))‖ ^ q
          ≤ r₂⁻¹ * (r₂ ^ (-2 : ℤ)) ^ (n * q) * ((1 - p₁)⁻¹) ^ (k * q) * ((1 - p₁)⁻¹) ^ (m * q) *
              (1 + c) ^ (k * q) * (1 + c) ^ (m * q) := by
            gcongr
        _ = r₂⁻¹ * ((1 - p₁)⁻¹ * (1 + c) * r₂ ^ (-2 : ℤ)) ^ (n * q) := by
            have hnq : n * q = k * q + m * q := by dsimp [n]; ring
            rw [hnq, pow_add, pow_add, mul_pow, mul_pow]
            ring
        _ ≤ r₂⁻¹ * ((95 / 117 : ℝ) * (2 / r) ^ 2) ^ (n * q) := by
            gcongr
    dsimp only [modeHol]
    simp only [norm_mul]
    calc ‖ω ^ (-(2 * (n : ℤ) * (q : ℤ)) - 1)‖ * ‖A_fun η (((r : ℂ) * ω)⁻¹) ^ (k * q)‖ *
          ‖sqrtHol (A_fun η (((r : ℂ) * ω)⁻¹))‖ * ‖B_fun η (((r : ℂ) * ω)⁻¹) ^ (-(q : ℤ))‖ *
          ‖A_fun ηs (ω / (r : ℂ)) ^ (-(k * (q : ℤ)))‖ * ‖sqrtHol (A_fun ηs (ω / (r : ℂ)))‖ *
          ‖B_fun ηs (ω / (r : ℂ)) ^ q‖
        = (‖ω ^ (-(2 * (n : ℤ) * (q : ℤ)) - 1)‖ * ‖A_fun η (((r : ℂ) * ω)⁻¹) ^ (k * q)‖ *
            ‖B_fun η (((r : ℂ) * ω)⁻¹) ^ (-(q : ℤ))‖ * ‖A_fun ηs (ω / (r : ℂ)) ^ (-(k * (q : ℤ)))‖ *
            ‖B_fun ηs (ω / (r : ℂ)) ^ q‖) *
          (‖sqrtHol (A_fun η (((r : ℂ) * ω)⁻¹))‖ * ‖sqrtHol (A_fun ηs (ω / (r : ℂ)))‖) := by ring
      _ ≤ (r₂⁻¹ * ((95 / 117 : ℝ) * (2 / r) ^ 2) ^ (n * q)) * 4 :=
          mul_le_mul hmain_bd hsqrt_bd (by positivity) (by positivity)
      _ = M := by dsimp [M]; ring
  have hcint : ‖∮ ω in C(0, r₂), modeHol ω‖ ≤ 2 * Real.pi * r₂ * M := by
    simpa [abs_of_pos hr₂_pos] using
      circleIntegral.norm_integral_le_of_norm_le_const' (c := (0 : ℂ)) (R := r₂)
        (fun ω hω => hbound_r₂ ω (by simpa [abs_of_pos hr₂_pos] using hω))
  calc (m : ℝ) / r * ‖∮ ω in C(0, r₂), modeHol ω‖
      ≤ (m : ℝ) / r * (2 * Real.pi * r₂ * M) := mul_le_mul_of_nonneg_left hcint (by positivity)
    _ = 2 * Real.pi * (4 * (m : ℝ) / r) * ((95 / 117 : ℝ) * (2 / r) ^ 2) ^ (n * q) := by
        dsimp [M]
        field_simp [hr_pos.ne', hr₂_pos.ne']

lemma annulus_mode_integral_bound {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k)
    {R T : ℝ} (hR : 0 < R) (hT : 2 * R ≤ T) (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ R) :
    let n : ℕ := m + k
    let P : ℂ[X] := ∏ j : Fin m, (X - Polynomial.C (ξ j))
    let V : ℂ → ℂ := fun z => ∑ j : Fin m, 1 / (z - ξ j)
    IntegrableOn (fun z : ℂ => ‖V z‖ * (PkKernel k ((k : ℝ) * Complex.arg (V z) - Complex.arg (P.eval z)) - 2 / Real.pi))
      (ball (0 : ℂ) T \ closedBall (0 : ℂ) (2 * R)) ∧
    (1 / 2 : ℝ) * ∫ z in (ball (0 : ℂ) T \ closedBall (0 : ℂ) (2 * R)),
      ‖V z‖ * (PkKernel k ((k : ℝ) * Complex.arg (V z) - Complex.arg (P.eval z)) - 2 / Real.pi) ≤
      8 * Real.pi * (m : ℝ) * R * betaK k * (95 / 117 : ℝ) ^ n / (2 * (n : ℝ) - 1) := by
  intro n P V
  have hm1 : 1 ≤ m := by omega
  let Aset : Set ℂ := ball (0 : ℂ) T \ closedBall (0 : ℂ) (2 * R)
  have hA_meas : MeasurableSet Aset := measurableSet_ball.diff measurableSet_closedBall
  let f : ℂ → ℝ := fun z => ‖V z‖ * (PkKernel k ((k : ℝ) * Complex.arg (V z) - Complex.arg (P.eval z)) - 2 / Real.pi)
  have hf_meas : Measurable f := by
    dsimp [f, V, PkKernel, P]
    fun_prop
  have hf_bd : ∀ z ∈ Aset, |f z| ≤ ((m : ℝ) / R) * (alphaK k + 2 / Real.pi) := by
    intro z hz
    have hz_gt : 2 * R < ‖z‖ := not_le.mp (by simpa [mem_closedBall, dist_zero_right] using hz.2)
    have hVz : ‖V z‖ ≤ (m : ℝ) / R := by
      dsimp [V]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j : Fin m, ‖1 / (z - ξ j)‖
          ≤ ∑ _j : Fin m, R⁻¹ := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [one_div, norm_inv]
            refine inv_anti₀ hR ?_
            have := norm_sub_norm_le z (ξ j)
            linarith [hξ j]
        _ = (m : ℝ) / R := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]
    have hpk_bd : |PkKernel k ((k : ℝ) * Complex.arg (V z) - Complex.arg (P.eval z)) - 2 / Real.pi| ≤
        alphaK k + 2 / Real.pi := by
      have h1 : PkKernel k ((k : ℝ) * Complex.arg (V z) - Complex.arg (P.eval z)) - 2 / Real.pi ≤ alphaK k :=
        PkKernel_sub_two_div_pi_le hk _
      have h0 : 0 ≤ PkKernel k ((k : ℝ) * Complex.arg (V z) - Complex.arg (P.eval z)) := by
        unfold PkKernel
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k)) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      have ha : 0 ≤ alphaK k := by
        have hku : (k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ))) ≤ Real.pi / 2 := by
          have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
          have hsin_lt : Real.sin (Real.pi / (2 * (k : ℝ))) ≤ Real.pi / (2 * (k : ℝ)) :=
            (Real.sin_lt (by positivity)).le
          calc (k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ))) ≤ (k : ℝ) * (Real.pi / (2 * (k : ℝ))) :=
              mul_le_mul_of_nonneg_left hsin_lt hk_pos.le
            _ = Real.pi / 2 := by field_simp [hk_pos.ne']
        have hsp : 0 < (k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ))) := by
          have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
          have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
          have hlt : Real.pi / (2 * (k : ℝ)) < Real.pi := div_lt_self Real.pi_pos (by linarith)
          exact mul_pos hk_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt)
        unfold alphaK
        rw [sub_nonneg, div_le_div_iff₀ Real.pi_pos hsp]
        linarith
      have hpi2_pos : 0 < 2 / Real.pi := by positivity
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    dsimp [f]
    rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul hVz hpk_bd (abs_nonneg _) (by positivity)
  have hf_int : IntegrableOn f Aset := by
    have hfin_vol : volume Aset < ⊤ :=
      (measure_mono (Set.sdiff_subset : Aset ⊆ ball (0 : ℂ) T)).trans_lt (measure_ball_lt_top)
    refine (integrableOn_const (C := ((m : ℝ) / R) * (alphaK k + 2 / Real.pi)) (hs := hfin_vol.ne)).mono'
      hf_meas.aestronglyMeasurable ?_
    rw [ae_restrict_iff' hA_meas]
    exact Filter.Eventually.of_forall fun z hz => by simpa [Real.norm_eq_abs] using hf_bd z hz
  refine ⟨hf_int, ?_⟩
  let η : Fin m → ℂ := fun j => ξ j / (R : ℂ)
  have hη : ∀ j : Fin m, ‖η j‖ ≤ 1 := fun j => by
    dsimp [η]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_le_one hR]
    exact hξ j
  let P_tilde : ℂ[X] := ∏ j : Fin m, (X - Polynomial.C (η j))
  let V_tilde : ℂ → ℂ := fun z => ∑ j : Fin m, 1 / (z - η j)
  have hRC_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hV_scale : ∀ w : ℂ, V ((R : ℂ) * w) = (((R⁻¹ : ℝ) : ℂ) * V_tilde w) := by
    intro w
    dsimp [V, V_tilde]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hw : w - η j = 0
    · have hw' : (R : ℂ) * w - ξ j = 0 := by
        have h1 : w = ξ j / (R : ℂ) := sub_eq_zero.mp hw
        rw [h1, mul_div_cancel₀ _ hRC_ne, sub_self]
      simp [hw, hw']
    · have hw' : (R : ℂ) * w - ξ j ≠ 0 := by
        intro h0
        apply hw
        have h1 : (R : ℂ) * w = ξ j := sub_eq_zero.mp h0
        dsimp [η]; rw [← h1, mul_comm (R : ℂ) w, mul_div_cancel_right₀ w hRC_ne, sub_self]
      push_cast [η]
      field_simp [hRC_ne, hw, hw']
  have hP_scale : ∀ w : ℂ, P.eval ((R : ℂ) * w) = (((R ^ m : ℝ) : ℂ) * P_tilde.eval w) := by
    intro w
    dsimp [P, P_tilde]
    rw [eval_prod, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    have hpow : ((R ^ m : ℝ) : ℂ) = ∏ _j : Fin m, (R : ℂ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.ofReal_pow]
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp [η]; rw [mul_sub, mul_div_cancel₀ _ hRC_ne]
  have hV_norm_scale : ∀ w : ℂ, ‖V ((R : ℂ) * w)‖ = R⁻¹ * ‖V_tilde w‖ := fun w => by
    rw [hV_scale, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
  have hV_arg_scale : ∀ w : ℂ, Complex.arg (V ((R : ℂ) * w)) = Complex.arg (V_tilde w) := fun w => by
    rw [hV_scale, Complex.arg_real_mul _ (inv_pos.mpr hR)]
  have hP_arg_scale : ∀ w : ℂ, Complex.arg (P.eval ((R : ℂ) * w)) = Complex.arg (P_tilde.eval w) := fun w => by
    rw [hP_scale, Complex.arg_real_mul _ (pow_pos hR m)]
  have hpol_eq : ∀ p : ℝ × ℝ,
      ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) = Complex.polarCoord.symm p := fun p => by
    rw [Complex.polarCoord_symm_apply, Complex.exp_ofReal_mul_I]
  let Box : Set (ℝ × ℝ) := Set.Ioo (2 * R) T ×ˢ Set.Ioo (-Real.pi) Real.pi
  let gPol : ℝ × ℝ → ℝ := fun p => p.1 * f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
  have hgPol_meas : Measurable gPol := by
    dsimp [gPol]
    exact measurable_fst.mul (hf_meas.comp
      ((Complex.continuous_ofReal.comp continuous_fst).measurable.mul
        ((Complex.continuous_ofReal.comp continuous_snd).measurable.mul measurable_const).cexp))
  have hgPol_int : IntegrableOn gPol Box := by
    have hBox_vol : volume Box < ⊤ := by
      dsimp [Box]
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top
    let Cbox : ℝ := T * (((m : ℝ) / R) * (alphaK k + 2 / Real.pi))
    refine (integrableOn_const (C := Cbox) (hs := hBox_vol.ne)).mono' hgPol_meas.aestronglyMeasurable ?_
    rw [ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)]
    refine Filter.Eventually.of_forall fun p hp => ?_
    have hp1_pos : 0 < p.1 := by linarith [hp.1.1]
    have hz_norm : ‖(p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)‖ = p.1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp1_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hz_mem : (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) ∈ Aset := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_zero_right, hz_norm]; exact hp.1.2
      · rw [mem_closedBall, dist_zero_right, hz_norm]; exact not_le_of_gt hp.1.1
    dsimp [gPol]
    rw [abs_mul, abs_of_pos hp1_pos]
    exact mul_le_mul hp.1.2.le (hf_bd _ hz_mem) (abs_nonneg _) (by linarith [hp.1.2])
  have hpol_id : ∫ z in Aset, f z = ∫ p in Box, gPol p := by
    rw [← MeasureTheory.integral_indicator hA_meas, ← Complex.integral_comp_polarCoord_symm]
    have hcongr_ind : ∀ p : ℝ × ℝ,
        (Complex.polarCoord.target).indicator
          (fun p => p.1 • Aset.indicator f (Complex.polarCoord.symm p)) p =
        Box.indicator gPol p := by
      intro p
      by_cases hp : p ∈ Complex.polarCoord.target
      · have hp_pos : 0 < p.1 := hp.1
        have hp_ang : p.2 ∈ Set.Ioo (-Real.pi) Real.pi := hp.2
        have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
          rw [Complex.norm_polarCoord_symm, abs_of_pos hp_pos]
        rw [indicator_of_mem hp, smul_eq_mul]
        by_cases hA : Complex.polarCoord.symm p ∈ Aset
        · have hp1_mem : p.1 ∈ Set.Ioo (2 * R) T := by
            have hlt : ‖Complex.polarCoord.symm p‖ < T := by
              simpa [mem_ball, dist_zero_right] using hA.1
            have hgt : 2 * R < ‖Complex.polarCoord.symm p‖ :=
              not_le.mp (by simpa [mem_closedBall, dist_zero_right] using hA.2)
            rw [hn] at hlt hgt
            exact ⟨hgt, hlt⟩
          rw [indicator_of_mem hA, indicator_of_mem (show p ∈ Box from ⟨hp1_mem, hp_ang⟩)]
          dsimp [gPol]
          rw [hpol_eq p]
        · have hnBox : p ∉ Box := fun hB => hA
            ⟨by rw [mem_ball, dist_zero_right, hn]; exact hB.1.2,
             by rw [mem_closedBall, dist_zero_right, hn]; exact not_le_of_gt hB.1.1⟩
          rw [indicator_of_notMem hA, mul_zero, indicator_of_notMem hnBox]
      · have hnBox : p ∉ Box := fun hB => by
          rw [Complex.polarCoord_target] at hp
          dsimp [Box] at hB
          exact hp ⟨by change (0 : ℝ) < p.1; linarith [hB.1.1, hR], hB.2⟩
        rw [indicator_of_notMem hp, indicator_of_notMem hnBox]
    change ∫ p : ℝ × ℝ in Complex.polarCoord.target,
        p.1 • Aset.indicator f (Complex.polarCoord.symm p) = ∫ p in Box, gPol p
    rw [← MeasureTheory.integral_indicator Complex.polarCoord.open_target.measurableSet]
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hcongr_ind)]
    exact MeasureTheory.integral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)
  have hprod_id : ∫ p in Box, gPol p =
      ∫ ρ in Set.Ioo (2 * R) T,
        ρ * ∫ θ in Set.Ioo (-Real.pi) Real.pi, f ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    have hgPol_prod : IntegrableOn gPol (Set.Ioo (2 * R) T ×ˢ Set.Ioo (-Real.pi) Real.pi)
        (volume.prod volume) := by
      simpa [Measure.volume_eq_prod, Box] using hgPol_int
    dsimp only [Box]
    rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod gPol hgPol_prod]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun ρ _ => ?_
    simpa [gPol] using MeasureTheory.integral_const_mul (μ := volume.restrict (Set.Ioo (-Real.pi) Real.pi))
      ρ (fun θ : ℝ => f ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
  let C_ρ : ℝ := 8 * Real.pi * (m : ℝ) * betaK k * (95 / 117 : ℝ) ^ n
  have hC_ρ_nn : 0 ≤ C_ρ := by
    have hbeta_nn : 0 ≤ betaK k := by
      refine (hasSum_PkKernel_fourier_zero hk).nonneg fun q => ?_
      have hq1 : (1 : ℝ) ≤ ((q : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) q]
      have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by
        have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
      have hden_pos : 0 < 4 * (k : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2 - 1 := by nlinarith
      positivity
    dsimp [C_ρ]
    positivity
  have hslice_bd : ∀ ρ ∈ Set.Ioo (2 * R) T,
      ρ * ∫ θ in Set.Ioo (-Real.pi) Real.pi, f ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ≤
        C_ρ * (2 * R / ρ) ^ (2 * n) := by
    intro ρ hρ
    have hρ_pos : 0 < ρ := by linarith [hρ.1]
    let r : ℝ := ρ / R
    have hr : 2 ≤ r := by dsimp [r]; rw [le_div_iff₀ hR]; linarith [hρ.1]
    let φ : ℝ → ℝ := fun θ => f ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    have hφ_per : Function.Periodic φ (2 * Real.pi) := fun θ => by
      dsimp [φ]
      have hexp : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I) := by
        push_cast
        rw [add_mul, Complex.exp_add,
          show (2 * (Real.pi : ℂ)) * Complex.I = 2 * Real.pi * Complex.I by ring,
          Complex.exp_two_pi_mul_I, mul_one]
      rw [hexp]
    have hφ_bd : ∀ θ : ℝ, |φ θ| ≤ ((m : ℝ) / R) * (alphaK k + 2 / Real.pi) := fun θ => by
      apply hf_bd
      have hz_norm : ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = ρ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_zero_right, hz_norm]; exact hρ.2
      · rw [mem_closedBall, dist_zero_right, hz_norm]; exact not_le_of_gt hρ.1
    have hφ_shift : ∫ θ in Set.Ioo (-Real.pi) Real.pi, φ θ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ := by
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      have h1 := hφ_per.intervalIntegral_add_eq (-Real.pi) 0
      simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using h1
    rw [hφ_shift, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    let vθ : ℝ → ℝ := fun θ =>
      (k : ℝ) * Complex.arg (V ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) -
        Complex.arg (P.eval ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
    let Fq : ℕ → ℝ → ℝ := fun q θ =>
      -((4 / Real.pi) / (4 * (k : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2 - 1)) *
        (‖V ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ *
          Real.cos (2 * ((q : ℝ) + 1) * vθ θ))
    have hpt_sum : ∀ θ : ℝ, (∑' q : ℕ, Fq q θ) = φ θ := fun θ => by
      have hhs := (hasSum_PkKernel_fourier hk (vθ θ)).neg.mul_left
        ‖V ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖
      rw [show ‖V ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ *
          -(2 / Real.pi - PkKernel k (vθ θ)) = φ θ by dsimp [φ, f, vθ]; ring] at hhs
      have hhs' : HasSum (fun q : ℕ => Fq q θ) (φ θ) :=
        hhs.congr_fun fun q => by dsimp [Fq]; ring
      exact hhs'.tsum_eq
    have hVz_bd : ∀ θ : ℝ, ‖V ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ (m : ℝ) / R := fun θ => by
      dsimp [V]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j : Fin m, ‖1 / ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ξ j)‖
          ≤ ∑ _j : Fin m, R⁻¹ := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [one_div, norm_inv]
            refine inv_anti₀ hR ?_
            have hz_norm : ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = ρ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
                Complex.norm_exp_ofReal_mul_I, mul_one]
            have := norm_sub_norm_le ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (ξ j)
            linarith [hξ j, hρ.1]
        _ = (m : ℝ) / R := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]
    have hFq_den_pos : ∀ q : ℕ, 0 < 4 * (k : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2 - 1 := fun q => by
      have hq1 : (1 : ℝ) ≤ ((q : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) q]
      have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by
        have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
      nlinarith
    have hm_exp : Measurable fun θ : ℝ => (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
      measurable_const.mul ((Complex.continuous_ofReal.measurable.mul measurable_const).cexp)
    have hm_V : Measurable V := by dsimp [V]; fun_prop
    have hm_P : Measurable (fun z : ℂ => P.eval z) := P.continuous.measurable
    have hm_vθ : Measurable vθ :=
      (measurable_const.mul (Complex.measurable_arg.comp (hm_V.comp hm_exp))).sub
        (Complex.measurable_arg.comp (hm_P.comp hm_exp))
    have hFq_int : ∀ q : ℕ, Integrable (Fq q) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
      intro q
      have hFm : Measurable (Fq q) :=
        measurable_const.mul ((hm_V.comp hm_exp).norm.mul
          (Real.continuous_cos.measurable.comp (measurable_const.mul hm_vθ)))
      let c_q : ℝ := ((4 / Real.pi) / (4 * (k : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2 - 1)) * ((m : ℝ) / R)
      refine (integrableOn_const (C := c_q) (hs := measure_Ioc_lt_top.ne)).mono' hFm.aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun θ => ?_
      dsimp [Fq, c_q]
      have hden_pos := hFq_den_pos q
      rw [abs_mul, abs_neg, abs_of_pos (by positivity), abs_mul,
        abs_of_nonneg (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (norm_nonneg _)).trans
          (by simpa [mul_one] using hVz_bd θ)) (by positivity)
    have hFq_norm_le : ∀ q : ℕ, ∫ θ in Set.Ioc 0 (2 * Real.pi), ‖Fq q θ‖ ≤
        (2 * Real.pi * ((m : ℝ) / R)) * ((4 / Real.pi) / (4 * (k : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2 - 1)) := by
      intro q
      have hden_pos := hFq_den_pos q
      let c_q : ℝ := ((4 / Real.pi) / (4 * (k : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2 - 1)) * ((m : ℝ) / R)
      calc ∫ θ in Set.Ioc 0 (2 * Real.pi), ‖Fq q θ‖
          ≤ ∫ _θ in Set.Ioc 0 (2 * Real.pi), c_q := by
            refine setIntegral_mono (hFq_int q).norm (integrableOn_const (hs := measure_Ioc_lt_top.ne)) fun θ => ?_
            dsimp [Fq, c_q]
            rw [abs_mul, abs_neg, abs_of_pos (by positivity), abs_mul,
              abs_of_nonneg (norm_nonneg _)]
            exact mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (norm_nonneg _)).trans
                (by simpa [mul_one] using hVz_bd θ)) (by positivity)
        _ = (2 * Real.pi * ((m : ℝ) / R)) * ((4 / Real.pi) / (4 * (k : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2 - 1)) := by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le (by positivity), sub_zero, smul_eq_mul]
            dsimp [c_q]; ring
    have hFq_sum : Summable fun q : ℕ => ∫ θ in Set.Ioc 0 (2 * Real.pi), ‖Fq q θ‖ := by
      refine Summable.of_nonneg_of_le
        (fun q => integral_nonneg fun _ => norm_nonneg _)
        hFq_norm_le
        ((hasSum_PkKernel_fourier_zero hk).summable.mul_left _)
    have htsum_int : ∫ θ in Set.Ioc 0 (2 * Real.pi), φ θ =
        ∑' q : ℕ, ∫ θ in Set.Ioc 0 (2 * Real.pi), Fq q θ := by
      rw [show (fun θ => φ θ) = (fun θ => ∑' q : ℕ, Fq q θ) from funext fun θ => (hpt_sum θ).symm]
      exact (MeasureTheory.integral_tsum_of_summable_integral_norm hFq_int hFq_sum).symm
    rw [htsum_int, ← tsum_mul_left]
    let Mq : ℕ → ℝ := fun q =>
      ((4 / Real.pi) / (4 * (k : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2 - 1)) *
        (8 * Real.pi * (m : ℝ) * (95 / 117 : ℝ) ^ n * (2 * R / ρ) ^ (2 * n))
    have hq_bd : ∀ q : ℕ, ρ * ∫ θ in Set.Ioc 0 (2 * Real.pi), Fq q θ ≤ Mq q := by
      intro q
      have hden_pos := hFq_den_pos q
      have hρ_eq : (ρ : ℂ) = (R : ℂ) * (r : ℂ) := by
        dsimp [r]; push_cast; field_simp [hR.ne']
      let cq : ℝ := (4 / Real.pi) / (4 * (k : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2 - 1)
      have hcq_nn : 0 ≤ cq := by dsimp [cq]; positivity
      let gqC : ℝ → ℂ := fun θ =>
        ((‖V_tilde ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ : ℝ) : ℂ) *
          Complex.exp (((2 * ((q + 1 : ℕ) : ℝ) *
            ((k : ℝ) * Complex.arg (V_tilde ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) -
              Complex.arg (P_tilde.eval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))) : ℝ) * Complex.I)
      have hm_exp_r : Measurable fun θ : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
        measurable_const.mul ((Complex.continuous_ofReal.measurable.mul measurable_const).cexp)
      have hm_Vt : Measurable V_tilde := by dsimp [V_tilde]; fun_prop
      have hm_Pt : Measurable (fun z : ℂ => P_tilde.eval z) := P_tilde.continuous.measurable
      have hgqC_meas : Measurable gqC :=
        (Complex.continuous_ofReal.measurable.comp (hm_Vt.comp hm_exp_r).norm).mul
          ((Complex.continuous_ofReal.measurable.comp
            (measurable_const.mul
              ((measurable_const.mul (Complex.measurable_arg.comp (hm_Vt.comp hm_exp_r))).sub
                (Complex.measurable_arg.comp (hm_Pt.comp hm_exp_r))))).mul measurable_const).cexp
      have hgqC_int : Integrable gqC (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
        refine (integrableOn_const (C := R * ((m : ℝ) / R)) (hs := measure_Ioc_lt_top.ne)).mono'
          hgqC_meas.aestronglyMeasurable ?_
        refine Filter.Eventually.of_forall fun θ => ?_
        dsimp [gqC]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          Complex.norm_exp_ofReal_mul_I, mul_one]
        have hbn := hVz_bd θ
        rw [hρ_eq, mul_assoc, hV_norm_scale] at hbn
        calc ‖V_tilde ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖
            = R * (R⁻¹ * ‖V_tilde ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) := by
              field_simp [hR.ne']
          _ ≤ R * ((m : ℝ) / R) := mul_le_mul_of_nonneg_left hbn hR.le
      have hFq_eq_re : ∫ θ in Set.Ioc 0 (2 * Real.pi), Fq q θ =
          -(cq * R⁻¹) * (∫ θ in Set.Ioc 0 (2 * Real.pi), gqC θ).re := by
        have hre_pt : ∀ θ : ℝ, Fq q θ = -(cq * R⁻¹) * (gqC θ).re := fun θ => by
          dsimp [Fq, cq, gqC, vθ]
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
            zero_mul, sub_zero]
          simp_rw [hρ_eq, mul_assoc, hV_norm_scale, hV_arg_scale, hP_arg_scale]
          push_cast; ring
        simp_rw [hre_pt, integral_const_mul]
        congr 1
        simp_rw [← Complex.reCLM_apply]
        rw [← Complex.reCLM.integral_comp_comm hgqC_int]
      have hcm_norm : ‖∫ θ in Set.Ioc 0 (2 * Real.pi), gqC θ‖ ≤
          2 * Real.pi * (4 * (m : ℝ) / r) * ((95 / 117 : ℝ) * (2 / r) ^ 2) ^ (n * (q + 1)) := by
        rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        exact exterior_contour_mode_le hm hk η hη (Nat.succ_le_succ (Nat.zero_le q)) hr
      have hpow_drop1 : (95 / 117 : ℝ) ^ (n * (q + 1)) ≤ (95 / 117 : ℝ) ^ n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_right n (Nat.succ_pos q))
      have h2r_eq : (2 / r : ℝ) = 2 * R / ρ := by
        dsimp [r]; field_simp [hR.ne', hρ_pos.ne']
      have h2r_le1 : 2 * R / ρ ≤ 1 := by rw [div_le_one hρ_pos]; exact hρ.1.le
      have hpow_drop2 : ((2 / r : ℝ) ^ 2) ^ (n * (q + 1)) ≤ (2 * R / ρ) ^ (2 * n) := by
        rw [h2r_eq, ← pow_mul]
        exact pow_le_pow_of_le_one (by positivity) h2r_le1 (by nlinarith)
      calc ρ * ∫ θ in Set.Ioc 0 (2 * Real.pi), Fq q θ
          ≤ ρ * |∫ θ in Set.Ioc 0 (2 * Real.pi), Fq q θ| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hρ_pos.le
        _ = ρ * (cq * R⁻¹ * |(∫ θ in Set.Ioc 0 (2 * Real.pi), gqC θ).re|) := by
            rw [hFq_eq_re, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hcq_nn (inv_nonneg.mpr hR.le))]
        _ ≤ ρ * (cq * R⁻¹ * ‖∫ θ in Set.Ioc 0 (2 * Real.pi), gqC θ‖) := by
            gcongr; exact Complex.abs_re_le_norm _
        _ ≤ ρ * (cq * R⁻¹ * (2 * Real.pi * (4 * (m : ℝ) / r) *
              ((95 / 117 : ℝ) * (2 / r) ^ 2) ^ (n * (q + 1)))) := by
            gcongr
        _ = cq * (8 * Real.pi * (m : ℝ) * ((95 / 117 : ℝ) ^ (n * (q + 1)) * ((2 / r) ^ 2) ^ (n * (q + 1)))) := by
            rw [mul_pow]; dsimp [r]; field_simp [hR.ne', hρ_pos.ne']; ring
        _ ≤ cq * (8 * Real.pi * (m : ℝ) * ((95 / 117 : ℝ) ^ n * (2 * R / ρ) ^ (2 * n))) := by
            gcongr
        _ = Mq q := by dsimp [Mq, cq]; ring
    have hsum_lhs : Summable fun q : ℕ => ρ * ∫ θ in Set.Ioc 0 (2 * Real.pi), Fq q θ :=
      (Summable.of_norm_bounded hFq_sum fun q => by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (Fq q)).mul_left ρ
    have hsum_Mq : Summable Mq := by
      dsimp [Mq]
      exact (hasSum_PkKernel_fourier_zero hk).summable.mul_right _
    calc ∑' q : ℕ, ρ * ∫ θ in Set.Ioc 0 (2 * Real.pi), Fq q θ
        ≤ ∑' q : ℕ, Mq q := hsum_lhs.tsum_le_tsum hq_bd hsum_Mq
      _ = betaK k * (8 * Real.pi * (m : ℝ) * (95 / 117 : ℝ) ^ n * (2 * R / ρ) ^ (2 * n)) := by
          dsimp [Mq]
          rw [tsum_mul_right, (hasSum_PkKernel_fourier_zero hk).tsum_eq]
      _ = C_ρ * (2 * R / ρ) ^ (2 * n) := by dsimp [C_ρ]; ring
  have hrhs_int : IntegrableOn (fun ρ : ℝ => C_ρ * (2 * R / ρ) ^ (2 * n)) (Set.Ioo (2 * R) T) := by
    have hcont : ContinuousOn (fun ρ : ℝ => C_ρ * (2 * R / ρ) ^ (2 * n)) (Set.Icc (2 * R) T) := by
      intro ρ hρ
      have hρ0 : ρ ≠ 0 := by linarith [hρ.1]
      exact (continuousAt_const.mul ((continuousAt_const.div continuousAt_id hρ0).pow _)).continuousWithinAt
    exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hlhs_int : IntegrableOn (fun ρ : ℝ => ρ * ∫ θ in Set.Ioo (-Real.pi) Real.pi,
      f ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) (Set.Ioo (2 * R) T) := by
    have hgPol_prod : Integrable gPol ((volume.restrict (Set.Ioo (2 * R) T)).prod
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
      rw [Measure.prod_restrict]
      exact (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸ hgPol_int)
    refine hgPol_prod.integral_prod_left.congr (Filter.Eventually.of_forall fun ρ => ?_)
    simpa [gPol] using MeasureTheory.integral_const_mul (μ := volume.restrict (Set.Ioo (-Real.pi) Real.pi))
      ρ (fun θ : ℝ => f ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
  have hpol_bd : ∫ z in Aset, f z ≤ ∫ ρ in Set.Ioo (2 * R) T, C_ρ * (2 * R / ρ) ^ (2 * n) := by
    rw [hpol_id, hprod_id]
    exact setIntegral_mono_on hlhs_int hrhs_int measurableSet_Ioo hslice_bd
  have hrad_int : ∫ ρ in Set.Ioo (2 * R) T, (2 * R / ρ) ^ (2 * n) ≤ 2 * R / (2 * (n : ℝ) - 1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT]
    have hn4 : 4 ≤ n := by dsimp [n]; omega
    have h2n1_ne : (2 * (n : ℝ) - 1) ≠ 0 := by
      have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
      linarith
    have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
      have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
      linarith
    let G : ℝ → ℝ := fun ρ => -((2 * R) ^ (2 * n)) / ((2 * (n : ℝ) - 1) * ρ ^ (2 * n - 1))
    have hG_deriv : ∀ ρ ∈ Set.uIcc (2 * R) T, HasDerivAt G ((2 * R / ρ) ^ (2 * n)) ρ := by
      intro ρ hρ
      rw [Set.uIcc_of_le hT] at hρ
      have hρ_pos : 0 < ρ := by linarith [hρ.1]
      have hpow : HasDerivAt (fun x : ℝ => x ^ (2 * n - 1)) (((2 * n - 1 : ℕ) : ℝ) * ρ ^ (2 * n - 2)) ρ := by
        simpa [show 2 * n - 1 - 1 = 2 * n - 2 by omega] using hasDerivAt_pow (2 * n - 1) ρ
      have hden_deriv : HasDerivAt (fun x : ℝ => (2 * (n : ℝ) - 1) * x ^ (2 * n - 1))
          ((2 * (n : ℝ) - 1) * (((2 * n - 1 : ℕ) : ℝ) * ρ ^ (2 * n - 2))) ρ :=
        hpow.const_mul _
      have hden_ne : (2 * (n : ℝ) - 1) * ρ ^ (2 * n - 1) ≠ 0 :=
        mul_ne_zero h2n1_ne (pow_ne_zero _ hρ_pos.ne')
      have hquot := (hden_deriv.inv hden_ne).const_mul (-((2 * R) ^ (2 * n)))
      refine hquot.congr_deriv ?_
      have hcast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ 2 * n)
      have hpow_eq : ρ ^ (2 * n - 2) * ρ ^ (2 * n) = ρ ^ (2 * n - 1) * ρ ^ (2 * n - 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hcast, div_pow]
      field_simp [h2n1_ne, hρ_pos.ne']
      linarith [hpow_eq]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (by
      have hcont : ContinuousOn (fun ρ : ℝ => (2 * R / ρ) ^ (2 * n)) (Set.uIcc (2 * R) T) := by
        rw [Set.uIcc_of_le hT]
        exact fun ρ hρ => ((continuousAt_const.div continuousAt_id (by change ρ ≠ 0; linarith [hρ.1, hR])).pow _).continuousWithinAt
      exact hcont.intervalIntegrable)]
    dsimp [G]
    rw [show -((2 * R) ^ (2 * n)) / ((2 * (n : ℝ) - 1) * T ^ (2 * n - 1)) -
        (-((2 * R) ^ (2 * n)) / ((2 * (n : ℝ) - 1) * (2 * R) ^ (2 * n - 1))) =
        (2 * R) ^ (2 * n) / ((2 * (n : ℝ) - 1) * (2 * R) ^ (2 * n - 1)) -
        (2 * R) ^ (2 * n) / ((2 * (n : ℝ) - 1) * T ^ (2 * n - 1)) by ring]
    have hpow2R : (2 * R) ^ (2 * n) / ((2 * (n : ℝ) - 1) * (2 * R) ^ (2 * n - 1)) =
        2 * R / (2 * (n : ℝ) - 1) := by
      have heq : (2 * R) ^ (2 * n) = (2 * R) ^ (2 * n - 1) * (2 * R) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * n)]
      rw [heq]
      field_simp [h2n1_ne, (by positivity : (2 * R) ^ (2 * n - 1) ≠ 0)]
    have hnonneg_tail : 0 ≤ (2 * R) ^ (2 * n) / ((2 * (n : ℝ) - 1) * T ^ (2 * n - 1)) := by
      have hT_pos : 0 < T := by linarith
      positivity
    linarith
  calc (1 / 2 : ℝ) * ∫ z in Aset, f z
      ≤ (1 / 2 : ℝ) * ∫ ρ in Set.Ioo (2 * R) T, C_ρ * (2 * R / ρ) ^ (2 * n) :=
        mul_le_mul_of_nonneg_left hpol_bd (by norm_num)
    _ = (1 / 2 : ℝ) * C_ρ * ∫ ρ in Set.Ioo (2 * R) T, (2 * R / ρ) ^ (2 * n) := by
        rw [MeasureTheory.integral_const_mul]; ring
    _ ≤ (1 / 2 : ℝ) * C_ρ * (2 * R / (2 * (n : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hrad_int (mul_nonneg (by norm_num) hC_ρ_nn)
    _ = 8 * Real.pi * (m : ℝ) * R * betaK k * (95 / 117 : ℝ) ^ n / (2 * (n : ℝ) - 1) := by
        dsimp [C_ρ]; ring

end ExteriorContourShift

end Erdos114Sec4

section OMAFinalH1Assembly

open Polynomial Complex MeasureTheory Filter Set Metric Finset
open scoped Topology ENNReal

private lemma PkKernel_nonneg_of_pos {k : ℕ} (hk : 1 ≤ k) (v : ℝ) :
    0 ≤ Erdos114Sec4.PkKernel k v := by
  unfold Erdos114Sec4.PkKernel
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)

private lemma PkKernel_le_one_of_pos {k : ℕ} (hk : 1 ≤ k) (v : ℝ) :
    Erdos114Sec4.PkKernel k v ≤ 1 := by
  unfold Erdos114Sec4.PkKernel
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  calc (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, |Real.sin ((v + (j : ℝ) * Real.pi) / (k : ℝ))|
      ≤ (k : ℝ)⁻¹ * ∑ _j ∈ Finset.range k, (1 : ℝ) := by
        gcongr with j _; exact Real.abs_sin_le_one _
    _ = (k : ℝ)⁻¹ * (k : ℝ) := by simp
    _ = 1 := inv_mul_cancel₀ hk_pos.ne'

private lemma alphaK_nonneg {k : ℕ} (hk : 2 ≤ k) : 0 ≤ Erdos114Sec4.alphaK k := by
  unfold Erdos114Sec4.alphaK
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hu_pos : 0 < Real.pi / (2 * (k : ℝ)) := by positivity
  have hk2R : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hu_lt : Real.pi / (2 * (k : ℝ)) < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos zero_lt_two (by linarith)
  have hs_pos : 0 < Real.sin (Real.pi / (2 * (k : ℝ))) :=
    Real.sin_pos_of_pos_of_lt_pi hu_pos (hu_lt.trans (by linarith [Real.pi_pos]))
  have hs_lt : Real.sin (Real.pi / (2 * (k : ℝ))) < Real.pi / (2 * (k : ℝ)) :=
    Real.sin_lt hu_pos
  have hmul_lt : (k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ))) < Real.pi / 2 := by
    have h1 := mul_lt_mul_of_pos_left hs_lt hk_pos
    have h2 : (k : ℝ) * (Real.pi / (2 * (k : ℝ))) = Real.pi / 2 := by
      field_simp [hk_pos.ne']
    linarith
  have hks_pos : 0 < (k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ))) := mul_pos hk_pos hs_pos
  have hinv : 2 / Real.pi < 1 / ((k : ℝ) * Real.sin (Real.pi / (2 * (k : ℝ)))) := by
    rw [div_lt_div_iff₀ Real.pi_pos hks_pos]
    nlinarith
  linarith

private lemma sliceSet_eq_slicePoly {Q : ℂ[X]} (α θ h : ℝ) :
    {x : ℝ | (Complex.exp ((α : ℂ) * Complex.I) *
      Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0} =
    {x : ℝ | (Erdos114H1Proof.slicePoly Q α θ h).eval x = 0} := by
  ext x
  change (Complex.exp ((α : ℂ) * Complex.I) *
      Q.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0 ↔
    (Erdos114H1Proof.slicePoly Q α θ h).eval x = 0
  rw [Erdos114H1Proof.slicePoly_eval]

private lemma integrableOn_sum_inv_sub {m : ℕ} (ξ : Fin m → ℂ) {R S : ℝ}
    (hRbd : ∀ j : Fin m, ‖ξ j‖ ≤ R) (hRS : R ≤ S) :
    IntegrableOn (fun z : ℂ => ∑ j : Fin m, ‖1 / (z - ξ j)‖) (closedBall (0 : ℂ) S) := by
  exact integrable_finset_sum _ fun j _ =>
    Erdos114H1Proof.integrableOn_inv_sub_closedBall (ξ j) ((hRbd j).trans hRS)

private lemma lintegral_samp_lt_top {m k : ℕ} (hk : 1 ≤ k) (ξ : Fin m → ℂ)
    {R : ℝ} (hRbd : ∀ j : Fin m, ‖ξ j‖ ≤ R) {T : ℝ} (_hT : 0 < T) :
    (∫⁻ z in ball (0 : ℂ) T, ENNReal.ofReal (‖Erdos114Sec3.logDerivVec ξ z‖ *
      Erdos114Sec3.PkKernelSec3 k ((k : ℝ) * Complex.arg (Erdos114Sec3.logDerivVec ξ z) -
        Complex.arg ((∏ j : Fin m, (X - C (ξ j))).eval z)))) < ⊤ := by
  let S : ℝ := max T R
  have hRS : R ≤ S := le_max_right _ _
  have hsub : ball (0 : ℂ) T ⊆ closedBall (0 : ℂ) S :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hpt : ∀ z : ℂ, ENNReal.ofReal (‖Erdos114Sec3.logDerivVec ξ z‖ *
      Erdos114Sec3.PkKernelSec3 k ((k : ℝ) * Complex.arg (Erdos114Sec3.logDerivVec ξ z) -
        Complex.arg ((∏ j : Fin m, (X - C (ξ j))).eval z))) ≤
      ENNReal.ofReal (∑ j : Fin m, ‖1 / (z - ξ j)‖) := fun z => by
    refine ENNReal.ofReal_le_ofReal ?_
    have hPk : Erdos114Sec3.PkKernelSec3 k ((k : ℝ) * Complex.arg (Erdos114Sec3.logDerivVec ξ z) -
        Complex.arg ((∏ j : Fin m, (X - C (ξ j))).eval z)) ≤ 1 := by
      change Erdos114Sec4.PkKernel k _ ≤ 1
      exact PkKernel_le_one_of_pos hk _
    have hVle : ‖Erdos114Sec3.logDerivVec ξ z‖ ≤ ∑ j : Fin m, ‖1 / (z - ξ j)‖ :=
      norm_sum_le _ _
    exact (mul_le_mul_of_nonneg_left hPk (norm_nonneg _)).trans (by simpa using hVle)
  have h1 := lintegral_mono_set (μ := (volume : Measure ℂ)) hsub (f := fun z => ENNReal.ofReal (‖Erdos114Sec3.logDerivVec ξ z‖ *
      Erdos114Sec3.PkKernelSec3 k ((k : ℝ) * Complex.arg (Erdos114Sec3.logDerivVec ξ z) -
        Complex.arg ((∏ j : Fin m, (X - C (ξ j))).eval z))))
  have h2 : (∫⁻ z in closedBall (0 : ℂ) S, ENNReal.ofReal (‖Erdos114Sec3.logDerivVec ξ z‖ *
      Erdos114Sec3.PkKernelSec3 k ((k : ℝ) * Complex.arg (Erdos114Sec3.logDerivVec ξ z) -
        Complex.arg ((∏ j : Fin m, (X - C (ξ j))).eval z)))) ≤
      ∑ j : Fin m, ∫⁻ z in closedBall (0 : ℂ) S, ENNReal.ofReal ‖1 / (z - ξ j)‖ := by
    have hm1 := lintegral_mono (μ := volume.restrict (closedBall (0 : ℂ) S)) hpt
    have hsum_eq : (fun z : ℂ => ENNReal.ofReal (∑ j : Fin m, ‖1 / (z - ξ j)‖)) =
        fun z => ∑ j : Fin m, ENNReal.ofReal ‖1 / (z - ξ j)‖ := by
      ext z; exact ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _
    rw [hsum_eq, lintegral_finsetSum Finset.univ fun j _ =>
      (by fun_prop : Measurable (fun z : ℂ => ‖1 / (z - ξ j)‖)).ennreal_ofReal] at hm1
    exact hm1
  refine (h1.trans h2).trans_lt ?_
  exact ENNReal.sum_lt_top.mpr fun j _ =>
    (Erdos114H1Proof.lintegral_inv_sub_closedBall_le (ξ j) ((hRbd j).trans hRS)).trans_lt ENNReal.ofReal_lt_top

private noncomputable def samplingConst (n k : ℕ) : ℝ :=
  2 * Real.pi * ((n - k : ℕ) : ℝ) * Erdos114Sec4.alphaK k +
    8 * Real.pi * ((n - k : ℕ) : ℝ) * Erdos114Sec4.betaK k * (95 / 117 : ℝ) ^ n /
      (2 * (n : ℝ) - 1)

private lemma betaK_nonneg {k : ℕ} (hk : 2 ≤ k) : 0 ≤ Erdos114Sec4.betaK k := by
  refine (Erdos114Sec4.hasSum_PkKernel_fourier_zero hk).nonneg fun q => ?_
  have hq1 : (1 : ℝ) ≤ ((q : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) q]
  have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hden_pos : 0 < 4 * (k : ℝ) ^ 2 * ((q : ℝ) + 1) ^ 2 - 1 := by nlinarith
  positivity

private lemma samplingConst_nonneg {n k : ℕ} (hk2 : 2 ≤ k) (hk2n : k + 2 ≤ n) :
    0 ≤ samplingConst n k := by
  unfold samplingConst
  have ha := alphaK_nonneg hk2
  have hb := betaK_nonneg hk2
  have h2n1 : 0 < 2 * (n : ℝ) - 1 := by
    have : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
    linarith
  positivity

private lemma integral_ball_rootDefect_le {n k : ℕ} (hk2 : 2 ≤ k) (hk2n : k + 2 ≤ n)
    {G : ℂ[X]} (hG : G.Monic) (hdG : G.natDegree = n)
    (hcG : G.coeff (n - 1) = 0)
    (hD : (1 / 2 : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
      (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) *
        ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) ≤ (4 : ℝ) / 5)
    (ξ : Fin (n - k) → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ) =
      (C (n.descFactorial k : ℂ)⁻¹ * Polynomial.derivative^[k] G).roots)
    {R : ℝ} (hR_pos : 0 < R) (hRbd : ∀ j : Fin (n - k), ‖ξ j‖ ≤ R) :
    ∃ C_err : ℝ, 0 ≤ C_err ∧
      ∀ T : ℝ, max (2 * R + 1) (64 * ((n - k : ℕ) : ℝ) * Erdos114Sec3.remConst ξ) ≤ T →
        (ENNReal.ofReal Real.pi)⁻¹ *
          ∫⁻ z in ball (0 : ℂ) T, ENNReal.ofReal (Erdos114H1Proof.rootDefect ξ z) ≤
          ENNReal.ofReal ((4 : ℝ) / 5 + samplingConst n k * R + C_err / T) := by
  let m : ℕ := n - k
  have hm2 : 2 ≤ m := by dsimp [m]; omega
  have hm1 : 1 ≤ m := by omega
  have hk_lt : k < n := by omega
  have hnk : m + k = n := Nat.sub_add_cancel hk_lt.le
  obtain ⟨hP_mon, hP_deg, hP_cent, _⟩ :=
    OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1.monicIteratedDerivative_props hk_lt G hG hdG hcG
  let P : ℂ[X] := C (n.descFactorial k : ℂ)⁻¹ * Polynomial.derivative^[k] G
  have hP_fac : P = ∏ j : Fin m, (X - C (ξ j)) := by
    have hs := (IsAlgClosed.splits P).eq_prod_roots_of_monic hP_mon
    have hξ' : (List.ofFn ξ : Multiset ℂ) = P.roots := hξ
    rw [← hξ', Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn] at hs
    exact hs
  have hP_cent_fac : (∏ j : Fin m, (X - C (ξ j))).coeff (m - 1) = 0 := by
    rw [← hP_fac, show m - 1 = n - k - 1 from rfl]
    exact hP_cent
  have hP_deg_fac : (∏ j : Fin m, (X - C (ξ j))).natDegree = m := by
    rw [← hP_fac]; exact hP_deg
  have hP_mon_fac : (∏ j : Fin m, (X - C (ξ j))).Monic := by
    rw [← hP_fac]; exact hP_mon
  obtain ⟨hP_slice_int, hP_outer_int, hP_rolle⟩ :=
    Erdos114H1Proof.slice_integrable_and_rolle_le hk_lt hm1 hG hdG
  have hslice_int : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
      Integrable (fun h : ℝ => (m : ℝ) -
        (({x : ℝ | (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) *
          (∏ j : Fin m, (X - C (ξ j))).eval
            (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) := by
    filter_upwards [hP_slice_int] with θ hθ
    have hfun : (fun h : ℝ => (m : ℝ) -
        (({x : ℝ | (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) *
          (∏ j : Fin m, (X - C (ξ j))).eval
            (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) =
        (fun h : ℝ => ((n - k : ℕ) : ℝ) -
          (({x : ℝ | (Erdos114H1Proof.slicePoly P ((k : ℝ) * θ) θ h).eval x = 0}).ncard : ℝ)) := by
      ext h; congr 3; rw [← sliceSet_eq_slicePoly ((k : ℝ) * θ) θ h, hP_fac]
    rwa [hfun]
  have houter_int : IntegrableOn (fun θ : ℝ => ∫ h : ℝ, ((m : ℝ) -
      (({x : ℝ | (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) *
        (∏ j : Fin m, (X - C (ξ j))).eval
          (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)))
      (Set.Ioo (0 : ℝ) Real.pi) := by
    have hfun : (fun θ : ℝ => ∫ h : ℝ, ((m : ℝ) -
        (({x : ℝ | (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) *
          (∏ j : Fin m, (X - C (ξ j))).eval
            (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) =
        (fun θ : ℝ => ∫ h : ℝ, ((n - k : ℕ) : ℝ) -
          (({x : ℝ | (Erdos114H1Proof.slicePoly P ((k : ℝ) * θ) θ h).eval x = 0}).ncard : ℝ)) := by
      ext θ; congr 1; funext h; congr 3; rw [← sliceSet_eq_slicePoly ((k : ℝ) * θ) θ h, hP_fac]
    rwa [hfun]
  have hrolle_45 : (1 / 2 : ℝ) * (∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((m : ℝ) -
      (({x : ℝ | (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) *
        (∏ j : Fin m, (X - C (ξ j))).eval
          (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) ≤
      (4 : ℝ) / 5 := by
    have hfunL : (∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((m : ℝ) -
        (({x : ℝ | (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) *
          (∏ j : Fin m, (X - C (ξ j))).eval
            (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ))) =
        ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n - k : ℕ) : ℝ) -
          (({x : ℝ | (Erdos114H1Proof.slicePoly P ((k : ℝ) * θ) θ h).eval x = 0}).ncard : ℝ) := by
      congr 1; funext θ; congr 1; funext h; congr 3; rw [← sliceSet_eq_slicePoly ((k : ℝ) * θ) θ h, hP_fac]
    have hfunG : (∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
        (({x : ℝ | (Erdos114H1Proof.slicePoly G 0 θ h).eval x = 0}).ncard : ℝ))) =
        ∫ θ in Set.Ioo (0 : ℝ) Real.pi, ∫ h : ℝ, ((n : ℝ) -
          (({x : ℝ | (G.eval (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard : ℝ)) := by
      congr 1; funext θ; congr 1; funext h; congr 3; rw [← sliceSet_eq_slicePoly 0 θ h]; simp
    have hle1 := mul_le_mul_of_nonneg_left (hP_rolle.trans_eq hfunG) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← hfunL] at hle1
    exact hle1.trans hD
  have hslice_card : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, Real.sin (((m + k : ℕ) : ℝ) * θ) ≠ 0 →
      ∀ h : ℝ,
        ({x : ℝ | (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) *
          (∏ j : Fin m, (X - C (ξ j))).eval
            (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).Finite ∧
        ({x : ℝ | (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) *
          (∏ j : Fin m, (X - C (ξ j))).eval
            (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard ≤ m := by
    intro θ _ hsin h
    have hsin' : Real.sin ((k : ℝ) * θ + (m : ℝ) * θ) ≠ 0 := by
      rwa [show (k : ℝ) * θ + (m : ℝ) * θ = ((m + k : ℕ) : ℝ) * θ by push_cast; ring]
    have hsc := Erdos114H1Proof.slicePoly_ncard_le hP_mon_fac hP_deg_fac (h := h) hsin'
    rw [sliceSet_eq_slicePoly ((k : ℝ) * θ) θ h]
    exact ⟨hsc.2.1, hsc.2.2⟩
  have hslice_supp : ∃ H_P : ℝ, ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, Real.sin (((m + k : ℕ) : ℝ) * θ) ≠ 0 →
      ∀ h : ℝ, H_P ≤ |h| →
        ({x : ℝ | (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) *
          (∏ j : Fin m, (X - C (ξ j))).eval
            (Complex.exp ((θ : ℂ) * Complex.I) * ((x : ℂ) + (h : ℂ) * Complex.I))).im = 0}).ncard = m := by
    let Q := ∏ j : Fin m, (X - C (ξ j))
    refine ⟨1 + 2 * (∑ r ∈ Finset.range m, ‖Q.coeff r‖) / Real.sin (Real.pi / (2 * (m : ℝ))), ?_⟩
    intro θ _ hsin h hh
    have hsin' : Real.sin ((k : ℝ) * θ + (m : ℝ) * θ) ≠ 0 := by
      rwa [show (k : ℝ) * θ + (m : ℝ) * θ = ((m + k : ℕ) : ℝ) * θ by push_cast; ring]
    rw [sliceSet_eq_slicePoly ((k : ℝ) * θ) θ h]
    exact Erdos114H1Proof.slicePoly_ncard_eq_deg_of_abs_ge Q hm1 hP_mon_fac hP_deg_fac ((k : ℝ) * θ) θ hsin' h hh
  have hV_int_lt_top : ∀ T : ℝ, 0 < T →
      (∫⁻ z in ball (0 : ℂ) T, ENNReal.ofReal (‖Erdos114Sec3.logDerivVec ξ z‖ *
        Erdos114Sec3.PkKernelSec3 k ((k : ℝ) * Complex.arg (Erdos114Sec3.logDerivVec ξ z) -
          Complex.arg ((∏ j : Fin m, (X - C (ξ j))).eval z)))) < ⊤ :=
    fun T hT_pos => lintegral_samp_lt_top (by omega) ξ hRbd hT_pos
  obtain ⟨C_err, hC_err_nn, hlow⟩ :=
    Erdos114Sec3.sampling_area_lower_bound hm2 hk2 ξ hP_cent_fac hslice_int houter_int hslice_card hslice_supp hV_int_lt_top
  refine ⟨C_err, hC_err_nn, fun T hT_max => ?_⟩
  have hT_2R1 : 2 * R + 1 ≤ T := (le_max_left _ _).trans hT_max
  have hT_64 : 64 * (m : ℝ) * Erdos114Sec3.remConst ξ ≤ T := (le_max_right _ _).trans hT_max
  have hT_gt_2R : 2 * R < T := by linarith
  have hRT : R ≤ T := by linarith
  have hT_pos : 0 < T := by linarith
  have h2RT : 2 * R ≤ T := hT_gt_2R.le
  let fSum : ℂ → ℝ := fun z => ∑ j : Fin m, ‖1 / (z - ξ j)‖
  let fSamp : ℂ → ℝ := fun z =>
    ‖Erdos114Sec3.logDerivVec ξ z‖ *
      Erdos114Sec3.PkKernelSec3 k ((k : ℝ) * Complex.arg (Erdos114Sec3.logDerivVec ξ z) -
        Complex.arg ((∏ j : Fin m, (X - C (ξ j))).eval z))
  let fDiff : ℂ → ℝ := fun z =>
    ‖Erdos114Sec3.logDerivVec ξ z‖ *
      (Erdos114Sec4.PkKernel k ((k : ℝ) * Complex.arg (Erdos114Sec3.logDerivVec ξ z) -
          Complex.arg ((∏ j : Fin m, (X - C (ξ j))).eval z)) -
        2 / Real.pi)
  have hfSum_intT : IntegrableOn fSum (ball (0 : ℂ) T) :=
    (integrableOn_sum_inv_sub ξ hRbd hRT).mono_set ball_subset_closedBall
  have hfSum_int2R : IntegrableOn fSum (closedBall (0 : ℂ) (2 * R)) :=
    integrableOn_sum_inv_sub ξ hRbd (by linarith)
  have hfSamp_meas : Measurable fSamp := by
    dsimp [fSamp, Erdos114Sec3.PkKernelSec3]; unfold Erdos114Sec3.logDerivVec; fun_prop
  have hfSamp_intT : IntegrableOn fSamp (ball (0 : ℂ) T) := by
    have hSamp_nn : ∀ z, 0 ≤ fSamp z := fun z =>
      mul_nonneg (norm_nonneg _) (PkKernel_nonneg_of_pos (by omega) _)
    refine ⟨hfSamp_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [Real.enorm_eq_ofReal_abs]
    refine (lintegral_mono fun z => ?_).trans_lt (lintegral_samp_lt_top (by omega : 1 ≤ k) ξ hRbd hT_pos)
    rw [abs_of_nonneg (hSamp_nn z)]
  have hfDef_intT : IntegrableOn (Erdos114H1Proof.rootDefect ξ) (ball (0 : ℂ) T) := by
    refine Integrable.mono hfSum_intT (Erdos114H1Proof.measurable_rootDefect ξ).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    have hnn := Erdos114H1Proof.rootDefect_nonneg ξ z
    have hle : Erdos114H1Proof.rootDefect ξ z ≤ fSum z := by
      unfold Erdos114H1Proof.rootDefect; dsimp [fSum]; linarith [norm_nonneg (∑ j : Fin m, 1 / (z - ξ j))]
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    exact hle
  have hfSum_bdT : (1 / Real.pi) * (∫ z in ball (0 : ℂ) T, fSum z) ≤ 2 * (m : ℝ) * T := by
    have hint_le : ∫ z in ball (0 : ℂ) T, fSum z ≤ 2 * Real.pi * (m : ℝ) * T := by
      have h_each : ∀ j : Fin m, ∫ z in ball (0 : ℂ) T, ‖1 / (z - ξ j)‖ ≤ 2 * Real.pi * T := fun j => by
        have hij := Erdos114H1Proof.integrableOn_inv_sub_closedBall (ξ j) ((hRbd j).trans hRT)
        have hm_sub : ∫ z in ball (0 : ℂ) T, ‖1 / (z - ξ j)‖ ≤
            ∫ z in closedBall (0 : ℂ) T, ‖1 / (z - ξ j)‖ :=
          setIntegral_mono_set hij (ae_of_all _ fun _ => norm_nonneg _) ball_subset_closedBall.eventuallyLE
        have heq_l : ENNReal.ofReal (∫ z in closedBall (0 : ℂ) T, ‖1 / (z - ξ j)‖) =
            ∫⁻ z in closedBall (0 : ℂ) T, ENNReal.ofReal ‖1 / (z - ξ j)‖ :=
          ofReal_integral_eq_lintegral_ofReal hij (ae_of_all _ fun _ => norm_nonneg _)
        have hle_enn := heq_l.le.trans (Erdos114H1Proof.lintegral_inv_sub_closedBall_le (ξ j) ((hRbd j).trans hRT))
        have hle_r := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
        exact hm_sub.trans hle_r
      have hsum_eq : ∫ z in ball (0 : ℂ) T, fSum z = ∑ j : Fin m, ∫ z in ball (0 : ℂ) T, ‖1 / (z - ξ j)‖ :=
        integral_finset_sum Finset.univ fun j _ =>
          (Erdos114H1Proof.integrableOn_inv_sub_closedBall (ξ j) ((hRbd j).trans hRT)).mono_set ball_subset_closedBall
      rw [hsum_eq]
      calc ∑ j : Fin m, ∫ z in ball (0 : ℂ) T, ‖1 / (z - ξ j)‖
          ≤ ∑ _j : Fin m, (2 * Real.pi * T) := Finset.sum_le_sum fun j _ => h_each j
        _ = 2 * Real.pi * (m : ℝ) * T := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    calc (1 / Real.pi) * (∫ z in ball (0 : ℂ) T, fSum z)
        ≤ (1 / Real.pi) * (2 * Real.pi * (m : ℝ) * T) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = 2 * (m : ℝ) * T := by field_simp [Real.pi_pos.ne']
  have hfDiff_int2R : IntegrableOn fDiff (closedBall (0 : ℂ) (2 * R)) := by
    have hmeas : Measurable fDiff := by
      dsimp [fDiff, Erdos114Sec4.PkKernel]; unfold Erdos114Sec3.logDerivVec; fun_prop
    refine (hfSum_int2R.const_mul (1 + 2 / Real.pi)).mono hmeas.aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    have hPk0 := PkKernel_nonneg_of_pos (by omega : 1 ≤ k)
      ((k : ℝ) * Complex.arg (Erdos114Sec3.logDerivVec ξ z) -
        Complex.arg ((∏ j : Fin m, (X - C (ξ j))).eval z))
    have hPk1 := PkKernel_le_one_of_pos (by omega : 1 ≤ k)
      ((k : ℝ) * Complex.arg (Erdos114Sec3.logDerivVec ξ z) -
        Complex.arg ((∏ j : Fin m, (X - C (ξ j))).eval z))
    have habs_k : |Erdos114Sec4.PkKernel k ((k : ℝ) * Complex.arg (Erdos114Sec3.logDerivVec ξ z) -
        Complex.arg ((∏ j : Fin m, (X - C (ξ j))).eval z)) - 2 / Real.pi| ≤ 1 + 2 / Real.pi := by
      have h2pi_pos : (0 : ℝ) < 2 / Real.pi := by positivity
      rw [abs_le]; constructor <;> linarith [hPk0, hPk1, h2pi_pos]
    dsimp [fDiff, fSum]
    rw [abs_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _))]
    calc ‖Erdos114Sec3.logDerivVec ξ z‖ * |Erdos114Sec4.PkKernel k _ - 2 / Real.pi|
        ≤ fSum z * (1 + 2 / Real.pi) :=
          mul_le_mul (norm_sum_le _ _) habs_k (abs_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      _ = (1 + 2 / Real.pi) * fSum z := mul_comm _ _
  have h2R_bd : (1 / 2 : ℝ) * (∫ z in closedBall (0 : ℂ) (2 * R), fDiff z) ≤
      2 * Real.pi * (m : ℝ) * Erdos114Sec4.alphaK k * R := by
    have hpt : ∀ z : ℂ, fDiff z ≤ Erdos114Sec4.alphaK k * fSum z := fun z => by
      dsimp [fDiff, fSum]
      have ha_nn := alphaK_nonneg hk2
      have hk_bd := Erdos114Sec4.PkKernel_sub_two_div_pi_le hk2
        ((k : ℝ) * Complex.arg (Erdos114Sec3.logDerivVec ξ z) -
          Complex.arg ((∏ j : Fin m, (X - C (ξ j))).eval z))
      calc ‖Erdos114Sec3.logDerivVec ξ z‖ * _
          ≤ ‖Erdos114Sec3.logDerivVec ξ z‖ * Erdos114Sec4.alphaK k :=
            mul_le_mul_of_nonneg_left hk_bd (norm_nonneg _)
        _ = Erdos114Sec4.alphaK k * ‖Erdos114Sec3.logDerivVec ξ z‖ := mul_comm _ _
        _ ≤ Erdos114Sec4.alphaK k * fSum z :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) ha_nn
    have hint_2R_sum : ∫ z in closedBall (0 : ℂ) (2 * R), fSum z ≤ 4 * Real.pi * (m : ℝ) * R := by
      have h_each : ∀ j : Fin m, ∫ z in closedBall (0 : ℂ) (2 * R), ‖1 / (z - ξ j)‖ ≤ 4 * Real.pi * R := fun j => by
        have hij := Erdos114H1Proof.integrableOn_inv_sub_closedBall (ξ j) ((hRbd j).trans (show R ≤ 2 * R by linarith))
        have heq_l : ENNReal.ofReal (∫ z in closedBall (0 : ℂ) (2 * R), ‖1 / (z - ξ j)‖) =
            ∫⁻ z in closedBall (0 : ℂ) (2 * R), ENNReal.ofReal ‖1 / (z - ξ j)‖ :=
          ofReal_integral_eq_lintegral_ofReal hij (ae_of_all _ fun _ => norm_nonneg _)
        have hle_enn := heq_l.le.trans (Erdos114H1Proof.lintegral_inv_sub_closedBall_le (ξ j) ((hRbd j).trans (show R ≤ 2 * R by linarith)))
        have hle_r := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
        linarith
      have hsum_eq : ∫ z in closedBall (0 : ℂ) (2 * R), fSum z =
          ∑ j : Fin m, ∫ z in closedBall (0 : ℂ) (2 * R), ‖1 / (z - ξ j)‖ :=
        integral_finset_sum Finset.univ fun j _ =>
          Erdos114H1Proof.integrableOn_inv_sub_closedBall (ξ j) ((hRbd j).trans (show R ≤ 2 * R by linarith))
      rw [hsum_eq]
      calc ∑ j : Fin m, ∫ z in closedBall (0 : ℂ) (2 * R), ‖1 / (z - ξ j)‖
          ≤ ∑ _j : Fin m, (4 * Real.pi * R) := Finset.sum_le_sum fun j _ => h_each j
        _ = 4 * Real.pi * (m : ℝ) * R := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hmono := setIntegral_mono_on hfDiff_int2R (hfSum_int2R.const_mul (Erdos114Sec4.alphaK k))
      measurableSet_closedBall fun z _ => hpt z
    rw [integral_const_mul] at hmono
    calc (1 / 2 : ℝ) * (∫ z in closedBall (0 : ℂ) (2 * R), fDiff z)
        ≤ (1 / 2 : ℝ) * (Erdos114Sec4.alphaK k * ∫ z in closedBall (0 : ℂ) (2 * R), fSum z) :=
          mul_le_mul_of_nonneg_left hmono (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (Erdos114Sec4.alphaK k * (4 * Real.pi * (m : ℝ) * R)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_2R_sum (alphaK_nonneg hk2)) (by norm_num)
      _ = 2 * Real.pi * (m : ℝ) * Erdos114Sec4.alphaK k * R := by ring
  obtain ⟨hAnn_int, hAnn_bd⟩ := Erdos114Sec4.annulus_mode_integral_bound hm2 hk2 hR_pos h2RT ξ hRbd
  have hAnn_int' : IntegrableOn fDiff (ball (0 : ℂ) T \ closedBall (0 : ℂ) (2 * R)) := hAnn_int
  have hAnn_bd' : (1 / 2 : ℝ) * (∫ z in (ball (0 : ℂ) T \ closedBall (0 : ℂ) (2 * R)), fDiff z) ≤
      8 * Real.pi * (m : ℝ) * R * Erdos114Sec4.betaK k * (95 / 117 : ℝ) ^ n / (2 * (n : ℝ) - 1) := by
    dsimp [fDiff, Erdos114Sec3.logDerivVec]
    simpa only [hnk] using hAnn_bd
  have hcb_sub : closedBall (0 : ℂ) (2 * R) ⊆ ball (0 : ℂ) T := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    rw [mem_ball, dist_zero_right]
    linarith
  have hfDiff_intT : IntegrableOn fDiff (ball (0 : ℂ) T) := by
    have hu : closedBall (0 : ℂ) (2 * R) ∪ (ball (0 : ℂ) T \ closedBall (0 : ℂ) (2 * R)) = ball (0 : ℂ) T :=
      Set.union_diff_cancel hcb_sub
    rw [← hu]
    exact hfDiff_int2R.union hAnn_int'
  have hfDiff_split : ∫ z in ball (0 : ℂ) T, fDiff z =
      (∫ z in closedBall (0 : ℂ) (2 * R), fDiff z) +
        ∫ z in (ball (0 : ℂ) T \ closedBall (0 : ℂ) (2 * R)), fDiff z := by
    have hu : closedBall (0 : ℂ) (2 * R) ∪ (ball (0 : ℂ) T \ closedBall (0 : ℂ) (2 * R)) = ball (0 : ℂ) T :=
      Set.union_diff_cancel hcb_sub
    have hdisj : Disjoint (closedBall (0 : ℂ) (2 * R)) (ball (0 : ℂ) T \ closedBall (0 : ℂ) (2 * R)) :=
      disjoint_sdiff_self_right
    conv_lhs => rw [← hu]
    exact setIntegral_union hdisj (measurableSet_ball.diff measurableSet_closedBall) hfDiff_int2R hAnn_int'
  have hpt_id : ∀ z : ℂ,
      (1 / Real.pi) * Erdos114H1Proof.rootDefect ξ z =
        ((1 / Real.pi) * fSum z - (1 / 2 : ℝ) * fSamp z) + (1 / 2 : ℝ) * fDiff z := fun z => by
    unfold Erdos114H1Proof.rootDefect
    dsimp [fSum, fSamp, fDiff, Erdos114Sec3.logDerivVec, Erdos114Sec3.PkKernelSec3, Erdos114Sec4.PkKernel]
    ring
  have hint_id : (1 / Real.pi) * (∫ z in ball (0 : ℂ) T, Erdos114H1Proof.rootDefect ξ z) =
      ((1 / Real.pi) * (∫ z in ball (0 : ℂ) T, fSum z) - (1 / 2 : ℝ) * (∫ z in ball (0 : ℂ) T, fSamp z)) +
        (1 / 2 : ℝ) * (∫ z in ball (0 : ℂ) T, fDiff z) := by
    have h12_int : IntegrableOn (fun z => (1 / Real.pi) * fSum z - (1 / 2 : ℝ) * fSamp z) (ball (0 : ℂ) T) :=
      (hfSum_intT.const_mul (1 / Real.pi)).sub (hfSamp_intT.const_mul (1 / 2))
    rw [← MeasureTheory.integral_const_mul,
      integral_congr_ae (ae_of_all _ fun z => hpt_id z),
      integral_add h12_int (hfDiff_intT.const_mul (1 / 2)),
      integral_sub (hfSum_intT.const_mul (1 / Real.pi)) (hfSamp_intT.const_mul (1 / 2)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have htail_le : (1 / 2 : ℝ) * (∫ z in ball (0 : ℂ) T, fDiff z) ≤ samplingConst n k * R := by
    rw [hfDiff_split, mul_add]
    have h12 := add_le_add h2R_bd hAnn_bd'
    have hfac : 2 * Real.pi * (m : ℝ) * Erdos114Sec4.alphaK k * R +
        8 * Real.pi * (m : ℝ) * R * Erdos114Sec4.betaK k * (95 / 117 : ℝ) ^ n / (2 * (n : ℝ) - 1) =
        samplingConst n k * R := by
      dsimp [samplingConst, m]
      ring
    rwa [hfac] at h12
  have hlow_T := hlow T hT_64
  have hreal_bd : (1 / Real.pi) * (∫ z in ball (0 : ℂ) T, Erdos114H1Proof.rootDefect ξ z) ≤
      (4 : ℝ) / 5 + samplingConst n k * R + C_err / T := by
    rw [hint_id]
    linarith [hlow_T, hrolle_45, hfSum_bdT, htail_le]
  have heq_enn : (ENNReal.ofReal Real.pi)⁻¹ *
      ∫⁻ z in ball (0 : ℂ) T, ENNReal.ofReal (Erdos114H1Proof.rootDefect ξ z) =
      ENNReal.ofReal ((1 / Real.pi) * (∫ z in ball (0 : ℂ) T, Erdos114H1Proof.rootDefect ξ z)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hfDef_intT
      (ae_of_all _ fun z => Erdos114H1Proof.rootDefect_nonneg ξ z),
      ← ENNReal.ofReal_inv_of_pos Real.pi_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le), one_div]
  rw [heq_enn]
  exact ENNReal.ofReal_le_ofReal hreal_bd

end OMAFinalH1Assembly

section OMAFinalMain
open scoped ENNReal

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H3_R1.H1 := by
  intro n k hk2 hk2n G hG hdG hcG hD ξ hξ R hR0 hRbd
  constructor
  · exact Erdos114H1Proof.rootEnergy_lt_top ξ hR0 hRbd
  · have hS_nn := samplingConst_nonneg hk2 hk2n
    change ((ENNReal.ofReal Real.pi)⁻¹ *
        ∫⁻ z : ℂ, ENNReal.ofReal (Erdos114H1Proof.rootDefect ξ z)).toReal ≤
      (4 : ℝ) / 5 + samplingConst n k * R
    rcases eq_or_lt_of_le hR0 with rfl | hR_pos
    · have h0 : ∀ j : Fin (n - k), ξ j = 0 := fun j => norm_le_zero_iff.mp (hRbd j)
      have hzero : (∫⁻ z : ℂ, ENNReal.ofReal (Erdos114H1Proof.rootDefect ξ z)) = 0 := by
        simp [Erdos114H1Proof.rootDefect_eq_zero_of_all_zero ξ h0]
      rw [hzero, mul_zero, mul_zero, add_zero, ENNReal.toReal_zero]
      norm_num
    · obtain ⟨C_err, _hCerr_nn, hT_bd⟩ :=
        integral_ball_rootDefect_le hk2 hk2n hG hdG hcG hD ξ hξ hR_pos hRbd
      let m : ℕ := n - k
      let T₀ : ℝ := max (2 * R + 1) (64 * (m : ℝ) * Erdos114Sec3.remConst ξ)
      let T_seq : ℕ → ℝ := fun q => T₀ + (q : ℝ)
      have hT_ge : ∀ q : ℕ, T₀ ≤ T_seq q := fun q => by
        dsimp [T_seq]; linarith [Nat.cast_nonneg (α := ℝ) q]
      have hT_pos : ∀ q : ℕ, 0 < T_seq q := fun q => by
        have h0 : 0 < T₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        exact h0.trans_le (hT_ge q)
      have hmono_ball : Monotone (fun q : ℕ => Metric.ball (0 : ℂ) (T_seq q)) := by
        intro a b hab z hz
        rw [Metric.mem_ball, dist_zero_right] at hz ⊢
        dsimp [T_seq] at hz ⊢
        linarith [show (a : ℝ) ≤ b from Nat.cast_le.mpr hab]
      have hunion : (⋃ q : ℕ, Metric.ball (0 : ℂ) (T_seq q)) = Set.univ := by
        ext z
        simp only [Set.mem_iUnion, Metric.mem_ball, dist_zero_right, Set.mem_univ, iff_true]
        obtain ⟨q, hq⟩ := exists_nat_gt ‖z‖
        refine ⟨q, ?_⟩
        dsimp [T_seq]
        have h0 : 0 ≤ T₀ := le_trans (by linarith) (le_max_left _ _)
        linarith
      have hsup : (∫⁻ z : ℂ, ENNReal.ofReal (Erdos114H1Proof.rootDefect ξ z)) =
          ⨆ q : ℕ, ∫⁻ z in Metric.ball (0 : ℂ) (T_seq q),
            ENNReal.ofReal (Erdos114H1Proof.rootDefect ξ z) := by
        let g : ℕ → ℂ → ℝ≥0∞ := fun q z =>
          (Metric.ball (0 : ℂ) (T_seq q)).indicator
            (fun w => ENNReal.ofReal (Erdos114H1Proof.rootDefect ξ w)) z
        have hg_meas : ∀ q : ℕ, Measurable (g q) := fun q =>
          (Erdos114H1Proof.measurable_rootDefect ξ).ennreal_ofReal.indicator measurableSet_ball
        have hg_mono : Monotone g := fun a b hab z =>
          Set.indicator_le_indicator_of_subset (hmono_ball hab) (fun _ => by positivity) z
        have hpt_sup : ∀ z : ℂ, ENNReal.ofReal (Erdos114H1Proof.rootDefect ξ z) = ⨆ q : ℕ, g q z := fun z => by
          apply le_antisymm
          · have hz_mem : z ∈ ⋃ q : ℕ, Metric.ball (0 : ℂ) (T_seq q) := by rw [hunion]; trivial
            rcases Set.mem_iUnion.mp hz_mem with ⟨q₀, hq₀⟩
            exact le_trans (by dsimp [g]; rw [Set.indicator_of_mem hq₀]) (le_iSup (fun q => g q z) q₀)
          · exact iSup_le fun q => by
              dsimp [g]
              by_cases hz : z ∈ Metric.ball (0 : ℂ) (T_seq q)
              · rw [Set.indicator_of_mem hz]
              · rw [Set.indicator_of_notMem hz]; exact bot_le
        have h_int_eq : (∫⁻ z : ℂ, ENNReal.ofReal (Erdos114H1Proof.rootDefect ξ z)) =
            ∫⁻ z : ℂ, ⨆ q : ℕ, g q z := by
          congr 1; funext z; exact hpt_sup z
        rw [h_int_eq, MeasureTheory.lintegral_iSup hg_meas hg_mono]
        exact iSup_congr fun q => MeasureTheory.lintegral_indicator measurableSet_ball _
      have hle_all : ∀ ε : ℝ, 0 < ε →
          ((ENNReal.ofReal Real.pi)⁻¹ *
            ∫⁻ z : ℂ, ENNReal.ofReal (Erdos114H1Proof.rootDefect ξ z)).toReal ≤
          (4 : ℝ) / 5 + samplingConst n k * R + ε := by
        intro ε hε
        obtain ⟨q₀, hq₀⟩ := exists_nat_gt (C_err / ε)
        have hq_cap : ∀ q : ℕ,
            (ENNReal.ofReal Real.pi)⁻¹ *
              ∫⁻ z in Metric.ball (0 : ℂ) (T_seq q),
                ENNReal.ofReal (Erdos114H1Proof.rootDefect ξ z) ≤
            ENNReal.ofReal ((4 : ℝ) / 5 + samplingConst n k * R + ε) := by
          intro q
          let r := max q q₀
          have hsub : Metric.ball (0 : ℂ) (T_seq q) ⊆ Metric.ball (0 : ℂ) (T_seq r) := by
            intro z hz
            rw [Metric.mem_ball, dist_zero_right] at hz ⊢
            dsimp [T_seq] at hz ⊢
            linarith [show (q : ℝ) ≤ (r : ℝ) from Nat.cast_le.mpr (le_max_left q q₀)]
          have hm1 : (ENNReal.ofReal Real.pi)⁻¹ *
              ∫⁻ z in Metric.ball (0 : ℂ) (T_seq q),
                ENNReal.ofReal (Erdos114H1Proof.rootDefect ξ z) ≤
              (ENNReal.ofReal Real.pi)⁻¹ *
                ∫⁻ z in Metric.ball (0 : ℂ) (T_seq r),
                  ENNReal.ofReal (Erdos114H1Proof.rootDefect ξ z) :=
            mul_le_mul_of_nonneg_left (MeasureTheory.lintegral_mono_set hsub) (by positivity)
          have hm2 := hT_bd (T_seq r) (hT_ge r)
          have hCerr_le : C_err / T_seq r ≤ ε := by
            have hr_ge : (q₀ : ℝ) ≤ T_seq r := by
              have h0 : 0 ≤ T₀ := le_trans (by linarith) (le_max_left _ _)
              have hq_le : (q₀ : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (le_max_right q q₀)
              dsimp [T_seq]; linarith
            have hT_pos_r := hT_pos r
            have hC_lt : C_err < ε * (q₀ : ℝ) := by linarith [(div_lt_iff₀ hε).mp hq₀]
            have hC_le : C_err ≤ ε * T_seq r := hC_lt.le.trans (mul_le_mul_of_nonneg_left hr_ge hε.le)
            exact (div_le_iff₀ hT_pos_r).mpr hC_le
          exact (hm1.trans hm2).trans (ENNReal.ofReal_le_ofReal (by linarith))
        have htot_enn : (ENNReal.ofReal Real.pi)⁻¹ *
            ∫⁻ z : ℂ, ENNReal.ofReal (Erdos114H1Proof.rootDefect ξ z) ≤
            ENNReal.ofReal ((4 : ℝ) / 5 + samplingConst n k * R + ε) := by
          rw [hsup, ENNReal.mul_iSup]
          exact iSup_le hq_cap
        exact (ENNReal.toReal_le_of_le_ofReal (by nlinarith [hS_nn, hR_pos, hε]) htot_enn)
      exact le_of_forall_pos_le_add hle_all

end OMAFinalMain
