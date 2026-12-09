import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1_H2_R1

/-!
The affine-linear cutoff of the signed ideal counts has a Mellin transform
that agrees with the Euler inverse in absolute convergence. Weighted
integrability gives a holomorphic extension by differentiating under the
integral. The analytic identity with the regularized zeta function excludes
zeros off one. A compact minimum supplies the strict mesh margin, and
differences of consecutive Taylor remainders control the mesh loss.

The uniform Taylor input is the statement proved for
ERH.extended_riemann_hypothesis.R1.H2.R2.H1. The normalization of the signed
coefficients is the one used for ERH.extended_riemann_hypothesis.R1.H2.R1.H1.
-/

open Complex Filter Set Metric MeasureTheory NumberField
open scoped Topology BigOperators NumberField

namespace OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1_H2_R1_H2_R1

/-- Uniform Taylor approximation for the regularized and damped continuation. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let T := fun w : ℂ => (2 + w) / (1 - w)
    let d := Module.finrank ℚ K + 5
    let F := fun w : ℂ => (1 - w) ^ d * ((T w - 1) * dedekindZeta K (T w))
    let a := fun j : ℕ => iteratedDeriv j F 0 / j.factorial
    ∃ W : ℂ → ℂ, Differentiable ℂ W ∧
      (∀ s : ℂ, 1 < s.re → W s = (s - 1) * dedekindZeta K s) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ (N : ℕ) (w : ℂ), ‖w‖ < 1 →
        ‖(1 - w) ^ d * W (T w) - ∑ j ∈ Finset.range (N + 2), a j * w ^ j‖ ≤
          M / ((N : ℝ) + 1)

/-- The Euler inverse and the linearly smoothed sum agree in absolute convergence. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let P := {I : Ideal (𝓞 K) // I.IsPrime ∧ I ≠ ⊥}
    let N (S : Finset P) : ℕ := ∏ p ∈ S, Ideal.absNorm p.1
    let a (n : ℕ) : ℂ := ∑' S : N ⁻¹' {n}, (-1 : ℂ) ^ S.1.card
    let B (t : ℝ) := ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n * (1 - (n : ℂ) / (t : ℂ))
    ∀ s : ℂ, 1 < s.re →
      dedekindZeta K s *
        (s * (s + 1) * ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-(s + 1)) * B t) = 1

/-- Weighted integrability of the signed reciprocal coefficients after one linear smoothing. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let P := {I : Ideal (𝓞 K) // I.IsPrime ∧ I ≠ ⊥}
    let N (S : Finset P) : ℕ := ∏ p ∈ S, Ideal.absNorm p.1
    let a (n : ℕ) : ℂ := ∑' S : N ⁻¹' {n}, (-1 : ℂ) ^ S.1.card
    let B (t : ℝ) := ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n * (1 - (n : ℂ) / (t : ℂ))
    ∀ r : ℝ, 1 / 2 < r → IntegrableOn (fun t : ℝ => ‖B t‖ * t ^ (-r - 1)) (Ioi 1)

lemma log_le_power {t ρ : ℝ} (ht : 1 < t) (hρ : 0 < ρ) :
    Real.log t ≤ t ^ ρ / ρ := by
  have ht₀ : 0 < t := zero_lt_one.trans ht
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht₀ ρ)
  rw [Real.log_rpow ht₀] at h
  apply (le_div_iff₀ hρ).mpr
  linarith only [h, show Real.log t * ρ = ρ * Real.log t by ring]

lemma differentiable_weighted {A : ℝ → ℂ}
    (hA : AEStronglyMeasurable A (volume.restrict (Ioi 1)))
    (hweighted : ∀ r : ℝ, 1 / 2 < r →
      IntegrableOn (fun t : ℝ => ‖A t‖ * t ^ (-r - 1)) (Ioi 1)) {s : ℂ}
    (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ => ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-(z + 1)) * A t) s := by
  obtain ⟨r, hr, hrs⟩ := exists_between hs
  obtain ⟨q, hrq, hqs⟩ := exists_between hrs
  let v := s.re - q
  have hv : 0 < v := sub_pos.mpr hqs
  let F (z : ℂ) (t : ℝ) := (t : ℂ) ^ (-(z + 1)) * A t
  let F' (z : ℂ) (t : ℝ) := (-Complex.log (t : ℂ)) * (t : ℂ) ^ (-(z + 1)) * A t
  let B (t : ℝ) := (‖A t‖ * t ^ (-r - 1)) / (q - r)
  have hB : IntegrableOn B (Ioi 1) := (hweighted r hr).div_const _
  have hcr (z : ℂ) : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(z + 1))) (Ioi 1) :=
    continuousOn_of_forall_continuousAt fun t ht =>
      continuousAt_ofReal_cpow_const _ _ (Or.inr ((zero_lt_one.trans ht).ne'))
  have hlogc : ContinuousOn (fun t : ℝ => -Complex.log (t : ℂ)) (Ioi 1) := by
    have he : EqOn (fun t : ℝ => -((Real.log t : ℝ) : ℂ))
        (fun t : ℝ => -Complex.log (t : ℂ)) (Ioi 1) :=
      fun t ht => by simpa only using congrArg Neg.neg (Complex.ofReal_log (zero_lt_one.trans ht).le)
    exact (Complex.continuous_ofReal.comp_continuousOn
      (Real.continuousOn_log.mono (fun t ht => (zero_lt_one.trans ht).ne'))).neg.congr he.symm
  have hFm : ∀ᶠ z : ℂ in 𝓝 s, AEStronglyMeasurable (F z) (volume.restrict (Ioi 1)) :=
    Eventually.of_forall fun z => ((hcr z).aestronglyMeasurable measurableSet_Ioi).mul hA
  have hF'm : AEStronglyMeasurable (F' s) (volume.restrict (Ioi 1)) :=
    ((hlogc.mul (hcr s)).aestronglyMeasurable measurableSet_Ioi).mul hA
  have hFi : IntegrableOn (F s) (Ioi 1) := by
    have hbase : Integrable (fun t : ℝ => ‖A t‖ * t ^ (-r - 1))
        (volume.restrict (Ioi 1)) := hweighted r hr
    refine hbase.mono (((hcr s).aestronglyMeasurable measurableSet_Ioi).mul hA) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht₀ : 0 < t := zero_lt_one.trans ht
    have hR : 0 ≤ ‖A t‖ * t ^ (-r - 1) :=
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ht₀.le _)
    rw [Real.norm_of_nonneg hR]
    simp only [F, norm_mul, norm_cpow_eq_rpow_re_of_pos ht₀, neg_re, add_re, one_re]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith only [hrs])) (norm_nonneg _)
  have hBd : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 1),
      ∀ z : ℂ, z ∈ ball s v → ‖F' z t‖ ≤ B t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro z hz
    have ht₀ : 0 < t := zero_lt_one.trans ht
    have hzq : q < z.re := by
      have hh := (Complex.re_le_norm (s - z)).trans_lt (mem_ball_iff_norm'.mp hz)
      rw [sub_re] at hh
      dsimp [v] at hh
      linarith only [hh]
    simp only [F', B, norm_mul, norm_neg, ← ofReal_log ht₀.le, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg ht.le), norm_cpow_eq_rpow_re_of_pos ht₀,
      neg_re, add_re, one_re]
    calc
      _ ≤ (t ^ (q - r) / (q - r) * t ^ (-(q + 1))) * ‖A t‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact mul_le_mul (log_le_power ht (sub_pos.mpr hrq))
          (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith only [hzq]))
          (Real.rpow_nonneg ht₀.le _) (by positivity)
      _ = _ := by
        rw [div_mul_eq_mul_div, ← Real.rpow_add ht₀,
          show q - r + -(q + 1) = -r - 1 by ring]
        ring
  have hDiff : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 1),
      ∀ z : ℂ, z ∈ ball s v → HasDerivAt (fun y => F y t) (F' z t) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro z _
    have ht₀ : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
    have hlin : HasDerivAt (fun y : ℂ => -(y + 1)) (-1) z :=
      ((hasDerivAt_id' z).add_const 1).neg
    have hd := (hlin.const_cpow (Or.inl ht₀)).mul_const (A t)
    have he : F' z t = ((t : ℂ) ^ (-(z + 1)) * Complex.log (t : ℂ) * (-1)) * A t := by
      dsimp [F']
      ring
    rw [he]
    exact hd
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds s hv)
    hFm hFi hF'm hBd hB hDiff).2.differentiableAt

lemma smoothed_measurable (a : ℕ → ℂ) :
    Measurable (fun t : ℝ =>
      ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n * (1 - (n : ℂ) / (t : ℂ))) := by
  have hSum (b : ℕ → ℂ) : Measurable (fun t : ℝ => ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, b n) :=
    (Measurable.of_discrete (f := fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, b n)).comp
      Nat.measurable_floor
  have he : (fun t : ℝ => ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n * (1 - (n : ℂ) / (t : ℂ))) =
      (fun t : ℝ => (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n) -
        (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n * (n : ℂ)) / (t : ℂ)) := by
    funext t
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_div, mul_div_assoc]
  rw [he]
  exact (hSum a).sub ((hSum fun n => a n * (n : ℂ)).div
    Complex.continuous_ofReal.measurable)

lemma strip_nonzero_from_smoothed (a : ℕ → ℂ) {W Z : ℂ → ℂ}
    (hW : Differentiable ℂ W)
    (hWg : ∀ s : ℂ, 1 < s.re → W s = (s - 1) * Z s)
    (hinv :
      let A (t : ℝ) := ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n * (1 - (n : ℂ) / (t : ℂ))
      ∀ s : ℂ, 1 < s.re →
        Z s * (s * (s + 1) * ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-(s + 1)) * A t) = 1)
    (hw :
      let A (t : ℝ) := ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n * (1 - (n : ℂ) / (t : ℂ))
      ∀ r : ℝ, 1 / 2 < r → IntegrableOn (fun t : ℝ => ‖A t‖ * t ^ (-r - 1)) (Ioi 1)) :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → W s ≠ 0 := by
  let A (t : ℝ) := ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, a n * (1 - (n : ℂ) / (t : ℂ))
  let F (s : ℂ) := s * (s + 1) * ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-(s + 1)) * A t
  let D : Set ℂ := {s | 1 / 2 < s.re}
  have hD : IsOpen D := isOpen_lt continuous_const Complex.continuous_re
  have hAs : AEStronglyMeasurable A (volume.restrict (Ioi 1)) :=
    (smoothed_measurable a).aestronglyMeasurable
  have hF : AnalyticOnNhd ℂ F D := by
    apply DifferentiableOn.analyticOnNhd _ hD
    intro s hs
    have hJ := differentiable_weighted hAs hw hs
    exact ((differentiableAt_id.mul (differentiableAt_id.add_const 1)).mul
      hJ).differentiableWithinAt
  have hprod (s : ℂ) (hs : 1 < s.re) : W s * F s = s - 1 := by
    have hZ : Z s * F s = 1 := hinv s hs
    rw [hWg s hs, mul_assoc, hZ, mul_one]
  have hWa : AnalyticOnNhd ℂ W D := hW.differentiableOn.analyticOnNhd hD
  have hId : AnalyticOnNhd ℂ (fun s : ℂ => s - 1) D :=
    analyticOnNhd_id.sub analyticOnNhd_const
  have hDcon : IsPreconnected D := (convex_halfSpace_gt Complex.reLm.isLinear _).isPreconnected
  have hAgree : Set.EqOn (fun s => W s * F s) (fun s => s - 1) D := by
    apply (hWa.mul hF).eqOn_of_preconnected_of_eventuallyEq hId hDcon (z₀ := 2)
    · norm_num [D]
    · have hR : ∀ᶠ s : ℂ in 𝓝 (2 : ℂ), 1 < s.re :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (show 1 < (2 : ℂ).re by norm_num)
      exact hR.mono (fun s hs => hprod s hs)
  intro s hs hs1 h0
  have he := hAgree (show s ∈ D from hs)
  change W s * F s = s - 1 at he
  rw [h0, zero_mul] at he
  exact hs1 (sub_eq_zero.mp he.symm)

lemma one_sub_ne {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h
  have he : w = 1 := (sub_eq_zero.mp h).symm
  simp [he] at hw

lemma mobius_coordinates (w : ℂ) :
    ((2 + w) / (1 - w)).re = (2 - w.re - (w.re ^ 2 + w.im ^ 2)) / normSq (1 - w) ∧
    ((2 + w) / (1 - w)).im = (3 * w.im) / normSq (1 - w) := by
  simp only [Complex.div_re, Complex.div_im, add_re, add_im, sub_re, sub_im,
    one_re, one_im, show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num]
  constructor <;> ring


lemma mobius_half {w : ℂ} (hw : ‖w‖ < 1) : 1 / 2 < ((2 + w) / (1 - w)).re := by
  have hd : 0 < normSq (1 - w) := normSq_pos.mpr (one_sub_ne hw)
  have hs : w.re ^ 2 + w.im ^ 2 < 1 := by
    have hn : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
    rwa [Complex.sq_norm, Complex.normSq_apply, ← pow_two, ← pow_two] at hn
  rw [(mobius_coordinates w).1, lt_div_iff₀ hd, normSq_apply]
  simp only [sub_re, one_re, sub_im, one_im]
  nlinarith only [hs]

lemma mobius_im_nonneg {w : ℂ} (hw : ‖w‖ < 1) (hi : 0 ≤ w.im) :
    0 ≤ ((2 + w) / (1 - w)).im := by
  rw [(mobius_coordinates w).2]
  exact div_nonneg (by linarith) (normSq_pos.mpr (one_sub_ne hw)).le

lemma collar_iff {q : ℝ} (hq : 0 < q) {w : ℂ} (hw : ‖w‖ < 1) :
    ((2 + w) / (1 - w)).re ≤ 1 - 1 / q ↔
      q * (1 + w.re - 2 * (w.re ^ 2 + w.im ^ 2)) +
        ((1 - w.re) ^ 2 + w.im ^ 2) ≤ 0 := by
  have hd : 0 < normSq (1 - w) := normSq_pos.mpr (one_sub_ne hw)
  rw [(mobius_coordinates w).1, div_le_iff₀ hd]
  constructor <;> intro h
  · have hh := mul_le_mul_of_nonneg_left h hq.le
    rw [show q * ((1 - 1 / q) * normSq (1 - w)) = (q - 1) * normSq (1 - w) by
      field_simp [hq.ne']] at hh
    rw [normSq_apply] at hh
    simp only [sub_re, one_re, sub_im, one_im] at hh
    linarith only [show q * (2 - w.re - (w.re ^ 2 + w.im ^ 2)) -
        (q - 1) * ((1 - w.re) * (1 - w.re) + (0 - w.im) * (0 - w.im)) =
      q * (1 + w.re - 2 * (w.re ^ 2 + w.im ^ 2)) +
        ((1 - w.re) ^ 2 + w.im ^ 2) by ring, hh]
  · apply (mul_le_mul_iff_right₀ hq).mp
    rw [show q * ((1 - 1 / q) * normSq (1 - w)) = (q - 1) * normSq (1 - w) by
      field_simp [hq.ne'], normSq_apply]
    simp only [sub_re, one_re, sub_im, one_im]
    linarith only [show q * (2 - w.re - (w.re ^ 2 + w.im ^ 2)) -
        (q - 1) * ((1 - w.re) * (1 - w.re) + (0 - w.im) * (0 - w.im)) =
      q * (1 + w.re - 2 * (w.re ^ 2 + w.im ^ 2)) +
        ((1 - w.re) ^ 2 + w.im ^ 2) by ring, h]

lemma grid_collar {q D : ℕ} (hq : 0 < q) (hD : 0 < D) {j k : ℤ}
    (hneg : (q : ℤ) * ((D : ℤ) ^ 2 + (D : ℤ) * j - 2 * (j ^ 2 + k ^ 2)) +
        ((D : ℤ) - j) ^ 2 + k ^ 2 < 0)
    (hw : ‖(⟨(j : ℝ) / D, (k : ℝ) / D⟩ : ℂ)‖ < 1) :
    ((2 + (⟨(j : ℝ) / D, (k : ℝ) / D⟩ : ℂ)) /
      (1 - (⟨(j : ℝ) / D, (k : ℝ) / D⟩ : ℂ))).re ≤ 1 - 1 / (q : ℝ) := by
  have hDR : 0 < (D : ℝ) := by exact_mod_cast hD
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hnegR : (q : ℝ) * ((D : ℝ) ^ 2 + (D : ℝ) * (j : ℝ) -
      2 * ((j : ℝ) ^ 2 + (k : ℝ) ^ 2)) +
      ((D : ℝ) - (j : ℝ)) ^ 2 + (k : ℝ) ^ 2 < 0 := by exact_mod_cast hneg
  apply (collar_iff hqR hw).mpr
  change (q : ℝ) * (1 + (j : ℝ) / D -
      2 * (((j : ℝ) / D) ^ 2 + ((k : ℝ) / D) ^ 2)) +
      ((1 - (j : ℝ) / D) ^ 2 + ((k : ℝ) / D) ^ 2) ≤ 0
  have hd2 : 0 < (D : ℝ) ^ 2 := pow_pos hDR 2
  apply (mul_le_mul_iff_right₀ hd2).mp
  rw [mul_zero]
  convert hnegR.le using 1
  field_simp [hDR.ne']
  ring

lemma weighted_coefficients (a : ℕ → ℂ) (G : ℂ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hrem : ∀ N : ℕ, ∀ w : ℂ, ‖w‖ < 1 →
      ‖G w - (∑ i ∈ Finset.range (N + 2), a i * w ^ i)‖ ≤ M / ((N : ℝ) + 1)) :
    ∀ j : ℕ, ‖a j‖ * (j : ℝ) ≤ 4 * M + ‖a 1‖ := by
  intro j
  match j with
  | 0 => simp; positivity
  | 1 => simp; positivity
  | n + 2 =>
    have hone : ∀ x ∈ Ioo (0 : ℝ) 1,
        ‖a (n + 2) * (x : ℂ) ^ (n + 2)‖ ≤ M / ((n : ℝ) + 1) + M / ((n : ℝ) + 2) := by
      intro x hx
      have hx' : ‖(x : ℂ)‖ < 1 := by
        simpa [Complex.norm_real, abs_of_pos hx.1] using hx.2
      have hdiff : a (n + 2) * (x : ℂ) ^ (n + 2) =
          (G x - (∑ i ∈ Finset.range (n + 2), a i * x ^ i)) - (G x - (∑ i ∈ Finset.range (n + 1 + 2), a i * x ^ i)) := by
        simp only [show n + 1 + 2 = n + 2 + 1 by omega,
          Finset.sum_range_succ]
        ring
      rw [hdiff]
      exact (norm_sub_le _ _).trans
        (by simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
          using add_le_add (hrem n x hx') (hrem (n + 1) x hx'))
    have hlim : Tendsto (fun x : ℝ => ‖a (n + 2) * (x : ℂ) ^ (n + 2)‖)
        (𝓝[<] (1 : ℝ)) (𝓝 ‖a (n + 2)‖) := by
      have hc : Continuous (fun x : ℝ => ‖a (n + 2) * (x : ℂ) ^ (n + 2)‖) :=
        (continuous_const.mul (Complex.continuous_ofReal.pow _)).norm
      have ht := (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
      simpa using ht
    have hcoef : ‖a (n + 2)‖ ≤ M / ((n : ℝ) + 1) + M / ((n : ℝ) + 2) := by
      apply le_of_tendsto hlim
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from zero_lt_one)] with x hx
      exact hone x hx
    have hcoef' : ‖a (n + 2)‖ ≤ (2 * M) / ((n : ℝ) + 1) := by
      have hdiv : M / ((n : ℝ) + 2) ≤ M / ((n : ℝ) + 1) :=
        div_le_div_of_nonneg_left hM (by positivity) (by linarith)
      rw [mul_div_assoc]
      linarith
    have hmul : ‖a (n + 2)‖ * ((n : ℝ) + 1) ≤ 2 * M :=
      (le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mp hcoef'
    have hle : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    push_cast
    calc
      _ ≤ ‖a (n + 2)‖ * (2 * ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ ≤ 4 * M + ‖a 1‖ := by nlinarith only [hmul, norm_nonneg (a 1)]

lemma compact_margin {S : Set ℂ} (hS : IsCompact S) {G : ℂ → ℂ}
    (hc : ContinuousOn G S) (hne : ∀ w ∈ S, G w ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ S, δ ≤ ‖G w‖ := by
  exact hS.exists_forall_le' hc.norm (fun w hw => norm_pos_iff.mpr (hne w hw))

private lemma scalar_margin (u b b' e e' g p δ : ℝ)
    (hb : b ≤ b') (he : e ≤ e') (hδg : δ ≤ g) (htriangle : g ≤ e + p)
    (hsize : u + b' + e' < δ) : u + b < p := by
  linarith only [hb, he, hδg, htriangle, hsize]

lemma eventual_margin (a : ℕ → ℂ) (G : ℂ → ℂ) {M C δ : ℝ}
    (hM : 0 ≤ M) (hδ : 0 < δ)
    (hcoeff : ∀ j : ℕ, ‖a j‖ * (j : ℝ) ≤ C)
    (hrem : ∀ N : ℕ, ∀ w : ℂ, ‖w‖ < 1 →
      ‖G w - (∑ i ∈ Finset.range (N + 2), a i * w ^ i)‖ ≤ M / ((N : ℝ) + 1)) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ w : ℂ, ‖w‖ < 1 → δ ≤ ‖G w‖ →
      let l := (n + 1) ^ 2 + 2
      let D := l * (n + 1)
      let B := ∑ i ∈ Finset.range l, ‖a i‖ * (i : ℝ)
      1 / ((n : ℝ) + 1) + 2 * B / (D : ℝ) < ‖(∑ i ∈ Finset.range l, a i * w ^ i)‖ := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 + 2 * C + M) / δ)
  refine ⟨N, fun n hn w hw hG => ?_⟩
  let k := (n + 1) ^ 2
  let l := k + 2
  let D := l * (n + 1)
  let B := ∑ i ∈ Finset.range l, ‖a i‖ * (i : ℝ)
  change 1 / ((n : ℝ) + 1) + 2 * B / (D : ℝ) < ‖(∑ i ∈ Finset.range l, a i * w ^ i)‖
  have hlen : 0 < (l : ℝ) := by dsimp [l, k]; positivity
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hB : B ≤ (l : ℝ) * C := by
    calc B ≤ ∑ _ ∈ Finset.range l, C := Finset.sum_le_sum fun i _ => hcoeff i
      _ = _ := by simp [nsmul_eq_mul]
  have hmesh : 2 * B / (D : ℝ) ≤ 2 * C / ((n : ℝ) + 1) := by
    have hD : (D : ℝ) = (l : ℝ) * ((n : ℝ) + 1) := by dsimp [D]; push_cast; rfl
    rw [hD, div_le_div_iff₀ (mul_pos hlen hn1) hn1]
    calc
      _ ≤ (2 * ((l : ℝ) * C)) * ((n : ℝ) + 1) := by gcongr
      _ = _ := by ring
  have hrem' : ‖G w - (∑ i ∈ Finset.range l, a i * w ^ i)‖ ≤ M / ((n : ℝ) + 1) := by
    apply (hrem k w hw).trans
    apply div_le_div_of_nonneg_left hM hn1
    dsimp [k]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hsmall : (1 + 2 * C + M) / ((n : ℝ) + 1) < δ := by
    apply (div_lt_iff₀ hn1).mpr
    have hroot := (div_lt_iff₀ hδ).mp hN
    have hle : (N : ℝ) ≤ n := by exact_mod_cast hn
    exact hroot.trans_le ((mul_le_mul_of_nonneg_right (by linarith : (N : ℝ) ≤ (n : ℝ) + 1)
      hδ.le).trans_eq (mul_comm _ _))
  have htri := norm_add_le (G w - (∑ i ∈ Finset.range l, a i * w ^ i)) ((∑ i ∈ Finset.range l, a i * w ^ i))
  rw [sub_add_cancel] at htri
  rw [add_div, add_div] at hsmall
  exact scalar_margin (1 / ((n : ℝ) + 1)) (2 * B / (D : ℝ)) (2 * C / ((n : ℝ) + 1))
    ‖G w - (∑ i ∈ Finset.range l, a i * w ^ i)‖ (M / ((n : ℝ) + 1)) ‖G w‖ ‖(∑ i ∈ Finset.range l, a i * w ^ i)‖ δ
    hmesh hrem' hG htri hsmall

lemma outer_from_strip (W : ℂ → ℂ) (hW : Continuous W) (d : ℕ) (a : ℕ → ℂ)
    {M : ℝ} (hM : 0 ≤ M)
    (hrem : ∀ N : ℕ, ∀ w : ℂ, ‖w‖ < 1 →
      ‖(1 - w) ^ d * W ((2 + w) / (1 - w)) - (∑ i ∈ Finset.range (N + 2), a i * w ^ i)‖ ≤ M / ((N : ℝ) + 1))
    (hstrip : ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 ≤ s.im → W s ≠ 0) :
    ∀ m q : ℕ, 3 ≤ q → 2 ≤ m → q + 1 < m * (q - 2) → ∀ L : ℕ, ∃ n ≥ L,
      let l := (n + 1) ^ 2 + 2
      let D := l * (n + 1)
      let B := ∑ i ∈ Finset.range l, ‖a i‖ * (i : ℝ)
      ∀ j ∈ Finset.Icc (-(D : ℤ)) D, ∀ k ∈ Finset.Icc (0 : ℤ) D,
        let v : ℂ := ⟨(j : ℝ) / D, (k : ℝ) / D⟩
        (q : ℤ) * ((D : ℤ) ^ 2 + (D : ℤ) * j - 2 * (j ^ 2 + k ^ 2)) + ((D : ℤ) - j) ^ 2 + k ^ 2 < 0 →
          ((q : ℝ) + 1) / (2 * (q : ℝ) - 1) < ‖v‖ →
          ‖v‖ ≤ (m : ℝ) / (m + 1) →
          1 / ((n : ℝ) + 1) + 2 * B / (D : ℝ) < ‖(∑ i ∈ Finset.range l, a i * v ^ i)‖ := by
  intro m q hq _ _ L
  let r := (m : ℝ) / ((m : ℝ) + 1)
  have hm1 : 0 < (m : ℝ) + 1 := by positivity
  have hr : r < 1 := (div_lt_one hm1).mpr (lt_add_one (m : ℝ))
  have hq0 : 0 < q := by omega
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq0
  let P (w : ℂ) := (q : ℝ) * (1 + w.re - 2 * (w.re ^ 2 + w.im ^ 2)) +
    ((1 - w.re) ^ 2 + w.im ^ 2)
  let S : Set ℂ := closedBall 0 r ∩ ({w | P w ≤ 0} ∩ {w | 0 ≤ w.im})
  let G (w : ℂ) := (1 - w) ^ d * W ((2 + w) / (1 - w))
  have hPS : Continuous P := by
    dsimp [P]
    exact (continuous_const.mul
      ((continuous_const.add continuous_re).sub
        (continuous_const.mul ((continuous_re.pow 2).add (continuous_im.pow 2))))).add
      (((continuous_const.sub continuous_re).pow 2).add (continuous_im.pow 2))
  have hS : IsCompact S :=
    (isCompact_closedBall 0 r).inter_right
      ((isClosed_le hPS continuous_const).inter (isClosed_le continuous_const continuous_im))
  have hnorm : ∀ w ∈ S, ‖w‖ < 1 := fun w hw =>
    (mem_closedBall_zero_iff.mp hw.1).trans_lt hr
  have hGc : ContinuousOn G S := by
    intro w hw
    have hT : ContinuousAt (fun z : ℂ => (2 + z) / (1 - z)) w :=
      (continuousAt_const.add continuousAt_id).div
        (continuousAt_const.sub continuousAt_id) (one_sub_ne (hnorm w hw))
    exact (((continuousAt_const.sub continuousAt_id).pow d).mul
      (hW.continuousAt.comp hT)).continuousWithinAt
  have hGn (w : ℂ) (hw : w ∈ S) : G w ≠ 0 := by
    have hw' := hnorm w hw
    have hc := (collar_iff hqR hw').mpr hw.2.1
    have hu : ((2 + w) / (1 - w)).re < 1 := hc.trans_lt (by linarith [one_div_pos.mpr hqR])
    exact mul_ne_zero (pow_ne_zero _ (one_sub_ne hw'))
      (hstrip _ (mobius_half hw') hu (mobius_im_nonneg hw' hw.2.2))
  obtain ⟨δ, hδ, hδG⟩ := compact_margin hS hGc hGn
  let C := 4 * M + ‖a 1‖
  have hcoef : ∀ i : ℕ, ‖a i‖ * (i : ℝ) ≤ C := weighted_coefficients a G hM hrem
  obtain ⟨N, hN⟩ := eventual_margin a G hM hδ hcoef hrem
  let n := max L N
  refine ⟨n, le_max_left .., ?_⟩
  let l := (n + 1) ^ 2 + 2
  let D := l * (n + 1)
  have hD : 0 < D := by dsimp [D, l]; positivity
  have hD' : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  dsimp only
  intro j _ k hk hc _ hrad
  let v : ℂ := ⟨(j : ℝ) / D, (k : ℝ) / D⟩
  change ‖v‖ ≤ r at hrad
  have hv' : ‖v‖ < 1 := hrad.trans_lt hr
  have hv : v ∈ S := by
    refine ⟨mem_closedBall_zero_iff.mpr hrad, ?_, ?_⟩
    · exact (collar_iff hqR hv').mp (grid_collar hq0 hD hc hv')
    · have hk' : 0 ≤ k := (Finset.mem_Icc.mp hk).1
      change 0 ≤ (k : ℝ) / (D : ℝ)
      exact div_nonneg (by exact_mod_cast hk') hD'.le
  exact hN n (le_max_right ..) v hv' (hδG v hv)

theorem main : H1 → H2 → H3 → OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro hTaylor hEuler hMean K _ _ T d F a
  obtain ⟨W, hW, hWg, M, hM, hrem⟩ := hTaylor K
  let P := {I : Ideal (𝓞 K) // I.IsPrime ∧ I ≠ ⊥}
  let N (S : Finset P) : ℕ := ∏ p ∈ S, Ideal.absNorm p.1
  let c (n : ℕ) : ℂ := ∑' S : N ⁻¹' {n}, (-1 : ℂ) ^ S.1.card
  have hfree : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → W s ≠ 0 :=
    strip_nonzero_from_smoothed c hW hWg (hEuler K) (hMean K)
  refine outer_from_strip W hW.continuous d a hM hrem ?_
  intro s hs hs1 _
  refine hfree s hs ?_
  rintro rfl
  simp at hs1

end OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R2_H2_R1_H2_R1_H2_R1
