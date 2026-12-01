import OMAStatements.S_mo_395817

/-!
For `m ≥ 2`, `U = B(0, 1) \ {0}` is bounded and open with `E = {0} = B(0, 1/2) ∩ ∂U`.
Extending the two-dimensional fundamental solution `(x₁, x₂) ↦ -log √(x₁² + x₂²)` (with value `+∞`
when `x₁ = x₂ = 0`) trivially along the remaining `m - 2` coordinates yields a global superharmonic
function on `ℝ^m` taking `+∞` on `E`, proved via Jensen's zero-mean circle integral for
`log |1 + r e^{iθ}|`, polar coordinates in `ℝ²`, and Fubini's theorem.
-/

namespace MO395817Proof

open scoped MeasureTheory

noncomputable def r2 (p : ℝ × ℝ) : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)

lemma r2_nonneg (p : ℝ × ℝ) : 0 ≤ r2 p := Real.sqrt_nonneg _

lemma r2_pos {p : ℝ × ℝ} (hp : p ≠ (0, 0)) : 0 < r2 p := by
  refine Real.sqrt_pos.mpr ?_
  by_contra h
  have hle : p.1 ^ 2 + p.2 ^ 2 ≤ 0 := not_lt.mp h
  have h1 : p.1 ^ 2 + p.2 ^ 2 = 0 := le_antisymm hle (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hp1 : p.1 ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg p.2]) (sq_nonneg _)
  have hp2 : p.2 ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg p.1]) (sq_nonneg _)
  apply hp
  ext <;> exact sq_eq_zero_iff.mp ‹_›

lemma r2_zero : r2 (0, 0) = 0 := by simp [r2]

lemma r2_eq_zero_iff {p : ℝ × ℝ} : r2 p = 0 ↔ p = (0, 0) := by
  constructor
  · intro h
    by_contra hp
    exact (r2_pos hp).ne' h
  · rintro rfl; exact r2_zero

lemma continuous_r2 : Continuous r2 := by
  unfold r2
  fun_prop

noncomputable def v2 (p : ℝ × ℝ) : EReal :=
  if p = (0, 0) then ⊤ else ((-Real.log (r2 p) : ℝ) : EReal)

noncomputable def ft (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  (min (v2 p) (t : EReal)).toReal

lemma toReal_min_coe (a b : ℝ) : (min (a : EReal) (b : EReal)).toReal = min a b := by
  by_cases h : a ≤ b
  · have h' : (a : EReal) ≤ (b : EReal) := EReal.coe_le_coe_iff.mpr h
    rw [min_eq_left h', min_eq_left h, EReal.toReal_coe]
  · have h' : (b : EReal) ≤ (a : EReal) := EReal.coe_le_coe_iff.mpr (le_of_not_ge h)
    rw [min_eq_right h', min_eq_right (le_of_not_ge h), EReal.toReal_coe]

lemma ft_le (t : ℝ) (p : ℝ × ℝ) : ft t p ≤ t := by
  unfold ft
  by_cases hp : p = (0, 0)
  · simp [v2, hp]
  · simp only [v2, hp, ↓reduceIte]
    rw [toReal_min_coe]
    exact min_le_right _ _

lemma ft_le_neg_log {t : ℝ} {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    ft t p ≤ -Real.log (r2 p) := by
  simp only [ft, v2, hp, ↓reduceIte]
  rw [toReal_min_coe]
  exact min_le_left _ _

lemma measurable_r2 : Measurable r2 := continuous_r2.measurable

lemma measurable_ft (t : ℝ) : Measurable (ft t) := by
  have h1 : ft t = fun p => if p = (0, 0) then t else min (-Real.log (r2 p)) t := by
    ext p
    by_cases hp : p = (0, 0)
    · simp [ft, v2, hp]
    · simp only [ft, v2, hp, ↓reduceIte]
      exact toReal_min_coe _ _
  rw [h1]
  refine Measurable.ite (measurableSet_singleton (0, 0)) measurable_const ?_
  exact ((continuous_r2.measurable.log.neg).min measurable_const)

lemma r2_add_cos_sin_ne_zero {c : ℝ × ℝ} {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≠ r2 c) (θ : ℝ) :
    (c.1 + s * Real.cos θ, c.2 + s * Real.sin θ) ≠ (0, 0) := by
  intro h
  have h1 : c.1 = -s * Real.cos θ := by
    have := congrArg Prod.fst h; dsimp at this; linarith
  have h2 : c.2 = -s * Real.sin θ := by
    have := congrArg Prod.snd h; dsimp at this; linarith
  have hsq : c.1 ^ 2 + c.2 ^ 2 = s ^ 2 := by
    rw [h1, h2]
    have hcs := Real.cos_sq_add_sin_sq θ
    linear_combination s ^ 2 * hcs
  have hrc : r2 c = s := by
    rw [r2, hsq, Real.sqrt_sq hs0]
  exact hs hrc.symm

lemma circle_log_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi,
      Real.log (r2 (1 + r * Real.cos θ, r * Real.sin θ)) = 0 := by
  let f : ℕ → ℝ → ℝ := fun n θ =>
    if n = 0 then 0 else ((-1 : ℝ) ^ (n + 1) / (n : ℝ)) * r ^ n * Real.cos ((n : ℝ) * θ)
  have hpoint : ∀ θ : ℝ,
      Real.log (r2 (1 + r * Real.cos θ, r * Real.sin θ)) = ∑' n : ℕ, f n θ := by
    intro θ
    let w : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hw_norm : ‖w‖ = r := by
      rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hw1 : ‖w‖ < 1 := hw_norm ▸ hr1
    have hce0 : Complex.exp ((θ : ℂ) * Complex.I) =
        ↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I := Complex.exp_ofReal_mul_I θ
    have hnorm : r2 (1 + r * Real.cos θ, r * Real.sin θ) = ‖1 + w‖ := by
      have hw_re : (1 + w).re = 1 + r * Real.cos θ := by
        dsimp [w]
        rw [hce0, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
          Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
      have hw_im : (1 + w).im = r * Real.sin θ := by
        dsimp [w]
        rw [hce0, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
          Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
      rw [r2, ← hw_re, ← hw_im, Complex.norm_def, Complex.normSq_apply]
      congr 1; ring
    rw [hnorm, ← Complex.log_re]
    have hsum := Complex.hasSum_taylorSeries_log hw1
    have hre := (Complex.reCLM.hasSum hsum).tsum_eq.symm
    dsimp [Complex.reCLM_apply] at hre
    rw [hre]
    refine tsum_congr fun n => ?_
    cases n with
    | zero => simp [f]
    | succ m =>
      have hwpow : w ^ (m + 1) =
          ((r ^ (m + 1) : ℝ) : ℂ) * Complex.exp ((((m + 1 : ℕ) : ℝ) * θ : ℝ) * Complex.I) := by
        dsimp [w]
        rw [mul_pow, ← Complex.exp_nat_mul]
        congr 1
        · norm_cast
        · congr 1; push_cast; ring
      have hc : (((-1 : ℂ) ^ (m + 1 + 1) * w ^ (m + 1) / ((m + 1 : ℕ) : ℂ))).re =
          f (m + 1) θ := by
        rw [hwpow]
        have hce : Complex.exp ((((m + 1 : ℕ) : ℝ) * θ : ℝ) * Complex.I) =
            ↑(Real.cos (((m + 1 : ℕ) : ℝ) * θ)) + ↑(Real.sin (((m + 1 : ℕ) : ℝ) * θ)) * Complex.I :=
          Complex.exp_ofReal_mul_I _
        calc (((-1 : ℂ) ^ (m + 1 + 1) * (((r ^ (m + 1) : ℝ) : ℂ) *
                Complex.exp ((((m + 1 : ℕ) : ℝ) * θ : ℝ) * Complex.I)) / ((m + 1 : ℕ) : ℂ))).re
            = (((((-1 : ℝ) ^ (m + 1 + 1) / ((m + 1 : ℕ) : ℝ) * r ^ (m + 1)) : ℝ) : ℂ) *
                Complex.exp ((((m + 1 : ℕ) : ℝ) * θ : ℝ) * Complex.I)).re := by
                congr 1; push_cast; ring
          _ = ((-1 : ℝ) ^ (m + 1 + 1) / ((m + 1 : ℕ) : ℝ) * r ^ (m + 1)) *
                Real.cos (((m + 1 : ℕ) : ℝ) * θ) := by
                rw [hce, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
                  Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
                  Complex.ofReal_im, Complex.I_re, Complex.I_im]
                ring
          _ = f (m + 1) θ := by simp [f]
      exact hc
  simp_rw [hpoint]
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioo (-Real.pi) Real.pi)
  have hmeas : ∀ n : ℕ, MeasureTheory.AEStronglyMeasurable (f n) μ := by
    intro n
    apply Continuous.aestronglyMeasurable
    dsimp [f]
    split_ifs <;> fun_prop
  have hnorm_le : ∀ n : ℕ, ∀ θ : ℝ, ‖f n θ‖ ≤ r ^ n := by
    intro n θ
    dsimp [f]
    split_ifs with hn
    · simpa using pow_nonneg hr0 n
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      change |((-1 : ℝ) ^ (n + 1) / (n : ℝ)) * r ^ n * Real.cos ((n : ℝ) * θ)| ≤ r ^ n
      rw [abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        one_div, abs_of_pos (by linarith), abs_of_nonneg (pow_nonneg hr0 n)]
      calc (n : ℝ)⁻¹ * r ^ n * |Real.cos ((n : ℝ) * θ)|
          ≤ 1 * r ^ n * 1 := by
            gcongr
            · exact inv_le_one_of_one_le₀ hn1
            · exact Real.abs_cos_le_one _
        _ = r ^ n := by ring
  have hbound : ∑' n : ℕ, ∫⁻ θ, ‖f n θ‖ₑ ∂μ ≠ ⊤ := by
    have hterm : ∀ n : ℕ, ∫⁻ θ, ‖f n θ‖ₑ ∂μ ≤ μ Set.univ * ENNReal.ofReal (r ^ n) := by
      intro n
      calc ∫⁻ θ, ‖f n θ‖ₑ ∂μ
          ≤ ∫⁻ _, ENNReal.ofReal (r ^ n) ∂μ := by
            refine MeasureTheory.lintegral_mono fun θ => ?_
            rw [Real.enorm_eq_ofReal_abs, ← Real.norm_eq_abs]
            exact ENNReal.ofReal_le_ofReal (hnorm_le n θ)
        _ = ENNReal.ofReal (r ^ n) * μ Set.univ := MeasureTheory.lintegral_const _
        _ = μ Set.univ * ENNReal.ofReal (r ^ n) := mul_comm _ _
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm) ?_)
    rw [ENNReal.tsum_mul_left]
    have hμ : μ Set.univ < ⊤ := by
      simp [μ, Real.volume_Ioo]
    have hrsum : ∑' n : ℕ, ENNReal.ofReal (r ^ n) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg hr0 n) (summable_geometric_of_lt_one hr0 hr1)]
      exact ENNReal.ofReal_lt_top
    exact ENNReal.mul_lt_top hμ hrsum
  rw [MeasureTheory.integral_tsum hmeas hbound]
  have hzero : ∀ n : ℕ, ∫ θ, f n θ ∂μ = 0 := by
    intro n
    cases n with
    | zero => simp [f]
    | succ m =>
      simp only [f, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [MeasureTheory.integral_const_mul, show ∫ θ, Real.cos (↑(m + 1) * θ) ∂μ =
          ∫ θ in Set.Ioo (-Real.pi) Real.pi, Real.cos (↑(m + 1) * θ) from rfl,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      have hint : ∫ θ in (-Real.pi)..Real.pi, Real.cos (((m : ℝ) + 1) * θ) = 0 := by
        have hm0 : ((m : ℝ) + 1) ≠ 0 := by positivity
        rw [intervalIntegral.integral_comp_mul_left (fun u => Real.cos u) hm0,
          integral_cos, mul_neg, Real.sin_neg,
          show ((m : ℝ) + 1) * Real.pi = ↑(m + 1) * Real.pi by push_cast; ring,
          Real.sin_nat_mul_pi]
        ring
      push_cast
      rw [hint, mul_zero]
  simp_rw [hzero, tsum_zero]

lemma circle_log_pos_a {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (hne : s ≠ a) :
    2 * Real.pi * Real.log a ≤
      ∫ θ in Set.Ioo (-Real.pi) Real.pi, Real.log (r2 (a + s * Real.cos θ, s * Real.sin θ)) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hne1 : s / a ≠ r2 (1, 0) := by
      rw [r2, show (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1 by norm_num, Real.sqrt_one]
      exact ((div_lt_one ha).mpr hlt).ne
    have hstep : ∀ θ : ℝ,
        Real.log (r2 (a + s * Real.cos θ, s * Real.sin θ)) =
          Real.log a + Real.log (r2 (1 + (s / a) * Real.cos θ, (s / a) * Real.sin θ)) := by
      intro θ
      have hr2 : r2 (a + s * Real.cos θ, s * Real.sin θ) =
          a * r2 (1 + (s / a) * Real.cos θ, (s / a) * Real.sin θ) := by
        calc r2 (a + s * Real.cos θ, s * Real.sin θ)
            = Real.sqrt (a ^ 2 * ((1 + s / a * Real.cos θ) ^ 2 + (s / a * Real.sin θ) ^ 2)) := by
              rw [r2]; congr 1; field_simp
          _ = a * r2 (1 + s / a * Real.cos θ, s / a * Real.sin θ) := by
              rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le, r2]
      have hpos : r2 (1 + (s / a) * Real.cos θ, (s / a) * Real.sin θ) ≠ 0 := by
        simpa using (r2_pos (r2_add_cos_sin_ne_zero (div_nonneg hs.le ha.le) hne1 θ)).ne'
      rw [hr2, Real.log_mul ha.ne' hpos]
    simp_rw [hstep]
    have hcont : Continuous (fun θ => Real.log (r2 (1 + (s / a) * Real.cos θ, (s / a) * Real.sin θ))) := by
      refine Continuous.log (continuous_r2.comp (by fun_prop)) fun θ => ?_
      simpa using (r2_pos (r2_add_cos_sin_ne_zero (div_nonneg hs.le ha.le) hne1 θ)).ne'
    have hint2 : MeasureTheory.IntegrableOn
        (fun θ => Real.log (r2 (1 + (s / a) * Real.cos θ, (s / a) * Real.sin θ)))
        (Set.Ioo (-Real.pi) Real.pi) :=
      (hcont.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    have hint1 : MeasureTheory.IntegrableOn (fun _ : ℝ => Real.log a) (Set.Ioo (-Real.pi) Real.pi) :=
      MeasureTheory.integrableOn_const (hs := by simp [Real.volume_Ioo])
    rw [MeasureTheory.integral_add hint1 hint2,
      circle_log_zero (div_nonneg hs.le ha.le) ((div_lt_one ha).mpr hlt),
      add_zero, MeasureTheory.setIntegral_const, Real.volume_real_Ioo,
      max_eq_left (by linarith [Real.pi_pos]), smul_eq_mul]
    linarith
  · have hne1 : a / s ≠ r2 (1, 0) := by
      rw [r2, show (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1 by norm_num, Real.sqrt_one]
      exact ((div_lt_one hs).mpr hgt).ne
    have hstep : ∀ θ : ℝ,
        Real.log (r2 (a + s * Real.cos θ, s * Real.sin θ)) =
          Real.log s + Real.log (r2 (1 + (a / s) * Real.cos θ, (a / s) * Real.sin θ)) := by
      intro θ
      have hr2 : r2 (a + s * Real.cos θ, s * Real.sin θ) =
          s * r2 (1 + (a / s) * Real.cos θ, (a / s) * Real.sin θ) := by
        calc r2 (a + s * Real.cos θ, s * Real.sin θ)
            = Real.sqrt (s ^ 2 * ((1 + a / s * Real.cos θ) ^ 2 + (a / s * Real.sin θ) ^ 2)) := by
              rw [r2]
              congr 1
              have hcs := Real.cos_sq_add_sin_sq θ
              field_simp
              linear_combination (s ^ 2 - a ^ 2) * hcs
          _ = s * r2 (1 + a / s * Real.cos θ, a / s * Real.sin θ) := by
              rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le, r2]
      have hpos : r2 (1 + (a / s) * Real.cos θ, (a / s) * Real.sin θ) ≠ 0 := by
        simpa using (r2_pos (r2_add_cos_sin_ne_zero (div_nonneg ha.le hs.le) hne1 θ)).ne'
      rw [hr2, Real.log_mul hs.ne' hpos]
    simp_rw [hstep]
    have hcont : Continuous (fun θ => Real.log (r2 (1 + (a / s) * Real.cos θ, (a / s) * Real.sin θ))) := by
      refine Continuous.log (continuous_r2.comp (by fun_prop)) fun θ => ?_
      simpa using (r2_pos (r2_add_cos_sin_ne_zero (div_nonneg ha.le hs.le) hne1 θ)).ne'
    have hint2 : MeasureTheory.IntegrableOn
        (fun θ => Real.log (r2 (1 + (a / s) * Real.cos θ, (a / s) * Real.sin θ)))
        (Set.Ioo (-Real.pi) Real.pi) :=
      (hcont.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    have hint1 : MeasureTheory.IntegrableOn (fun _ : ℝ => Real.log s) (Set.Ioo (-Real.pi) Real.pi) :=
      MeasureTheory.integrableOn_const (hs := by simp [Real.volume_Ioo])
    rw [MeasureTheory.integral_add hint1 hint2,
      circle_log_zero (div_nonneg ha.le hs.le) ((div_lt_one hs).mpr hgt),
      add_zero, MeasureTheory.setIntegral_const, Real.volume_real_Ioo,
      max_eq_left (by linarith [Real.pi_pos]), smul_eq_mul,
      show Real.pi - -Real.pi = 2 * Real.pi by ring]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log ha hgt.le) (by linarith [Real.pi_pos])

lemma circle_supermean {c : ℝ × ℝ} (hc : c ≠ (0, 0)) {s : ℝ} (hs : 0 < s) (hne : s ≠ r2 c) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        (-Real.log (r2 (c.1 + s * Real.cos θ, c.2 + s * Real.sin θ))) ≤
      2 * Real.pi * (-Real.log (r2 c)) := by
  let a := r2 c
  have ha : 0 < a := r2_pos hc
  let z : ℂ := ⟨c.1, c.2⟩
  have hz : z ≠ 0 := by
    intro h
    apply hc
    ext
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h
  have hznorm : ‖z‖ = a := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [a, r2, z, sq]
  let φ := z.arg
  have hc1 : c.1 = a * Real.cos φ := by
    have := Complex.cos_arg hz
    rw [hznorm] at this
    change Real.cos φ = c.1 / a at this
    rw [this]; field_simp
  have hc2 : c.2 = a * Real.sin φ := by
    have := Complex.sin_arg z
    rw [hznorm] at this
    change Real.sin φ = c.2 / a at this
    rw [this]; field_simp
  have hrot' : ∀ θ : ℝ,
      (c.1 + s * Real.cos θ) ^ 2 + (c.2 + s * Real.sin θ) ^ 2 =
        (a + s * Real.cos (θ - φ)) ^ 2 + (s * Real.sin (θ - φ)) ^ 2 := by
    intro θ
    rw [hc1, hc2, Real.cos_sub, Real.sin_sub]
    have h1 := Real.cos_sq_add_sin_sq φ
    linear_combination a ^ 2 * h1 - s ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) * h1
  have hper : Function.Periodic (fun u : ℝ => Real.log (r2 (a + s * Real.cos u, s * Real.sin u))) (2 * Real.pi) := by
    intro u
    simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have heq : ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        (-Real.log (r2 (c.1 + s * Real.cos θ, c.2 + s * Real.sin θ))) =
      -(∫ u in Set.Ioo (-Real.pi) Real.pi, Real.log (r2 (a + s * Real.cos u, s * Real.sin u))) := by
    rw [MeasureTheory.integral_neg]
    congr 1
    have hsub : ∀ θ : ℝ,
        Real.log (r2 (c.1 + s * Real.cos θ, c.2 + s * Real.sin θ)) =
          Real.log (r2 (a + s * Real.cos (θ - φ), s * Real.sin (θ - φ))) := by
      intro θ; rw [r2, hrot' θ]; rfl
    simp_rw [hsub]
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    rw [intervalIntegral.integral_comp_sub_right
      (fun u => Real.log (r2 (a + s * Real.cos u, s * Real.sin u))) φ]
    have hper2 : ∫ u in (-Real.pi - φ)..(Real.pi - φ), Real.log (r2 (a + s * Real.cos u, s * Real.sin u)) =
        ∫ u in (-Real.pi)..Real.pi, Real.log (r2 (a + s * Real.cos u, s * Real.sin u)) := by
      simpa [show -Real.pi - φ + 2 * Real.pi = Real.pi - φ by ring,
        show -Real.pi + 2 * Real.pi = Real.pi by ring] using
        hper.intervalIntegral_add_eq (-Real.pi - φ) (-Real.pi)
    rw [hper2, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [heq]
  have hpos := circle_log_pos_a ha hs hne
  linarith

def disk2 (c : ℝ × ℝ) (ρ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 < ρ ^ 2}

lemma measurableSet_disk2 (c : ℝ × ℝ) (ρ : ℝ) : MeasurableSet (disk2 c ρ) :=
  (isOpen_lt (by fun_prop) continuous_const).measurableSet

lemma r2_le_of_mem_disk2 {c : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ) {p : ℝ × ℝ} (hp : p ∈ disk2 c ρ) :
    r2 p ≤ r2 c + ρ := by
  have hdiff : r2 (p.1 - c.1, p.2 - c.2) ≤ ρ := by
    rw [r2, ← Real.sqrt_sq hρ.le]
    exact Real.sqrt_le_sqrt (le_of_lt hp)
  have htri : r2 p ≤ r2 c + r2 (p.1 - c.1, p.2 - c.2) := by
    let zp : ℂ := ⟨p.1, p.2⟩
    let zc : ℂ := ⟨c.1, c.2⟩
    have h1 : ‖zp‖ = r2 p := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [r2, zp, sq]
    have h2 : ‖zc‖ = r2 c := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [r2, zc, sq]
    have h3 : ‖zp - zc‖ = r2 (p.1 - c.1, p.2 - c.2) := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [r2, zp, zc, sq]
    rw [← h1, ← h2, ← h3]
    simpa [add_comm] using norm_add_le zc (zp - zc)
  linarith

lemma ft_bounded_on_disk2 (c : ℝ × ℝ) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ disk2 c ρ, |ft t p| ≤ C := by
  let M : ℝ := max (r2 c + ρ) 1
  let L : ℝ := min (-Real.log M) t
  refine ⟨max |L| |t|, le_max_of_le_right (abs_nonneg _), fun p hp => ?_⟩
  have hup : ft t p ≤ t := ft_le t p
  have hlo : L ≤ ft t p := by
    by_cases hp0 : p = (0, 0)
    · simp [ft, v2, hp0, L]
    · have hrp_pos : 0 < r2 p := r2_pos hp0
      have hrp_le : r2 p ≤ M := le_trans (r2_le_of_mem_disk2 hρ hp) (le_max_left _ _)
      have hlog : -Real.log M ≤ -Real.log (r2 p) :=
        neg_le_neg (Real.log_le_log hrp_pos hrp_le)
      simp only [ft, v2, hp0, ↓reduceIte]
      rw [toReal_min_coe]
      exact min_le_min hlog le_rfl
  exact abs_le.mpr ⟨by linarith [neg_abs_le L, le_max_left |L| |t|],
    le_trans hup (le_trans (le_abs_self t) (le_max_right |L| |t|))⟩

lemma disk2_supermean {c : ℝ × ℝ} (hc : c ≠ (0, 0)) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    ∫ p in disk2 c ρ, ft t p ≤ ∫ _p in disk2 c ρ, (-Real.log (r2 c)) := by
  let g1 : ℝ × ℝ → ℝ := (disk2 (0, 0) ρ).indicator (fun p => ft t (c + p))
  let g2 : ℝ × ℝ → ℝ := (disk2 (0, 0) ρ).indicator (fun _ => -Real.log (r2 c))
  have hshift1 : ∫ p in disk2 c ρ, ft t p = ∫ p : ℝ × ℝ, g1 p := by
    rw [← MeasureTheory.integral_indicator (measurableSet_disk2 c ρ)]
    rw [← MeasureTheory.integral_add_left_eq_self _ c]
    congr 1; ext p
    simp [g1, disk2, Set.indicator_apply]
  have hshift2 : ∫ _p in disk2 c ρ, (-Real.log (r2 c)) = ∫ p : ℝ × ℝ, g2 p := by
    rw [← MeasureTheory.integral_indicator (measurableSet_disk2 c ρ)]
    rw [← MeasureTheory.integral_add_left_eq_self _ c]
    congr 1; ext p
    simp [g2, disk2, Set.indicator_apply]
  rw [hshift1, hshift2]
  rw [← integral_comp_polarCoord_symm g1, ← integral_comp_polarCoord_symm g2]
  have hset : ∀ q : ℝ × ℝ, q ∈ polarCoord.target →
      ((polarCoord.symm q : ℝ × ℝ) ∈ disk2 (0, 0) ρ ↔ q.1 < ρ) := by
    intro q hq
    rw [polarCoord_target] at hq
    have hq1 : 0 < q.1 := hq.1
    rw [polarCoord_symm_apply]
    simp only [disk2, Set.mem_ofPred_eq, sub_zero]
    have hsq : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
      have hcs := Real.cos_sq_add_sin_sq q.2
      linear_combination q.1 ^ 2 * hcs
    rw [hsq]
    exact sq_lt_sq₀ hq1.le hρ.le
  let S : Set (ℝ × ℝ) := Set.Ioo 0 ρ ×ˢ Set.Ioo (-Real.pi) Real.pi
  have hSsub : S ⊆ polarCoord.target := by
    rw [polarCoord_target]
    exact Set.prod_mono Set.Ioo_subset_Ioi_self Set.Subset.rfl
  have htarget_meas : MeasurableSet polarCoord.target := polarCoord.open_target.measurableSet
  have hzero1 : ∀ q ∈ polarCoord.target \ S, q.1 • g1 (polarCoord.symm q) = 0 := by
    intro q ⟨hq, hqS⟩
    rw [Set.mem_prod] at hqS
    have hq1 : 0 < q.1 := by rw [polarCoord_target] at hq; exact hq.1
    have hq2 : q.2 ∈ Set.Ioo (-Real.pi) Real.pi := by rw [polarCoord_target] at hq; exact hq.2
    have hnot : ¬ q.1 < ρ := fun hlt => hqS ⟨⟨hq1, hlt⟩, hq2⟩
    have hnd : (polarCoord.symm q : ℝ × ℝ) ∉ disk2 (0, 0) ρ := by rwa [hset q hq]
    rw [polarCoord_symm_apply] at hnd ⊢
    simp [g1, hnd]
  have hzero2 : ∀ q ∈ polarCoord.target \ S, q.1 • g2 (polarCoord.symm q) = 0 := by
    intro q ⟨hq, hqS⟩
    rw [Set.mem_prod] at hqS
    have hq1 : 0 < q.1 := by rw [polarCoord_target] at hq; exact hq.1
    have hq2 : q.2 ∈ Set.Ioo (-Real.pi) Real.pi := by rw [polarCoord_target] at hq; exact hq.2
    have hnot : ¬ q.1 < ρ := fun hlt => hqS ⟨⟨hq1, hlt⟩, hq2⟩
    have hnd : (polarCoord.symm q : ℝ × ℝ) ∉ disk2 (0, 0) ρ := by rwa [hset q hq]
    rw [polarCoord_symm_apply] at hnd ⊢
    simp [g2, hnd]
  rw [MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero htarget_meas hSsub hzero1,
    MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero htarget_meas hSsub hzero2]
  let F1 : ℝ × ℝ → ℝ := fun q => q.1 * ft t (c.1 + q.1 * Real.cos q.2, c.2 + q.1 * Real.sin q.2)
  let F2 : ℝ × ℝ → ℝ := fun q => q.1 * (-Real.log (r2 c))
  have heq1 : ∫ q in S, q.1 • g1 (polarCoord.symm q) = ∫ q in S, F1 q := by
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) ?_
    intro q hq
    have hqt : q ∈ polarCoord.target := hSsub hq
    have hd : (polarCoord.symm q : ℝ × ℝ) ∈ disk2 (0, 0) ρ := (hset q hqt).mpr hq.1.2
    dsimp only
    rw [polarCoord_symm_apply] at hd ⊢
    simp only [g1, Set.indicator_of_mem hd, smul_eq_mul, F1]
    rfl
  have heq2 : ∫ q in S, q.1 • g2 (polarCoord.symm q) = ∫ q in S, F2 q := by
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) ?_
    intro q hq
    have hqt : q ∈ polarCoord.target := hSsub hq
    have hd : (polarCoord.symm q : ℝ × ℝ) ∈ disk2 (0, 0) ρ := (hset q hqt).mpr hq.1.2
    simp only [g2, Set.indicator_of_mem hd, smul_eq_mul, F2]
  rw [heq1, heq2]
  obtain ⟨C, _, hC⟩ := ft_bounded_on_disk2 c hρ t
  have hS_fin : MeasureTheory.volume S < ⊤ := by
    rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
    exact ENNReal.mul_lt_top (by simp [Real.volume_Ioo]) (by simp [Real.volume_Ioo])
  have hF1_int : MeasureTheory.IntegrableOn F1 S := by
    refine ⟨?_, ?_⟩
    · have hmeas : Measurable F1 :=
        measurable_fst.mul ((measurable_ft t).comp (by fun_prop))
      exact hmeas.aestronglyMeasurable
    · refine MeasureTheory.HasFiniteIntegral.restrict_of_bounded (ρ * C) hS_fin ?_
      refine MeasureTheory.ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo)
        fun q hq => ?_
      have hd : (c.1 + q.1 * Real.cos q.2, c.2 + q.1 * Real.sin q.2) ∈ disk2 c ρ := by
        simp only [disk2, Set.mem_ofPred_eq, add_sub_cancel_left]
        have hcs := Real.cos_sq_add_sin_sq q.2
        have hsq : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
          linear_combination q.1 ^ 2 * hcs
        rw [hsq]
        exact (sq_lt_sq₀ hq.1.1.le hρ.le).mpr hq.1.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hq.1.1]
      exact mul_le_mul hq.1.2.le (hC _ hd) (abs_nonneg _) hρ.le
  have hF2_int : MeasureTheory.IntegrableOn F2 S := by
    have hcont : Continuous F2 := by dsimp [F2]; fun_prop
    exact (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  rw [MeasureTheory.Measure.volume_eq_prod]
  rw [MeasureTheory.setIntegral_prod F1 hF1_int, MeasureTheory.setIntegral_prod F2 hF2_int]
  have hF1_left : MeasureTheory.IntegrableOn
      (fun s => ∫ θ in Set.Ioo (-Real.pi) Real.pi, F1 (s, θ)) (Set.Ioo 0 ρ) := by
    have h' : MeasureTheory.Integrable F1
        ((MeasureTheory.volume.restrict (Set.Ioo 0 ρ)).prod
          (MeasureTheory.volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
      simpa only [MeasureTheory.IntegrableOn, MeasureTheory.Measure.volume_eq_prod,
        MeasureTheory.Measure.prod_restrict] using hF1_int
    exact h'.integral_prod_left
  have hF2_left : MeasureTheory.IntegrableOn
      (fun s => ∫ θ in Set.Ioo (-Real.pi) Real.pi, F2 (s, θ)) (Set.Ioo 0 ρ) := by
    have h' : MeasureTheory.Integrable F2
        ((MeasureTheory.volume.restrict (Set.Ioo 0 ρ)).prod
          (MeasureTheory.volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
      simpa only [MeasureTheory.IntegrableOn, MeasureTheory.Measure.volume_eq_prod,
        MeasureTheory.Measure.prod_restrict] using hF2_int
    exact h'.integral_prod_left
  refine MeasureTheory.setIntegral_mono_ae_restrict hF1_left hF2_left ?_
  have hne_ae : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Set.Ioo 0 ρ)), s ≠ r2 c := by
    rw [MeasureTheory.ae_iff]
    simp [MeasureTheory.measure_singleton]
  have hmem_ae : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Set.Ioo 0 ρ)), s ∈ Set.Ioo 0 ρ :=
    MeasureTheory.ae_restrict_mem measurableSet_Ioo
  filter_upwards [hmem_ae, hne_ae] with s hs hne
  have hs0 : 0 < s := hs.1
  have hslt : s < ρ := hs.2
  let G1 : ℝ → ℝ := fun θ => -Real.log (r2 (c.1 + s * Real.cos θ, c.2 + s * Real.sin θ))
  have hG1_cont : Continuous G1 := by
    refine Continuous.neg (Continuous.log (continuous_r2.comp (by fun_prop)) fun θ => ?_)
    exact (r2_pos (r2_add_cos_sin_ne_zero hs0.le hne θ)).ne'
  have hG1_int : MeasureTheory.IntegrableOn G1 (Set.Ioo (-Real.pi) Real.pi) :=
    (hG1_cont.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hF1_s_int : MeasureTheory.IntegrableOn (fun θ => F1 (s, θ)) (Set.Ioo (-Real.pi) Real.pi) := by
    refine ⟨?_, ?_⟩
    · exact (measurable_const.mul ((measurable_ft t).comp (by fun_prop))).aestronglyMeasurable
    · refine MeasureTheory.HasFiniteIntegral.restrict_of_bounded (ρ * C)
        (by simp [Real.volume_Ioo]) ?_
      refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo fun θ _ => ?_
      have hd : (c.1 + s * Real.cos θ, c.2 + s * Real.sin θ) ∈ disk2 c ρ := by
        simp only [disk2, Set.mem_ofPred_eq, add_sub_cancel_left]
        have hcs := Real.cos_sq_add_sin_sq θ
        have hsq : (s * Real.cos θ) ^ 2 + (s * Real.sin θ) ^ 2 = s ^ 2 := by
          linear_combination s ^ 2 * hcs
        rw [hsq]
        exact (sq_lt_sq₀ hs0.le hρ.le).mpr hslt
      rw [Real.norm_eq_abs]
      dsimp [F1]
      rw [abs_mul, abs_of_pos hs0]
      exact mul_le_mul hslt.le (hC _ hd) (abs_nonneg _) hρ.le
  calc ∫ θ in Set.Ioo (-Real.pi) Real.pi, F1 (s, θ)
      ≤ ∫ θ in Set.Ioo (-Real.pi) Real.pi, s * G1 θ := by
        refine MeasureTheory.setIntegral_mono_on hF1_s_int (hG1_int.const_mul s)
          measurableSet_Ioo fun θ _ => ?_
        exact mul_le_mul_of_nonneg_left
          (ft_le_neg_log (r2_add_cos_sin_ne_zero hs0.le hne θ)) hs0.le
    _ = s * ∫ θ in Set.Ioo (-Real.pi) Real.pi, G1 θ := MeasureTheory.integral_const_mul _ _
    _ ≤ s * (2 * Real.pi * (-Real.log (r2 c))) :=
        mul_le_mul_of_nonneg_left (circle_supermean hc hs0 hne) hs0.le
    _ = ∫ θ in Set.Ioo (-Real.pi) Real.pi, F2 (s, θ) := by
        simp only [F2, MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_const,
          Real.volume_real_Ioo, smul_eq_mul]
        rw [max_eq_left (by linarith [Real.pi_pos])]
        ring

lemma lowerSemicontinuous_v2 : LowerSemicontinuous v2 := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  cases y with
  | bot =>
    convert isOpen_univ
    ext p
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
    by_cases hp : p = (0, 0)
    · simp [v2, hp]
    · simp [v2, hp]
      exact EReal.bot_lt_coe _
  | top =>
    convert isOpen_empty
    ext p
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false]
    exact not_top_lt
  | coe r =>
    have heq : v2 ⁻¹' Set.Ioi (r : EReal) = {p : ℝ × ℝ | r2 p < Real.exp (-r)} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq]
      by_cases hp : p = (0, 0)
      · simp [v2, hp, r2_zero, Real.exp_pos]
      · simp only [v2, hp, ↓reduceIte, EReal.coe_lt_coe_iff]
        rw [lt_neg, ← Real.log_lt_iff_lt_exp (r2_pos hp)]
    rw [heq]
    exact isOpen_lt continuous_r2 continuous_const

noncomputable def splitEquiv (k : ℕ) :
    EuclideanSpace ℝ (Fin (k + 2)) ≃ᵐ (ℝ × ℝ) × (Fin k → ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin (k + 2) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0)).trans
    (((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0)).trans
      MeasurableEquiv.prodAssoc.symm)

lemma splitEquiv_apply (k : ℕ) (y : EuclideanSpace ℝ (Fin (k + 2))) :
    splitEquiv k y = ((y 0, y 1), fun j : Fin k => y j.succ.succ) := by
  rfl

lemma volume_preserving_splitEquiv (k : ℕ) :
    MeasureTheory.MeasurePreserving (splitEquiv k) := by
  unfold splitEquiv
  refine ((MeasureTheory.measurePreserving_prodAssoc _ _ _).symm).comp ?_
  refine ((MeasureTheory.MeasurePreserving.id _).prod
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0)).comp ?_
  exact (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) 0).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (k + 2)))

lemma norm_sq_split {k : ℕ} (y x : EuclideanSpace ℝ (Fin (k + 2))) :
    ‖y - x‖ ^ 2 = (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 +
      ∑ j : Fin k, (y j.succ.succ - x j.succ.succ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [Fin.succ_zero_eq_one, add_assoc]

lemma norm_sq_ge_proj {k : ℕ} (y : EuclideanSpace ℝ (Fin (k + 2))) :
    r2 (y 0, y 1) ≤ ‖y‖ := by
  have h : r2 (y 0, y 1) ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [r2, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.succ_zero_eq_one]
    have hsum : 0 ≤ ∑ j : Fin k, y j.succ.succ ^ 2 :=
      Finset.sum_nonneg fun (j : Fin k) _ => sq_nonneg (y j.succ.succ)
    linarith
  exact le_of_sq_le_sq h (norm_nonneg y)

lemma superharmonic_lift (k : ℕ) :
    OMA.S_mo_395817.SuperharmonicOn
      (fun x : EuclideanSpace ℝ (Fin (k + 2)) => v2 (x 0, x 1)) Set.univ := by
  have hproj : Continuous (fun x : EuclideanSpace ℝ (Fin (k + 2)) => (x 0, x 1)) :=
    (EuclideanSpace.proj (0 : Fin (k + 2))).continuous.prodMk
      (EuclideanSpace.proj (1 : Fin (k + 2))).continuous
  refine ⟨(lowerSemicontinuous_v2.comp hproj).lowerSemicontinuousOn _, ?_, ?_, ?_⟩
  · intro x _
    by_cases hp : (x 0, x 1) = (0, 0)
    · simp [v2, hp]
    · simp [v2, hp]
  · intro x _
    let y : EuclideanSpace ℝ (Fin (k + 2)) := EuclideanSpace.single 0 1
    refine ⟨y, ?_, ?_⟩
    · rw [connectedComponentIn_univ, preconnectedSpace_iff_connectedComponent.mp inferInstance x]
      exact Set.mem_univ _
    · have hy0 : (y 0, y 1) ≠ (0, 0) := by
        intro h
        have := congrArg Prod.fst h
        simp [y] at this
      simp [v2, hy0]
  · intro x r hr _ t
    have hft_int : MeasureTheory.IntegrableOn
        (fun y : EuclideanSpace ℝ (Fin (k + 2)) => (min (v2 (y 0, y 1)) (t : EReal)).toReal)
        (Metric.ball x r) MeasureTheory.volume := by
      have hmeas : Measurable (fun y : EuclideanSpace ℝ (Fin (k + 2)) => ft t (y 0, y 1)) :=
        (measurable_ft t).comp hproj.measurable
      change MeasureTheory.IntegrableOn (fun y => ft t (y 0, y 1)) (Metric.ball x r) MeasureTheory.volume
      refine ⟨hmeas.aestronglyMeasurable, ?_⟩
      let M : ℝ := max (‖x‖ + r) 1
      let L : ℝ := min (-Real.log M) t
      refine MeasureTheory.HasFiniteIntegral.restrict_of_bounded (max |L| |t|)
        MeasureTheory.measure_ball_lt_top ?_
      refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_
      have hy_norm : ‖y‖ ≤ ‖x‖ + r := by
        have := norm_sub_norm_le y x
        rw [Metric.mem_ball, dist_eq_norm] at hy
        linarith
      have hr2_le : r2 (y 0, y 1) ≤ M := le_trans (norm_sq_ge_proj y) (le_trans hy_norm (le_max_left _ _))
      have hup : ft t (y 0, y 1) ≤ t := ft_le t (y 0, y 1)
      have hlo : L ≤ ft t (y 0, y 1) := by
        by_cases hp : (y 0, y 1) = (0, 0)
        · simp [ft, v2, hp, L]
        · have hlog : -Real.log M ≤ -Real.log (r2 (y 0, y 1)) :=
            neg_le_neg (Real.log_le_log (r2_pos hp) hr2_le)
          simp only [ft, v2, hp, ↓reduceIte]
          rw [toReal_min_coe]
          exact min_le_min hlog le_rfl
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [neg_abs_le L, le_max_left |L| |t|],
        le_trans hup (le_trans (le_abs_self t) (le_max_right |L| |t|))⟩
    refine ⟨hft_int, ?_⟩
    by_cases hcx : (x 0, x 1) = (0, 0)
    · simp [v2, hcx]
    · simp only [v2, hcx, ↓reduceIte, EReal.coe_le_coe_iff]
      have hvol_lt : MeasureTheory.volume (Metric.ball x r) < ⊤ := MeasureTheory.measure_ball_lt_top
      have hvol_pos : 0 < MeasureTheory.volume.real (Metric.ball x r) := by
        rw [MeasureTheory.measureReal_def]
        exact ENNReal.toReal_pos (Metric.measure_ball_pos MeasureTheory.volume x hr).ne'
          hvol_lt.ne
      rw [MeasureTheory.setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hvol_pos]
      change ∫ y in Metric.ball x r, ft t (y 0, y 1) ≤
        MeasureTheory.volume.real (Metric.ball x r) * (-Real.log (r2 (x 0, x 1)))
      have hconst_eq : MeasureTheory.volume.real (Metric.ball x r) * (-Real.log (r2 (x 0, x 1))) =
          ∫ _y in Metric.ball x r, (-Real.log (r2 (x 0, x 1))) := by
        simp [smul_eq_mul]
      rw [hconst_eq]
      let c : ℝ × ℝ := (x 0, x 1)
      let d2 : (Fin k → ℝ) → ℝ := fun z => ∑ j : Fin k, (z j - x j.succ.succ) ^ 2
      let B : Set ((ℝ × ℝ) × (Fin k → ℝ)) :=
        {q | (q.1.1 - c.1) ^ 2 + (q.1.2 - c.2) ^ 2 + d2 q.2 < r ^ 2}
      have hB_open : IsOpen B := isOpen_lt (by fun_prop) continuous_const
      have hB_meas : MeasurableSet B := hB_open.measurableSet
      have hpre : splitEquiv k ⁻¹' B = Metric.ball x r := by
        ext y
        simp only [Set.mem_preimage, B, Set.mem_ofPred_eq, Metric.mem_ball, dist_eq_norm,
          splitEquiv_apply, d2, c]
        rw [← sq_lt_sq₀ (norm_nonneg _) hr.le, norm_sq_split]
      have he := volume_preserving_splitEquiv k
      have hLHS : ∫ y in Metric.ball x r, ft t (y 0, y 1) =
          ∫ q in B, ft t q.1 := by
        have h1 : (fun y : EuclideanSpace ℝ (Fin (k + 2)) =>
              (Metric.ball x r).indicator (fun y => ft t (y 0, y 1)) y) =
            fun y => B.indicator (fun q => ft t q.1) (splitEquiv k y) := by
          ext y
          by_cases hy : y ∈ Metric.ball x r
          · have hyB : splitEquiv k y ∈ B := by rwa [← Set.mem_preimage, hpre]
            rw [Set.indicator_of_mem hy, Set.indicator_of_mem hyB, splitEquiv_apply]
          · have hyB : splitEquiv k y ∉ B := by rwa [← Set.mem_preimage, hpre]
            rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hyB]
        rw [← MeasureTheory.integral_indicator measurableSet_ball, h1,
          he.integral_comp' (fun q => B.indicator (fun q => ft t q.1) q),
          MeasureTheory.integral_indicator hB_meas]
      have hRHS : ∫ _y in Metric.ball x r, (-Real.log (r2 c)) =
          ∫ _q in B, (-Real.log (r2 c)) := by
        have h1 : (fun y : EuclideanSpace ℝ (Fin (k + 2)) =>
              (Metric.ball x r).indicator (fun _ => -Real.log (r2 c)) y) =
            fun y => B.indicator (fun _ => -Real.log (r2 c)) (splitEquiv k y) := by
          ext y
          by_cases hy : y ∈ Metric.ball x r
          · have hyB : splitEquiv k y ∈ B := by rwa [← Set.mem_preimage, hpre]
            simp [Set.indicator_of_mem hy, Set.indicator_of_mem hyB]
          · have hyB : splitEquiv k y ∉ B := by rwa [← Set.mem_preimage, hpre]
            simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hyB]
        rw [← MeasureTheory.integral_indicator measurableSet_ball, h1,
          he.integral_comp' (fun q => B.indicator (fun _ => -Real.log (r2 c)) q),
          MeasureTheory.integral_indicator hB_meas]
      rw [hLHS, hRHS]
      let G1 : (ℝ × ℝ) × (Fin k → ℝ) → ℝ := B.indicator (fun q => ft t q.1)
      let G2 : (ℝ × ℝ) × (Fin k → ℝ) → ℝ := B.indicator (fun _ => -Real.log (r2 c))
      have hG1_int : MeasureTheory.Integrable G1 := by
        have hint : MeasureTheory.IntegrableOn (fun q : (ℝ × ℝ) × (Fin k → ℝ) => ft t q.1) B := by
          have : MeasureTheory.IntegrableOn (fun y => ft t (y 0, y 1)) (splitEquiv k ⁻¹' B)
              MeasureTheory.volume := by
            rw [hpre]
            exact hft_int
          exact (he.integrableOn_comp_preimage (splitEquiv k).measurableEmbedding).mp this
        exact (MeasureTheory.integrable_indicator_iff hB_meas).mpr hint
      have hG2_int : MeasureTheory.Integrable G2 := by
        have hvolB_lt : MeasureTheory.volume B < ⊤ := by
          rw [← he.measure_preimage hB_meas.nullMeasurableSet, hpre]
          exact MeasureTheory.measure_ball_lt_top
        exact (MeasureTheory.integrable_indicator_iff hB_meas).mpr
          (MeasureTheory.integrableOn_const (hs := hvolB_lt.ne))
      rw [← MeasureTheory.integral_indicator hB_meas, ← MeasureTheory.integral_indicator hB_meas]
      change ∫ q, G1 q ≤ ∫ q, G2 q
      rw [MeasureTheory.Measure.volume_eq_prod,
        MeasureTheory.integral_prod_symm G1 hG1_int,
        MeasureTheory.integral_prod_symm G2 hG2_int]
      refine MeasureTheory.integral_mono hG1_int.integral_prod_right hG2_int.integral_prod_right ?_
      intro z
      dsimp only
      by_cases hz : d2 z < r ^ 2
      · let ρ : ℝ := Real.sqrt (r ^ 2 - d2 z)
        have hρ : 0 < ρ := Real.sqrt_pos.mpr (sub_pos.mpr hz)
        have hρ2 : ρ ^ 2 = r ^ 2 - d2 z := Real.sq_sqrt (sub_nonneg.mpr hz.le)
        have hslice : ∀ p : ℝ × ℝ, (p, z) ∈ B ↔ p ∈ disk2 c ρ := by
          intro p
          simp only [B, disk2, Set.mem_ofPred_eq, hρ2]
          constructor <;> intro h <;> linarith
        have hs1 : ∫ p : ℝ × ℝ, G1 (p, z) = ∫ p in disk2 c ρ, ft t p := by
          rw [← MeasureTheory.integral_indicator (measurableSet_disk2 c ρ)]
          congr 1; ext p
          by_cases hp : p ∈ disk2 c ρ
          · simp [G1, Set.indicator_of_mem hp, Set.indicator_of_mem ((hslice p).mpr hp)]
          · simp [G1, Set.indicator_of_notMem hp, Set.indicator_of_notMem (mt (hslice p).mp hp)]
        have hs2 : ∫ p : ℝ × ℝ, G2 (p, z) = ∫ _p in disk2 c ρ, (-Real.log (r2 c)) := by
          rw [← MeasureTheory.integral_indicator (measurableSet_disk2 c ρ)]
          congr 1; ext p
          by_cases hp : p ∈ disk2 c ρ
          · simp [G2, Set.indicator_of_mem hp, Set.indicator_of_mem ((hslice p).mpr hp)]
          · simp [G2, Set.indicator_of_notMem hp, Set.indicator_of_notMem (mt (hslice p).mp hp)]
        rw [hs1, hs2]
        exact disk2_supermean hcx hρ t
      · have hnot : ∀ p : ℝ × ℝ, (p, z) ∉ B := by
          intro p hp
          simp only [B, Set.mem_ofPred_eq] at hp
          have h1 := sq_nonneg (p.1 - c.1)
          have h2 := sq_nonneg (p.2 - c.2)
          linarith
        have hs1 : ∫ p : ℝ × ℝ, G1 (p, z) = 0 := by
          simp [G1, Set.indicator_of_notMem (hnot _)]
        have hs2 : ∫ p : ℝ × ℝ, G2 (p, z) = 0 := by
          simp [G2, Set.indicator_of_notMem (hnot _)]
        rw [hs1, hs2]

end MO395817Proof

theorem OMA.solution : type_of% @OMA.S_mo_395817.main := by
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  refine ⟨Metric.ball 0 1 \ {0}, Metric.isOpen_ball.sdiff isClosed_singleton,
    Metric.isBounded_ball.subset Set.sdiff_subset, {0}, Set.singleton_nonempty 0, ?_, ?_⟩
  · refine ⟨Metric.ball 0 (1 / 2), Metric.isOpen_ball, ?_⟩
    ext y
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right]
    constructor
    · rintro rfl
      refine ⟨by norm_num, ?_, ?_⟩
      · rw [mem_closure_iff_nhds_basis Metric.nhds_basis_ball]
        intro ε hε
        let δ := min (ε / 2) (1 / 2)
        have hδpos : 0 < δ := lt_min (half_pos hε) (by norm_num)
        have hδlt1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
        have hδltε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
        let w : EuclideanSpace ℝ (Fin (k + 2)) := EuclideanSpace.single 0 δ
        have hw_norm : ‖w‖ = δ := by
          simp [w, PiLp.norm_single, abs_of_pos hδpos]
        have hw_ball : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 2))) ε := by
          simpa [Metric.mem_ball, dist_zero_right, hw_norm] using hδltε
        have hw_U : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 \ {0} := by
          refine ⟨?_, ?_⟩
          · simpa [Metric.mem_ball, dist_zero_right, hw_norm] using hδlt1
          · intro hw0
            have := congrArg (fun f : EuclideanSpace ℝ (Fin (k + 2)) => f 0) hw0
            simp [w] at this
            linarith
        exact ⟨w, hw_U, hw_ball⟩
      · intro h
        exact (interior_subset h).2 rfl
    · rintro ⟨hy_half, hy_front⟩
      by_contra hy0
      have hyU : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 \ {0} :=
        ⟨by simpa [Metric.mem_ball, dist_zero_right] using lt_trans hy_half (by norm_num), hy0⟩
      have hy_int : y ∈ interior (Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 \ {0}) := by
        rw [(Metric.isOpen_ball.sdiff isClosed_singleton).interior_eq]
        exact hyU
      exact hy_front.2 hy_int
  · refine ⟨Set.univ, isOpen_univ, Set.subset_univ _,
      fun x => MO395817Proof.v2 (x 0, x 1), MO395817Proof.superharmonic_lift k, ?_⟩
    rintro x rfl
    simp [MO395817Proof.v2]
