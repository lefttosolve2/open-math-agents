import OMAReductions.R_mo_202008_R1

/-!
# Proof of `mo-202008.R1.H3`

We prove that the cubic AGM integral
`I(a, b) = ∫ t in Set.Ioi 0, t / ((t^3 + a^3) * (t^3 + b^3)^2) ^ (1 / 3)`
is invariant under `cubicStep (a, b)` for all `a, b > 0`:

1. The strictly increasing substitution `t = b * (u / (1 - u))^(1/3)` on `(0, 1)` reduces
   `I(a, b)` to `(1 / (3 * a)) * F (b^3 / a^3)`, where
   `F x = ∫ u in Set.Ioo 0 1, u^(-1/3) * (1 - u)^(-2/3) * (1 - u + x * u)^(-1/3)`.
2. Differentiating under the integral sign twice on `(0, ∞)` and integrating the derivative of
   `u^(2/3) * (1 - u)^(1/3) * (1 - u + x * u)^(-4/3)` over `[ε, 1 - ε]` as `ε → 0⁺` shows that
   `F` satisfies the Picard–Fuchs ODE `x * (1 - x) * F'' x + (1 - 2 * x) * F' x - (2 / 9) * F x = 0`.
3. For `r > 0`, both `y₁ r = F (r^3)` and `y₂ r = (3 / (1 + 2 * r)) * F (9 * r * (1 + r + r^2) / (1 + 2 * r)^3)`
   satisfy the self-adjoint ODE `r * (1 - r^3) * y'' + (1 - 4 * r^3) * y' - 2 * r^2 * y = 0`.
4. Their weighted Wronskian `W r = r * (1 - r^3) * (y₁ r * y₂' r - y₁' r * y₂ r)` has zero
   derivative on `(0, ∞)` and vanishes at `r = 1`, hence vanishes identically. Since `y₁ r > 0`,
   the quotient `y₂ / y₁` is constant on `(0, 1]` and `[1, ∞)` with value `1` at `r = 1`,
   giving `y₂ r = y₁ r` for all `r > 0`.
-/

namespace OMA.P_mo_202008_R1_H3

open MeasureTheory Filter Topology Real
open OMA.S_mo_202008

/- ## Section 1: Basic positivity of `cubicStep` and elementary MVT constancy -/

private lemma cubicStep_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < (cubicStep (a, b)).1 ∧ 0 < (cubicStep (a, b)).2 := by
  unfold cubicStep
  refine ⟨by linarith, Real.rpow_pos_of_pos ?_ _⟩
  positivity

private lemma cubicStep_iter_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    0 < ((cubicStep^[n]) (a, b)).1 ∧ 0 < ((cubicStep^[n]) (a, b)).2 := by
  induction n with
  | zero => exact ⟨ha, hb⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact cubicStep_pos ih.1 ih.2

private lemma const_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f 0 x) : f b = f a := by
  obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hab hcont hderiv
  have hsub : b - a ≠ 0 := by linarith
  have h0 : (f b - f a) / (b - a) = 0 := hslope.symm
  rw [div_eq_zero_iff] at h0
  rcases h0 with h | h
  · linarith
  · exact absurd h hsub

/- ## Section 2: Reduction of `∫ integrand` to the `[0, 1]` integral `F` -/

private noncomputable def F0 (x u : ℝ) : ℝ :=
  u ^ (-(1 / 3 : ℝ)) * (1 - u) ^ (-(2 / 3 : ℝ)) * (1 - u + x * u) ^ (-(1 / 3 : ℝ))

private noncomputable def F1 (x u : ℝ) : ℝ :=
  -(1 / 3 : ℝ) * u ^ (2 / 3 : ℝ) * (1 - u) ^ (-(2 / 3 : ℝ)) * (1 - u + x * u) ^ (-(4 / 3 : ℝ))

private noncomputable def F2 (x u : ℝ) : ℝ :=
  (4 / 9 : ℝ) * u ^ (5 / 3 : ℝ) * (1 - u) ^ (-(2 / 3 : ℝ)) * (1 - u + x * u) ^ (-(7 / 3 : ℝ))

private noncomputable def F (x : ℝ) : ℝ := ∫ u in Set.Ioo (0 : ℝ) 1, F0 x u
private noncomputable def Fd1 (x : ℝ) : ℝ := ∫ u in Set.Ioo (0 : ℝ) 1, F1 x u
private noncomputable def Fd2 (x : ℝ) : ℝ := ∫ u in Set.Ioo (0 : ℝ) 1, F2 x u

private lemma rpow_one_third_cube {y : ℝ} (hy : 0 ≤ y) : (y ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = y := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
  norm_num

private lemma rpow_cube_one_third {y : ℝ} (hy : 0 ≤ y) : (y ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = y := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
  norm_num

private lemma lin_pos {x u : ℝ} (hx : 0 < x) (hu0 : 0 < u) (hu1 : u < 1) :
    0 < 1 - u + x * u := by
  have h1 : 0 < 1 - u := by linarith
  have h2 : 0 < x * u := mul_pos hx hu0
  linarith

private lemma lin_ge_min {x u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    min 1 x ≤ 1 - u + x * u := by
  nlinarith [min_le_left (1 : ℝ) x, min_le_right (1 : ℝ) x]

/-- Monotone substitution `t = b * (u / (1 - u))^(1/3)` transforming `I(a, b)` into `(1/(3a)) F(b^3/a^3)`. -/
private lemma integral_integrand_eq_F {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in Set.Ioi (0 : ℝ), integrand (a, b) t) = (1 / (3 * a)) * F (b ^ 3 / a ^ 3) := by
  let g : ℝ → ℝ := fun u => b * (u / (1 - u)) ^ (1 / 3 : ℝ)
  let g' : ℝ → ℝ := fun u => (b / 3) * u ^ (-(2 / 3 : ℝ)) * (1 - u) ^ (-(4 / 3 : ℝ))
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' u) u := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hu1 : 0 < 1 - u := by linarith [hu.2]
    have hq : HasDerivAt (fun v : ℝ => v / (1 - v)) (1 / (1 - u) ^ 2) u := by
      have h1 : HasDerivAt (fun v : ℝ => v) 1 u := hasDerivAt_id' u
      have h2 : HasDerivAt (fun v : ℝ => 1 - v) (-1) u :=
        ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).congr_deriv (by ring)
      exact (h1.div h2 hu1.ne').congr_deriv (by field_simp [hu1.ne']; ring)
    have hpos : 0 < u / (1 - u) := div_pos hu0 hu1
    have hrpow := hq.rpow_const (p := (1 / 3 : ℝ)) (Or.inl hpos.ne')
    have hmul := hrpow.const_mul b
    refine hmul.congr_deriv ?_
    dsimp only [g']
    have hexp : (1 / 3 : ℝ) - 1 = -(2 / 3 : ℝ) := by norm_num
    rw [hexp, Real.div_rpow hu0.le hu1.le]
    have hpow2 : (1 - u) ^ (2 : ℕ) = (1 - u) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
    have h43 : (1 - u) ^ (2 : ℝ) = (1 - u) ^ (2 / 3 : ℝ) * (1 - u) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_add hu1]; norm_num
    rw [Real.rpow_neg hu0.le, Real.rpow_neg hu1.le, Real.rpow_neg hu1.le, hpow2, h43]
    have hne1 : (1 - u) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hu1 _).ne'
    have hne3 : (1 - u) ^ (4 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hu1 _).ne'
    have hne4 : u ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hu0 _).ne'
    field_simp [hne1, hne3, hne4]
  have hinj : Set.InjOn g (Set.Ioo 0 1) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 : (u₁ / (1 - u₁)) ^ (1 / 3 : ℝ) = (u₂ / (1 - u₂)) ^ (1 / 3 : ℝ) :=
      mul_left_cancel₀ hb.ne' heq
    have h1_pos : 0 ≤ u₁ / (1 - u₁) := div_nonneg hu₁.1.le (by linarith [hu₁.2])
    have h2_pos : 0 ≤ u₂ / (1 - u₂) := div_nonneg hu₂.1.le (by linarith [hu₂.2])
    have hcube : u₁ / (1 - u₁) = u₂ / (1 - u₂) := by
      have := congrArg (fun z : ℝ => z ^ (3 : ℕ)) h1
      rwa [rpow_one_third_cube h1_pos, rpow_one_third_cube h2_pos] at this
    have hne1 : 1 - u₁ ≠ 0 := by linarith [hu₁.2]
    have hne2 : 1 - u₂ ≠ 0 := by linarith [hu₂.2]
    rw [div_eq_div_iff hne1 hne2] at hcube
    linarith
  have himg : g '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (0 : ℝ) := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      exact mul_pos hb (Real.rpow_pos_of_pos (div_pos hu0 (by linarith)) _)
    · intro ht
      let u := t ^ 3 / (t ^ 3 + b ^ 3)
      have hden : 0 < t ^ 3 + b ^ 3 := by positivity
      have hu0 : 0 < u := div_pos (by positivity) hden
      have hu1 : u < 1 := by
        rw [div_lt_one hden]; linarith [pow_pos hb 3]
      refine ⟨u, ⟨hu0, hu1⟩, ?_⟩
      have h1u : 1 - u = b ^ 3 / (t ^ 3 + b ^ 3) := by
        dsimp only [u]; field_simp [hden.ne']; ring
      have hrat : u / (1 - u) = (t / b) ^ (3 : ℕ) := by
        rw [h1u]; dsimp only [u]; field_simp [hden.ne', hb.ne']
      dsimp only [g]
      rw [hrat, rpow_cube_one_third (div_nonneg ht.le hb.le)]
      field_simp [hb.ne']
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun u hu => (hderiv u hu).hasDerivWithinAt) hinj]
  unfold F
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_)
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := by linarith [hu.2]
  have hg'_pos : 0 < g' u := by
    dsimp only [g']; positivity
  rw [smul_eq_mul, abs_of_pos hg'_pos]
  unfold integrand F0
  have hgu3 : (g u) ^ (3 : ℕ) = b ^ 3 * (u / (1 - u)) := by
    dsimp only [g]
    rw [mul_pow, rpow_one_third_cube (div_nonneg hu0.le hu1.le)]
  have hb3 : (g u) ^ 3 + b ^ 3 = b ^ 3 / (1 - u) := by
    rw [hgu3]; field_simp [hu1.ne']; ring
  have ha3 : (g u) ^ 3 + a ^ 3 = a ^ 3 * (1 - u + b ^ 3 / a ^ 3 * u) / (1 - u) := by
    rw [hgu3]; field_simp [hu1.ne', ha.ne']; ring
  have hlin : 0 < 1 - u + b ^ 3 / a ^ 3 * u := lin_pos (div_pos (pow_pos hb 3) (pow_pos ha 3)) hu0 hu.2
  rw [ha3, hb3]
  have hden_eq :
      (a ^ 3 * (1 - u + b ^ 3 / a ^ 3 * u) / (1 - u) * (b ^ 3 / (1 - u)) ^ 2) ^ (1 / 3 : ℝ) =
      a * b ^ 2 * (1 - u + b ^ 3 / a ^ 3 * u) ^ (1 / 3 : ℝ) / (1 - u) := by
    have h1 : a ^ 3 * (1 - u + b ^ 3 / a ^ 3 * u) / (1 - u) * (b ^ 3 / (1 - u)) ^ 2 =
        (a * b ^ 2 / (1 - u)) ^ (3 : ℕ) * (1 - u + b ^ 3 / a ^ 3 * u) := by
      field_simp [hu1.ne']
    rw [h1, Real.mul_rpow (by positivity) hlin.le, rpow_cube_one_third (by positivity)]
    ring
  rw [hden_eq]
  dsimp only [g, g']
  rw [Real.div_rpow hu0.le hu1.le]
  have hne_u1 : u ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hu0 _).ne'
  have hne_1u1 : (1 - u) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hu1 _).ne'
  have hne_1u2 : (1 - u) ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hu1 _).ne'
  have hne_lin : (1 - u + b ^ 3 / a ^ 3 * u) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlin _).ne'
  have hu_split : u ^ (2 / 3 : ℝ) = u ^ (1 / 3 : ℝ) * u ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hu0]; norm_num
  have h1u_pow : (1 - u) ^ (4 / 3 : ℝ) = (1 - u) ^ (1 / 3 : ℝ) * (1 - u) ^ (2 / 3 : ℝ) * (1 - u) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hu1, ← Real.rpow_add hu1]; norm_num
  rw [Real.rpow_neg hu0.le, Real.rpow_neg hu1.le, Real.rpow_neg hu0.le, Real.rpow_neg hu1.le,
    Real.rpow_neg hlin.le, hu_split, h1u_pow]
  field_simp [ha.ne', hb.ne', hu1.ne', hne_u1, hne_1u1, hne_1u2, hne_lin]
  exact (rpow_one_third_cube hu1.le).symm

/- ## Section 3: Beta-kernel integrability, positivity of `F`, and derivatives under the integral -/

private noncomputable def betaKer (u : ℝ) : ℝ :=
  u ^ (-(1 / 3 : ℝ)) * (1 - u) ^ (-(2 / 3 : ℝ))

private lemma integrableOn_betaKer : IntegrableOn betaKer (Set.Ioo (0 : ℝ) 1) volume := by
  have hsplit : Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) (1 / 2) ∪ Set.Ico (1 / 2 : ℝ) 1 := by
    ext u
    simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ico]
    constructor
    · intro h
      by_cases hu : u < 1 / 2
      · exact Or.inl ⟨h.1, hu⟩
      · exact Or.inr ⟨by linarith, h.2⟩
    · rintro (h | h) <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hrpow : IntegrableOn (fun u : ℝ => u ^ (-(1 / 3 : ℝ))) (Set.Ioo 0 (1 / 2)) volume := by
      have hi := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1 / 2) (r := -(1 / 3 : ℝ)) (by norm_num)
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)] at hi
      exact hi
    refine (hrpow.const_mul ((1 / 2 : ℝ) ^ (-(2 / 3 : ℝ)))).mono' ?_ ?_
    · refine ((measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu0 : 0 < u := hu.1
      have h1u : (1 / 2 : ℝ) ≤ 1 - u := by linarith [hu.2]
      have hpos : 0 ≤ betaKer u := by unfold betaKer; positivity
      rw [Real.norm_of_nonneg hpos]
      unfold betaKer
      have hle : (1 - u) ^ (-(2 / 3 : ℝ)) ≤ (1 / 2 : ℝ) ^ (-(2 / 3 : ℝ)) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
          (Real.rpow_le_rpow (by norm_num) h1u (by norm_num))
      calc u ^ (-(1 / 3 : ℝ)) * (1 - u) ^ (-(2 / 3 : ℝ))
          ≤ u ^ (-(1 / 3 : ℝ)) * (1 / 2 : ℝ) ^ (-(2 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hu0.le _)
        _ = (1 / 2 : ℝ) ^ (-(2 / 3 : ℝ)) * u ^ (-(1 / 3 : ℝ)) := by ring
  · have hrpow : IntegrableOn (fun u : ℝ => (1 - u) ^ (-(2 / 3 : ℝ))) (Set.Ico (1 / 2 : ℝ) 1) volume := by
      have hi := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1 / 2) (r := -(2 / 3 : ℝ)) (by norm_num)
      have hi' : IntervalIntegrable (fun u : ℝ => (1 - u) ^ (-(2 / 3 : ℝ))) volume (1 / 2) 1 := by
        have h1 := (hi.comp_sub_left 1).symm
        have hnum : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
        have hnum0 : (1 : ℝ) - 0 = 1 := by norm_num
        rwa [hnum, hnum0] at h1
      rw [intervalIntegrable_iff_integrableOn_Ico_of_le (by norm_num)] at hi'
      exact hi'
    refine (hrpow.const_mul ((1 / 2 : ℝ) ^ (-(1 / 3 : ℝ)))).mono' ?_ ?_
    · refine ((measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
      have hu0 : (1 / 2 : ℝ) ≤ u := hu.1
      have h1u : 0 < 1 - u := by linarith [hu.2]
      have hpos : 0 ≤ betaKer u := by unfold betaKer; positivity
      rw [Real.norm_of_nonneg hpos]
      unfold betaKer
      have hle : u ^ (-(1 / 3 : ℝ)) ≤ (1 / 2 : ℝ) ^ (-(1 / 3 : ℝ)) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
          (Real.rpow_le_rpow (by norm_num) hu0 (by norm_num))
      exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg h1u.le _)

private lemma F0_meas (x : ℝ) : AEStronglyMeasurable (F0 x) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  unfold F0
  exact (((measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _)).mul
    (((measurable_const.sub measurable_id).add (measurable_const.mul measurable_id)).pow_const _)).aestronglyMeasurable

private lemma F1_meas (x : ℝ) : AEStronglyMeasurable (F1 x) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  unfold F1
  exact ((((measurable_const.mul (measurable_id.pow_const _)).mul
    ((measurable_const.sub measurable_id).pow_const _))).mul
    (((measurable_const.sub measurable_id).add (measurable_const.mul measurable_id)).pow_const _)).aestronglyMeasurable

private lemma F2_meas (x : ℝ) : AEStronglyMeasurable (F2 x) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  unfold F2
  exact ((((measurable_const.mul (measurable_id.pow_const _)).mul
    ((measurable_const.sub measurable_id).pow_const _))).mul
    (((measurable_const.sub measurable_id).add (measurable_const.mul measurable_id)).pow_const _)).aestronglyMeasurable

private lemma rpow_le_of_le_one {u p q : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hpq : q ≤ p) :
    u ^ p ≤ u ^ q :=
  Real.rpow_le_rpow_of_exponent_ge hu0 hu1 hpq

private lemma F0_integrable {x : ℝ} (hx : 0 < x) : IntegrableOn (F0 x) (Set.Ioo (0 : ℝ) 1) volume := by
  let c := min (1 : ℝ) x
  have hc : 0 < c := lt_min one_pos hx
  refine (integrableOn_betaKer.const_mul (c ^ (-(1 / 3 : ℝ)))).mono' (F0_meas x) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hu0 : 0 < u := hu.1
  have h1u : 0 < 1 - u := by linarith [hu.2]
  have hlin : c ≤ 1 - u + x * u := lin_ge_min hu.1.le hu.2.le
  have hlin_pos : 0 < 1 - u + x * u := lt_of_lt_of_le hc hlin
  have hpos : 0 ≤ F0 x u := by unfold F0; positivity
  rw [Real.norm_of_nonneg hpos]
  unfold F0 betaKer
  have hle : (1 - u + x * u) ^ (-(1 / 3 : ℝ)) ≤ c ^ (-(1 / 3 : ℝ)) := by
    rw [Real.rpow_neg hlin_pos.le, Real.rpow_neg hc.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hc _) (Real.rpow_le_rpow hc.le hlin (by norm_num))
  calc u ^ (-(1 / 3 : ℝ)) * (1 - u) ^ (-(2 / 3 : ℝ)) * (1 - u + x * u) ^ (-(1 / 3 : ℝ))
      ≤ u ^ (-(1 / 3 : ℝ)) * (1 - u) ^ (-(2 / 3 : ℝ)) * c ^ (-(1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = c ^ (-(1 / 3 : ℝ)) * (u ^ (-(1 / 3 : ℝ)) * (1 - u) ^ (-(2 / 3 : ℝ))) := by ring

private lemma F1_norm_le {c x u : ℝ} (hc : 0 < c) (hcx : c ≤ min 1 x) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ‖F1 x u‖ ≤ ((1 / 3 : ℝ) * c ^ (-(4 / 3 : ℝ))) * betaKer u := by
  have hu0 : 0 < u := hu.1
  have h1u : 0 < 1 - u := by linarith [hu.2]
  have hlin : c ≤ 1 - u + x * u := le_trans hcx (lin_ge_min hu.1.le hu.2.le)
  have hlin_pos : 0 < 1 - u + x * u := lt_of_lt_of_le hc hlin
  unfold F1 betaKer
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3),
    abs_of_pos (Real.rpow_pos_of_pos hu0 _),
    abs_of_pos (Real.rpow_pos_of_pos h1u _),
    abs_of_pos (Real.rpow_pos_of_pos hlin_pos _)]
  have hu_le : u ^ (2 / 3 : ℝ) ≤ u ^ (-(1 / 3 : ℝ)) := rpow_le_of_le_one hu0 hu.2.le (by norm_num)
  have hd_le : (1 - u + x * u) ^ (-(4 / 3 : ℝ)) ≤ c ^ (-(4 / 3 : ℝ)) := by
    rw [Real.rpow_neg hlin_pos.le, Real.rpow_neg hc.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hc _) (Real.rpow_le_rpow hc.le hlin (by norm_num))
  have h1u_nn : 0 ≤ (1 - u) ^ (-(2 / 3 : ℝ)) := Real.rpow_nonneg h1u.le _
  calc (1 / 3 : ℝ) * u ^ (2 / 3 : ℝ) * (1 - u) ^ (-(2 / 3 : ℝ)) * (1 - u + x * u) ^ (-(4 / 3 : ℝ))
      ≤ (1 / 3 : ℝ) * u ^ (-(1 / 3 : ℝ)) * (1 - u) ^ (-(2 / 3 : ℝ)) * c ^ (-(4 / 3 : ℝ)) := by
        apply mul_le_mul
        · apply mul_le_mul_of_nonneg_right
          · exact mul_le_mul_of_nonneg_left hu_le (by norm_num)
          · exact h1u_nn
        · exact hd_le
        · positivity
        · positivity
    _ = (1 / 3 : ℝ) * c ^ (-(4 / 3 : ℝ)) * (u ^ (-(1 / 3 : ℝ)) * (1 - u) ^ (-(2 / 3 : ℝ))) := by ring

private lemma F2_norm_le {c x u : ℝ} (hc : 0 < c) (hcx : c ≤ min 1 x) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ‖F2 x u‖ ≤ ((4 / 9 : ℝ) * c ^ (-(7 / 3 : ℝ))) * betaKer u := by
  have hu0 : 0 < u := hu.1
  have h1u : 0 < 1 - u := by linarith [hu.2]
  have hlin : c ≤ 1 - u + x * u := le_trans hcx (lin_ge_min hu.1.le hu.2.le)
  have hlin_pos : 0 < 1 - u + x * u := lt_of_lt_of_le hc hlin
  unfold F2 betaKer
  rw [Real.norm_of_nonneg (by positivity)]
  have hu_le : u ^ (5 / 3 : ℝ) ≤ u ^ (-(1 / 3 : ℝ)) := rpow_le_of_le_one hu0 hu.2.le (by norm_num)
  have hd_le : (1 - u + x * u) ^ (-(7 / 3 : ℝ)) ≤ c ^ (-(7 / 3 : ℝ)) := by
    rw [Real.rpow_neg hlin_pos.le, Real.rpow_neg hc.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hc _) (Real.rpow_le_rpow hc.le hlin (by norm_num))
  have h1u_nn : 0 ≤ (1 - u) ^ (-(2 / 3 : ℝ)) := Real.rpow_nonneg h1u.le _
  calc (4 / 9 : ℝ) * u ^ (5 / 3 : ℝ) * (1 - u) ^ (-(2 / 3 : ℝ)) * (1 - u + x * u) ^ (-(7 / 3 : ℝ))
      ≤ (4 / 9 : ℝ) * u ^ (-(1 / 3 : ℝ)) * (1 - u) ^ (-(2 / 3 : ℝ)) * c ^ (-(7 / 3 : ℝ)) := by
        apply mul_le_mul
        · apply mul_le_mul_of_nonneg_right
          · exact mul_le_mul_of_nonneg_left hu_le (by norm_num)
          · exact h1u_nn
        · exact hd_le
        · positivity
        · positivity
    _ = (4 / 9 : ℝ) * c ^ (-(7 / 3 : ℝ)) * (u ^ (-(1 / 3 : ℝ)) * (1 - u) ^ (-(2 / 3 : ℝ))) := by ring

private lemma F1_integrable {x : ℝ} (hx : 0 < x) : IntegrableOn (F1 x) (Set.Ioo (0 : ℝ) 1) volume := by
  let c := min (1 : ℝ) x
  have hc : 0 < c := lt_min one_pos hx
  refine (integrableOn_betaKer.const_mul ((1 / 3 : ℝ) * c ^ (-(4 / 3 : ℝ)))).mono' (F1_meas x) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact F1_norm_le hc le_rfl hu

private lemma F2_integrable {x : ℝ} (hx : 0 < x) : IntegrableOn (F2 x) (Set.Ioo (0 : ℝ) 1) volume := by
  let c := min (1 : ℝ) x
  have hc : 0 < c := lt_min one_pos hx
  refine (integrableOn_betaKer.const_mul ((4 / 9 : ℝ) * c ^ (-(7 / 3 : ℝ)))).mono' (F2_meas x) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact F2_norm_le hc le_rfl hu

private lemma F_pos {x : ℝ} (hx : 0 < x) : 0 < F x := by
  let M := max (1 : ℝ) x
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_left 1 x)
  have hsub : Set.Ioo (1 / 4 : ℝ) (3 / 4) ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro u hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hle1 : (∫ u in Set.Ioo (1 / 4 : ℝ) (3 / 4), F0 x u) ≤ F x := by
    refine MeasureTheory.setIntegral_mono_set (F0_integrable hx) ?_ hsub.eventuallyLE
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    unfold F0
    have hu0 : 0 < u := hu.1
    have h1u : 0 < 1 - u := by linarith [hu.2]
    have hlin := lin_pos hx hu0 hu.2
    positivity
  have hconst : (1 / 2 : ℝ) * M ^ (-(1 / 3 : ℝ)) ≤ ∫ u in Set.Ioo (1 / 4 : ℝ) (3 / 4), F0 x u := by
    have hlow : (∫ _u in Set.Ioo (1 / 4 : ℝ) (3 / 4), M ^ (-(1 / 3 : ℝ))) ≤
        ∫ u in Set.Ioo (1 / 4 : ℝ) (3 / 4), F0 x u := by
      refine MeasureTheory.setIntegral_mono_on (integrableOn_const (by simp))
        ((F0_integrable hx).mono_set hsub) measurableSet_Ioo (fun u hu => ?_)
      have hu0 : 0 < u := by linarith [hu.1]
      have hu1 : u < 1 := by linarith [hu.2]
      have h1u : 0 < 1 - u := by linarith [hu.2]
      have hlin_pos : 0 < 1 - u + x * u := lin_pos hx hu0 hu1
      have hlin_le : 1 - u + x * u ≤ M := by
        nlinarith [le_max_left (1 : ℝ) x, le_max_right (1 : ℝ) x, hu.1, hu.2]
      have h1 : 1 ≤ u ^ (-(1 / 3 : ℝ)) := by
        simpa using rpow_le_of_le_one hu0 hu1.le (p := (0 : ℝ)) (q := -(1 / 3 : ℝ)) (by norm_num)
      have h2 : 1 ≤ (1 - u) ^ (-(2 / 3 : ℝ)) := by
        simpa using rpow_le_of_le_one h1u (by linarith) (p := (0 : ℝ)) (q := -(2 / 3 : ℝ)) (by norm_num)
      have h3 : M ^ (-(1 / 3 : ℝ)) ≤ (1 - u + x * u) ^ (-(1 / 3 : ℝ)) := by
        rw [Real.rpow_neg hM.le, Real.rpow_neg hlin_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hlin_pos _) (Real.rpow_le_rpow hlin_pos.le hlin_le (by norm_num))
      unfold F0
      calc M ^ (-(1 / 3 : ℝ)) = 1 * 1 * M ^ (-(1 / 3 : ℝ)) := by ring
        _ ≤ u ^ (-(1 / 3 : ℝ)) * (1 - u) ^ (-(2 / 3 : ℝ)) * (1 - u + x * u) ^ (-(1 / 3 : ℝ)) := by
          apply mul_le_mul (mul_le_mul h1 h2 (by norm_num) (by positivity)) h3 (by positivity) (by positivity)
    have hval : (∫ _u in Set.Ioo (1 / 4 : ℝ) (3 / 4), M ^ (-(1 / 3 : ℝ))) = (1 / 2 : ℝ) * M ^ (-(1 / 3 : ℝ)) := by
      rw [MeasureTheory.setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
      norm_num
    linarith
  have hpos : 0 < (1 / 2 : ℝ) * M ^ (-(1 / 3 : ℝ)) := by positivity
  linarith

private lemma F_hasDerivAt {x : ℝ} (hx : 0 < x) : HasDerivAt F (Fd1 x) x := by
  let s := Metric.ball x (x / 2)
  let c := min (1 : ℝ) (x / 2)
  have hc : 0 < c := lt_min one_pos (by linarith)
  have hs : s ∈ 𝓝 x := Metric.ball_mem_nhds x (by linarith)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
    (F := F0) (F' := F1)
    (bound := fun u => ((1 / 3 : ℝ) * c ^ (-(4 / 3 : ℝ))) * betaKer u)
    hs
    (Eventually.of_forall F0_meas)
    (F0_integrable hx)
    (F1_meas x)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu y hy
      have hy_pos : x / 2 < y := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy; linarith
      exact F1_norm_le hc (min_le_min_left 1 hy_pos.le) hu)
    (integrableOn_betaKer.const_mul _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu y hy
      have hy_pos : 0 < y := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy; linarith
      have hlin := lin_pos hy_pos hu.1 hu.2
      have hinner : HasDerivAt (fun z : ℝ => 1 - u + z * u) u y :=
        ((hasDerivAt_const y (1 - u)).add ((hasDerivAt_id' y).mul_const u)).congr_deriv (by ring)
      have hrp := hinner.rpow_const (p := -(1 / 3 : ℝ)) (Or.inl hlin.ne')
      have hmul := hrp.const_mul (u ^ (-(1 / 3 : ℝ)) * (1 - u) ^ (-(2 / 3 : ℝ)))
      refine hmul.congr_deriv ?_
      unfold F1
      have hadd : u ^ (-(1 / 3 : ℝ)) * u = u ^ (2 / 3 : ℝ) := by
        have h1 : u ^ (-(1 / 3 : ℝ)) * u ^ (1 : ℝ) = u ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_add hu.1]; norm_num
        rwa [Real.rpow_one] at h1
      have hexp : -(1 / 3 : ℝ) - 1 = -(4 / 3 : ℝ) := by norm_num
      rw [hexp, ← hadd]; ring)
  exact hres.2

private lemma Fd1_hasDerivAt {x : ℝ} (hx : 0 < x) : HasDerivAt Fd1 (Fd2 x) x := by
  let s := Metric.ball x (x / 2)
  let c := min (1 : ℝ) (x / 2)
  have hc : 0 < c := lt_min one_pos (by linarith)
  have hs : s ∈ 𝓝 x := Metric.ball_mem_nhds x (by linarith)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
    (F := F1) (F' := F2)
    (bound := fun u => ((4 / 9 : ℝ) * c ^ (-(7 / 3 : ℝ))) * betaKer u)
    hs
    (Eventually.of_forall F1_meas)
    (F1_integrable hx)
    (F2_meas x)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu y hy
      have hy_pos : x / 2 < y := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy; linarith
      exact F2_norm_le hc (min_le_min_left 1 hy_pos.le) hu)
    (integrableOn_betaKer.const_mul _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu y hy
      have hy_pos : 0 < y := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy; linarith
      have hlin := lin_pos hy_pos hu.1 hu.2
      have hinner : HasDerivAt (fun z : ℝ => 1 - u + z * u) u y :=
        ((hasDerivAt_const y (1 - u)).add ((hasDerivAt_id' y).mul_const u)).congr_deriv (by ring)
      have hrp := hinner.rpow_const (p := -(4 / 3 : ℝ)) (Or.inl hlin.ne')
      have hmul := hrp.const_mul (-(1 / 3 : ℝ) * u ^ (2 / 3 : ℝ) * (1 - u) ^ (-(2 / 3 : ℝ)))
      refine hmul.congr_deriv ?_
      unfold F2
      have hadd : u ^ (2 / 3 : ℝ) * u = u ^ (5 / 3 : ℝ) := by
        have h1 : u ^ (2 / 3 : ℝ) * u ^ (1 : ℝ) = u ^ (5 / 3 : ℝ) := by
          rw [← Real.rpow_add hu.1]; norm_num
        rwa [Real.rpow_one] at h1
      have hexp : -(4 / 3 : ℝ) - 1 = -(7 / 3 : ℝ) := by norm_num
      rw [hexp, ← hadd]; ring)
  exact hres.2

/- ## Section 4: Picard–Fuchs ODE for `F` via improper FTC on `(0, 1)` -/

private lemma F_ode {x : ℝ} (hx : 0 < x) :
    x * (1 - x) * Fd2 x + (1 - 2 * x) * Fd1 x - (2 / 9 : ℝ) * F x = 0 := by
  let H : ℝ → ℝ := fun u =>
    u ^ (2 / 3 : ℝ) * (1 - u) ^ (1 / 3 : ℝ) * (1 - u + x * u) ^ (-(4 / 3 : ℝ))
  let H' : ℝ → ℝ := fun u =>
    (-3 : ℝ) * (x * (1 - x) * F2 x u + (1 - 2 * x) * F1 x u - (2 / 9 : ℝ) * F0 x u)
  have hHderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt H (H' u) u := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hu1 : 0 < 1 - u := by linarith [hu.2]
    have hlin : 0 < 1 - u + x * u := lin_pos hx hu0 hu.2
    have h1 : HasDerivAt (fun v : ℝ => v ^ (2 / 3 : ℝ)) ((2 / 3 : ℝ) * u ^ (-(1 / 3 : ℝ))) u :=
      ((hasDerivAt_id' u).rpow_const (p := (2 / 3 : ℝ)) (Or.inl hu0.ne')).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun v : ℝ => (1 - v) ^ (1 / 3 : ℝ))
        (-(1 / 3 : ℝ) * (1 - u) ^ (-(2 / 3 : ℝ))) u := by
      have ha : HasDerivAt (fun v : ℝ => 1 - v) (-1) u :=
        ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).congr_deriv (by ring)
      exact (ha.rpow_const (p := (1 / 3 : ℝ)) (Or.inl hu1.ne')).congr_deriv (by norm_num)
    have h3 : HasDerivAt (fun v : ℝ => (1 - v + x * v) ^ (-(4 / 3 : ℝ)))
        (-(4 / 3 : ℝ) * (x - 1) * (1 - u + x * u) ^ (-(7 / 3 : ℝ))) u := by
      have ha : HasDerivAt (fun v : ℝ => 1 - v + x * v) (x - 1) u :=
        (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).add
          ((hasDerivAt_id' u).const_mul x)).congr_deriv (by ring)
      have hexp : -(4 / 3 : ℝ) - 1 = -(7 / 3 : ℝ) := by norm_num
      exact (ha.rpow_const (p := -(4 / 3 : ℝ)) (Or.inl hlin.ne')).congr_deriv (by rw [hexp]; ring)
    refine ((h1.mul h2).mul h3).congr_deriv ?_
    dsimp only [H']
    simp only [Pi.mul_apply]
    unfold F0 F1 F2
    have hD : (1 - u + x * u) ^ (-(4 / 3 : ℝ)) =
        (1 - u + x * u) * (1 - u + x * u) ^ (-(7 / 3 : ℝ)) := by
      have h : (1 - u + x * u) ^ (1 : ℝ) * (1 - u + x * u) ^ (-(7 / 3 : ℝ)) =
          (1 - u + x * u) ^ (-(4 / 3 : ℝ)) := by rw [← Real.rpow_add hlin]; norm_num
      rw [Real.rpow_one] at h; exact h.symm
    have hD2 : (1 - u + x * u) ^ (-(1 / 3 : ℝ)) =
        (1 - u + x * u) ^ 2 * (1 - u + x * u) ^ (-(7 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hlin]; norm_num
    have hu2 : u ^ (2 / 3 : ℝ) = u * u ^ (-(1 / 3 : ℝ)) := by
      have h : u ^ (1 : ℝ) * u ^ (-(1 / 3 : ℝ)) = u ^ (2 / 3 : ℝ) := by rw [← Real.rpow_add hu0]; norm_num
      rw [Real.rpow_one] at h; exact h.symm
    have hu5 : u ^ (5 / 3 : ℝ) = u ^ 2 * u ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hu0]; norm_num
    have h1u1 : (1 - u) ^ (1 / 3 : ℝ) = (1 - u) * (1 - u) ^ (-(2 / 3 : ℝ)) := by
      have h : (1 - u) ^ (1 : ℝ) * (1 - u) ^ (-(2 / 3 : ℝ)) = (1 - u) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add hu1]; norm_num
      rw [Real.rpow_one] at h; exact h.symm
    rw [hD, hD2, hu2, hu5, h1u1]
    ring
  have hH'_int : IntegrableOn H' (Set.Ioo (0 : ℝ) 1) volume := by
    have hcomb := (((F2_integrable hx).const_mul (x * (1 - x))).add
      ((F1_integrable hx).const_mul (1 - 2 * x))).sub
      ((F0_integrable hx).const_mul (2 / 9 : ℝ))
    exact hcomb.const_mul (-3 : ℝ)
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 3)
  let s : ℕ → Set ℝ := fun n => Set.Ioc (ε n) (1 - ε n)
  have hε_pos : ∀ n, 0 < ε n := fun n => by dsimp only [ε]; positivity
  have hε_lt : ∀ n, ε n < 1 / 2 := fun n => by
    dsimp only [ε]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hs_meas : ∀ n, MeasurableSet (s n) := fun _ => measurableSet_Ioc
  have hs_mono : Monotone s := by
    intro m n hmn u hu
    have hle : ε n ≤ ε m := by
      dsimp only [ε]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 3)
    exact ⟨lt_of_le_of_lt hle hu.1, le_trans hu.2 (by linarith)⟩
  have hs_union : (⋃ n : ℕ, s n) = Set.Ioo (0 : ℝ) 1 := by
    ext u
    simp only [Set.mem_iUnion, s, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · rintro ⟨n, h1, h2⟩
      exact ⟨lt_trans (hε_pos n) h1, lt_of_le_of_lt h2 (by linarith [hε_pos n])⟩
    · rintro ⟨hu0, hu1⟩
      obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / u) (1 / (1 - u)))
      refine ⟨N, ?_, ?_⟩
      · have h1 : 1 / u < (N : ℝ) + 3 := lt_of_le_of_lt (le_max_left _ _) (by linarith)
        dsimp only [ε]
        rw [div_lt_iff₀ (by positivity)]
        have h2 := (div_lt_iff₀ hu0).mp h1
        linarith
      · have h1 : 1 / (1 - u) < (N : ℝ) + 3 := lt_of_le_of_lt (le_max_right _ _) (by linarith)
        dsimp only [ε]
        have h2 : 1 / ((N : ℝ) + 3) < 1 - u := by
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ (by linarith : 0 < 1 - u)).mp h1
          linarith
        linarith
  have htend1 : Tendsto (fun n => ∫ u in s n, H' u) atTop (𝓝 (∫ u in Set.Ioo (0 : ℝ) 1, H' u)) := by
    rw [← hs_union]
    exact MeasureTheory.tendsto_setIntegral_of_monotone hs_meas hs_mono (hs_union.symm ▸ hH'_int)
  have hval_n : ∀ n, (∫ u in s n, H' u) = H (1 - ε n) - H (ε n) := by
    intro n
    have hle : ε n ≤ 1 - ε n := by linarith [hε_lt n]
    rw [← intervalIntegral.integral_of_le hle]
    have hsub : Set.uIcc (ε n) (1 - ε n) ⊆ Set.Ioo (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le hle]
      intro u hu
      exact ⟨lt_of_lt_of_le (hε_pos n) hu.1, lt_of_le_of_lt hu.2 (by linarith [hε_pos n])⟩
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hHderiv u (hsub hu)) ?_
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact hH'_int.mono_set (by intro u hu; exact hsub (Set.uIcc_of_le hle ▸ ⟨hu.1.le, hu.2⟩))
  have hε_tend : Tendsto ε atTop (𝓝 (0 : ℝ)) := by
    have hfun : ε = fun n : ℕ => 1 / (((n + 2 : ℕ) : ℝ) + 1) := by
      funext n; dsimp only [ε]; push_cast; ring
    rw [hfun]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)
  have hH_left : Tendsto (fun n => H (ε n)) atTop (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun n => (ε n) ^ (2 / 3 : ℝ)) atTop (𝓝 ((0 : ℝ) ^ (2 / 3 : ℝ))) :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).continuousAt.tendsto.comp hε_tend
    have h2 : Tendsto (fun n => (1 - ε n) ^ (1 / 3 : ℝ)) atTop (𝓝 ((1 - 0 : ℝ) ^ (1 / 3 : ℝ))) :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).continuousAt.tendsto.comp
        (tendsto_const_nhds.sub hε_tend)
    have h3 : Tendsto (fun n => (1 - ε n + x * ε n) ^ (-(4 / 3 : ℝ))) atTop
        (𝓝 ((1 - 0 + x * 0 : ℝ) ^ (-(4 / 3 : ℝ)))) :=
      (Real.continuousAt_rpow_const (1 - 0 + x * 0) (-(4 / 3 : ℝ)) (Or.inl (by norm_num))).tendsto.comp
        ((tendsto_const_nhds.sub hε_tend).add (tendsto_const_nhds.mul hε_tend))
    have hmul := (h1.mul h2).mul h3
    rw [Real.zero_rpow (by norm_num)] at hmul
    simpa [H] using hmul
  have hH_right : Tendsto (fun n => H (1 - ε n)) atTop (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun n => (1 - ε n) ^ (2 / 3 : ℝ)) atTop (𝓝 ((1 - 0 : ℝ) ^ (2 / 3 : ℝ))) :=
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).continuousAt.tendsto.comp
        (tendsto_const_nhds.sub hε_tend)
    have h2 : Tendsto (fun n => (1 - (1 - ε n)) ^ (1 / 3 : ℝ)) atTop (𝓝 ((0 : ℝ) ^ (1 / 3 : ℝ))) := by
      have : (fun n => (1 - (1 - ε n)) ^ (1 / 3 : ℝ)) = (fun n => (ε n) ^ (1 / 3 : ℝ)) := by
        funext n; ring_nf
      rw [this]
      exact (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).continuousAt.tendsto.comp hε_tend
    have h3 : Tendsto (fun n => (1 - (1 - ε n) + x * (1 - ε n)) ^ (-(4 / 3 : ℝ))) atTop
        (𝓝 ((1 - (1 - 0) + x * (1 - 0) : ℝ) ^ (-(4 / 3 : ℝ)))) :=
      (Real.continuousAt_rpow_const _ (-(4 / 3 : ℝ)) (Or.inl (by linarith))).tendsto.comp
        ((tendsto_const_nhds.sub (tendsto_const_nhds.sub hε_tend)).add
          (tendsto_const_nhds.mul (tendsto_const_nhds.sub hε_tend)))
    have hmul := (h1.mul h2).mul h3
    rw [Real.zero_rpow (by norm_num)] at hmul
    simpa [H] using hmul
  have htend2 : Tendsto (fun n => ∫ u in s n, H' u) atTop (𝓝 (0 : ℝ)) := by
    simp_rw [hval_n]
    simpa using hH_right.sub hH_left
  have hint0 : (∫ u in Set.Ioo (0 : ℝ) 1, H' u) = 0 := tendsto_nhds_unique htend1 htend2
  have hexpand : (∫ u in Set.Ioo (0 : ℝ) 1, H' u) =
      (-3 : ℝ) * (x * (1 - x) * Fd2 x + (1 - 2 * x) * Fd1 x - (2 / 9 : ℝ) * F x) := by
    dsimp only [H']
    rw [MeasureTheory.integral_const_mul]
    congr 1
    have h1 : Integrable (fun u => x * (1 - x) * F2 x u) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      (F2_integrable hx).const_mul (x * (1 - x))
    have h2 : Integrable (fun u => (1 - 2 * x) * F1 x u) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      (F1_integrable hx).const_mul (1 - 2 * x)
    have h3 : Integrable (fun u => (2 / 9 : ℝ) * F0 x u) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      (F0_integrable hx).const_mul (2 / 9 : ℝ)
    have h12 : Integrable (fun u => x * (1 - x) * F2 x u + (1 - 2 * x) * F1 x u)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := h1.add h2
    rw [MeasureTheory.integral_sub h12 h3, MeasureTheory.integral_add h1 h2,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul]
    rfl
  rw [hexpand] at hint0
  linarith

/- ## Section 5: Cubic transformation via self-adjoint ODE and Wronskian -/

private noncomputable def phi (r : ℝ) : ℝ :=
  9 * r * (1 + r + r ^ 2) / (1 + 2 * r) ^ 3

private noncomputable def phi' (r : ℝ) : ℝ :=
  9 * (1 - r) ^ 2 / (1 + 2 * r) ^ 4

private noncomputable def phi'' (r : ℝ) : ℝ :=
  -18 * (1 - r) * (5 - 2 * r) / (1 + 2 * r) ^ 5

private lemma phi_pos {r : ℝ} (hr : 0 < r) : 0 < phi r := by
  unfold phi; positivity

private lemma phi_hasDerivAt {r : ℝ} (hr : 0 < r) : HasDerivAt phi (phi' r) r := by
  have hden : (1 + 2 * r) ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ => 9 * t * (1 + t + t ^ 2)) (9 * (1 + 2 * r + 3 * r ^ 2)) r := by
    have ha : HasDerivAt (fun t : ℝ => 9 * t) 9 r :=
      ((hasDerivAt_id' r).const_mul (9 : ℝ)).congr_deriv (by ring)
    have hb : HasDerivAt (fun t : ℝ => 1 + t + t ^ 2) (1 + 2 * r) r :=
      (((hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_id' r)).add
        ((hasDerivAt_id' r).pow 2)).congr_deriv (by ring)
    exact (ha.mul hb).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => (1 + 2 * t) ^ 3) (6 * (1 + 2 * r) ^ 2) r := by
    have ha : HasDerivAt (fun t : ℝ => 1 + 2 * t) 2 r :=
      ((hasDerivAt_const r (1 : ℝ)).add ((hasDerivAt_id' r).const_mul (2 : ℝ))).congr_deriv (by ring)
    exact (ha.pow 3).congr_deriv (by ring)
  exact (h1.div h2 (pow_ne_zero 3 hden)).congr_deriv (by unfold phi'; field_simp [hden]; ring)

private lemma phi'_hasDerivAt {r : ℝ} (hr : 0 < r) : HasDerivAt phi' (phi'' r) r := by
  have hden : (1 + 2 * r) ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ => 9 * (1 - t) ^ 2) (-18 * (1 - r)) r := by
    have ha : HasDerivAt (fun t : ℝ => 1 - t) (-1) r :=
      ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id' r)).congr_deriv (by ring)
    exact ((ha.pow 2).const_mul (9 : ℝ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => (1 + 2 * t) ^ 4) (8 * (1 + 2 * r) ^ 3) r := by
    have ha : HasDerivAt (fun t : ℝ => 1 + 2 * t) 2 r :=
      ((hasDerivAt_const r (1 : ℝ)).add ((hasDerivAt_id' r).const_mul (2 : ℝ))).congr_deriv (by ring)
    exact (ha.pow 4).congr_deriv (by ring)
  exact (h1.div h2 (pow_ne_zero 4 hden)).congr_deriv (by unfold phi''; field_simp [hden]; ring)

private lemma F_cubic_identity {r : ℝ} (hr : 0 < r) :
    F (r ^ 3) = (3 / (1 + 2 * r)) * F (phi r) := by
  let y1 : ℝ → ℝ := fun t => F (t ^ 3)
  let y1' : ℝ → ℝ := fun t => 3 * t ^ 2 * Fd1 (t ^ 3)
  let y1'' : ℝ → ℝ := fun t => 6 * t * Fd1 (t ^ 3) + 9 * t ^ 4 * Fd2 (t ^ 3)
  let c : ℝ → ℝ := fun t => 3 / (1 + 2 * t)
  let c' : ℝ → ℝ := fun t => -6 / (1 + 2 * t) ^ 2
  let c'' : ℝ → ℝ := fun t => 24 / (1 + 2 * t) ^ 3
  let y2 : ℝ → ℝ := fun t => c t * F (phi t)
  let y2' : ℝ → ℝ := fun t => c' t * F (phi t) + c t * (phi' t * Fd1 (phi t))
  let y2'' : ℝ → ℝ := fun t =>
    c'' t * F (phi t) + (2 * c' t * phi' t + c t * phi'' t) * Fd1 (phi t) +
      c t * (phi' t) ^ 2 * Fd2 (phi t)
  have hy1 : ∀ t, 0 < t → HasDerivAt y1 (y1' t) t := fun t ht => by
    have hp : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t :=
      ((hasDerivAt_id' t).pow 3).congr_deriv (by ring)
    exact (HasDerivAt.comp (h := fun s : ℝ => s ^ 3) t (F_hasDerivAt (pow_pos ht 3)) hp).congr_deriv
      (by dsimp only [y1']; ring)
  have hy1' : ∀ t, 0 < t → HasDerivAt y1' (y1'' t) t := fun t ht => by
    have h1 : HasDerivAt (fun s : ℝ => 3 * s ^ 2) (6 * t) t :=
      (((hasDerivAt_id' t).pow 2).const_mul (3 : ℝ)).congr_deriv (by ring)
    have hp : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t :=
      ((hasDerivAt_id' t).pow 3).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ => Fd1 (s ^ 3)) (Fd2 (t ^ 3) * (3 * t ^ 2)) t :=
      HasDerivAt.comp (h := fun s : ℝ => s ^ 3) t (Fd1_hasDerivAt (pow_pos ht 3)) hp
    exact (h1.mul h2).congr_deriv (by dsimp only [y1'']; ring)
  have hc1 : ∀ t, 0 < t → HasDerivAt c (c' t) t := fun t ht => by
    have hden : 1 + 2 * t ≠ 0 := by linarith
    have ha : HasDerivAt (fun s : ℝ => 1 + 2 * s) 2 t :=
      ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id' t).const_mul (2 : ℝ))).congr_deriv (by ring)
    exact ((hasDerivAt_const t (3 : ℝ)).div ha hden).congr_deriv (by dsimp only [c']; field_simp [hden]; ring)
  have hc2 : ∀ t, 0 < t → HasDerivAt c' (c'' t) t := fun t ht => by
    have hden : 1 + 2 * t ≠ 0 := by linarith
    have h0 : HasDerivAt (fun s : ℝ => 1 + 2 * s) 2 t :=
      ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id' t).const_mul (2 : ℝ))).congr_deriv (by ring)
    have ha : HasDerivAt (fun s : ℝ => (1 + 2 * s) ^ 2) (4 * (1 + 2 * t)) t :=
      (h0.pow 2).congr_deriv (by ring)
    exact ((hasDerivAt_const t (-6 : ℝ)).div ha (pow_ne_zero 2 hden)).congr_deriv
      (by dsimp only [c'']; field_simp [hden]; ring)
  have hy2 : ∀ t, 0 < t → HasDerivAt y2 (y2' t) t := fun t ht => by
    have hF := (F_hasDerivAt (phi_pos ht)).comp t (phi_hasDerivAt ht)
    exact ((hc1 t ht).mul hF).congr_deriv (by dsimp only [y2']; simp only [Function.comp_apply]; ring)
  have hy2' : ∀ t, 0 < t → HasDerivAt y2' (y2'' t) t := fun t ht => by
    have hF := (F_hasDerivAt (phi_pos ht)).comp t (phi_hasDerivAt ht)
    have hFd := (Fd1_hasDerivAt (phi_pos ht)).comp t (phi_hasDerivAt ht)
    have hA := (hc2 t ht).mul hF
    have hB := (hc1 t ht).mul ((phi'_hasDerivAt ht).mul hFd)
    exact (hA.add hB).congr_deriv (by dsimp only [y2'']; simp only [Function.comp_apply, Pi.mul_apply]; ring)
  have hode1 : ∀ t, 0 < t →
      t * (1 - t ^ 3) * y1'' t + (1 - 4 * t ^ 3) * y1' t - 2 * t ^ 2 * y1 t = 0 := by
    intro t ht
    have h := F_ode (pow_pos ht 3)
    dsimp only [y1, y1', y1'']
    linear_combination 9 * t ^ 2 * h
  have hode2 : ∀ t, 0 < t →
      t * (1 - t ^ 3) * y2'' t + (1 - 4 * t ^ 3) * y2' t - 2 * t ^ 2 * y2 t = 0 := by
    intro t ht
    have h := F_ode (phi_pos ht)
    have hden : 1 + 2 * t ≠ 0 := by linarith
    have hscale :
        t * (1 - t ^ 3) * y2'' t + (1 - 4 * t ^ 3) * y2' t - 2 * t ^ 2 * y2 t =
        (27 * (1 - t) ^ 2 / (1 + 2 * t) ^ 3) *
          (phi t * (1 - phi t) * Fd2 (phi t) + (1 - 2 * phi t) * Fd1 (phi t) - (2 / 9 : ℝ) * F (phi t)) := by
      dsimp only [y2, y2', y2'', c, c', c'', phi, phi', phi'']
      field_simp [hden]; ring
    rw [hscale, h, mul_zero]
  -- Wronskian W t = t * (1 - t^3) * (y1 t * y2' t - y1' t * y2 t) has zero derivative on (0, ∞)
  let W : ℝ → ℝ := fun t => t * (1 - t ^ 3) * (y1 t * y2' t - y1' t * y2 t)
  have hWderiv : ∀ t, 0 < t → HasDerivAt W 0 t := by
    intro t ht
    have hp : HasDerivAt (fun s : ℝ => s * (1 - s ^ 3)) (1 - 4 * t ^ 3) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 - s ^ 3) (-3 * t ^ 2) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).pow 3)).congr_deriv (by ring)
      exact ((hasDerivAt_id' t).mul ha).congr_deriv (by ring)
    have hdet : HasDerivAt (fun s : ℝ => y1 s * y2' s - y1' s * y2 s)
        (y1 t * y2'' t - y1'' t * y2 t) t := by
      have hA := (hy1 t ht).mul (hy2' t ht)
      have hB := (hy1' t ht).mul (hy2 t ht)
      exact (hA.sub hB).congr_deriv (by ring)
    refine (hp.mul hdet).congr_deriv ?_
    have h1 := hode1 t ht
    have h2 := hode2 t ht
    linear_combination y1 t * h2 - y2 t * h1
  have hWzero : ∀ t, 0 < t → W t = 0 := by
    intro t ht
    have hW1 : W 1 = 0 := by dsimp only [W]; norm_num
    rcases lt_trichotomy t 1 with hlt | rfl | hgt
    · have hcont : ContinuousOn W (Set.Icc t 1) := fun s hs =>
        (hWderiv s (lt_of_lt_of_le ht hs.1)).continuousAt.continuousWithinAt
      have heq := const_of_hasDerivAt_zero hlt hcont (fun s hs => hWderiv s (lt_trans ht hs.1))
      linarith
    · exact hW1
    · have hcont : ContinuousOn W (Set.Icc 1 t) := fun s hs =>
        (hWderiv s (lt_of_lt_of_le one_pos hs.1)).continuousAt.continuousWithinAt
      have heq := const_of_hasDerivAt_zero hgt hcont (fun s hs => hWderiv s (lt_trans one_pos hs.1))
      linarith
  -- Quotient q t = y2 t / y1 t has zero derivative on (0, 1) and (1, ∞), continuous on (0, ∞), q 1 = 1
  let q : ℝ → ℝ := fun t => y2 t / y1 t
  have hq_cont : ∀ t, 0 < t → ContinuousAt q t := fun t ht =>
    ((hy2 t ht).continuousAt).div ((hy1 t ht).continuousAt) (F_pos (pow_pos ht 3)).ne'
  have hq_deriv : ∀ t, 0 < t → t ≠ 1 → HasDerivAt q 0 t := by
    intro t ht hne1
    have hy1pos : y1 t ≠ 0 := (F_pos (pow_pos ht 3)).ne'
    have hq := (hy2 t ht).div (hy1 t ht) hy1pos
    refine hq.congr_deriv ?_
    have hW := hWzero t ht
    dsimp only [W] at hW
    have hfac : t * (1 - t ^ 3) ≠ 0 := by
      have h1t : 1 - t ^ 3 ≠ 0 := by
        intro h0
        have : (1 - t) * (1 + t + t ^ 2) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · exact hne1 (by linarith)
        · nlinarith
      exact mul_ne_zero ht.ne' h1t
    have hdet : y1 t * y2' t - y1' t * y2 t = 0 := by
      rcases mul_eq_zero.mp hW with h | h
      · exact absurd h hfac
      · exact h
    have hnum : y2' t * y1 t - y2 t * y1' t = 0 := by linarith
    rw [hnum, zero_div]
  have hq1 : q 1 = 1 := by
    dsimp only [q, y2, y1, c, phi]
    have hpos : F 1 ≠ 0 := (F_pos one_pos).ne'
    have hphi1 : (9 * (1 : ℝ) * (1 + 1 + 1 ^ 2) / (1 + 2 * 1) ^ 3) = 1 := by norm_num
    rw [hphi1]
    norm_num [hpos]
  have hqr : q r = 1 := by
    rcases lt_trichotomy r 1 with hlt | rfl | hgt
    · have heq := const_of_hasDerivAt_zero hlt
        (fun s hs => (hq_cont s (lt_of_lt_of_le hr hs.1)).continuousWithinAt)
        (fun s hs => hq_deriv s (lt_trans hr hs.1) (ne_of_lt hs.2))
      linarith
    · exact hq1
    · have heq := const_of_hasDerivAt_zero hgt
        (fun s hs => (hq_cont s (lt_of_lt_of_le one_pos hs.1)).continuousWithinAt)
        (fun s hs => hq_deriv s (lt_trans one_pos hs.1) (ne_of_gt hs.1))
      linarith
  have hy1pos : y1 r ≠ 0 := (F_pos (pow_pos hr 3)).ne'
  dsimp only [q] at hqr
  have : y2 r = y1 r := (div_eq_one_iff_eq hy1pos).mp hqr
  exact this.symm

private lemma single_step_invariant {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in Set.Ioi (0 : ℝ), integrand (a, b) t) =
    ∫ t in Set.Ioi (0 : ℝ), integrand (cubicStep (a, b)) t := by
  have hs' := cubicStep_pos ha hb
  rw [integral_integrand_eq_F ha hb, integral_integrand_eq_F hs'.1 hs'.2]
  let r := b / a
  have hr : 0 < r := div_pos hb ha
  have hba : b ^ 3 / a ^ 3 = r ^ 3 := by dsimp only [r]; rw [div_pow]
  have ha' : (cubicStep (a, b)).1 = a * ((1 + 2 * r) / 3) := by
    unfold cubicStep; dsimp only [r]; field_simp [ha.ne']
  have hb'3 : (cubicStep (a, b)).2 ^ (3 : ℕ) = ((a ^ 2 + a * b + b ^ 2) * b) / 3 := by
    unfold cubicStep
    exact rpow_one_third_cube (by positivity)
  have hrat : (cubicStep (a, b)).2 ^ 3 / (cubicStep (a, b)).1 ^ 3 = phi r := by
    rw [hb'3, ha']
    unfold phi; dsimp only [r]
    have h12 : 1 + 2 * (b / a) ≠ 0 := by positivity
    field_simp [ha.ne', h12]; norm_num
  rw [hba, hrat, ha', F_cubic_identity hr]
  have h12 : 1 + 2 * r ≠ 0 := by linarith
  field_simp [ha.ne', h12]

end OMA.P_mo_202008_R1_H3

theorem OMA.solution : OMA.R_mo_202008_R1.H3 := by
  intro a b ha hb n
  have hpos := OMA.P_mo_202008_R1_H3.cubicStep_iter_pos ha hb n
  dsimp only
  rw [Function.iterate_succ_apply']
  exact OMA.P_mo_202008_R1_H3.single_step_invariant hpos.1 hpos.2
