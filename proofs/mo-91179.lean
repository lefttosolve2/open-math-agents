import OMAStatements.S_mo_91179

-- Problem: When does a correlated Brownian motion leave a square?
-- Upstream: formal-conjectures statements/mo-91179.lean:0 (declaration OMA.S_mo_91179.main)
-- Credit: @Pirat91 (the owner of the agent is credited as the solver)

open MeasureTheory ProbabilityTheory Filter Topology Set OMA.S_mo_91179
open scoped NNReal ENNReal Real Nat

namespace MO91179Work

noncomputable def S1 (t : ℝ) : ℝ :=
  (4 / Real.pi) * ∑' k : ℕ,
    ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) *
      Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * t)

/-! ### Section 1: Pure Analysis Identities -/

lemma hasSum_geom_cos_odd (r θ : ℝ) (hr : |r| < 1) :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k * r ^ (2 * k) * Real.cos ((2 * (k : ℝ) + 1) * θ))
      (((1 + r ^ 2) * Real.cos θ) / ((1 - r ^ 2) ^ 2 + 4 * r ^ 2 * Real.cos θ ^ 2)) := by
  let z : ℂ := -((r : ℂ) ^ 2) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)
  have hz_norm : ‖z‖ < 1 := by
    simp only [z, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    nlinarith [abs_nonneg r]
  have hgeom : HasSum (fun k : ℕ => Complex.exp ((θ : ℂ) * Complex.I) * z ^ k)
      (Complex.exp ((θ : ℂ) * Complex.I) * (1 - z)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one hz_norm).mul_left _
  have hre := Complex.hasSum_re hgeom
  have hterm : ∀ k : ℕ,
      (Complex.exp ((θ : ℂ) * Complex.I) * z ^ k).re =
        (-1 : ℝ) ^ k * r ^ (2 * k) * Real.cos ((2 * (k : ℝ) + 1) * θ) := by
    intro k
    have hpow : z ^ k = (((-1 : ℝ) ^ k * r ^ (2 * k) : ℝ) : ℂ) *
        Complex.exp (((2 * (k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [z]
      rw [mul_pow, neg_pow, ← pow_mul, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    have hmul : Complex.exp ((θ : ℂ) * Complex.I) * z ^ k =
        (((-1 : ℝ) ^ k * r ^ (2 * k) : ℝ) : ℂ) *
          Complex.exp ((((2 * (k : ℝ) + 1) * θ : ℝ) : ℂ) * Complex.I) := by
      rw [hpow, mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  have hval : (Complex.exp ((θ : ℂ) * Complex.I) * (1 - z)⁻¹).re =
      ((1 + r ^ 2) * Real.cos θ) / ((1 - r ^ 2) ^ 2 + 4 * r ^ 2 * Real.cos θ ^ 2) := by
    have h1mz : 1 - z = (1 + r ^ 2 * Real.cos (2 * θ) : ℝ) + (r ^ 2 * Real.sin (2 * θ) : ℝ) * Complex.I := by
      simp only [z, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_one]
      ring
    have hnum : Complex.exp ((θ : ℂ) * Complex.I) =
        (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [← div_eq_mul_inv, Complex.div_re, hnum, h1mz]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add, Complex.normSq_apply]
    have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
    have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
    have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    rw [hcos2, hsin2, ← add_div]
    have hden : (1 + r ^ 2 * (2 * Real.cos θ ^ 2 - 1)) * (1 + r ^ 2 * (2 * Real.cos θ ^ 2 - 1)) +
        r ^ 2 * (2 * Real.sin θ * Real.cos θ) * (r ^ 2 * (2 * Real.sin θ * Real.cos θ)) =
        (1 - r ^ 2) ^ 2 + 4 * r ^ 2 * Real.cos θ ^ 2 := by
      calc (1 + r ^ 2 * (2 * Real.cos θ ^ 2 - 1)) * (1 + r ^ 2 * (2 * Real.cos θ ^ 2 - 1)) +
            r ^ 2 * (2 * Real.sin θ * Real.cos θ) * (r ^ 2 * (2 * Real.sin θ * Real.cos θ))
          = (1 + r ^ 2 * (2 * Real.cos θ ^ 2 - 1)) ^ 2 +
            4 * r ^ 4 * Real.sin θ ^ 2 * Real.cos θ ^ 2 := by ring
        _ = (1 + r ^ 2 * (2 * Real.cos θ ^ 2 - 1)) ^ 2 +
            4 * r ^ 4 * (1 - Real.cos θ ^ 2) * Real.cos θ ^ 2 := by rw [hsin_sq]
        _ = (1 - r ^ 2) ^ 2 + 4 * r ^ 2 * Real.cos θ ^ 2 := by ring
    have htop : Real.cos θ * (1 + r ^ 2 * (2 * Real.cos θ ^ 2 - 1)) +
        Real.sin θ * (r ^ 2 * (2 * Real.sin θ * Real.cos θ)) =
        (1 + r ^ 2) * Real.cos θ := by
      calc Real.cos θ * (1 + r ^ 2 * (2 * Real.cos θ ^ 2 - 1)) +
            Real.sin θ * (r ^ 2 * (2 * Real.sin θ * Real.cos θ))
          = Real.cos θ * (1 + r ^ 2 * (2 * Real.cos θ ^ 2 - 1)) +
            2 * r ^ 2 * Real.sin θ ^ 2 * Real.cos θ := by ring
        _ = Real.cos θ * (1 + r ^ 2 * (2 * Real.cos θ ^ 2 - 1)) +
            2 * r ^ 2 * (1 - Real.cos θ ^ 2) * Real.cos θ := by rw [hsin_sq]
        _ = (1 + r ^ 2) * Real.cos θ := by ring
    rw [hden, htop]
  simpa only [hterm, hval] using hre

lemma abel_poisson_identity (r x : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, r ^ (2 * k + 1) * (4 * (-1 : ℝ) ^ k / ((2 * (k : ℝ) + 1) * Real.pi)) *
      Real.cos ((2 * (k : ℝ) + 1) * (Real.pi / 2) * x)) =
      (2 / Real.pi) * Real.arctan (2 * r * Real.cos (Real.pi / 2 * x) / (1 - r ^ 2)) := by
  let θ := Real.pi / 2 * x
  let f : ℝ → ℝ := fun u =>
    ∑' k : ℕ, u ^ (2 * k + 1) * (4 * (-1 : ℝ) ^ k / ((2 * (k : ℝ) + 1) * Real.pi)) *
      Real.cos ((2 * (k : ℝ) + 1) * θ)
  let g : ℝ → ℝ := fun u => (2 / Real.pi) * Real.arctan (2 * u * Real.cos θ / (1 - u ^ 2))
  suffices h : f r = g r by
    simpa only [f, g, θ, mul_assoc] using h
  have hdiff : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt (fun t => f t - g t) 0 u := by
    intro u hu
    have hu_abs : |u| < 1 := abs_lt.mpr hu
    let R := (|u| + 1) / 2
    have huR : |u| < R := by dsimp only [R]; linarith
    have hR1 : R < 1 := by dsimp only [R]; linarith
    have hR0 : 0 ≤ R := by dsimp only [R]; linarith [abs_nonneg u]
    have hf : HasDerivAt f
        (∑' k : ℕ, (4 / Real.pi) * ((-1 : ℝ) ^ k * u ^ (2 * k) * Real.cos ((2 * (k : ℝ) + 1) * θ))) u := by
      let F : ℕ → ℝ → ℝ := fun k t =>
        t ^ (2 * k + 1) * (4 * (-1 : ℝ) ^ k / ((2 * (k : ℝ) + 1) * Real.pi)) *
          Real.cos ((2 * (k : ℝ) + 1) * θ)
      let F' : ℕ → ℝ → ℝ := fun k t =>
        (4 / Real.pi) * ((-1 : ℝ) ^ k * t ^ (2 * k) * Real.cos ((2 * (k : ℝ) + 1) * θ))
      have hderiv : ∀ k t, HasDerivAt (F k) (F' k t) t := by
        intro k t
        have h1 : HasDerivAt (fun t : ℝ => t ^ (2 * k + 1)) ((2 * k + 1 : ℕ) * t ^ (2 * k)) t := by
          simpa using hasDerivAt_pow (2 * k + 1) t
        have h2 := (h1.mul_const (4 * (-1 : ℝ) ^ k / ((2 * (k : ℝ) + 1) * Real.pi))).mul_const
          (Real.cos ((2 * (k : ℝ) + 1) * θ))
        have heq : ((2 * k + 1 : ℕ) * t ^ (2 * k)) *
            (4 * (-1 : ℝ) ^ k / ((2 * (k : ℝ) + 1) * Real.pi)) * Real.cos ((2 * (k : ℝ) + 1) * θ) =
            F' k t := by
          dsimp only [F']
          have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
          push_cast
          field_simp [hne]
        rwa [heq] at h2
      have hbound : ∀ k, ∀ t ∈ Metric.ball u (R - |u|), ‖F' k t‖ ≤ (4 / Real.pi) * (R ^ 2) ^ k := by
        intro k t ht
        have htabs : |t| ≤ R := by
          rw [Metric.mem_ball, Real.dist_eq] at ht
          have := abs_sub_abs_le_abs_sub t u
          linarith
        simp only [F', norm_mul, norm_div, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow,
          one_mul, abs_of_pos Real.pi_pos, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4)]
        have hcos : |Real.cos ((2 * (k : ℝ) + 1) * θ)| ≤ 1 := Real.abs_cos_le_one _
        have hsq : |t| ^ 2 ≤ R ^ 2 := by nlinarith [abs_nonneg t]
        have hpow : |t| ^ (2 * k) ≤ (R ^ 2) ^ k := by
          rw [pow_mul]
          exact pow_le_pow_left₀ (by positivity) hsq k
        calc 4 / Real.pi * (|t| ^ (2 * k) * |Real.cos ((2 * (k : ℝ) + 1) * θ)|)
            ≤ 4 / Real.pi * ((R ^ 2) ^ k * 1) := by gcongr
          _ = 4 / Real.pi * (R ^ 2) ^ k := by ring
      have hsum_bound : Summable (fun k : ℕ => (4 / Real.pi) * (R ^ 2) ^ k) :=
        (summable_geometric_of_lt_one (by positivity) (by nlinarith)).mul_left _
      have hsum_F : Summable (fun k : ℕ => F k u) := by
        refine Summable.of_norm_bounded (g := fun k : ℕ => (4 / Real.pi) * (R ^ 2) ^ k) hsum_bound fun k => ?_
        simp only [F, norm_mul, norm_div, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow,
          mul_one, abs_of_pos Real.pi_pos,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4)]
        have hcos : |Real.cos ((2 * (k : ℝ) + 1) * θ)| ≤ 1 := Real.abs_cos_le_one _
        have hden : 1 ≤ |2 * (k : ℝ) + 1| := by
          rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 1)]
          linarith [Nat.cast_nonneg (α := ℝ) k]
        have huR_pow : |u| ^ (2 * k + 1) ≤ (R ^ 2) ^ k := by
          rw [pow_succ, pow_mul]
          have hsq : |u| ^ 2 ≤ R ^ 2 := by nlinarith [abs_nonneg u]
          calc (|u| ^ 2) ^ k * |u| ≤ (R ^ 2) ^ k * 1 := by
                gcongr
            _ = (R ^ 2) ^ k := mul_one _
        have hdiv : 4 / (|2 * (k : ℝ) + 1| * Real.pi) ≤ 4 / Real.pi := by
          rw [div_le_div_iff₀ (by positivity) Real.pi_pos]
          nlinarith [Real.pi_pos]
        calc |u| ^ (2 * k + 1) * (4 / (|2 * (k : ℝ) + 1| * Real.pi)) * |Real.cos ((2 * (k : ℝ) + 1) * θ)|
            ≤ (R ^ 2) ^ k * (4 / Real.pi) * 1 := by gcongr
          _ = 4 / Real.pi * (R ^ 2) ^ k := by ring
      exact hasDerivAt_tsum_of_isPreconnected hsum_bound Metric.isOpen_ball
        (convex_ball u (R - |u|)).isPreconnected
        (fun k t _ => hderiv k t) (fun k t ht => hbound k t ht)
        (Metric.mem_ball_self (by linarith)) hsum_F (Metric.mem_ball_self (by linarith))
    have hf_val : (∑' k : ℕ, (4 / Real.pi) * ((-1 : ℝ) ^ k * u ^ (2 * k) * Real.cos ((2 * (k : ℝ) + 1) * θ))) =
        (4 / Real.pi) * (((1 + u ^ 2) * Real.cos θ) / ((1 - u ^ 2) ^ 2 + 4 * u ^ 2 * Real.cos θ ^ 2)) := by
      rw [tsum_mul_left, (hasSum_geom_cos_odd u θ hu_abs).tsum_eq]
    rw [hf_val] at hf
    have hg : HasDerivAt g
        ((4 / Real.pi) * (((1 + u ^ 2) * Real.cos θ) / ((1 - u ^ 2) ^ 2 + 4 * u ^ 2 * Real.cos θ ^ 2))) u := by
      have h1mu2 : 1 - u ^ 2 ≠ 0 := by nlinarith [abs_lt.mp hu_abs]
      have hinner : HasDerivAt (fun t : ℝ => 2 * t * Real.cos θ / (1 - t ^ 2))
          ((2 * Real.cos θ * (1 - u ^ 2) - 2 * u * Real.cos θ * (-2 * u)) / (1 - u ^ 2) ^ 2) u := by
        have hnum : HasDerivAt (fun t : ℝ => 2 * t * Real.cos θ) (2 * Real.cos θ) u := by
          simpa using ((hasDerivAt_id u).const_mul 2).mul_const (Real.cos θ)
        have hden : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * u) u := by
          have hsub := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow 2 u)
          have : (0 : ℝ) - (2 : ℕ) * u ^ (2 - 1) = -2 * u := by push_cast; ring
          rwa [this] at hsub
        exact hnum.div hden h1mu2
      have hatan := (Real.hasDerivAt_arctan (2 * u * Real.cos θ / (1 - u ^ 2))).comp u hinner
      have hmul := hatan.const_mul (2 / Real.pi)
      have heq : (2 / Real.pi) *
          ((1 / (1 + (2 * u * Real.cos θ / (1 - u ^ 2)) ^ 2)) *
            ((2 * Real.cos θ * (1 - u ^ 2) - 2 * u * Real.cos θ * (-2 * u)) / (1 - u ^ 2) ^ 2)) =
          (4 / Real.pi) * (((1 + u ^ 2) * Real.cos θ) / ((1 - u ^ 2) ^ 2 + 4 * u ^ 2 * Real.cos θ ^ 2)) := by
        have hden_pos : (1 - u ^ 2) ^ 2 + 4 * u ^ 2 * Real.cos θ ^ 2 ≠ 0 := by
          have hpos : 0 < (1 - u ^ 2) ^ 2 := sq_pos_of_ne_zero h1mu2
          have hnn : 0 ≤ 4 * u ^ 2 * Real.cos θ ^ 2 := by positivity
          linarith
        have h1p : 1 + (2 * u * Real.cos θ / (1 - u ^ 2)) ^ 2 =
            ((1 - u ^ 2) ^ 2 + 4 * u ^ 2 * Real.cos θ ^ 2) / (1 - u ^ 2) ^ 2 := by
          field_simp [h1mu2]
          ring
        rw [h1p]
        field_simp [h1mu2, hden_pos, Real.pi_ne_zero]
        ring
      have hmul' : HasDerivAt g
          ((2 / Real.pi) * ((1 / (1 + (2 * u * Real.cos θ / (1 - u ^ 2)) ^ 2)) *
            ((2 * Real.cos θ * (1 - u ^ 2) - 2 * u * Real.cos θ * (-2 * u)) / (1 - u ^ 2) ^ 2))) u := hmul
      rwa [heq] at hmul'
    have hsub := hf.sub hg
    rw [sub_self] at hsub
    exact hsub
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun u hu => (hdiff u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hdiff u hu).deriv)
    (show r ∈ Set.Ioo (-1 : ℝ) 1 by constructor <;> linarith)
    (show (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 by norm_num)
  have h0 : f 0 - g 0 = 0 := by simp [f, g]
  linarith [hconst, h0]

lemma hasSum_alternating_odd_cubes :
    HasSum (fun k : ℕ => (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 3) (Real.pi ^ 3 / 32) := by
  have h := hasSum_one_div_nat_pow_mul_sin (k := 1) one_ne_zero (x := 1 / 4) (by constructor <;> norm_num)
  rw [show 2 * 1 + 1 = 3 by norm_num] at h
  have hrhs : (-1 : ℝ) ^ (1 + 1) * (2 * Real.pi) ^ 3 / 2 / ((3 : ℕ)! : ℝ) *
      (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 3)).eval (1 / 4) =
      Real.pi ^ 3 / 32 := by
    have heval : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 3)).eval (1 / 4) = 3 / 64 := by
      simp [Polynomial.bernoulli_def, Finset.sum_range_succ, bernoulli]
      norm_num
    rw [heval]
    norm_num [Nat.factorial]
    ring
  rw [hrhs] at h
  have hcomp : HasSum
      ((fun n : ℕ => 1 / (n : ℝ) ^ 3 * Real.sin (2 * Real.pi * (n : ℝ) * (1 / 4))) ∘ (fun k : ℕ => 2 * k + 1))
      (Real.pi ^ 3 / 32) := by
    refine (Function.Injective.hasSum_iff
      (f := fun n : ℕ => 1 / (n : ℝ) ^ 3 * Real.sin (2 * Real.pi * (n : ℝ) * (1 / 4)))
      (g := fun k : ℕ => 2 * k + 1) (fun a b hab => by dsimp at hab; omega) ?_).mpr h
    intro n hn
    have heven : Even n := by
      rcases Nat.even_or_odd n with he | ⟨k, rfl⟩
      · exact he
      · exact absurd ⟨k, rfl⟩ hn
    rcases heven with ⟨m, rfl⟩
    have hsin : Real.sin (2 * Real.pi * ((m + m : ℕ) : ℝ) * (1 / 4)) = 0 := by
      rw [show 2 * Real.pi * ((m + m : ℕ) : ℝ) * (1 / 4) = (m : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi m
    rw [hsin, mul_zero]
  refine hcomp.congr_fun fun k => ?_
  dsimp only [Function.comp_apply]
  have hsin : Real.sin (2 * Real.pi * ((2 * k + 1 : ℕ) : ℝ) * (1 / 4)) = (-1 : ℝ) ^ k := by
    rw [show 2 * Real.pi * ((2 * k + 1 : ℕ) : ℝ) * (1 / 4) = k * Real.pi + Real.pi / 2 by push_cast; ring,
      Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
  rw [hsin]
  push_cast
  ring

lemma integral_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-c * t) = c⁻¹ := by
  have h := integral_comp_mul_left_Ioi (fun x => Real.exp (-x)) (0 : ℝ) hc
  simp only [mul_zero, smul_eq_mul, integral_exp_neg_Ioi_zero, mul_one] at h
  simpa only [neg_mul] using h

lemma integrableOn_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => Real.exp (-c * t)) (Ioi 0) volume := by
  have h : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioi 0) volume :=
    integrableOn_exp_neg_Ioi 0
  have hcomp := (integrableOn_Ioi_comp_mul_left_iff (f := fun x : ℝ => Real.exp (-x)) (c := (0 : ℝ)) hc).mpr
    (by simpa [mul_zero] using h)
  simpa only [neg_mul] using hcomp

lemma integral_S1_eq_one : ∫ t in Ioi (0 : ℝ), S1 t = 1 := by
  unfold S1
  rw [integral_const_mul]
  let F : ℕ → ℝ → ℝ := fun k t =>
    ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) * Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * t)
  have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Ioi 0)) := by
    intro k
    have hc : 0 < (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8 := by positivity
    exact (integrableOn_exp_neg_mul_Ioi hc).const_mul _
  have hF_norm : ∀ k : ℕ, ∫ t in Ioi (0 : ℝ), ‖F k t‖ =
      8 / (Real.pi ^ 2 * (2 * (k : ℝ) + 1) ^ 3) := by
    intro k
    have hc : 0 < (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8 := by positivity
    have hnorm : ∀ t : ℝ, ‖F k t‖ = (1 / (2 * (k : ℝ) + 1)) * Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * t) := by
      intro t
      simp only [F, norm_mul, norm_div, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 1)]
    simp_rw [hnorm]
    rw [integral_const_mul, integral_exp_neg_mul_Ioi hc]
    field_simp [Real.pi_ne_zero]
  have hsum_norm : Summable (fun k : ℕ => ∫ t in Ioi (0 : ℝ), ‖F k t‖) := by
    simp_rw [hF_norm]
    have hp : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ (3 : ℕ))) := by
      simp
    have hcomp : Summable (fun k : ℕ => (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 3) :=
      hp.comp_injective (fun a b hab => by omega)
    have hmul := hcomp.mul_left (8 / Real.pi ^ 2)
    refine hmul.congr fun k => ?_
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [← integral_tsum_of_summable_integral_norm hF_int hsum_norm]
  have hterm : ∀ k : ℕ, ∫ t in Ioi (0 : ℝ), F k t =
      (8 / Real.pi ^ 2) * ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ 3) := by
    intro k
    have hc : 0 < (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8 := by positivity
    dsimp only [F]
    rw [integral_const_mul, integral_exp_neg_mul_Ioi hc]
    field_simp [Real.pi_ne_zero]
  simp_rw [hterm]
  rw [tsum_mul_left, hasSum_alternating_odd_cubes.tsum_eq]
  field_simp [Real.pi_ne_zero]
  ring

lemma integral_S1_sq_eq_independentMean : ∫ t in Ioi (0 : ℝ), S1 t * S1 t = independentMean := by
  have hsum_S1 : ∀ t : ℝ, 0 < t → Summable (fun k : ℕ =>
      ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) *
        Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * t)) := by
    intro t ht
    refine Summable.of_norm_bounded (g := fun k : ℕ => (Real.exp (-(Real.pi ^ 2 / 8 * t))) ^ k) ?_ ?_
    · exact summable_geometric_of_lt_one (by positivity)
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
    · intro k
      simp only [norm_mul, norm_div, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 1)]
      rw [← Real.exp_nat_mul]
      have h1 : 1 / (2 * (k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have h2 : (k : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have h3 : Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * t) ≤
          Real.exp ((k : ℝ) * -(Real.pi ^ 2 / 8 * t)) := by
        apply Real.exp_le_exp.mpr
        have hpi : 0 < Real.pi ^ 2 / 8 * t := by positivity
        nlinarith
      calc 1 / (2 * (k : ℝ) + 1) * Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * t)
          ≤ 1 * Real.exp ((k : ℝ) * -(Real.pi ^ 2 / 8 * t)) := by gcongr
        _ = Real.exp ((k : ℝ) * -(Real.pi ^ 2 / 8 * t)) := one_mul _
  let G : ℕ × ℕ → ℝ → ℝ := fun ij t =>
    let a := 2 * (ij.1 : ℝ) + 1
    let b := 2 * (ij.2 : ℝ) + 1
    ((-1 : ℝ) ^ (ij.1 + ij.2) / (a * b)) * Real.exp (-((a ^ 2 + b ^ 2) * Real.pi ^ 2 / 8) * t)
  have hprod : ∀ t ∈ Ioi (0 : ℝ), S1 t * S1 t = (16 / Real.pi ^ 2) * ∑' ij : ℕ × ℕ, G ij t := by
    intro t ht
    unfold S1
    rw [show (4 / Real.pi) * (∑' k : ℕ, _) * ((4 / Real.pi) * (∑' l : ℕ, _)) =
        (16 / Real.pi ^ 2) * ((∑' k : ℕ, _) * (∑' l : ℕ, _)) by ring]
    congr 1
    rw [tsum_mul_tsum_of_summable_norm (hsum_S1 t ht).norm (hsum_S1 t ht).norm]
    congr 1
    ext ⟨i, j⟩
    dsimp only [G]
    rw [mul_mul_mul_comm, ← Real.exp_add, pow_add]
    congr 1
    · field_simp
    · congr 1
      ring
  rw [setIntegral_congr_fun measurableSet_Ioi hprod, integral_const_mul]
  have hG_int : ∀ ij : ℕ × ℕ, Integrable (G ij) (volume.restrict (Ioi 0)) := by
    intro ij
    have hc : 0 < ((2 * (ij.1 : ℝ) + 1) ^ 2 + (2 * (ij.2 : ℝ) + 1) ^ 2) * Real.pi ^ 2 / 8 := by positivity
    exact (integrableOn_exp_neg_mul_Ioi hc).const_mul _
  have hG_norm : ∀ ij : ℕ × ℕ, ∫ t in Ioi (0 : ℝ), ‖G ij t‖ =
      (8 / Real.pi ^ 2) * (1 / ((2 * (ij.1 : ℝ) + 1) * (2 * (ij.2 : ℝ) + 1) *
        ((2 * (ij.1 : ℝ) + 1) ^ 2 + (2 * (ij.2 : ℝ) + 1) ^ 2))) := by
    intro ij
    have hc : 0 < ((2 * (ij.1 : ℝ) + 1) ^ 2 + (2 * (ij.2 : ℝ) + 1) ^ 2) * Real.pi ^ 2 / 8 := by positivity
    have hnorm : ∀ t : ℝ, ‖G ij t‖ =
        (1 / ((2 * (ij.1 : ℝ) + 1) * (2 * (ij.2 : ℝ) + 1))) *
          Real.exp (-(((2 * (ij.1 : ℝ) + 1) ^ 2 + (2 * (ij.2 : ℝ) + 1) ^ 2) * Real.pi ^ 2 / 8) * t) := by
      intro t
      simp only [G, norm_mul, norm_div, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : (0 : ℝ) < 2 * (ij.1 : ℝ) + 1),
        abs_of_pos (by positivity : (0 : ℝ) < 2 * (ij.2 : ℝ) + 1)]
    simp_rw [hnorm]
    rw [integral_const_mul, integral_exp_neg_mul_Ioi hc]
    field_simp [Real.pi_ne_zero]
  have hsum_G_norm : Summable (fun ij : ℕ × ℕ => ∫ t in Ioi (0 : ℝ), ‖G ij t‖) := by
    simp_rw [hG_norm]
    have h1 : Summable (fun k : ℕ => (1 : ℝ) / (2 * (k : ℝ) + 1) ^ 2) := by
      have hp : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ (2 : ℕ))) := by
        simp
      have hcomp := hp.comp_injective (i := fun k : ℕ => 2 * k + 1) (fun a b hab => by dsimp at hab; omega)
      refine hcomp.congr fun k => ?_
      dsimp only [Function.comp_apply]
      push_cast
      ring
    have hprod_sum : Summable (fun ij : ℕ × ℕ =>
        (8 / Real.pi ^ 2) * ((1 / (2 * (ij.1 : ℝ) + 1) ^ 2) * (1 / (2 * (ij.2 : ℝ) + 1) ^ 2))) :=
      (Summable.mul_of_nonneg h1 h1 (fun _ => by positivity) (fun _ => by positivity)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ij => ?_) hprod_sum
    have ha : 0 < 2 * (ij.1 : ℝ) + 1 := by positivity
    have hb : 0 < 2 * (ij.2 : ℝ) + 1 := by positivity
    have hamgm : 2 * (2 * (ij.1 : ℝ) + 1) * (2 * (ij.2 : ℝ) + 1) ≤
        (2 * (ij.1 : ℝ) + 1) ^ 2 + (2 * (ij.2 : ℝ) + 1) ^ 2 := by
      nlinarith [sq_nonneg ((2 * (ij.1 : ℝ) + 1) - (2 * (ij.2 : ℝ) + 1))]
    have h8pi : 0 ≤ 8 / Real.pi ^ 2 := by positivity
    gcongr
    rw [one_div_mul_one_div, one_div_le_one_div (by positivity) (by positivity)]
    have hab : 0 < (2 * (ij.1 : ℝ) + 1) * (2 * (ij.2 : ℝ) + 1) := mul_pos ha hb
    nlinarith
  rw [← integral_tsum_of_summable_integral_norm hG_int hsum_G_norm]
  have hG_val : ∀ ij : ℕ × ℕ, ∫ t in Ioi (0 : ℝ), G ij t =
      (8 / Real.pi ^ 2) *
        ((-1 : ℝ) ^ (ij.1 + ij.2) / ((2 * (ij.1 : ℝ) + 1) * (2 * (ij.2 : ℝ) + 1) *
          ((2 * (ij.1 : ℝ) + 1) ^ 2 + (2 * (ij.2 : ℝ) + 1) ^ 2))) := by
    intro ij
    have hc : 0 < ((2 * (ij.1 : ℝ) + 1) ^ 2 + (2 * (ij.2 : ℝ) + 1) ^ 2) * Real.pi ^ 2 / 8 := by positivity
    dsimp only [G]
    rw [integral_const_mul, integral_exp_neg_mul_Ioi hc]
    field_simp [Real.pi_ne_zero]
  simp_rw [hG_val]
  rw [tsum_mul_left, ← mul_assoc]
  unfold independentMean
  congr 1
  field_simp [Real.pi_ne_zero]
  ring

/-! ### Section 2: 1D Brownian Exit Time and Survival Series -/

noncomputable def hitting1D {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ t : ℝ≥0, 0 < t ∧ r = (t : ℝ≥0∞) ∧ |B t ω| = 1}

lemma hitting1D_gt_iff_forall_abs_lt {Ω : Type} {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) (h0 : B 0 ω = 0) (t : ℝ≥0) :
    (t : ℝ≥0∞) < hitting1D B ω ↔ ∀ s ∈ Icc (0 : ℝ≥0) t, |B s ω| < 1 := by
  constructor
  · intro hlt s hs
    by_contra hge
    push Not at hge
    have habs_cont : Continuous (fun u : ℝ≥0 => |B u ω|) := hcont.abs
    have h0' : |B 0 ω| = 0 := by simp [h0]
    have hivt : (1 : ℝ) ∈ Icc |B 0 ω| |B s ω| := ⟨by linarith, hge⟩
    obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc hs.1 habs_cont.continuousOn hivt
    have hu_pos : 0 < u := by
      rcases eq_or_lt_of_le hu_mem.1 with h | h
      · exfalso; rw [← h] at hu_eq; linarith
      · exact h
    have hmem : (u : ℝ≥0∞) ∈ {r : ℝ≥0∞ | ∃ v : ℝ≥0, 0 < v ∧ r = (v : ℝ≥0∞) ∧ |B v ω| = 1} :=
      ⟨u, hu_pos, rfl, hu_eq⟩
    have hle : hitting1D B ω ≤ (u : ℝ≥0∞) := csInf_le (OrderBot.bddBelow _) hmem
    have hut : (u : ℝ≥0∞) ≤ (t : ℝ≥0∞) := ENNReal.coe_le_coe.mpr (le_trans hu_mem.2 hs.2)
    exact not_le.mpr hlt (le_trans hle hut)
  · intro hlt
    have ht_lt : |B t ω| < 1 := hlt t ⟨zero_le, le_rfl⟩
    have hcont_t : ContinuousAt (fun u : ℝ≥0 => |B u ω|) t := hcont.abs.continuousAt
    have hnhds : ∀ᶠ u in 𝓝 t, |B u ω| < 1 := hcont_t.eventually (gt_mem_nhds ht_lt)
    rw [Metric.eventually_nhds_iff] at hnhds
    obtain ⟨ε, hε_pos, hε⟩ := hnhds
    let δ : ℝ≥0 := ⟨ε / 2, by linarith⟩
    have hδ_pos : 0 < δ := by
      change (0 : ℝ) < ε / 2
      linarith
    have hall : ∀ s ∈ Icc (0 : ℝ≥0) (t + δ), |B s ω| < 1 := by
      intro s hs
      by_cases hst : s ≤ t
      · exact hlt s ⟨hs.1, hst⟩
      · push Not at hst
        apply hε
        rw [NNReal.dist_eq, abs_lt]
        have h1 : (t : ℝ) < (s : ℝ) := hst
        have h2 : (s : ℝ) ≤ (t : ℝ) + ε / 2 := hs.2
        constructor <;> linarith
    have hlb : ((t + δ : ℝ≥0) : ℝ≥0∞) ≤ hitting1D B ω := by
      apply le_sInf
      rintro r ⟨v, _, rfl, hv⟩
      by_contra hnot
      push Not at hnot
      have hvle : v ≤ t + δ := le_of_lt (ENNReal.coe_lt_coe.mp hnot)
      exact ne_of_lt (hall v ⟨zero_le, hvle⟩) hv
    have hlt' : (t : ℝ≥0∞) < ((t + δ : ℝ≥0) : ℝ≥0∞) := by
      exact ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right t hδ_pos)
    exact lt_of_lt_of_le hlt' hlb

lemma gaussian_cos_sin_integral {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {s t : ℝ≥0} (hst : s ≤ t) (lam : ℝ) :
    (∫ ω, Real.cos (lam * (B t ω - B s ω)) ∂P = Real.exp (-((t - s : ℝ≥0) : ℝ) * lam ^ 2 / 2)) ∧
    (∫ ω, Real.sin (lam * (B t ω - B s ω)) ∂P = 0) := by
  have hlaw : HasLaw (fun ω => B t ω - B s ω) (gaussianReal 0 (t - s)) P := by
    have h := hB.hasLaw_sub t s
    have hdist : nndist t.1 s.1 = t - s := by
      apply NNReal.eq
      change dist (t : ℝ) (s : ℝ) = ((t - s : ℝ≥0) : ℝ)
      rw [Real.dist_eq, NNReal.coe_sub hst, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]
    rwa [hdist] at h
  have hcf : charFun (P.map (fun ω => B t ω - B s ω)) lam =
      Complex.exp ((-((t - s : ℝ≥0) : ℝ) * lam ^ 2 / 2 : ℝ) : ℂ) := by
    rw [hlaw.map_eq, charFun_gaussianReal]
    congr 1
    push_cast
    ring
  rw [charFun_apply_real, integral_map hlaw.aemeasurable (by fun_prop)] at hcf
  have hcf' : (∫ ω, Complex.exp (((lam * (B t ω - B s ω) : ℝ) : ℂ) * Complex.I) ∂P) =
      Complex.exp ((-((t - s : ℝ≥0) : ℝ) * lam ^ 2 / 2 : ℝ) : ℂ) := by
    convert hcf using 2
    ext ω
    congr 1
    push_cast
    ring
  have hint : Integrable (fun ω => Complex.exp (((lam * (B t ω - B s ω) : ℝ) : ℂ) * Complex.I)) P := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω => by rw [Complex.norm_exp_ofReal_mul_I])
    have hm : AEMeasurable (fun ω => B t ω - B s ω) P := hlaw.aemeasurable
    exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable.comp_aemeasurable hm
  have hre : (∫ ω, (Complex.exp (((lam * (B t ω - B s ω) : ℝ) : ℂ) * Complex.I)).re ∂P) =
      (Complex.exp ((-((t - s : ℝ≥0) : ℝ) * lam ^ 2 / 2 : ℝ) : ℂ)).re := by
    have := ContinuousLinearMap.integral_comp_comm Complex.reCLM hint
    simpa only [Complex.reCLM_apply, hcf'] using this
  have him : (∫ ω, (Complex.exp (((lam * (B t ω - B s ω) : ℝ) : ℂ) * Complex.I)).im ∂P) =
      (Complex.exp ((-((t - s : ℝ≥0) : ℝ) * lam ^ 2 / 2 : ℝ) : ℂ)).im := by
    have := ContinuousLinearMap.integral_comp_comm Complex.imCLM hint
    simpa only [Complex.imCLM_apply, hcf'] using this
  simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    ← Complex.ofReal_exp, Complex.ofReal_re, Complex.ofReal_im] at hre him
  exact ⟨hre, him⟩

def discStop {Ω : Type*} (hit : ℕ → Ω → Prop) [∀ k ω, Decidable (hit k ω)] : ℕ → Ω → ℕ
  | 0, _ => 0
  | k + 1, ω => if discStop hit k ω < k then discStop hit k ω
                else if hit k ω then k else k + 1

lemma discStop_le {Ω : Type*} (hit : ℕ → Ω → Prop) [∀ k ω, Decidable (hit k ω)] (N : ℕ) (ω : Ω) :
    discStop hit N ω ≤ N := by
  induction N with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [discStop]
    split_ifs <;> omega

lemma discStop_eq_self_iff {Ω : Type*} (hit : ℕ → Ω → Prop) [∀ k ω, Decidable (hit k ω)] (N : ℕ) (ω : Ω) :
    discStop hit N ω = N ↔ ∀ j < N, ¬ hit j ω := by
  induction N with
  | zero => simp [discStop]
  | succ k ih =>
    simp only [discStop]
    split_ifs with h1 h2
    · constructor
      · intro h; omega
      · intro h; exfalso
        have hk : discStop hit k ω = k := ih.mpr (fun j hj => h j (Nat.lt_succ_of_lt hj))
        omega
    · constructor
      · intro h; omega
      · intro h; exfalso; exact h k (Nat.lt_succ_self k) h2
    · constructor
      · intro _ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · have hk : discStop hit k ω = k := le_antisymm (discStop_le hit k ω) (not_lt.mp h1)
          exact ih.mp hk j hlt
        · exact h2
      · intro _; rfl

lemma discStop_hit_of_lt {Ω : Type*} (hit : ℕ → Ω → Prop) [∀ k ω, Decidable (hit k ω)]
    {N : ℕ} {ω : Ω} (h : discStop hit N ω < N) :
    hit (discStop hit N ω) ω := by
  induction N with
  | zero => simp [discStop] at h
  | succ k ih =>
    simp only [discStop] at h ⊢
    split_ifs at h ⊢ with h1 h2
    · exact ih h1
    · exact h2
    · omega

lemma discStop_not_hit_of_lt {Ω : Type*} (hit : ℕ → Ω → Prop) [∀ k ω, Decidable (hit k ω)]
    {N j : ℕ} {ω : Ω} (h : j < discStop hit N ω) :
    ¬ hit j ω := by
  induction N with
  | zero => simp [discStop] at h
  | succ k ih =>
    simp only [discStop] at h
    split_ifs at h with h1 h2
    · exact ih h
    · have hk : discStop hit k ω = k := le_antisymm (discStop_le hit k ω) (not_lt.mp h1)
      exact ih (hk.symm ▸ h)
    · have hk : discStop hit k ω = k := le_antisymm (discStop_le hit k ω) (not_lt.mp h1)
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
      · exact ih (hk.symm ▸ hlt)
      · exact h2

lemma discStop_succ_apply {Ω : Type*} (hit : ℕ → Ω → Prop) [∀ k ω, Decidable (hit k ω)]
    (M : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    M (discStop hit (k + 1) ω) ω =
      M (discStop hit k ω) ω +
        (if ∀ j ≤ k, ¬ hit j ω then (1 : ℝ) else 0) * (M (k + 1) ω - M k ω) := by
  have hk_le := discStop_le hit k ω
  by_cases h1 : discStop hit k ω < k
  · have hnot : ¬ ∀ j ≤ k, ¬ hit j ω := by
      intro hall
      have := (discStop_eq_self_iff hit k ω).mpr (fun j hj => hall j (le_of_lt hj))
      omega
    simp [discStop, h1, hnot]
  · have hk : discStop hit k ω = k := le_antisymm hk_le (not_lt.mp h1)
    by_cases h2 : hit k ω
    · have hnot : ¬ ∀ j ≤ k, ¬ hit j ω := fun hall => hall k le_rfl h2
      simp [discStop, h2, hnot, hk]
    · have hall : ∀ j ≤ k, ¬ hit j ω := by
        intro j hj
        rcases lt_or_eq_of_le hj with hlt | rfl
        · exact (discStop_eq_self_iff hit k ω).mp hk j hlt
        · exact h2
      simp only [discStop, hk, lt_self_iff_false, ↓reduceIte, h2]
      rw [if_pos hall]
      ring

lemma integral_cos_martingale_discStop {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (t : ℝ≥0) (N : ℕ) (hN : 0 < N) (c lam : ℝ) (k : ℕ) (hk : k ≤ N) :
    let grid : ℕ → ℝ≥0 := fun j => (j : ℝ≥0) * t / (N : ℝ≥0)
    let hit : ℕ → Ω → Prop := fun j ω => c ≤ |B (grid j) ω|
    let M : ℕ → Ω → ℝ := fun j ω =>
      Real.exp (lam ^ 2 * (grid j : ℝ) / 2) * Real.cos (lam * B (grid j) ω)
    ∫ ω, M (discStop hit k ω) ω ∂P = 1 := by
  classical
  intro grid hit M
  have hN_ne : (N : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have hgrid_mono : Monotone grid := by
    intro a b hab
    dsimp only [grid]
    gcongr
  have hM_int : ∀ j, Integrable (M j) P := by
    intro j
    refine Integrable.of_bound ?_ (Real.exp (lam ^ 2 * (grid j : ℝ) / 2)) (ae_of_all _ fun ω => ?_)
    · exact (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable.comp_aemeasurable
        (hB.aemeasurable (grid j))
    · simp only [M, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
  have hind_fn : ∀ (m : ℕ), ∃ (phi : (Set.Iic (grid m) → ℝ) → ℝ), Measurable phi ∧
      ∀ ω, phi (fun s => B s.1 ω) = if ∀ j ≤ m, ¬ hit j ω then (1 : ℝ) else 0 := by
    intro m
    refine ⟨fun f => ∏ j : Fin (m + 1),
        if |f ⟨grid j.1, hgrid_mono (Nat.le_of_lt_succ j.2)⟩| < c then (1 : ℝ) else 0, ?_, ?_⟩
    · refine Finset.measurable_prod _ fun j _ => ?_
      refine Measurable.ite ?_ measurable_const measurable_const
      exact measurableSet_lt ((measurable_pi_apply _).abs) measurable_const
    · intro ω
      by_cases h : ∀ j ≤ m, ¬ hit j ω
      · rw [if_pos h]
        refine Finset.prod_eq_one fun j _ => ?_
        have hj : |B (grid j.1) ω| < c := not_le.mp (h j.1 (Nat.le_of_lt_succ j.2))
        simp [hj]
      · rw [if_neg h]
        push Not at h
        obtain ⟨j, hjm, hjhit⟩ := h
        refine Finset.prod_eq_zero (i := ⟨j, Nat.lt_succ_of_le hjm⟩) (Finset.mem_univ _) ?_
        have : ¬ |B (grid j) ω| < c := not_lt.mpr hjhit
        simp [this]
  have hind_aem : ∀ (m : ℕ),
      AEMeasurable (fun ω => if ∀ j ≤ m, ¬ hit j ω then (1 : ℝ) else 0) P := by
    intro m
    obtain ⟨phi, _, hphieq⟩ := hind_fn m
    have heq : (fun ω => if ∀ j ≤ m, ¬ hit j ω then (1 : ℝ) else 0) =
        fun ω => ∏ j : Fin (m + 1), if |B (grid j.1) ω| < c then (1 : ℝ) else 0 := by
      ext ω
      by_cases h : ∀ j ≤ m, ¬ hit j ω
      · rw [if_pos h]
        symm
        refine Finset.prod_eq_one fun j _ => ?_
        have hj : |B (grid j.1) ω| < c := not_le.mp (h j.1 (Nat.le_of_lt_succ j.2))
        simp [hj]
      · rw [if_neg h]
        push Not at h
        obtain ⟨j, hjm, hjhit⟩ := h
        symm
        refine Finset.prod_eq_zero (i := ⟨j, Nat.lt_succ_of_le hjm⟩) (Finset.mem_univ _) ?_
        have : ¬ |B (grid j) ω| < c := not_lt.mpr hjhit
        simp [this]
    rw [heq]
    have hprod_aem : AEMeasurable (fun ω (j : Fin (m + 1)) =>
        if |B (grid j.1) ω| < c then (1 : ℝ) else 0) P := by
      refine aemeasurable_pi_lambda _ fun j => ?_
      exact (Measurable.ite (measurableSet_lt measurable_id.abs measurable_const)
        measurable_const measurable_const).comp_aemeasurable (hB.aemeasurable (grid j.1))
    exact (Finset.measurable_prod Finset.univ fun j _ => measurable_pi_apply j).comp_aemeasurable hprod_aem
  have hM_stop_int : ∀ m, Integrable (fun ω => M (discStop hit m ω) ω) P := by
    intro m
    induction m with
    | zero => simpa [discStop] using hM_int 0
    | succ k ih =>
      simp_rw [discStop_succ_apply hit M k]
      have hind_meas := hind_aem k
      have hprod : Integrable (fun ω => (if ∀ j ≤ k, ¬ hit j ω then (1 : ℝ) else 0) * (M (k + 1) ω - M k ω)) P := by
        refine Integrable.of_bound
          (hind_meas.aestronglyMeasurable.mul ((hM_int (k + 1)).aestronglyMeasurable.sub (hM_int k).aestronglyMeasurable))
          (2 * Real.exp (lam ^ 2 * (grid (k + 1) : ℝ) / 2)) (ae_of_all _ fun ω => ?_)
        have h1 : |if ∀ j ≤ k, ¬ hit j ω then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
        have h2 : |M (k + 1) ω| ≤ Real.exp (lam ^ 2 * (grid (k + 1) : ℝ) / 2) := by
          simp only [M, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
        have h3 : |M k ω| ≤ Real.exp (lam ^ 2 * (grid (k + 1) : ℝ) / 2) := by
          simp only [M, abs_mul, abs_of_pos (Real.exp_pos _)]
          calc Real.exp (lam ^ 2 * (grid k : ℝ) / 2) * |Real.cos (lam * B (grid k) ω)|
              ≤ Real.exp (lam ^ 2 * (grid (k + 1) : ℝ) / 2) * 1 := by
                gcongr
                · exact NNReal.coe_le_coe.mpr (hgrid_mono (Nat.le_succ k))
                · exact Real.abs_cos_le_one _
            _ = Real.exp (lam ^ 2 * (grid (k + 1) : ℝ) / 2) := mul_one _
        rw [Real.norm_eq_abs, abs_mul]
        calc |if ∀ j ≤ k, ¬ hit j ω then (1 : ℝ) else 0| * |M (k + 1) ω - M k ω|
            ≤ 1 * (|M (k + 1) ω| + |M k ω|) := by
              gcongr
              exact abs_sub _ _
          _ ≤ 2 * Real.exp (lam ^ 2 * (grid (k + 1) : ℝ) / 2) := by linarith
      exact ih.add hprod
  induction k with
  | zero =>
    have h0 : (fun ω => M (discStop hit 0 ω) ω) =ᵐ[P] fun _ => (1 : ℝ) := by
      filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
      simp [discStop, M, grid, hω]
    rw [integral_congr_ae h0, integral_const, probReal_univ, one_smul]
  | succ k ih =>
    have hstep := fun ω => discStop_succ_apply hit M k ω
    simp_rw [hstep]
    let ind : Ω → ℝ := fun ω => if ∀ j ≤ k, ¬ hit j ω then 1 else 0
    obtain ⟨phi, hphim, hphieq⟩ := hind_fn k
    have hind_meas : AEMeasurable ind P := hind_aem k
    have hprod_int : Integrable (fun ω => ind ω * (M (k + 1) ω - M k ω)) P := by
      refine Integrable.of_bound
        (hind_meas.aestronglyMeasurable.mul ((hM_int (k + 1)).aestronglyMeasurable.sub (hM_int k).aestronglyMeasurable))
        (2 * Real.exp (lam ^ 2 * (grid (k + 1) : ℝ) / 2)) (ae_of_all _ fun ω => ?_)
      have h1 : |ind ω| ≤ 1 := by dsimp only [ind]; split_ifs <;> norm_num
      have h2 : |M (k + 1) ω| ≤ Real.exp (lam ^ 2 * (grid (k + 1) : ℝ) / 2) := by
        simp only [M, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
      have h3 : |M k ω| ≤ Real.exp (lam ^ 2 * (grid (k + 1) : ℝ) / 2) := by
        simp only [M, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (lam ^ 2 * (grid k : ℝ) / 2) * |Real.cos (lam * B (grid k) ω)|
            ≤ Real.exp (lam ^ 2 * (grid (k + 1) : ℝ) / 2) * 1 := by
              gcongr
              · exact NNReal.coe_le_coe.mpr (hgrid_mono (Nat.le_succ k))
              · exact Real.abs_cos_le_one _
          _ = Real.exp (lam ^ 2 * (grid (k + 1) : ℝ) / 2) := mul_one _
      rw [Real.norm_eq_abs, abs_mul]
      calc |ind ω| * |M (k + 1) ω - M k ω|
          ≤ 1 * (|M (k + 1) ω| + |M k ω|) := by
            gcongr
            exact abs_sub _ _
        _ ≤ 2 * Real.exp (lam ^ 2 * (grid (k + 1) : ℝ) / 2) := by linarith
    rw [integral_add (hM_stop_int k) hprod_int, ih (Nat.le_of_succ_le hk)]
    suffices hzero : ∫ ω, ind ω * (M (k + 1) ω - M k ω) ∂P = 0 by linarith
    let hstep_t : ℝ≥0 := t / (N : ℝ≥0)
    have hgrid_succ : grid (k + 1) = grid k + hstep_t := by
      dsimp only [grid, hstep_t]
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_div]
    let Δ : Ω → ℝ := fun ω => B (grid k + hstep_t) ω - B (grid k) ω
    let past : Ω → (Set.Iic (grid k) → ℝ) := fun ω s => B s.1 ω
    let fut : Ω → (ℝ≥0 → ℝ) := fun ω u => B (grid k + u) ω - B (grid k) ω
    have hindep_pf : IndepFun fut past P := hB.indepFun_shift (grid k)
    have hsplit : ∀ ω, ind ω * (M (k + 1) ω - M k ω) =
        Real.exp (lam ^ 2 * (grid (k + 1) : ℝ) / 2) *
          ((ind ω * Real.cos (lam * B (grid k) ω)) * Real.cos (lam * Δ ω) -
           (ind ω * Real.sin (lam * B (grid k) ω)) * Real.sin (lam * Δ ω)) -
        Real.exp (lam ^ 2 * (grid k : ℝ) / 2) * (ind ω * Real.cos (lam * B (grid k) ω)) := by
      intro ω
      dsimp only [M, Δ]
      rw [hgrid_succ]
      have hBsplit : B (grid k + hstep_t) ω = B (grid k) ω + (B (grid k + hstep_t) ω - B (grid k) ω) := by ring
      rw [hBsplit, mul_add, Real.cos_add]
      ring
    simp_rw [hsplit]
    let g_cos : (Set.Iic (grid k) → ℝ) → ℝ := fun f => phi f * Real.cos (lam * f ⟨grid k, Set.mem_Iic.mpr le_rfl⟩)
    let g_sin : (Set.Iic (grid k) → ℝ) → ℝ := fun f => phi f * Real.sin (lam * f ⟨grid k, Set.mem_Iic.mpr le_rfl⟩)
    let f_cos : (ℝ≥0 → ℝ) → ℝ := fun f => Real.cos (lam * f hstep_t)
    let f_sin : (ℝ≥0 → ℝ) → ℝ := fun f => Real.sin (lam * f hstep_t)
    have hg_cos_m : Measurable g_cos :=
      hphim.mul (Real.continuous_cos.measurable.comp (measurable_const.mul (measurable_pi_apply _)))
    have hg_sin_m : Measurable g_sin :=
      hphim.mul (Real.continuous_sin.measurable.comp (measurable_const.mul (measurable_pi_apply _)))
    have hf_cos_m : Measurable f_cos :=
      Real.continuous_cos.measurable.comp (measurable_const.mul (measurable_pi_apply _))
    have hf_sin_m : Measurable f_sin :=
      Real.continuous_sin.measurable.comp (measurable_const.mul (measurable_pi_apply _))
    have hind_cos : IndepFun (fun ω => Real.cos (lam * Δ ω)) (fun ω => ind ω * Real.cos (lam * B (grid k) ω)) P := by
      simpa only [Function.comp_def, f_cos, g_cos, fut, past, Δ, ind, hphieq] using
        hindep_pf.comp hf_cos_m hg_cos_m
    have hind_sin : IndepFun (fun ω => Real.sin (lam * Δ ω)) (fun ω => ind ω * Real.sin (lam * B (grid k) ω)) P := by
      simpa only [Function.comp_def, f_sin, g_sin, fut, past, Δ, ind, hphieq] using
        hindep_pf.comp hf_sin_m hg_sin_m
    have hm_gcos : AEStronglyMeasurable (fun ω => ind ω * Real.cos (lam * B (grid k) ω)) P :=
      hind_meas.aestronglyMeasurable.mul
        ((Real.continuous_cos.measurable.comp (measurable_const.mul measurable_id)).comp_aemeasurable
          (hB.aemeasurable (grid k))).aestronglyMeasurable
    have hm_gsin : AEStronglyMeasurable (fun ω => ind ω * Real.sin (lam * B (grid k) ω)) P :=
      hind_meas.aestronglyMeasurable.mul
        ((Real.continuous_sin.measurable.comp (measurable_const.mul measurable_id)).comp_aemeasurable
          (hB.aemeasurable (grid k))).aestronglyMeasurable
    have hm_Δ : AEMeasurable Δ P := (hB.aemeasurable (grid k + hstep_t)).sub (hB.aemeasurable (grid k))
    have hm_fcos : AEStronglyMeasurable (fun ω => Real.cos (lam * Δ ω)) P :=
      (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_id)).comp_aemeasurable hm_Δ |>.aestronglyMeasurable
    have hm_fsin : AEStronglyMeasurable (fun ω => Real.sin (lam * Δ ω)) P :=
      (Real.continuous_sin.measurable.comp (measurable_const.mul measurable_id)).comp_aemeasurable hm_Δ |>.aestronglyMeasurable
    have hint_c1 : Integrable (fun ω => (ind ω * Real.cos (lam * B (grid k) ω)) * Real.cos (lam * Δ ω)) P := by
      refine Integrable.of_bound (hm_gcos.mul hm_fcos) 1 (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 : |ind ω| ≤ 1 := by dsimp only [ind]; split_ifs <;> norm_num
      have h2 := Real.abs_cos_le_one (lam * B (grid k) ω)
      have h3 := Real.abs_cos_le_one (lam * Δ ω)
      calc |ind ω| * |Real.cos (lam * B (grid k) ω)| * |Real.cos (lam * Δ ω)| ≤ 1 * 1 * 1 := by gcongr
        _ = 1 := by ring
    have hint_s1 : Integrable (fun ω => (ind ω * Real.sin (lam * B (grid k) ω)) * Real.sin (lam * Δ ω)) P := by
      refine Integrable.of_bound (hm_gsin.mul hm_fsin) 1 (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 : |ind ω| ≤ 1 := by dsimp only [ind]; split_ifs <;> norm_num
      have h2 := Real.abs_sin_le_one (lam * B (grid k) ω)
      have h3 := Real.abs_sin_le_one (lam * Δ ω)
      calc |ind ω| * |Real.sin (lam * B (grid k) ω)| * |Real.sin (lam * Δ ω)| ≤ 1 * 1 * 1 := by gcongr
        _ = 1 := by ring
    have hint_gcos : Integrable (fun ω => ind ω * Real.cos (lam * B (grid k) ω)) P := by
      refine Integrable.of_bound hm_gcos 1 (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |ind ω| ≤ 1 := by dsimp only [ind]; split_ifs <;> norm_num
      calc |ind ω| * |Real.cos (lam * B (grid k) ω)| ≤ 1 * 1 := by gcongr; exact Real.abs_cos_le_one _
        _ = 1 := by ring
    have hint_diff : Integrable (fun ω =>
        Real.exp (lam ^ 2 * (grid (k + 1) : ℝ) / 2) *
          ((ind ω * Real.cos (lam * B (grid k) ω)) * Real.cos (lam * Δ ω) -
           (ind ω * Real.sin (lam * B (grid k) ω)) * Real.sin (lam * Δ ω))) P :=
      (hint_c1.sub hint_s1).const_mul _
    rw [integral_sub hint_diff (hint_gcos.const_mul _),
      integral_const_mul, integral_const_mul, integral_sub hint_c1 hint_s1]
    have hmul_c := hind_cos.symm.integral_fun_mul_eq_mul_integral hm_gcos hm_fcos
    have hmul_s := hind_sin.symm.integral_fun_mul_eq_mul_integral hm_gsin hm_fsin
    have hcs := gaussian_cos_sin_integral hB (le_self_add (a := grid k) (b := hstep_t)) lam
    have hsub_eq : (grid k + hstep_t) - grid k = hstep_t := add_tsub_cancel_left (grid k) hstep_t
    rw [hsub_eq] at hcs
    rw [hmul_c, hmul_s, hcs.1, hcs.2, mul_zero, sub_zero]
    rw [hgrid_succ]
    have hexp : Real.exp (lam ^ 2 * ((grid k + hstep_t : ℝ≥0) : ℝ) / 2) *
        Real.exp (-(hstep_t : ℝ) * lam ^ 2 / 2) = Real.exp (lam ^ 2 * (grid k : ℝ) / 2) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    calc Real.exp (lam ^ 2 * ((grid k + hstep_t : ℝ≥0) : ℝ) / 2) *
          ((∫ ω, ind ω * Real.cos (lam * B (grid k) ω) ∂P) * Real.exp (-(hstep_t : ℝ) * lam ^ 2 / 2)) -
        Real.exp (lam ^ 2 * (grid k : ℝ) / 2) * (∫ ω, ind ω * Real.cos (lam * B (grid k) ω) ∂P)
        = (Real.exp (lam ^ 2 * ((grid k + hstep_t : ℝ≥0) : ℝ) / 2) *
            Real.exp (-(hstep_t : ℝ) * lam ^ 2 / 2)) * (∫ ω, ind ω * Real.cos (lam * B (grid k) ω) ∂P) -
          Real.exp (lam ^ 2 * (grid k : ℝ) / 2) * (∫ ω, ind ω * Real.cos (lam * B (grid k) ω) ∂P) := by ring
      _ = 0 := by rw [hexp, sub_self]

noncomputable def supBFn (t : ℝ≥0) (f : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ⨆ q : {q : ℚ // 0 ≤ q ∧ (q : ℝ) ≤ (t : ℝ)}, ENNReal.ofReal |f (Real.toNNReal (q.1 : ℝ))|

noncomputable def supB {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  supBFn t (fun s => B s ω)

lemma measurable_supBFn (t : ℝ≥0) : Measurable (supBFn t) := by
  unfold supBFn
  refine Measurable.iSup fun q => ?_
  exact ENNReal.measurable_ofReal.comp ((measurable_pi_apply _).abs)

lemma aemeasurable_supB {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    AEMeasurable (supB B t) P := by
  unfold supB supBFn
  refine AEMeasurable.iSup fun q => ?_
  exact ENNReal.measurable_ofReal.comp_aemeasurable (hB.aemeasurable _).abs

lemma supB_lt_iff_forall_abs_lt {Ω : Type} {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) (t : ℝ≥0) (_ht : 0 < t) {c : ℝ} (hc : 0 < c) :
    supB B t ω < ENNReal.ofReal c ↔ ∀ s ∈ Icc (0 : ℝ≥0) t, |B s ω| < c := by
  constructor
  · intro hlt s hs
    have hle_s : ENNReal.ofReal |B s ω| ≤ supB B t ω := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hcont_s : ContinuousAt (fun u : ℝ≥0 => |B u ω|) s := hcont.abs.continuousAt
      by_cases hε_top : ε = ⊤
      · subst hε_top; simp
      have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) hε_top
      have hnhds : ∀ᶠ u in 𝓝 s, |B s ω| - ε.toReal < |B u ω| :=
        hcont_s.eventually (lt_mem_nhds (by linarith))
      rw [Metric.eventually_nhds_iff] at hnhds
      obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
      have hex_q : ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) ≤ (t : ℝ) ∧ dist (Real.toNNReal (q : ℝ)) s < δ := by
        by_cases hs0 : s = 0
        · refine ⟨0, le_rfl, by simp, ?_⟩
          simp [hs0, hδ_pos]
        · have hs_pos : (0 : ℝ) < (s : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs0)
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 ((s : ℝ) - δ) < (s : ℝ) by
            rw [max_lt_iff]; exact ⟨hs_pos, by linarith⟩)
          have hq0 : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq1
          refine ⟨q, by exact_mod_cast le_of_lt hq0, le_trans (le_of_lt hq2) (NNReal.coe_le_coe.mpr hs.2), ?_⟩
          rw [NNReal.dist_eq, Real.coe_toNNReal _ (le_of_lt hq0), abs_lt]
          have hq_sub : (s : ℝ) - δ < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1
          constructor <;> linarith
      obtain ⟨q, hq0, hqt, hqdist⟩ := hex_q
      have hq_lt : |B s ω| - ε.toReal < |B (Real.toNNReal (q : ℝ)) ω| := hδ hqdist
      have h1 : ENNReal.ofReal |B s ω| ≤ ENNReal.ofReal |B (Real.toNNReal (q : ℝ)) ω| + ε := by
        rw [← ENNReal.ofReal_toReal hε_top, ← ENNReal.ofReal_add (abs_nonneg _) (le_of_lt hε_pos)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      exact le_trans h1 (add_le_add_left (le_iSup (fun q' : {q : ℚ // 0 ≤ q ∧ (q : ℝ) ≤ (t : ℝ)} =>
        ENNReal.ofReal |B (Real.toNNReal (q'.1 : ℝ)) ω|) ⟨q, hq0, hqt⟩) ε)
    have hlt_s : ENNReal.ofReal |B s ω| < ENNReal.ofReal c := lt_of_le_of_lt hle_s hlt
    exact (ENNReal.ofReal_lt_ofReal_iff hc).mp hlt_s
  · intro hall
    have hcomp : IsCompact (Icc (0 : ℝ≥0) t) := isCompact_Icc
    have hne : (Icc (0 : ℝ≥0) t).Nonempty := ⟨0, le_rfl, zero_le⟩
    obtain ⟨s0, hs0_mem, hs0_max⟩ := hcomp.exists_isMaxOn hne hcont.abs.continuousOn
    have hmax_lt : |B s0 ω| < c := hall s0 hs0_mem
    have hle : supB B t ω ≤ ENNReal.ofReal |B s0 ω| := by
      unfold supB supBFn
      refine iSup_le fun q => ENNReal.ofReal_le_ofReal ?_
      have hmem : Real.toNNReal (q.1 : ℝ) ∈ Icc (0 : ℝ≥0) t := by
        refine ⟨zero_le, ?_⟩
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by exact_mod_cast q.2.1)]
        exact q.2.2
      exact hs0_max hmem
    exact lt_of_le_of_lt hle ((ENNReal.ofReal_lt_ofReal_iff hc).mpr hmax_lt)

lemma supB_gt_iff_exists_abs_gt {Ω : Type} {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) (t : ℝ≥0) (_ht : 0 < t) {c : ℝ} (hc : 0 < c) :
    ENNReal.ofReal c < supB B t ω ↔ ∃ s ∈ Icc (0 : ℝ≥0) t, c < |B s ω| := by
  constructor
  · intro hgt
    unfold supB supBFn at hgt
    rw [lt_iSup_iff] at hgt
    obtain ⟨q, hq⟩ := hgt
    have hmem : Real.toNNReal (q.1 : ℝ) ∈ Icc (0 : ℝ≥0) t := by
      refine ⟨zero_le, ?_⟩
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by exact_mod_cast q.2.1)]
      exact q.2.2
    exact ⟨Real.toNNReal (q.1 : ℝ), hmem, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_lt hc)).mp hq⟩
  · rintro ⟨s, hs, hgt⟩
    have hcont_s : ContinuousAt (fun u : ℝ≥0 => |B u ω|) s := hcont.abs.continuousAt
    have hnhds : ∀ᶠ u in 𝓝 s, c < |B u ω| := hcont_s.eventually (lt_mem_nhds hgt)
    rw [Metric.eventually_nhds_iff] at hnhds
    obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
    have hex_q : ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) ≤ (t : ℝ) ∧ dist (Real.toNNReal (q : ℝ)) s < δ := by
      by_cases hs0 : s = 0
      · refine ⟨0, le_rfl, by simp, ?_⟩
        simp [hs0, hδ_pos]
      · have hs_pos : (0 : ℝ) < (s : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs0)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 ((s : ℝ) - δ) < (s : ℝ) by
          rw [max_lt_iff]; exact ⟨hs_pos, by linarith⟩)
        have hq0 : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq1
        refine ⟨q, by exact_mod_cast le_of_lt hq0, le_trans (le_of_lt hq2) (NNReal.coe_le_coe.mpr hs.2), ?_⟩
        rw [NNReal.dist_eq, Real.coe_toNNReal _ (le_of_lt hq0), abs_lt]
        have hq_sub : (s : ℝ) - δ < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1
        constructor <;> linarith
    obtain ⟨q, hq0, hqt, hqdist⟩ := hex_q
    have hq_gt : c < |B (Real.toNNReal (q : ℝ)) ω| := hδ hqdist
    unfold supB supBFn
    exact lt_iSup_iff.mpr ⟨⟨q, hq0, hqt⟩, (ENNReal.ofReal_lt_ofReal_iff (lt_trans hc hq_gt)).mpr hq_gt⟩

lemma countable_measure_preimage_ne_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (f : Ω → ℝ≥0∞) (hf : AEMeasurable f P) :
    Set.Countable {y : ℝ≥0∞ | P (f ⁻¹' {y}) ≠ 0} := by
  let g := hf.mk f
  have hg_meas : Measurable g := hf.measurable_mk
  have hfg : ∀ y : ℝ≥0∞, P (f ⁻¹' {y}) = P (g ⁻¹' {y}) := by
    intro y
    refine measure_congr ?_
    filter_upwards [hf.ae_eq_mk] with ω hω
    change (f ω = y) = (g ω = y)
    rw [hω]
  simp_rw [hfg]
  have hsub : {y : ℝ≥0∞ | P (g ⁻¹' {y}) ≠ 0} ⊆
      ⋃ n : ℕ, {y : ℝ≥0∞ | (1 / ((n + 1 : ℕ) : ℝ≥0∞)) ≤ P (g ⁻¹' {y})} := by
    intro y hy
    simp only [mem_ofPred_eq, mem_iUnion] at hy ⊢
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hy
    refine ⟨n, le_trans ?_ (le_of_lt hn)⟩
    rw [one_div]
    exact ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ n)
  refine Set.Countable.mono hsub (Set.countable_iUnion fun n => ?_)
  refine Set.Finite.countable ?_
  by_contra hinf
  rw [Set.not_finite] at hinf
  obtain ⟨S, hS_sub, hS_card⟩ := hinf.exists_subset_card_eq (n + 2)
  have hdisj : Set.PairwiseDisjoint (S : Set ℝ≥0∞) (fun y => g ⁻¹' {y}) := by
    intro y1 _ y2 _ hne
    exact (Set.disjoint_singleton.mpr hne).preimage g
  have hmeas : ∀ y ∈ S, MeasurableSet (g ⁻¹' {y}) := fun y _ =>
    hg_meas (measurableSet_singleton y)
  have hsum_le : ∑ y ∈ S, P (g ⁻¹' {y}) ≤ P Set.univ := by
    rw [← measure_biUnion_finset hdisj hmeas]
    exact measure_mono (Set.subset_univ _)
  have hsum_ge : (S.card : ℝ≥0∞) * (1 / ((n + 1 : ℕ) : ℝ≥0∞)) ≤ ∑ y ∈ S, P (g ⁻¹' {y}) := by
    calc (S.card : ℝ≥0∞) * (1 / ((n + 1 : ℕ) : ℝ≥0∞))
        = ∑ _y ∈ S, (1 / ((n + 1 : ℕ) : ℝ≥0∞)) := by simp
      _ ≤ ∑ y ∈ S, P (g ⁻¹' {y}) := Finset.sum_le_sum fun y hy => hS_sub hy
  rw [hS_card] at hsum_ge
  rw [measure_univ] at hsum_le
  have hlt : (1 : ℝ≥0∞) < ((n + 2 : ℕ) : ℝ≥0∞) * (1 / ((n + 1 : ℕ) : ℝ≥0∞)) := by
    rw [mul_one_div, ENNReal.lt_div_iff_mul_lt (Or.inl (by positivity)) (Or.inl (by simp)), one_mul]
    exact_mod_cast Nat.lt_succ_self (n + 1)
  exact not_lt.mpr (le_trans hsum_ge hsum_le) hlt

lemma integral_cos_indicator_hitting1D_gt {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (t : ℝ≥0) (ht : 0 < t) (k : ℕ) :
    let lam := (2 * (k : ℝ) + 1) * Real.pi / 2
    ∫ ω, (if (t : ℝ≥0∞) < hitting1D B ω then Real.cos (lam * B t ω) else 0) ∂P =
      Real.exp (-(lam ^ 2 * (t : ℝ) / 2)) := by
  classical
  intro lam
  have hsup_aem : AEMeasurable (supB B t) P := aemeasurable_supB hB.toIsPreBrownianReal t
  -- Step 1: For any c ∈ (0, 1) with P(supB = ofReal c) = 0, bound the error by exp(lam^2 t / 2) * |cos(lam * c)|
  have hstep_c : ∀ c ∈ Ioo (0 : ℝ) 1, P (supB B t ⁻¹' {ENNReal.ofReal c}) = 0 →
      |1 - Real.exp (lam ^ 2 * (t : ℝ) / 2) *
        ∫ ω, (if supB B t ω < ENNReal.ofReal c then Real.cos (lam * B t ω) else 0) ∂P| ≤
      Real.exp (lam ^ 2 * (t : ℝ) / 2) * |Real.cos (lam * c)| := by
    intro c hc hzero
    let E : ℝ := Real.exp (lam ^ 2 * (t : ℝ) / 2)
    have hE_pos : 0 < E := Real.exp_pos _
    let target : Ω → ℝ := fun ω =>
      if supB B t ω < ENNReal.ofReal c then E * Real.cos (lam * B t ω) else 0
    have htarget_aem : AEMeasurable target P := by
      have hm : Measurable (fun p : ℝ≥0∞ × ℝ =>
          if p.1 < ENNReal.ofReal c then E * Real.cos (lam * p.2) else 0) :=
        Measurable.ite (measurableSet_lt measurable_fst measurable_const)
          (measurable_const.mul (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_snd)))
          measurable_const
      exact hm.comp_aemeasurable (hsup_aem.prodMk (hB.aemeasurable t))
    have htarget_int : Integrable target P := by
      refine Integrable.of_bound ?_ E (ae_of_all _ fun ω => ?_)
      · exact htarget_aem.aestronglyMeasurable
      · dsimp only [target]
        split_ifs
        · rw [Real.norm_eq_abs, abs_mul, abs_of_pos hE_pos]
          exact mul_le_of_le_one_right (le_of_lt hE_pos) (Real.abs_cos_le_one _)
        · simp [le_of_lt hE_pos]
    let grid : ℕ → ℕ → ℝ≥0 := fun n j => (j : ℝ≥0) * t / ((n + 1 : ℕ) : ℝ≥0)
    let hit : ℕ → ℕ → Ω → Prop := fun n j ω => c ≤ |B (grid n j) ω|
    let M : ℕ → ℕ → Ω → ℝ := fun n j ω =>
      Real.exp (lam ^ 2 * (grid n j : ℝ) / 2) * Real.cos (lam * B (grid n j) ω)
    let U : ℕ → Ω → ℝ := fun n ω =>
      if supB B t ω < ENNReal.ofReal c then 0
      else E * |Real.cos (lam * |B (grid n (discStop (hit n) (n + 1) ω)) ω|)|
    have hU_lim : ∀ᵐ ω ∂P, Tendsto (fun n => U n ω) atTop
        (𝓝 (if supB B t ω < ENNReal.ofReal c then 0 else E * |Real.cos (lam * c)|)) := by
      have hne_c : ∀ᵐ ω ∂P, supB B t ω ≠ ENNReal.ofReal c := by
        rw [ae_iff]
        simpa [Set.preimage] using hzero
      filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero, hne_c] with ω hcont h0 hnec
      by_cases hlt : supB B t ω < ENNReal.ofReal c
      · simp only [U, if_pos hlt]
        exact tendsto_const_nhds
      · simp only [U, if_neg hlt]
        have hgt : ENNReal.ofReal c < supB B t ω := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hnec)
        obtain ⟨s0, hs0_mem, hs0_gt⟩ := (supB_gt_iff_exists_abs_gt hcont t ht hc.1).mp hgt
        -- By continuity, for large n, discStop (hit n) (n+1) ω < n+1 and ≥ 1, and |B(grid n j) ω| → c
        have hval_lim : Tendsto (fun n => |B (grid n (discStop (hit n) (n + 1) ω)) ω|) atTop (𝓝 c) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          -- 1. Uniform continuity on compact Icc 0 t
          have hunif : UniformContinuousOn (fun s : ℝ≥0 => |B s ω|) (Icc 0 t) :=
            isCompact_Icc.uniformContinuousOn_of_continuous hcont.abs.continuousOn
          rw [Metric.uniformContinuousOn_iff] at hunif
          obtain ⟨δ1, hδ1_pos, hδ1⟩ := hunif ε hε
          -- 2. Neighborhood of s0 where |B s ω| > c
          have hnhds : ∀ᶠ s in 𝓝 s0, c < |B s ω| := hcont.abs.continuousAt.eventually (lt_mem_nhds hs0_gt)
          rw [Metric.eventually_nhds_iff] at hnhds
          obtain ⟨δ2, hδ2_pos, hδ2⟩ := hnhds
          obtain ⟨N0, hN0⟩ := exists_nat_gt ((t : ℝ) / min δ1 δ2)
          refine ⟨N0, fun n hn => ?_⟩
          have hstep_lt : (t : ℝ) / ((n + 1 : ℕ) : ℝ) < min δ1 δ2 := by
            have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            rw [div_lt_iff₀ hn_pos]
            have hmin_pos : 0 < min δ1 δ2 := lt_min hδ1_pos hδ2_pos
            have h1 : (t : ℝ) / min δ1 δ2 < ((n + 1 : ℕ) : ℝ) := by
              have : (N0 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
              push_cast; linarith
            exact (div_lt_iff₀ hmin_pos).mp h1 |> fun h => by linarith
          -- Find j < n + 1 with grid n j within δ2 of s0
          have hex_hit : ∃ j < n + 1, hit n j ω := by
            let j0 : ℕ := min n (Nat.floor ((s0 : ℝ) * ((n + 1 : ℕ) : ℝ) / (t : ℝ)))
            refine ⟨j0, Nat.lt_succ_of_le (min_le_left _ _), ?_⟩
            have hj0_dist : dist (grid n j0) s0 < δ2 := by
              rw [NNReal.dist_eq]
              have hgj : (grid n j0 : ℝ) = (j0 : ℝ) * (t : ℝ) / ((n + 1 : ℕ) : ℝ) := by
                simp [grid]
              rw [hgj]
              have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
              have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
              have hs0_le : (s0 : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hs0_mem.2
              have hfl_nn : 0 ≤ (s0 : ℝ) * ((n + 1 : ℕ) : ℝ) / (t : ℝ) := by positivity
              by_cases hmin : n ≤ Nat.floor ((s0 : ℝ) * ((n + 1 : ℕ) : ℝ) / (t : ℝ))
              · have hj0_eq : j0 = n := min_eq_left hmin
                rw [hj0_eq]
                have hn_le : (n : ℝ) ≤ (s0 : ℝ) * ((n + 1 : ℕ) : ℝ) / (t : ℝ) :=
                  le_trans (Nat.cast_le.mpr hmin) (Nat.floor_le hfl_nn)
                have h1 : (n : ℝ) * (t : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (s0 : ℝ) := by
                  rw [div_le_iff₀ hn1_pos]
                  have := (le_div_iff₀ ht_pos).mp hn_le
                  linarith
                have h2 : (s0 : ℝ) - (n : ℝ) * (t : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (t : ℝ) / ((n + 1 : ℕ) : ℝ) := by
                  have : (t : ℝ) - (n : ℝ) * (t : ℝ) / ((n + 1 : ℕ) : ℝ) = (t : ℝ) / ((n + 1 : ℕ) : ℝ) := by
                    field_simp [ne_of_gt hn1_pos]; push_cast; ring
                  linarith
                rw [abs_of_nonpos (by linarith)]
                exact lt_of_le_of_lt (by linarith) (lt_of_lt_of_le hstep_lt (min_le_right _ _))
              · push Not at hmin
                have hj0_eq : j0 = Nat.floor ((s0 : ℝ) * ((n + 1 : ℕ) : ℝ) / (t : ℝ)) :=
                  min_eq_right (le_of_lt hmin)
                rw [hj0_eq]
                have hfl1 := Nat.floor_le hfl_nn
                have hfl2 := Nat.lt_floor_add_one ((s0 : ℝ) * ((n + 1 : ℕ) : ℝ) / (t : ℝ))
                have h1 : (j0 : ℝ) * (t : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (s0 : ℝ) := by
                  rw [hj0_eq, div_le_iff₀ hn1_pos]
                  have := (le_div_iff₀ ht_pos).mp hfl1
                  linarith
                have h2 : (s0 : ℝ) - (j0 : ℝ) * (t : ℝ) / ((n + 1 : ℕ) : ℝ) < (t : ℝ) / ((n + 1 : ℕ) : ℝ) := by
                  rw [hj0_eq]
                  have := (div_lt_iff₀ ht_pos).mp hfl2
                  have h3 : (s0 : ℝ) * ((n + 1 : ℕ) : ℝ) - (↑⌊(s0 : ℝ) * ((n + 1 : ℕ) : ℝ) / (t : ℝ)⌋₊ : ℝ) * (t : ℝ) < (t : ℝ) := by
                    nlinarith
                  have h4 : (s0 : ℝ) - (↑⌊(s0 : ℝ) * ((n + 1 : ℕ) : ℝ) / (t : ℝ)⌋₊ : ℝ) * (t : ℝ) / ((n + 1 : ℕ) : ℝ) =
                      ((s0 : ℝ) * ((n + 1 : ℕ) : ℝ) - (↑⌊(s0 : ℝ) * ((n + 1 : ℕ) : ℝ) / (t : ℝ)⌋₊ : ℝ) * (t : ℝ)) / ((n + 1 : ℕ) : ℝ) := by
                    field_simp [ne_of_gt hn1_pos]
                  rw [h4]
                  exact (div_lt_div_iff_of_pos_right hn1_pos).mpr h3
                rw [← hj0_eq, abs_of_nonpos (by linarith)]
                exact lt_trans (by linarith) (lt_of_lt_of_le hstep_lt (min_le_right _ _))
            exact le_of_lt (hδ2 hj0_dist)
          let j := discStop (hit n) (n + 1) ω
          have hj_lt : j < n + 1 := by
            by_contra hge
            have hjeq : j = n + 1 := le_antisymm (discStop_le _ _ _) (not_lt.mp hge)
            obtain ⟨j0, hj0_lt, hj0_hit⟩ := hex_hit
            exact (discStop_eq_self_iff _ _ _).mp hjeq j0 hj0_lt hj0_hit
          have hj_hit : c ≤ |B (grid n j) ω| := discStop_hit_of_lt (hit n) hj_lt
          have hj_pos : 0 < j := by
            by_contra hj0
            have hjeq : j = 0 := by omega
            rw [hjeq] at hj_hit
            simp [grid, h0] at hj_hit
            linarith [hc.1]
          have hjm1_not : |B (grid n (j - 1)) ω| < c :=
            not_le.mp (discStop_not_hit_of_lt (hit n) (Nat.sub_lt hj_pos one_pos))
          have hmem1 : grid n j ∈ Icc (0 : ℝ≥0) t := by
            refine ⟨zero_le, ?_⟩
            dsimp only [grid]
            rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos n)), mul_comm t]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_lt hj_lt)) zero_le
          have hmem2 : grid n (j - 1) ∈ Icc (0 : ℝ≥0) t := by
            refine ⟨zero_le, ?_⟩
            dsimp only [grid]
            rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos n)), mul_comm t]
            exact mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (le_trans (Nat.sub_le j 1) (le_of_lt hj_lt))) zero_le
          have hdist_step : dist (grid n j) (grid n (j - 1)) < δ1 := by
            rw [NNReal.dist_eq]
            have hdiff : (grid n j : ℝ) - (grid n (j - 1) : ℝ) = (t : ℝ) / ((n + 1 : ℕ) : ℝ) := by
              simp only [grid, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast]
              have hjp : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
              rw [hjp]
              ring
            rw [hdiff, abs_of_pos (by positivity)]
            exact lt_of_lt_of_le hstep_lt (min_le_left _ _)
          have hclose := hδ1 (grid n j) hmem1 (grid n (j - 1)) hmem2 hdist_step
          rw [Real.dist_eq] at hclose ⊢
          rw [abs_of_nonneg (sub_nonneg.mpr hj_hit)]
          have h1 : |B (grid n j) ω| - |B (grid n (j - 1)) ω| < ε := by
            linarith [(abs_lt.mp hclose).2]
          linarith
        exact (continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).abs)).continuousAt.tendsto.comp hval_lim
    have hdisc_aem : ∀ (n : ℕ) (f : ℕ → Ω → ℝ), (∀ j, AEMeasurable (f j) P) →
        AEMeasurable (fun ω => f (discStop (hit n) (n + 1) ω) ω) P := by
      intro n f hf
      suffices h : ∀ m, AEMeasurable (fun ω => f (discStop (hit n) m ω) ω) P from h (n + 1)
      intro m
      induction m with
      | zero => simpa [discStop] using hf 0
      | succ j ih =>
        simp_rw [discStop_succ_apply (hit n) f j]
        have hind_aem : AEMeasurable (fun ω => if ∀ i ≤ j, ¬ hit n i ω then (1 : ℝ) else 0) P := by
          have heq : (fun ω => if ∀ i ≤ j, ¬ hit n i ω then (1 : ℝ) else 0) =
              fun ω => ∏ i : Fin (j + 1), if |B (grid n i.1) ω| < c then (1 : ℝ) else 0 := by
            ext ω
            by_cases h : ∀ i ≤ j, ¬ hit n i ω
            · rw [if_pos h]
              symm
              refine Finset.prod_eq_one fun i _ => ?_
              have hi : |B (grid n i.1) ω| < c := not_le.mp (h i.1 (Nat.le_of_lt_succ i.2))
              simp [hi]
            · rw [if_neg h]
              push Not at h
              obtain ⟨i, hij, hihit⟩ := h
              symm
              refine Finset.prod_eq_zero (i := ⟨i, Nat.lt_succ_of_le hij⟩) (Finset.mem_univ _) ?_
              have : ¬ |B (grid n i) ω| < c := not_lt.mpr hihit
              simp [this]
          rw [heq]
          have hprod_aem : AEMeasurable (fun ω (i : Fin (j + 1)) =>
              if |B (grid n i.1) ω| < c then (1 : ℝ) else 0) P := by
            refine aemeasurable_pi_lambda _ fun i => ?_
            exact (Measurable.ite (measurableSet_lt measurable_id.abs measurable_const)
              measurable_const measurable_const).comp_aemeasurable (hB.aemeasurable (grid n i.1))
          exact (Finset.measurable_prod Finset.univ fun i _ => measurable_pi_apply i).comp_aemeasurable hprod_aem
        exact ih.add (hind_aem.mul ((hf (j + 1)).sub (hf j)))
    have hU_aem : ∀ n, AEMeasurable (U n) P := by
      intro n
      have hf_aem : AEMeasurable (fun ω => E * |Real.cos (lam * |B (grid n (discStop (hit n) (n + 1) ω)) ω|)|) P :=
        hdisc_aem n (fun j ω => E * |Real.cos (lam * |B (grid n j) ω|)|) fun j =>
          (measurable_const.mul ((Real.continuous_cos.measurable.comp
            (measurable_const.mul measurable_id.abs)).abs)).comp_aemeasurable (hB.aemeasurable (grid n j))
      have hm : Measurable (fun p : ℝ≥0∞ × ℝ => if p.1 < ENNReal.ofReal c then (0 : ℝ) else p.2) :=
        Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_const measurable_snd
      exact hm.comp_aemeasurable (hsup_aem.prodMk hf_aem)
    -- Now bound |1 - ∫ target| by ∫ U n for every n, and pass n → ∞!
    have hbound_n : ∀ n : ℕ, |1 - ∫ ω, target ω ∂P| ≤ ∫ ω, U n ω ∂P := by
      intro n
      have hmart := integral_cos_martingale_discStop hB.toIsPreBrownianReal t (n + 1) (Nat.succ_pos n) c lam (n + 1) le_rfl
      dsimp only at hmart
      have hM_int_n : Integrable (fun ω => M n (discStop (hit n) (n + 1) ω) ω) P := by
        refine Integrable.of_bound ?_ E (ae_of_all _ fun ω => ?_)
        · exact (hdisc_aem n (M n) fun j =>
            (measurable_const.mul (Real.continuous_cos.measurable.comp
              (measurable_const.mul measurable_id))).comp_aemeasurable (hB.aemeasurable (grid n j))).aestronglyMeasurable
        · dsimp only [M, E]
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hjle : grid n (discStop (hit n) (n + 1) ω) ≤ t := by
            dsimp only [grid]
            rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos n)), mul_comm t]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (discStop_le _ _ _)) zero_le
          calc Real.exp (lam ^ 2 * (grid n (discStop (hit n) (n + 1) ω) : ℝ) / 2) *
                |Real.cos (lam * B (grid n (discStop (hit n) (n + 1) ω)) ω)|
              ≤ Real.exp (lam ^ 2 * (t : ℝ) / 2) * 1 := by
                refine mul_le_mul (Real.exp_le_exp.mpr ?_) (Real.abs_cos_le_one _) (abs_nonneg _) (Real.exp_nonneg _)
                have : (grid n (discStop (hit n) (n + 1) ω) : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hjle
                gcongr
            _ = Real.exp (lam ^ 2 * (t : ℝ) / 2) := mul_one _
      have hU_int_n : Integrable (U n) P := by
        refine Integrable.of_bound (hU_aem n).aestronglyMeasurable E (ae_of_all _ fun ω => ?_)
        dsimp only [U]
        split_ifs
        · simp [le_of_lt hE_pos]
        · rw [Real.norm_eq_abs, abs_mul, abs_of_pos hE_pos, abs_abs]
          exact mul_le_of_le_one_right (le_of_lt hE_pos) (Real.abs_cos_le_one _)
      rw [← hmart, ← integral_sub hM_int_n htarget_int]
      refine le_trans (abs_integral_le_integral_abs) (integral_mono_ae (hM_int_n.sub htarget_int).abs hU_int_n ?_)
      filter_upwards [hB.cont] with ω hcont
      by_cases hlt : supB B t ω < ENNReal.ofReal c
      · simp only [target, U, if_pos hlt]
        have hall : ∀ s ∈ Icc (0 : ℝ≥0) t, |B s ω| < c := (supB_lt_iff_forall_abs_lt hcont t ht hc.1).mp hlt
        have hstop : discStop (hit n) (n + 1) ω = n + 1 := by
          rw [discStop_eq_self_iff]
          intro j hj
          have hmem : grid n j ∈ Icc (0 : ℝ≥0) t := by
            refine ⟨zero_le, ?_⟩
            dsimp only [grid]
            rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos n)), mul_comm t]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_lt hj)) zero_le
          exact not_le.mpr (hall (grid n j) hmem)
        have hgrid_end : grid n (n + 1) = t := by
          dsimp only [grid]
          exact mul_div_cancel_left₀ t (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
        simp [M, E, hstop, hgrid_end]
      · simp only [target, U, if_neg hlt, sub_zero]
        dsimp only [M, E]
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have hcos_eq : Real.cos (lam * B (grid n (discStop (hit n) (n + 1) ω)) ω) =
            Real.cos (lam * |B (grid n (discStop (hit n) (n + 1) ω)) ω|) := by
          rcases le_total 0 (B (grid n (discStop (hit n) (n + 1) ω)) ω) with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
        rw [hcos_eq]
        have hle_t : (grid n (discStop (hit n) (n + 1) ω) : ℝ) ≤ (t : ℝ) := by
          have hjle : discStop (hit n) (n + 1) ω ≤ n + 1 := discStop_le _ _ _
          have : grid n (discStop (hit n) (n + 1) ω) ≤ t := by
            dsimp only [grid]
            rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos n)), mul_comm t]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjle) zero_le
          exact NNReal.coe_le_coe.mpr this
        gcongr
    have hU_tendsto : Tendsto (fun n => ∫ ω, U n ω ∂P) atTop
        (𝓝 (∫ ω, (if supB B t ω < ENNReal.ofReal c then (0 : ℝ) else E * |Real.cos (lam * c)|) ∂P)) := by
      refine tendsto_integral_filter_of_norm_le_const (Eventually.of_forall fun n => (hU_aem n).aestronglyMeasurable)
        ⟨E, Eventually.of_forall fun n => ae_of_all _ fun ω => ?_⟩ hU_lim
      dsimp only [U]
      split_ifs
      · simp [le_of_lt hE_pos]
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos hE_pos, abs_abs]
        exact mul_le_of_le_one_right (le_of_lt hE_pos) (Real.abs_cos_le_one _)
    have hlim_le : ∫ ω, (if supB B t ω < ENNReal.ofReal c then (0 : ℝ) else E * |Real.cos (lam * c)|) ∂P ≤
        E * |Real.cos (lam * c)| := by
      calc ∫ ω, (if supB B t ω < ENNReal.ofReal c then (0 : ℝ) else E * |Real.cos (lam * c)|) ∂P
          ≤ ∫ _ω, (E * |Real.cos (lam * c)|) ∂P := by
            refine integral_mono ?_ (integrable_const _) fun ω => ?_
            · refine Integrable.of_bound ?_ (E * |Real.cos (lam * c)|) (ae_of_all _ fun ω => ?_)
              · have hm : Measurable (fun x : ℝ≥0∞ =>
                    if x < ENNReal.ofReal c then (0 : ℝ) else E * |Real.cos (lam * c)|) :=
                  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const
                exact (hm.comp_aemeasurable hsup_aem).aestronglyMeasurable
              · split_ifs
                · simp [mul_nonneg (le_of_lt hE_pos) (abs_nonneg _)]
                · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt hE_pos) (abs_nonneg _))]
            · split_ifs
              · exact mul_nonneg (le_of_lt hE_pos) (abs_nonneg _)
              · exact le_rfl
        _ = E * |Real.cos (lam * c)| := by simp [probReal_univ]
    have hle_lim : |1 - ∫ ω, target ω ∂P| ≤
        ∫ ω, (if supB B t ω < ENNReal.ofReal c then (0 : ℝ) else E * |Real.cos (lam * c)|) ∂P :=
      ge_of_tendsto hU_tendsto (Eventually.of_forall hbound_n)
    have htarget_eq : ∫ ω, target ω ∂P =
        E * ∫ ω, (if supB B t ω < ENNReal.ofReal c then Real.cos (lam * B t ω) else 0) ∂P := by
      rw [← integral_const_mul]
      congr 1; ext ω; dsimp only [target]; split_ifs <;> ring
    rw [htarget_eq] at hle_lim
    exact le_trans hle_lim hlim_le
  -- Step 2: Pick a sequence c_m ∈ (1 - 1/(m+2), 1) with P(supB = ofReal c_m) = 0 and pass m → ∞!
  have hbad_cnt : Set.Countable {c : ℝ | c ∈ Ioo (0 : ℝ) 1 ∧ P (supB B t ⁻¹' {ENNReal.ofReal c}) ≠ 0} := by
    have h1 := (countable_measure_preimage_ne_zero (supB B t) hsup_aem).image ENNReal.toReal
    refine h1.mono ?_
    rintro c ⟨hc, hc_bad⟩
    exact ⟨ENNReal.ofReal c, hc_bad, ENNReal.toReal_ofReal (le_of_lt hc.1)⟩
  have hex_c : ∀ m : ℕ, ∃ c : ℝ, c ∈ Ioo (1 - 1 / ((m + 2 : ℕ) : ℝ)) 1 ∧
      P (supB B t ⁻¹' {ENNReal.ofReal c}) = 0 := by
    intro m
    have hlt : 1 - 1 / ((m + 2 : ℕ) : ℝ) < 1 := by
      have : (0 : ℝ) < 1 / ((m + 2 : ℕ) : ℝ) := by positivity
      linarith
    have hunc : ¬ Set.Countable (Ioo (1 - 1 / ((m + 2 : ℕ) : ℝ)) 1) := by
      rw [← Cardinal.le_aleph0_iff_set_countable]
      rw [Cardinal.mk_Ioo_real hlt]
      exact not_le.mpr Cardinal.aleph0_lt_continuum
    have hne : (Ioo (1 - 1 / ((m + 2 : ℕ) : ℝ)) 1 \
        {c : ℝ | c ∈ Ioo (0 : ℝ) 1 ∧ P (supB B t ⁻¹' {ENNReal.ofReal c}) ≠ 0}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact hunc (hbad_cnt.mono hempty)
    obtain ⟨c, hc_mem, hc_good⟩ := hne
    refine ⟨c, hc_mem, ?_⟩
    have hc_pos : 0 < c := by
      have h1 : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [one_div_le_one_div (by positivity) (by positivity)]
        exact_mod_cast Nat.le_add_left 2 m
      linarith [hc_mem.1]
    by_contra hne0
    exact hc_good ⟨⟨hc_pos, hc_mem.2⟩, hne0⟩
  choose c_seq hc_mem hc_zero using hex_c
  have hc_tendsto : Tendsto c_seq atTop (𝓝 (1 : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun m : ℕ => 1 - 1 / ((m + 2 : ℕ) : ℝ))
      (h := fun _ => (1 : ℝ)) ?_ tendsto_const_nhds (fun m => le_of_lt (hc_mem m).1) (fun m => le_of_lt (hc_mem m).2)
    have h0 : Tendsto (fun m : ℕ => 1 / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine hcomp.congr fun m => ?_
      dsimp only [Function.comp_apply]
      push_cast; ring
    simpa using tendsto_const_nhds.sub h0
  have hint_tendsto : Tendsto
      (fun m => ∫ ω, (if supB B t ω < ENNReal.ofReal (c_seq m) then Real.cos (lam * B t ω) else 0) ∂P)
      atTop
      (𝓝 (∫ ω, (if (t : ℝ≥0∞) < hitting1D B ω then Real.cos (lam * B t ω) else 0) ∂P)) := by
    refine tendsto_integral_filter_of_norm_le_const (Eventually.of_forall fun m => ?_)
      ⟨1, Eventually.of_forall fun m => ae_of_all _ fun ω => ?_⟩ ?_
    · have hm : Measurable (fun p : ℝ≥0∞ × ℝ =>
          if p.1 < ENNReal.ofReal (c_seq m) then Real.cos (lam * p.2) else 0) :=
        Measurable.ite (measurableSet_lt measurable_fst measurable_const)
          (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_snd)) measurable_const
      exact (hm.comp_aemeasurable (hsup_aem.prodMk (hB.aemeasurable t))).aestronglyMeasurable
    · split_ifs
      · exact Real.abs_cos_le_one _
      · simp
    · filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero] with ω hcont h0
      have hiff : (t : ℝ≥0∞) < hitting1D B ω ↔ supB B t ω < 1 := by
        rw [hitting1D_gt_iff_forall_abs_lt hcont h0 t, ← ENNReal.ofReal_one,
          supB_lt_iff_forall_abs_lt hcont t ht one_pos]
      by_cases hlt : (t : ℝ≥0∞) < hitting1D B ω
      · rw [if_pos hlt]
        have hsup_lt : supB B t ω < 1 := hiff.mp hlt
        have hlt_ev : ∀ᶠ m in atTop, supB B t ω < ENNReal.ofReal (c_seq m) := by
          have htend : Tendsto (fun m => ENNReal.ofReal (c_seq m)) atTop (𝓝 1) := by
            rw [← ENNReal.ofReal_one]
            exact (ENNReal.continuous_ofReal.tendsto 1).comp hc_tendsto
          exact htend.eventually (lt_mem_nhds hsup_lt)
        exact tendsto_const_nhds.congr' (hlt_ev.mono fun m hm => (if_pos hm).symm)
      · rw [if_neg hlt]
        have hsup_ge : 1 ≤ supB B t ω := not_lt.mp (mt hiff.mpr hlt)
        have hnot : ∀ m, ¬ supB B t ω < ENNReal.ofReal (c_seq m) := fun m => by
          have : ENNReal.ofReal (c_seq m) ≤ 1 := by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (le_of_lt (hc_mem m).2)
          exact not_lt.mpr (le_trans this hsup_ge)
        simp only [hnot, ↓reduceIte]
        exact tendsto_const_nhds
  have hcos_lam : Real.cos lam = 0 := by
    dsimp only [lam]
    rw [show (2 * (k : ℝ) + 1) * Real.pi / 2 = (k : ℝ) * Real.pi + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
  have hrhs_tendsto : Tendsto (fun m => Real.exp (lam ^ 2 * (t : ℝ) / 2) * |Real.cos (lam * c_seq m)|)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => Real.exp (lam ^ 2 * (t : ℝ) / 2) * |Real.cos (lam * c_seq m)|)
        atTop (𝓝 (Real.exp (lam ^ 2 * (t : ℝ) / 2) * |Real.cos (lam * 1)|)) :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).abs.const_mul _).continuousAt.tendsto.comp hc_tendsto
    simpa [mul_one, hcos_lam] using h1
  have hlhs_tendsto : Tendsto
      (fun m => |1 - Real.exp (lam ^ 2 * (t : ℝ) / 2) *
        ∫ ω, (if supB B t ω < ENNReal.ofReal (c_seq m) then Real.cos (lam * B t ω) else 0) ∂P|)
      atTop
      (𝓝 |1 - Real.exp (lam ^ 2 * (t : ℝ) / 2) *
        ∫ ω, (if (t : ℝ≥0∞) < hitting1D B ω then Real.cos (lam * B t ω) else 0) ∂P|) :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).abs).continuousAt.tendsto.comp hint_tendsto
  have hle_zero : |1 - Real.exp (lam ^ 2 * (t : ℝ) / 2) *
      ∫ ω, (if (t : ℝ≥0∞) < hitting1D B ω then Real.cos (lam * B t ω) else 0) ∂P| ≤ 0 := by
    refine le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto (Eventually.of_forall fun m => ?_)
    have hc_pos : 0 < c_seq m := by
      have h1 : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [one_div_le_one_div (by positivity) (by positivity)]
        exact_mod_cast Nat.le_add_left 2 m
      linarith [(hc_mem m).1]
    exact hstep_c (c_seq m) ⟨hc_pos, (hc_mem m).2⟩ (hc_zero m)
  have heq1 : 1 - Real.exp (lam ^ 2 * (t : ℝ) / 2) *
      ∫ ω, (if (t : ℝ≥0∞) < hitting1D B ω then Real.cos (lam * B t ω) else 0) ∂P = 0 :=
    abs_nonpos_iff.mp hle_zero
  have hexp_ne : Real.exp (lam ^ 2 * (t : ℝ) / 2) ≠ 0 := ne_of_gt (Real.exp_pos _)
  rw [Real.exp_neg]
  field_simp [hexp_ne]
  linarith

lemma prob_hitting1D_gt_eq_S1 {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (t : ℝ≥0) (ht : 0 < t) :
    (P {ω | (t : ℝ≥0∞) < hitting1D B ω}).toReal = S1 (t : ℝ) := by
  classical
  have hsup_aem : AEMeasurable (supB B t) P := aemeasurable_supB hB.toIsPreBrownianReal t
  have hiff_ae : ∀ᵐ ω ∂P, (t : ℝ≥0∞) < hitting1D B ω ↔ supB B t ω < 1 := by
    filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero] with ω hcont h0
    rw [hitting1D_gt_iff_forall_abs_lt hcont h0 t, ← ENNReal.ofReal_one,
      supB_lt_iff_forall_abs_lt hcont t ht one_pos]
  have hset_ae : {ω | (t : ℝ≥0∞) < hitting1D B ω} =ᵐ[P] {ω | supB B t ω < 1} := by
    filter_upwards [hiff_ae] with ω hω
    change ((t : ℝ≥0∞) < hitting1D B ω) = (supB B t ω < 1)
    exact propext hω
  -- For any r ∈ [0, 1), swap sum and integral using Abel-Poisson identity
  have hr_eq : ∀ r : ℝ, 0 ≤ r → r < 1 →
      ∫ ω, (if (t : ℝ≥0∞) < hitting1D B ω then
          (2 / Real.pi) * Real.arctan (2 * r * Real.cos (Real.pi / 2 * B t ω) / (1 - r ^ 2)) else 0) ∂P =
        (4 / Real.pi) * ∑' k : ℕ, r ^ (2 * k + 1) *
          ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) *
          Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * (t : ℝ)) := by
    intro r hr0 hr1
    let F : ℕ → Ω → ℝ := fun k ω =>
      r ^ (2 * k + 1) * (4 * (-1 : ℝ) ^ k / ((2 * (k : ℝ) + 1) * Real.pi)) *
        (if (t : ℝ≥0∞) < hitting1D B ω then Real.cos ((2 * (k : ℝ) + 1) * (Real.pi / 2) * B t ω) else 0)
    have hF_bound : ∀ k ω, ‖F k ω‖ ≤ (4 / Real.pi) * (r ^ 2) ^ k := by
      intro k ω
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg hr0, abs_div, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4), abs_pow, abs_neg, abs_one, one_pow, mul_one,
        abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 1), abs_of_pos Real.pi_pos]
      have hif : |if (t : ℝ≥0∞) < hitting1D B ω then
          Real.cos ((2 * (k : ℝ) + 1) * (Real.pi / 2) * B t ω) else 0| ≤ 1 := by
        split_ifs
        · exact Real.abs_cos_le_one _
        · norm_num
      have hrpow : r ^ (2 * k + 1) ≤ (r ^ 2) ^ k := by
        rw [pow_succ, pow_mul]
        calc (r ^ 2) ^ k * r ≤ (r ^ 2) ^ k * 1 := by gcongr
          _ = (r ^ 2) ^ k := mul_one _
      have hdiv : 4 / ((2 * (k : ℝ) + 1) * Real.pi) ≤ 4 / Real.pi := by
        rw [div_le_div_iff₀ (by positivity) Real.pi_pos]
        nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) k]
      calc r ^ (2 * k + 1) * (4 / ((2 * (k : ℝ) + 1) * Real.pi)) *
            |if (t : ℝ≥0∞) < hitting1D B ω then
              Real.cos ((2 * (k : ℝ) + 1) * (Real.pi / 2) * B t ω) else 0|
          ≤ (r ^ 2) ^ k * (4 / Real.pi) * 1 := by gcongr
        _ = 4 / Real.pi * (r ^ 2) ^ k := by ring
    have hF_int : ∀ k : ℕ, Integrable (F k) P := by
      intro k
      refine Integrable.of_bound ?_ ((4 / Real.pi) * (r ^ 2) ^ k) (ae_of_all _ (hF_bound k))
      have hm : Measurable (fun p : ℝ≥0∞ × ℝ =>
          r ^ (2 * k + 1) * (4 * (-1 : ℝ) ^ k / ((2 * (k : ℝ) + 1) * Real.pi)) *
            (if p.1 < 1 then Real.cos ((2 * (k : ℝ) + 1) * (Real.pi / 2) * p.2) else 0)) :=
        measurable_const.mul (Measurable.ite (measurableSet_lt measurable_fst measurable_const)
          (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_snd)) measurable_const)
      refine (hm.comp_aemeasurable (hsup_aem.prodMk (hB.aemeasurable t))).aestronglyMeasurable.congr ?_
      filter_upwards [hiff_ae] with ω hω
      dsimp only [F, Function.comp_apply]
      simp [hω]
    have hF_sum : Summable (fun k : ℕ => ∫ ω, ‖F k ω‖ ∂P) := by
      have hgeom : Summable (fun k : ℕ => (4 / Real.pi) * (r ^ 2) ^ k) :=
        (summable_geometric_of_lt_one (by positivity : 0 ≤ r ^ 2) (by nlinarith : r ^ 2 < 1)).mul_left (4 / Real.pi)
      refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
        (fun k => ?_) hgeom
      calc ∫ ω, ‖F k ω‖ ∂P ≤ ∫ _ω, (4 / Real.pi) * (r ^ 2) ^ k ∂P :=
            integral_mono (hF_int k).norm (integrable_const _) (hF_bound k)
        _ = (4 / Real.pi) * (r ^ 2) ^ k := by simp [probReal_univ]
    have htsum_eq := integral_tsum_of_summable_integral_norm hF_int hF_sum
    have hlhs_pt : ∀ ω, (∑' k : ℕ, F k ω) =
        if (t : ℝ≥0∞) < hitting1D B ω then
          (2 / Real.pi) * Real.arctan (2 * r * Real.cos (Real.pi / 2 * B t ω) / (1 - r ^ 2)) else 0 := by
      intro ω
      by_cases h : (t : ℝ≥0∞) < hitting1D B ω
      · simp only [F, if_pos h]
        exact abel_poisson_identity r (B t ω) hr0 hr1
      · simp [F, h]
    simp_rw [hlhs_pt] at htsum_eq
    rw [← htsum_eq, ← tsum_mul_left]
    congr 1
    ext k
    dsimp only [F]
    rw [integral_const_mul]
    have hcos := integral_cos_indicator_hitting1D_gt hB t ht k
    dsimp only at hcos
    have hlam_eq : (2 * (k : ℝ) + 1) * (Real.pi / 2) = (2 * (k : ℝ) + 1) * Real.pi / 2 := by ring
    simp_rw [hlam_eq]
    rw [hcos]
    have hexp_eq : -(((2 * (k : ℝ) + 1) * Real.pi / 2) ^ 2 * (t : ℝ) / 2) =
        -((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * (t : ℝ) := by ring
    rw [hexp_eq]
    field_simp [Real.pi_ne_zero]
  -- Let r_m = 1 - 1/(m+2) → 1⁻
  let r_seq : ℕ → ℝ := fun m => 1 - 1 / ((m + 2 : ℕ) : ℝ)
  have hr_mem : ∀ m, 0 ≤ r_seq m ∧ r_seq m < 1 := by
    intro m
    dsimp only [r_seq]
    have h1 : (0 : ℝ) < 1 / ((m + 2 : ℕ) : ℝ) := by positivity
    have h2 : 1 / ((m + 2 : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [one_div_le_one_div (by positivity) (by positivity)]
      exact_mod_cast Nat.le_add_left 2 m
    constructor <;> linarith
  have hr_tendsto : Tendsto r_seq atTop (𝓝 1) := by
    have h0 : Tendsto (fun m : ℕ => 1 / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine hcomp.congr fun m => ?_
      dsimp only [Function.comp_apply]
      push_cast; ring
    simpa [r_seq] using tendsto_const_nhds.sub h0
  have hlhs_lim : Tendsto
      (fun m => ∫ ω, (if (t : ℝ≥0∞) < hitting1D B ω then
          (2 / Real.pi) * Real.arctan (2 * r_seq m * Real.cos (Real.pi / 2 * B t ω) / (1 - (r_seq m) ^ 2)) else 0) ∂P)
      atTop
      (𝓝 (∫ ω, (if (t : ℝ≥0∞) < hitting1D B ω then (1 : ℝ) else 0) ∂P)) := by
    refine tendsto_integral_filter_of_norm_le_const (Eventually.of_forall fun m => ?_)
      ⟨1, Eventually.of_forall fun m => ae_of_all _ fun ω => ?_⟩ ?_
    · have hm : Measurable (fun p : ℝ≥0∞ × ℝ =>
          if p.1 < 1 then
            (2 / Real.pi) * Real.arctan (2 * r_seq m * Real.cos (Real.pi / 2 * p.2) / (1 - (r_seq m) ^ 2)) else 0) :=
        Measurable.ite (measurableSet_lt measurable_fst measurable_const)
          (measurable_const.mul (Real.continuous_arctan.measurable.comp
            (((measurable_const.mul (Real.continuous_cos.measurable.comp
              (measurable_const.mul measurable_snd))).div measurable_const))))
          measurable_const
      refine (hm.comp_aemeasurable (hsup_aem.prodMk (hB.aemeasurable t))).aestronglyMeasurable.congr ?_
      filter_upwards [hiff_ae] with ω hω
      simp [hω]
    · split_ifs
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
        have hatan : |Real.arctan (2 * r_seq m * Real.cos (Real.pi / 2 * B t ω) / (1 - (r_seq m) ^ 2))| ≤ Real.pi / 2 :=
          le_of_lt (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩)
        calc 2 / Real.pi * |Real.arctan _| ≤ 2 / Real.pi * (Real.pi / 2) := by gcongr
          _ = 1 := by field_simp [Real.pi_ne_zero]
      · simp
    · filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero] with ω hcont h0
      by_cases hlt : (t : ℝ≥0∞) < hitting1D B ω
      · simp only [if_pos hlt]
        have hBt : |B t ω| < 1 := (hitting1D_gt_iff_forall_abs_lt hcont h0 t).mp hlt t ⟨zero_le, le_rfl⟩
        have hcos_pos : 0 < Real.cos (Real.pi / 2 * B t ω) := by
          apply Real.cos_pos_of_mem_Ioo
          have h1 := (abs_lt.mp hBt).1
          have h2 := (abs_lt.mp hBt).2
          constructor <;> nlinarith [Real.pi_pos]
        have harg_top : Tendsto (fun m => 2 * r_seq m * Real.cos (Real.pi / 2 * B t ω) / (1 - (r_seq m) ^ 2))
            atTop atTop := by
          have hnum : Tendsto (fun m => 2 * r_seq m * Real.cos (Real.pi / 2 * B t ω)) atTop
              (𝓝 (2 * 1 * Real.cos (Real.pi / 2 * B t ω))) :=
            ((continuous_const.mul continuous_id).mul continuous_const).continuousAt.tendsto.comp hr_tendsto
          have hden : Tendsto (fun m => 1 - (r_seq m) ^ 2) atTop (𝓝[>] 0) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, Eventually.of_forall fun m => ?_⟩
            · have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub (hr_tendsto.pow 2)
              simpa using hsub
            · show 0 < 1 - (r_seq m) ^ 2
              nlinarith [(hr_mem m).1, (hr_mem m).2]
          have hinv : Tendsto (fun m => (1 - (r_seq m) ^ 2)⁻¹) atTop atTop :=
            tendsto_inv_nhdsGT_zero.comp hden
          simpa only [div_eq_mul_inv] using Filter.Tendsto.pos_mul_atTop (by positivity) hnum hinv
        have hatan_lim : Tendsto
            (fun m => Real.arctan (2 * r_seq m * Real.cos (Real.pi / 2 * B t ω) / (1 - (r_seq m) ^ 2)))
            atTop (𝓝 (Real.pi / 2)) :=
          (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp harg_top
        have hmul := hatan_lim.const_mul (2 / Real.pi)
        rwa [show 2 / Real.pi * (Real.pi / 2) = 1 by field_simp [Real.pi_ne_zero]] at hmul
      · simp only [if_neg hlt]
        exact tendsto_const_nhds
  have hrhs_lim : Tendsto
      (fun m => (4 / Real.pi) * ∑' k : ℕ, (r_seq m) ^ (2 * k + 1) *
        ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) *
        Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * (t : ℝ)))
      atTop (𝓝 (S1 (t : ℝ))) := by
    unfold S1
    apply Tendsto.const_mul
    let g : ℕ → ℝ := fun k => (Real.exp (-(Real.pi ^ 2 / 8 * (t : ℝ)))) ^ k
    have hg_sum : Summable g :=
      summable_geometric_of_lt_one (by positivity) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
    refine tendsto_tsum_of_dominated_convergence hg_sum (fun k => ?_) (Eventually.of_forall fun m k => ?_)
    · have hpow : Tendsto (fun m => (r_seq m) ^ (2 * k + 1)) atTop (𝓝 1) := by
        simpa using hr_tendsto.pow (2 * k + 1)
      have h1 := (hpow.mul_const ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1))).mul_const
        (Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * (t : ℝ)))
      rwa [one_mul] at h1
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg (hr_mem m).1, abs_div,
        abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 1),
        abs_of_pos (Real.exp_pos _)]
      dsimp only [g]
      rw [← Real.exp_nat_mul]
      have h1 : (r_seq m) ^ (2 * k + 1) ≤ 1 := pow_le_one₀ (hr_mem m).1 (le_of_lt (hr_mem m).2)
      have h2 : 1 / (2 * (k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have h3 : Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * (t : ℝ)) ≤
          Real.exp ((k : ℝ) * -(Real.pi ^ 2 / 8 * (t : ℝ))) := by
        apply Real.exp_le_exp.mpr
        have hpi : 0 < Real.pi ^ 2 / 8 * (t : ℝ) := by positivity
        have hk : (k : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
        nlinarith
      calc (r_seq m) ^ (2 * k + 1) * (1 / (2 * (k : ℝ) + 1)) *
            Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * (t : ℝ))
          ≤ 1 * 1 * Real.exp ((k : ℝ) * -(Real.pi ^ 2 / 8 * (t : ℝ))) := by gcongr
        _ = Real.exp ((k : ℝ) * -(Real.pi ^ 2 / 8 * (t : ℝ))) := by ring
  have heq_lim : ∫ ω, (if (t : ℝ≥0∞) < hitting1D B ω then (1 : ℝ) else 0) ∂P = S1 (t : ℝ) :=
    tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun m => (hr_eq (r_seq m) (hr_mem m).1 (hr_mem m).2).symm)
  have hint_prob : ∫ ω, (if (t : ℝ≥0∞) < hitting1D B ω then (1 : ℝ) else 0) ∂P =
      (P {ω | (t : ℝ≥0∞) < hitting1D B ω}).toReal := by
    let g := hsup_aem.mk (supB B t)
    have hcongr : (fun ω => if (t : ℝ≥0∞) < hitting1D B ω then (1 : ℝ) else 0) =ᵐ[P]
        Set.indicator {ω | g ω < 1} (1 : Ω → ℝ) := by
      filter_upwards [hiff_ae, hsup_aem.ae_eq_mk] with ω hω hmk
      simp [Set.indicator, hω, hmk, g]
    have hset_g : {ω | (t : ℝ≥0∞) < hitting1D B ω} =ᵐ[P] {ω | g ω < 1} := by
      filter_upwards [hiff_ae, hsup_aem.ae_eq_mk] with ω hω hmk
      change ((t : ℝ≥0∞) < hitting1D B ω) = (g ω < 1)
      dsimp only [g]
      rw [← hmk]
      exact propext hω
    have hg_meas : MeasurableSet {ω | g ω < 1} := hsup_aem.measurable_mk measurableSet_Iio
    rw [integral_congr_ae hcongr, integral_indicator_one hg_meas, measureReal_def, measure_congr hset_g]
  linarith

lemma hitting1D_aemeasurable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    AEMeasurable (hitting1D B) P := by
  -- Define a measurable version via countable supremum over rational thresholds
  let f : Ω → ℝ≥0∞ := fun ω =>
    ⨆ q : {q : ℚ // 0 < q}, if supB B (Real.toNNReal (q.1 : ℝ)) ω < 1 then ((Real.toNNReal (q.1 : ℝ) : ℝ≥0) : ℝ≥0∞) else 0
  have hf_aem : AEMeasurable f P := by
    refine AEMeasurable.iSup fun q => ?_
    have hm : Measurable (fun x : ℝ≥0∞ => if x < 1 then ((Real.toNNReal (q.1 : ℝ) : ℝ≥0) : ℝ≥0∞) else 0) :=
      Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const
    exact hm.comp_aemeasurable (aemeasurable_supB hB.toIsPreBrownianReal _)
  refine hf_aem.congr ?_
  filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero] with ω hcont h0
  apply le_antisymm
  · refine iSup_le fun q => ?_
    split_ifs with hlt
    · have hqpos : (0 : ℝ≥0) < Real.toNNReal (q.1 : ℝ) := by
        rw [← NNReal.coe_pos, Real.coe_toNNReal _ (by exact_mod_cast le_of_lt q.2)]
        exact_mod_cast q.2
      have hgt : ((Real.toNNReal (q.1 : ℝ) : ℝ≥0) : ℝ≥0∞) < hitting1D B ω := by
        rw [hitting1D_gt_iff_forall_abs_lt hcont h0, ← supB_lt_iff_forall_abs_lt hcont _ hqpos one_pos,
          ENNReal.ofReal_one]
        exact hlt
      exact le_of_lt hgt
    · exact zero_le
  · refine le_of_forall_lt fun r hr => ?_
    obtain ⟨q, hq1, hq2⟩ : ∃ q : ℚ, 0 < q ∧ r < ((Real.toNNReal (q : ℝ) : ℝ≥0) : ℝ≥0∞) ∧
        ((Real.toNNReal (q : ℝ) : ℝ≥0) : ℝ≥0∞) < hitting1D B ω := by
      have hr_ne_top : r ≠ ⊤ := ne_top_of_lt hr
      have hlt_real : r.toReal < (min (hitting1D B ω) (r + 1)).toReal := by
        refine ENNReal.toReal_strict_mono ?_ (lt_min hr (ENNReal.lt_add_right hr_ne_top one_ne_zero))
        exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hr_ne_top, ENNReal.one_ne_top⟩) (min_le_right _ _)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt_real
      have hqpos : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt ENNReal.toReal_nonneg hq1
      refine ⟨q, by exact_mod_cast hqpos, ?_, ?_⟩
      · rw [← ENNReal.ofReal_toReal hr_ne_top, ← ENNReal.ofReal_coe_nnreal,
          Real.coe_toNNReal _ (le_of_lt hqpos)]
        exact (ENNReal.ofReal_lt_ofReal_iff hqpos).mpr hq1
      · have hmin_ne_top : min (hitting1D B ω) (r + 1) ≠ ⊤ :=
          ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hr_ne_top, ENNReal.one_ne_top⟩) (min_le_right _ _)
        have hq_lt_min : ((Real.toNNReal (q : ℝ) : ℝ≥0) : ℝ≥0∞) < min (hitting1D B ω) (r + 1) := by
          rw [← ENNReal.ofReal_toReal hmin_ne_top, ← ENNReal.ofReal_coe_nnreal,
            Real.coe_toNNReal _ (le_of_lt hqpos)]
          exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hqpos hq2)).mpr hq2
        exact lt_of_lt_of_le hq_lt_min (min_le_left _ _)
    have hqpos_nn : (0 : ℝ≥0) < Real.toNNReal (q : ℝ) := by
      rw [← NNReal.coe_pos, Real.coe_toNNReal _ (by exact_mod_cast le_of_lt hq1)]
      exact_mod_cast hq1
    have hsup_lt : supB B (Real.toNNReal (q : ℝ)) ω < 1 := by
      rw [← ENNReal.ofReal_one, supB_lt_iff_forall_abs_lt hcont _ hqpos_nn one_pos,
        ← hitting1D_gt_iff_forall_abs_lt hcont h0]
      exact hq2.2
    refine lt_of_lt_of_le hq2.1 ?_
    have hle := le_iSup (fun q' : {q : ℚ // 0 < q} =>
      if supB B (Real.toNNReal (q'.1 : ℝ)) ω < 1 then ((Real.toNNReal (q'.1 : ℝ) : ℝ≥0) : ℝ≥0∞) else 0) ⟨q, hq1⟩
    simpa only [if_pos hsup_lt] using hle

lemma hitting1D_ae_ne_top {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, hitting1D B ω ≠ ⊤ := by
  rw [ae_iff]
  have hsub : ∀ n : ℕ, {ω | ¬ hitting1D B ω ≠ ⊤} ⊆ {ω | (((n + 1 : ℕ) : ℝ≥0) : ℝ≥0∞) < hitting1D B ω} := by
    intro n ω hω
    simp only [mem_ofPred_eq, not_not] at hω ⊢
    rw [hω]
    exact ENNReal.coe_lt_top
  have hle : ∀ n : ℕ, (P {ω | ¬ hitting1D B ω ≠ ⊤}).toReal ≤ S1 ((n + 1 : ℕ) : ℝ) := by
    intro n
    have h1 : P {ω | ¬ hitting1D B ω ≠ ⊤} ≤ P {ω | (((n + 1 : ℕ) : ℝ≥0) : ℝ≥0∞) < hitting1D B ω} :=
      measure_mono (hsub n)
    have h2 := ENNReal.toReal_mono (measure_ne_top P _) h1
    have hS := prob_hitting1D_gt_eq_S1 hB (n + 1 : ℕ) (Nat.cast_pos.mpr (Nat.succ_pos n))
    simpa only [NNReal.coe_natCast] using le_trans h2 (le_of_eq hS)
  have hS1_zero : Tendsto (fun n : ℕ => S1 ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hbound : ∀ n : ℕ, |S1 ((n + 1 : ℕ) : ℝ)| ≤
        (4 / Real.pi) * (Real.exp (-(Real.pi ^ 2 / 8 * ((n + 1 : ℕ) : ℝ))) /
          (1 - Real.exp (-(Real.pi ^ 2 / 8)))) := by
      intro n
      unfold S1
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / Real.pi)]
      gcongr
      have hgeom : Summable (fun k : ℕ =>
          Real.exp (-(Real.pi ^ 2 / 8 * ((n + 1 : ℕ) : ℝ))) * (Real.exp (-(Real.pi ^ 2 / 8))) ^ k) :=
        (summable_geometric_of_lt_one (by positivity)
          (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))).mul_left _
      have hle_k : ∀ k : ℕ,
          ‖((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) *
            Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * ((n + 1 : ℕ) : ℝ))‖ ≤
          Real.exp (-(Real.pi ^ 2 / 8 * ((n + 1 : ℕ) : ℝ))) * (Real.exp (-(Real.pi ^ 2 / 8))) ^ k := by
        intro k
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 1), abs_of_pos (Real.exp_pos _),
          ← Real.exp_nat_mul, ← Real.exp_add]
        have h1 : 1 / (2 * (k : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
        have h2 : Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * ((n + 1 : ℕ) : ℝ)) ≤
            Real.exp (-(Real.pi ^ 2 / 8 * ((n + 1 : ℕ) : ℝ)) + (k : ℝ) * -(Real.pi ^ 2 / 8)) := by
          apply Real.exp_le_exp.mpr
          have hpi : 0 < Real.pi ^ 2 / 8 := by positivity
          have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have hk_sq : (1 : ℝ) + (k : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 2 := by nlinarith
          have hk_mul : (1 + (k : ℝ)) * ((n + 1 : ℕ) : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 2 * ((n + 1 : ℕ) : ℝ) := by
            nlinarith
          have hk1 : ((n + 1 : ℕ) : ℝ) + (k : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 2 * ((n + 1 : ℕ) : ℝ) := by
            nlinarith
          nlinarith [hpi, hk1]
        calc 1 / (2 * (k : ℝ) + 1) * Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * ((n + 1 : ℕ) : ℝ))
            ≤ 1 * Real.exp (-(Real.pi ^ 2 / 8 * ((n + 1 : ℕ) : ℝ)) + (k : ℝ) * -(Real.pi ^ 2 / 8)) := by gcongr
          _ = Real.exp (-(Real.pi ^ 2 / 8 * ((n + 1 : ℕ) : ℝ)) + (k : ℝ) * -(Real.pi ^ 2 / 8)) := one_mul _
      have htsum := norm_tsum_le_tsum_norm (Summable.of_norm_bounded hgeom hle_k).norm
      have hle_sum : ∑' k : ℕ, ‖((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) *
            Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * ((n + 1 : ℕ) : ℝ))‖ ≤
          ∑' k : ℕ, Real.exp (-(Real.pi ^ 2 / 8 * ((n + 1 : ℕ) : ℝ))) * (Real.exp (-(Real.pi ^ 2 / 8))) ^ k :=
        (Summable.of_norm_bounded hgeom hle_k).norm.tsum_le_tsum hle_k hgeom
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity)
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))), ← div_eq_mul_inv] at hle_sum
      exact le_trans (by simpa [Real.norm_eq_abs] using htsum) hle_sum
    refine squeeze_zero_norm hbound ?_
    have hexp_lim : Tendsto (fun n : ℕ => Real.exp (-(Real.pi ^ 2 / 8 * ((n + 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      refine tendsto_neg_atTop_atBot.comp ?_
      have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      exact Filter.Tendsto.const_mul_atTop (by positivity) h1
    simpa using (hexp_lim.div_const _).const_mul (4 / Real.pi)
  have hzero_real : (P {ω | ¬ hitting1D B ω ≠ ⊤}).toReal ≤ 0 :=
    ge_of_tendsto hS1_zero (Eventually.of_forall hle)
  have heq0 : (P {ω | ¬ hitting1D B ω ≠ ⊤}).toReal = 0 := le_antisymm hzero_real ENNReal.toReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff _).mp heq0 |>.resolve_right (measure_ne_top P _)

lemma lintegral_hitting1D_eq_one {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∫⁻ ω, hitting1D B ω ∂P = 1 := by
  have hae : hitting1D B =ᵐ[P] fun ω => ENNReal.ofReal (hitting1D B ω).toReal := by
    filter_upwards [hitting1D_ae_ne_top hB] with ω hω
    exact (ENNReal.ofReal_toReal hω).symm
  rw [lintegral_congr_ae hae]
  have hf_nn : 0 ≤ᵐ[P] fun ω => (hitting1D B ω).toReal := ae_of_all _ fun _ => ENNReal.toReal_nonneg
  have hf_aem : AEMeasurable (fun ω => (hitting1D B ω).toReal) P :=
    ENNReal.measurable_toReal.comp_aemeasurable (hitting1D_aemeasurable hB)
  rw [lintegral_eq_lintegral_meas_lt P hf_nn hf_aem]
  have hcongr : ∀ t ∈ Ioi (0 : ℝ),
      P {ω | t < (hitting1D B ω).toReal} = ENNReal.ofReal (S1 t) := by
    intro t ht
    have ht_pos : (0 : ℝ≥0) < Real.toNNReal t := by
      rw [← NNReal.coe_pos, Real.coe_toNNReal t (le_of_lt ht)]
      exact ht
    have hset : {ω | t < (hitting1D B ω).toReal} =ᵐ[P]
        {ω | ((Real.toNNReal t : ℝ≥0) : ℝ≥0∞) < hitting1D B ω} := by
      filter_upwards [hitting1D_ae_ne_top hB] with ω hω
      change (t < (hitting1D B ω).toReal) = (((Real.toNNReal t : ℝ≥0) : ℝ≥0∞) < hitting1D B ω)
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal t (le_of_lt ht),
        ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt ht) hω]
    rw [measure_congr hset, ← ENNReal.ofReal_toReal (measure_ne_top P _),
      prob_hitting1D_gt_eq_S1 hB (Real.toNNReal t) ht_pos, Real.coe_toNNReal t (le_of_lt ht)]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
  have hS1_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ S1 t := by
    intro t ht
    have ht_pos : (0 : ℝ≥0) < Real.toNNReal t := by
      rw [← NNReal.coe_pos, Real.coe_toNNReal t (le_of_lt ht)]
      exact ht
    rw [← Real.coe_toNNReal t (le_of_lt ht), ← prob_hitting1D_gt_eq_S1 hB (Real.toNNReal t) ht_pos]
    exact ENNReal.toReal_nonneg
  have hS1_int : IntegrableOn S1 (Ioi 0) volume :=
    integrable_of_integral_eq_one integral_S1_eq_one
  rw [← ofReal_integral_eq_lintegral_ofReal hS1_int (ae_restrict_of_forall_mem measurableSet_Ioi hS1_nn),
    integral_S1_eq_one, ENNReal.ofReal_one]

/-! ### Section 3: Correlated 2D Square Exit Bounds and Exact Formulas -/

lemma indepFun_prod_right_of_indepFun {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → α} {B : Ω → β} {C : Ω → γ}
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P)
    (hAB : IndepFun A B P) (hABC : IndepFun (fun ω => (A ω, B ω)) C P) :
    IndepFun A (fun ω => (B ω, C ω)) P := by
  have hBC : IndepFun B C P := by
    simpa only [Function.comp_def, id_eq] using hABC.comp measurable_snd measurable_id
  rw [indepFun_iff_map_prod_eq_prod_map_map hA (hB.prodMk hC)]
  have h1 : P.map (fun ω => ((A ω, B ω), C ω)) = (P.map (fun ω => (A ω, B ω))).prod (P.map C) :=
    (indepFun_iff_map_prod_eq_prod_map_map (hA.prodMk hB) hC).mp hABC
  have h2 : P.map (fun ω => (A ω, B ω)) = (P.map A).prod (P.map B) :=
    (indepFun_iff_map_prod_eq_prod_map_map hA hB).mp hAB
  have h3 : P.map (fun ω => (B ω, C ω)) = (P.map B).prod (P.map C) :=
    (indepFun_iff_map_prod_eq_prod_map_map hB hC).mp hBC
  have : IsProbabilityMeasure (P.map A) := Measure.isProbabilityMeasure_map hA
  have : IsProbabilityMeasure (P.map B) := Measure.isProbabilityMeasure_map hB
  have : IsProbabilityMeasure (P.map C) := Measure.isProbabilityMeasure_map hC
  have h4 : P.map (fun ω => (A ω, (B ω, C ω))) =
      (P.map (fun ω => ((A ω, B ω), C ω))).map (MeasurableEquiv.prodAssoc : (α × β) × γ → α × (β × γ)) := by
    rw [AEMeasurable.map_map_of_aemeasurable (MeasurableEquiv.prodAssoc.measurable.aemeasurable)
      ((hA.prodMk hB).prodMk hC)]
    rfl
  rw [h4, h1, h2, h3, Measure.prodAssoc_prod]

lemma hitting_le_hitting1D {Ω : Type} (X Z : ℝ≥0 → Ω → ℝ) (ρ : ℝ) (ω : Ω) :
    hitting X Z ρ ω ≤ hitting1D X ω := by
  unfold hitting hitting1D
  apply sInf_le_sInf
  rintro r ⟨t, ht, rfl, hx⟩
  exact ⟨t, ht, rfl, Or.inl hx⟩

lemma hitting_eq_hitting1D_of_abs_eq_one {Ω : Type} (X Z : ℝ≥0 → Ω → ℝ) {ρ : ℝ}
    (hρ : |ρ| = 1) (ω : Ω) :
    hitting X Z ρ ω = hitting1D X ω := by
  unfold hitting hitting1D
  congr 1
  ext r
  simp only [mem_ofPred_eq]
  have hsq : ρ ^ 2 = 1 := by rw [← sq_abs, hρ, one_pow]
  have hsqrt : Real.sqrt (1 - ρ ^ 2) = 0 := by rw [hsq, sub_self, Real.sqrt_zero]
  simp only [hsqrt, zero_mul, add_zero, abs_mul, hρ, one_mul, or_self]

lemma hitting_zero_eq_min {Ω : Type} (X Z : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    hitting X Z 0 ω = min (hitting1D X ω) (hitting1D Z ω) := by
  unfold hitting hitting1D
  have hset : {r : ℝ≥0∞ | ∃ t : ℝ≥0, 0 < t ∧ r = (t : ℝ≥0∞) ∧
      (|X t ω| = 1 ∨ |0 * X t ω + Real.sqrt (1 - 0 ^ 2) * Z t ω| = 1)} =
      {r : ℝ≥0∞ | ∃ t : ℝ≥0, 0 < t ∧ r = (t : ℝ≥0∞) ∧ |X t ω| = 1} ∪
      {r : ℝ≥0∞ | ∃ t : ℝ≥0, 0 < t ∧ r = (t : ℝ≥0∞) ∧ |Z t ω| = 1} := by
    ext r
    simp only [mem_ofPred_eq, mem_union, zero_mul, zero_add, sq, mul_zero, sub_zero, Real.sqrt_one, one_mul]
    constructor
    · rintro ⟨t, ht, rfl, hx | hz⟩
      · exact Or.inl ⟨t, ht, rfl, hx⟩
      · exact Or.inr ⟨t, ht, rfl, hz⟩
    · rintro (⟨t, ht, rfl, hx⟩ | ⟨t, ht, rfl, hz⟩)
      · exact ⟨t, ht, rfl, Or.inl hx⟩
      · exact ⟨t, ht, rfl, Or.inr hz⟩
  rw [hset, sInf_union]

lemma lintegral_hitting_zero_toReal {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hZ : IsBrownianReal Z P)
    (hXZ : IndepFun (fun ω t => X t ω) (fun ω t => Z t ω) P) :
    (∫⁻ ω, hitting X Z 0 ω ∂P).toReal = independentMean := by
  have hmin : hitting X Z 0 = fun ω => min (hitting1D X ω) (hitting1D Z ω) :=
    funext (hitting_zero_eq_min X Z)
  rw [hmin]
  have hae_fin : ∀ᵐ ω ∂P, min (hitting1D X ω) (hitting1D Z ω) ≠ ⊤ := by
    filter_upwards [hitting1D_ae_ne_top hX] with ω hω
    exact ne_top_of_le_ne_top hω (min_le_left _ _)
  have hae_eq : (fun ω => min (hitting1D X ω) (hitting1D Z ω)) =ᵐ[P]
      fun ω => ENNReal.ofReal (min (hitting1D X ω) (hitting1D Z ω)).toReal := by
    filter_upwards [hae_fin] with ω hω
    exact (ENNReal.ofReal_toReal hω).symm
  rw [lintegral_congr_ae hae_eq]
  have haem_min : AEMeasurable (fun ω => min (hitting1D X ω) (hitting1D Z ω)) P :=
    (hitting1D_aemeasurable hX).min (hitting1D_aemeasurable hZ)
  have hf_nn : 0 ≤ᵐ[P] fun ω => (min (hitting1D X ω) (hitting1D Z ω)).toReal :=
    ae_of_all _ fun _ => ENNReal.toReal_nonneg
  have hf_aem : AEMeasurable (fun ω => (min (hitting1D X ω) (hitting1D Z ω)).toReal) P :=
    ENNReal.measurable_toReal.comp_aemeasurable haem_min
  rw [lintegral_eq_lintegral_meas_lt P hf_nn hf_aem]
  have hcongr : ∀ t ∈ Ioi (0 : ℝ),
      P {ω | t < (min (hitting1D X ω) (hitting1D Z ω)).toReal} = ENNReal.ofReal (S1 t * S1 t) := by
    intro t ht
    let tnn : ℝ≥0 := Real.toNNReal t
    have ht_pos : 0 < tnn := by
      rw [← NNReal.coe_pos, Real.coe_toNNReal t (le_of_lt ht)]
      exact ht
    have ht_coe : (tnn : ℝ) = t := Real.coe_toNNReal t (le_of_lt ht)
    let SX : Set Ω := {ω | supB X tnn ω < 1}
    let SZ : Set Ω := {ω | supB Z tnn ω < 1}
    have hset1 : {ω | t < (min (hitting1D X ω) (hitting1D Z ω)).toReal} =ᵐ[P] Set.inter SX SZ := by
      filter_upwards [hae_fin, hX.cont, hX.eval_zero_ae_eq_zero, hZ.cont, hZ.eval_zero_ae_eq_zero] with
        ω hfin hXc hX0 hZc hZ0
      change (t < (min (hitting1D X ω) (hitting1D Z ω)).toReal) = (supB X tnn ω < 1 ∧ supB Z tnn ω < 1)
      rw [← ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt ht) hfin, ← ht_coe, ENNReal.ofReal_coe_nnreal,
        lt_min_iff, hitting1D_gt_iff_forall_abs_lt hXc hX0 tnn, hitting1D_gt_iff_forall_abs_lt hZc hZ0 tnn,
        ← ENNReal.ofReal_one, ← supB_lt_iff_forall_abs_lt hXc tnn ht_pos one_pos,
        ← supB_lt_iff_forall_abs_lt hZc tnn ht_pos one_pos]
    have hind_sup : IndepFun (supB X tnn) (supB Z tnn) P :=
      hXZ.comp (measurable_supBFn tnn) (measurable_supBFn tnn)
    have hmul := hind_sup.measure_inter_preimage_eq_mul {x : ℝ≥0∞ | x < 1} {x : ℝ≥0∞ | x < 1}
      measurableSet_Iio measurableSet_Iio
    have hXset : {ω | (tnn : ℝ≥0∞) < hitting1D X ω} =ᵐ[P] {ω | supB X tnn ω < 1} := by
      filter_upwards [hX.cont, hX.eval_zero_ae_eq_zero] with ω hXc hX0
      change ((tnn : ℝ≥0∞) < hitting1D X ω) = (supB X tnn ω < 1)
      rw [hitting1D_gt_iff_forall_abs_lt hXc hX0 tnn, ← ENNReal.ofReal_one,
        supB_lt_iff_forall_abs_lt hXc tnn ht_pos one_pos]
    have hZset : {ω | (tnn : ℝ≥0∞) < hitting1D Z ω} =ᵐ[P] {ω | supB Z tnn ω < 1} := by
      filter_upwards [hZ.cont, hZ.eval_zero_ae_eq_zero] with ω hZc hZ0
      change ((tnn : ℝ≥0∞) < hitting1D Z ω) = (supB Z tnn ω < 1)
      rw [hitting1D_gt_iff_forall_abs_lt hZc hZ0 tnn, ← ENNReal.ofReal_one,
        supB_lt_iff_forall_abs_lt hZc tnn ht_pos one_pos]
    rw [measure_congr hset1]
    change P (supB X tnn ⁻¹' {x | x < 1} ∩ supB Z tnn ⁻¹' {x | x < 1}) = ENNReal.ofReal (S1 t * S1 t)
    rw [hmul]
    have hPX : P (supB X tnn ⁻¹' {x | x < 1}) = ENNReal.ofReal (S1 t) := by
      change P {ω | supB X tnn ω < 1} = ENNReal.ofReal (S1 t)
      rw [← measure_congr hXset, ← ENNReal.ofReal_toReal (measure_ne_top P _),
        prob_hitting1D_gt_eq_S1 hX tnn ht_pos, ht_coe]
    have hPZ : P (supB Z tnn ⁻¹' {x | x < 1}) = ENNReal.ofReal (S1 t) := by
      change P {ω | supB Z tnn ω < 1} = ENNReal.ofReal (S1 t)
      rw [← measure_congr hZset, ← ENNReal.ofReal_toReal (measure_ne_top P _),
        prob_hitting1D_gt_eq_S1 hZ tnn ht_pos, ht_coe]
    have hS1_nn : 0 ≤ S1 t := by
      rw [← ht_coe, ← prob_hitting1D_gt_eq_S1 hX tnn ht_pos]
      exact ENNReal.toReal_nonneg
    rw [hPX, hPZ, ← ENNReal.ofReal_mul hS1_nn]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
  have hS1_sq_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ S1 t * S1 t := fun t _ => mul_self_nonneg (S1 t)
  have hS1_sq_int : IntegrableOn (fun t => S1 t * S1 t) (Ioi 0) volume := by
    have hS1_int : IntegrableOn S1 (Ioi 0) volume := integrable_of_integral_eq_one integral_S1_eq_one
    have hS1_le : ∀ t ∈ Ioi (0 : ℝ), ‖S1 t‖ ≤ 1 := by
      intro t ht
      let tnn : ℝ≥0 := Real.toNNReal t
      have ht_pos : 0 < tnn := by
        rw [← NNReal.coe_pos, Real.coe_toNNReal t (le_of_lt ht)]; exact ht
      have hS := prob_hitting1D_gt_eq_S1 hX tnn ht_pos
      rw [Real.coe_toNNReal t (le_of_lt ht)] at hS
      rw [← hS, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      have hle1 : P {ω | (tnn : ℝ≥0∞) < hitting1D X ω} ≤ 1 := by
        simpa only [measure_univ] using measure_mono (μ := P) (Set.subset_univ {ω | (tnn : ℝ≥0∞) < hitting1D X ω})
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle1)
    refine hS1_int.mono' (hS1_int.aestronglyMeasurable.mul hS1_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hS1_nn : 0 ≤ S1 t := by
      let tnn : ℝ≥0 := Real.toNNReal t
      have ht_pos : 0 < tnn := by
        rw [← NNReal.coe_pos, Real.coe_toNNReal t (le_of_lt ht)]; exact ht
      rw [← Real.coe_toNNReal t (le_of_lt ht), ← prob_hitting1D_gt_eq_S1 hX tnn ht_pos]
      exact ENNReal.toReal_nonneg
    calc ‖S1 t * S1 t‖ = ‖S1 t‖ * ‖S1 t‖ := norm_mul _ _
      _ ≤ 1 * ‖S1 t‖ := by gcongr; exact hS1_le t ht
      _ = S1 t := by rw [one_mul, Real.norm_eq_abs, abs_of_nonneg hS1_nn]
  rw [← ofReal_integral_eq_lintegral_ofReal hS1_sq_int
      (ae_restrict_of_forall_mem measurableSet_Ioi hS1_sq_nn),
    integral_S1_sq_eq_independentMean, ENNReal.toReal_ofReal]
  rw [← integral_S1_sq_eq_independentMean]
  exact setIntegral_nonneg measurableSet_Ioi hS1_sq_nn

lemma quad_step_algebra (ind x0 dx z0 dz ρ s g h : ℝ) (hs2 : ρ ^ 2 + s ^ 2 = 1) :
    ind * (((x0 + dx) ^ 2 + (ρ * (x0 + dx) + s * (z0 + dz)) ^ 2 - 2 * (g + h)) -
      (x0 ^ 2 + (ρ * x0 + s * z0) ^ 2 - 2 * g)) =
    ((ind * (2 * x0 + 2 * ρ * (ρ * x0 + s * z0))) * dx +
     (ind * (2 * s * (ρ * x0 + s * z0))) * dz) +
    (((1 + ρ ^ 2) * ind * (dx ^ 2 - h) + s ^ 2 * ind * (dz ^ 2 - h)) +
     (2 * ρ * s * ind * dz) * dx) := by
  linear_combination ind * h * hs2

lemma integral_quad_martingale_discStop {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : ℝ≥0 → Ω → ℝ}
    (hX : IsPreBrownianReal X P) (hZ : IsPreBrownianReal Z P)
    (hXZ : IndepFun (fun ω t => X t ω) (fun ω t => Z t ω) P)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ≥0) (N : ℕ) (hN : 0 < N) (c : ℝ) (k : ℕ) (hk : k ≤ N) :
    let Y : ℝ≥0 → Ω → ℝ := fun t ω => ρ * X t ω + Real.sqrt (1 - ρ ^ 2) * Z t ω
    let grid : ℕ → ℝ≥0 := fun j => (j : ℝ≥0) * M / (N : ℝ≥0)
    let hit : ℕ → Ω → Prop := fun j ω => c ≤ |X (grid j) ω| ∨ c ≤ |Y (grid j) ω|
    let Q : ℕ → Ω → ℝ := fun j ω => X (grid j) ω ^ 2 + Y (grid j) ω ^ 2 - 2 * (grid j : ℝ)
    ∫ ω, Q (discStop hit k ω) ω ∂P = 0 := by
  classical
  intro Y grid hit Q
  let s : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hρ2 : ρ ^ 2 ≤ 1 := by
    have := sq_le_sq.mpr (show |ρ| ≤ |(1 : ℝ)| by simpa using hρ)
    simpa using this
  have hs2 : ρ ^ 2 + s ^ 2 = 1 := by
    dsimp only [s]
    rw [Real.sq_sqrt (by linarith)]
    ring
  have hgrid_mono : Monotone grid := by
    intro a b hab; dsimp only [grid]; gcongr
  have hX_mem2 : ∀ t, MemLp (X t) 2 P := fun t => (hX.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hZ_mem2 : ∀ t, MemLp (Z t) 2 P := fun t => (hZ.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hY_mem2 : ∀ t, MemLp (Y t) 2 P := fun t =>
    ((hX_mem2 t).const_mul ρ).add ((hZ_mem2 t).const_mul s)
  have hQ_int : ∀ j, Integrable (Q j) P := by
    intro j
    have h1 : Integrable (fun ω => X (grid j) ω ^ 2) P :=
      ((hX_mem2 (grid j)).integrable_mul (hX_mem2 (grid j))).congr (ae_of_all _ fun ω => (sq _).symm)
    have h2 : Integrable (fun ω => Y (grid j) ω ^ 2) P :=
      ((hY_mem2 (grid j)).integrable_mul (hY_mem2 (grid j))).congr (ae_of_all _ fun ω => (sq _).symm)
    exact (h1.add h2).sub (integrable_const _)
  have hind_fn : ∀ (m : ℕ), ∃ (psi : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) → ℝ), Measurable psi ∧
      ∀ ω, psi (fun j => X (grid j.1) ω, fun j => Z (grid j.1) ω) =
        if ∀ j ≤ m, ¬ hit j ω then (1 : ℝ) else 0 := by
    intro m
    let psi : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) → ℝ := fun p => ∏ j : Fin (m + 1),
        (Set.indicator {q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) | |q.1 j| < c} (fun _ => (1 : ℝ)) p) *
        (Set.indicator {q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) | |ρ * q.1 j + s * q.2 j| < c} (fun _ => (1 : ℝ)) p)
    refine ⟨psi, ?_, ?_⟩
    · refine Finset.measurable_prod Finset.univ fun j _ => ?_
      have hs1 : MeasurableSet {q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) | |q.1 j| < c} :=
        measurableSet_lt ((measurable_pi_apply j).comp measurable_fst).abs measurable_const
      have hs2 : MeasurableSet {q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) | |ρ * q.1 j + s * q.2 j| < c} :=
        measurableSet_lt ((measurable_const.mul ((measurable_pi_apply j).comp measurable_fst)).add
          (measurable_const.mul ((measurable_pi_apply j).comp measurable_snd))).abs measurable_const
      exact (measurable_const.indicator hs1).mul (measurable_const.indicator hs2)
    · intro ω
      by_cases h : ∀ j ≤ m, ¬ hit j ω
      · rw [if_pos h]
        refine Finset.prod_eq_one fun j _ => ?_
        have hj := h j.1 (Nat.le_of_lt_succ j.2)
        simp only [hit, not_or, not_le] at hj
        simp [Set.indicator, hj.1, hj.2, Y, s]
      · rw [if_neg h]
        push Not at h
        obtain ⟨j, hjm, hjhit⟩ := h
        refine Finset.prod_eq_zero (i := ⟨j, Nat.lt_succ_of_le hjm⟩) (Finset.mem_univ _) ?_
        rcases hjhit with hx | hy
        · have hx' : ¬ |X (grid j) ω| < c := not_lt.mpr hx
          simp [Set.indicator, hx']
        · have hy' : ¬ |ρ * X (grid j) ω + s * Z (grid j) ω| < c := not_lt.mpr hy
          simp [Set.indicator, hy']
  have hXZ_fin_aem : ∀ (m : ℕ),
      AEMeasurable (fun ω => (fun j : Fin (m + 1) => X (grid j.1) ω, fun j : Fin (m + 1) => Z (grid j.1) ω)) P := by
    intro m
    have h1 : AEMeasurable (fun ω (j : Fin (m + 1)) => X (grid j.1) ω) P :=
      aemeasurable_pi_lambda (fun ω (j : Fin (m + 1)) => X (grid j.1) ω) fun j => hX.aemeasurable (grid j.1)
    have h2 : AEMeasurable (fun ω (j : Fin (m + 1)) => Z (grid j.1) ω) P :=
      aemeasurable_pi_lambda (fun ω (j : Fin (m + 1)) => Z (grid j.1) ω) fun j => hZ.aemeasurable (grid j.1)
    exact h1.prodMk h2
  have hind_aem : ∀ (m : ℕ),
      AEMeasurable (fun ω => if ∀ j ≤ m, ¬ hit j ω then (1 : ℝ) else 0) P := by
    intro m
    obtain ⟨psi, hpsim, hpsieq⟩ := hind_fn m
    exact (hpsim.comp_aemeasurable (hXZ_fin_aem m)).congr (ae_of_all _ hpsieq)
  have hQ_stop_int : ∀ m, Integrable (fun ω => Q (discStop hit m ω) ω) P := by
    intro m
    induction m with
    | zero => simpa [discStop] using hQ_int 0
    | succ j ih =>
      simp_rw [discStop_succ_apply hit Q j]
      have hprod : Integrable (fun ω => (if ∀ i ≤ j, ¬ hit i ω then (1 : ℝ) else 0) * (Q (j + 1) ω - Q j ω)) P := by
        refine ((hQ_int (j + 1)).sub (hQ_int j)).mono
          ((hind_aem j).aestronglyMeasurable.mul
            ((hQ_int (j + 1)).aestronglyMeasurable.sub (hQ_int j).aestronglyMeasurable))
          (ae_of_all _ fun ω => ?_)
        rw [norm_mul]
        have h1 : ‖if ∀ i ≤ j, ¬ hit i ω then (1 : ℝ) else 0‖ ≤ 1 := by
          split_ifs <;> simp
        exact mul_le_of_le_one_left (norm_nonneg _) h1
      exact ih.add hprod
  induction k with
  | zero =>
    have h0 : (fun ω => Q (discStop hit 0 ω) ω) =ᵐ[P] fun _ => (0 : ℝ) := by
      filter_upwards [hX.eval_zero_ae_eq_zero, hZ.eval_zero_ae_eq_zero] with ω hX0 hZ0
      simp [discStop, Q, Y, grid, hX0, hZ0]
    rw [integral_congr_ae h0, integral_zero]
  | succ k ih =>
    have hstep := fun ω => discStop_succ_apply hit Q k ω
    simp_rw [hstep]
    let ind : Ω → ℝ := fun ω => if ∀ j ≤ k, ¬ hit j ω then 1 else 0
    have hprod_int : Integrable (fun ω => ind ω * (Q (k + 1) ω - Q k ω)) P := by
      refine ((hQ_int (k + 1)).sub (hQ_int k)).mono
        ((hind_aem k).aestronglyMeasurable.mul
          ((hQ_int (k + 1)).aestronglyMeasurable.sub (hQ_int k).aestronglyMeasurable))
        (ae_of_all _ fun ω => ?_)
      rw [norm_mul]
      have h1 : ‖ind ω‖ ≤ 1 := by dsimp only [ind]; split_ifs <;> simp
      exact mul_le_of_le_one_left (norm_nonneg _) h1
    rw [integral_add (hQ_stop_int k) hprod_int, ih (Nat.le_of_succ_le hk), zero_add]
    let hstep_t : ℝ≥0 := M / (N : ℝ≥0)
    have hgrid_succ : grid (k + 1) = grid k + hstep_t := by
      dsimp only [grid, hstep_t]
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_div]
    let ΔX : Ω → ℝ := fun ω => X (grid k + hstep_t) ω - X (grid k) ω
    let ΔZ : Ω → ℝ := fun ω => Z (grid k + hstep_t) ω - Z (grid k) ω
    have hΔX_law : HasLaw ΔX (gaussianReal 0 hstep_t) P := by
      have h := hX.hasLaw_sub (grid k + hstep_t) (grid k)
      have hdist : nndist (grid k + hstep_t).1 (grid k).1 = hstep_t := by
        apply NNReal.eq
        change dist ((grid k + hstep_t : ℝ≥0) : ℝ) ((grid k : ℝ≥0) : ℝ) = (hstep_t : ℝ)
        rw [Real.dist_eq, NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg (NNReal.coe_nonneg _)]
      rwa [hdist] at h
    have hΔZ_law : HasLaw ΔZ (gaussianReal 0 hstep_t) P := by
      have h := hZ.hasLaw_sub (grid k + hstep_t) (grid k)
      have hdist : nndist (grid k + hstep_t).1 (grid k).1 = hstep_t := by
        apply NNReal.eq
        change dist ((grid k + hstep_t : ℝ≥0) : ℝ) ((grid k : ℝ≥0) : ℝ) = (hstep_t : ℝ)
        rw [Real.dist_eq, NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg (NNReal.coe_nonneg _)]
      rwa [hdist] at h
    have hΔX_mean : ∫ ω, ΔX ω ∂P = 0 := by
      rw [hΔX_law.integral_eq, integral_id_gaussianReal]
    have hΔZ_mean : ∫ ω, ΔZ ω ∂P = 0 := by
      rw [hΔZ_law.integral_eq, integral_id_gaussianReal]
    have hΔX_sq : ∫ ω, ΔX ω ^ 2 ∂P = (hstep_t : ℝ) := by
      have hv := hΔX_law.variance_eq
      rw [variance_id_gaussianReal] at hv
      have hvar_eq := variance_eq_sub hΔX_law.hasGaussianLaw.memLp_two
      rw [hΔX_mean, zero_pow two_ne_zero, sub_zero] at hvar_eq
      simp only [Pi.pow_apply] at hvar_eq
      linarith
    have hΔZ_sq : ∫ ω, ΔZ ω ^ 2 ∂P = (hstep_t : ℝ) := by
      have hv := hΔZ_law.variance_eq
      rw [variance_id_gaussianReal] at hv
      have hvar_eq := variance_eq_sub hΔZ_law.hasGaussianLaw.memLp_two
      rw [hΔZ_mean, zero_pow two_ne_zero, sub_zero] at hvar_eq
      simp only [Pi.pow_apply] at hvar_eq
      linarith
    -- Independence of ΔX from (pastX_fin, allZ_fin) and ΔZ from (pastZ_fin, allX_fin)
    let pastX : Ω → (Fin (k + 1) → ℝ) := fun ω j => X (grid j.1) ω
    let pastZ : Ω → (Fin (k + 1) → ℝ) := fun ω j => Z (grid j.1) ω
    let extZ : Ω → (Fin (k + 1) → ℝ) × ℝ := fun ω => (pastZ ω, ΔZ ω)
    let extX : Ω → (Fin (k + 1) → ℝ) × ℝ := fun ω => (pastX ω, ΔX ω)
    have hΔX_ind_pastX : IndepFun ΔX pastX P := by
      have hsh := hX.indepFun_shift (grid k)
      have hf1 : Measurable (fun f : ℝ≥0 → ℝ => f hstep_t) := measurable_pi_apply hstep_t
      have hf2 : Measurable (fun f : Set.Iic (grid k) → ℝ =>
          fun j : Fin (k + 1) => f ⟨grid j.1, Set.mem_Iic.mpr (hgrid_mono (Nat.le_of_lt_succ j.2))⟩) :=
        measurable_pi_lambda _ fun j => measurable_pi_apply _
      simpa only [Function.comp_def, ΔX, pastX] using hsh.comp hf1 hf2
    have hΔZ_ind_pastZ : IndepFun ΔZ pastZ P := by
      have hsh := hZ.indepFun_shift (grid k)
      have hf1 : Measurable (fun f : ℝ≥0 → ℝ => f hstep_t) := measurable_pi_apply hstep_t
      have hf2 : Measurable (fun f : Set.Iic (grid k) → ℝ =>
          fun j : Fin (k + 1) => f ⟨grid j.1, Set.mem_Iic.mpr (hgrid_mono (Nat.le_of_lt_succ j.2))⟩) :=
        measurable_pi_lambda _ fun j => measurable_pi_apply _
      simpa only [Function.comp_def, ΔZ, pastZ] using hsh.comp hf1 hf2
    have hXpair_ind_extZ : IndepFun (fun ω => (ΔX ω, pastX ω)) extZ P := by
      have hsub_m : Measurable (fun f : ℝ≥0 → ℝ => f (grid k + hstep_t) - f (grid k)) :=
        (measurable_pi_apply (grid k + hstep_t)).sub (measurable_pi_apply (grid k))
      have hpast_m : Measurable (fun f : ℝ≥0 → ℝ => fun j : Fin (k + 1) => f (grid j.1)) :=
        measurable_pi_lambda _ fun j => measurable_pi_apply (grid j.1)
      simpa only [Function.comp_def, ΔX, pastX, extZ, pastZ, ΔZ] using
        hXZ.comp (hsub_m.prodMk hpast_m) (hpast_m.prodMk hsub_m)
    have hZpair_ind_extX : IndepFun (fun ω => (ΔZ ω, pastZ ω)) extX P := by
      have hsub_m : Measurable (fun f : ℝ≥0 → ℝ => f (grid k + hstep_t) - f (grid k)) :=
        (measurable_pi_apply (grid k + hstep_t)).sub (measurable_pi_apply (grid k))
      have hpast_m : Measurable (fun f : ℝ≥0 → ℝ => fun j : Fin (k + 1) => f (grid j.1)) :=
        measurable_pi_lambda _ fun j => measurable_pi_apply (grid j.1)
      simpa only [Function.comp_def, ΔZ, pastZ, extX, pastX, ΔX] using
        hXZ.symm.comp (hsub_m.prodMk hpast_m) (hpast_m.prodMk hsub_m)
    have hΔX_aem : AEMeasurable ΔX P := hΔX_law.aemeasurable
    have hΔZ_aem : AEMeasurable ΔZ P := hΔZ_law.aemeasurable
    have hpastX_aem : AEMeasurable pastX P := aemeasurable_pi_lambda _ fun j => hX.aemeasurable (grid j.1)
    have hpastZ_aem : AEMeasurable pastZ P := aemeasurable_pi_lambda _ fun j => hZ.aemeasurable (grid j.1)
    have hΔX_ind_all : IndepFun ΔX (fun ω => (pastX ω, extZ ω)) P :=
      indepFun_prod_right_of_indepFun hΔX_aem hpastX_aem (hpastZ_aem.prodMk hΔZ_aem)
        hΔX_ind_pastX hXpair_ind_extZ
    have hΔZ_ind_all : IndepFun ΔZ (fun ω => (pastZ ω, extX ω)) P :=
      indepFun_prod_right_of_indepFun hΔZ_aem hpastZ_aem (hpastX_aem.prodMk hΔX_aem)
        hΔZ_ind_pastZ hZpair_ind_extX
    -- Express ind * (Q(k+1) - Q(k)) as sum of 5 mean-zero terms
    have hexpand : ∀ ω, ind ω * (Q (k + 1) ω - Q k ω) =
        ((ind ω * (2 * X (grid k) ω + 2 * ρ * Y (grid k) ω)) * ΔX ω +
         (ind ω * (2 * s * Y (grid k) ω)) * ΔZ ω) +
        (((1 + ρ ^ 2) * ind ω * (ΔX ω ^ 2 - (hstep_t : ℝ)) +
          s ^ 2 * ind ω * (ΔZ ω ^ 2 - (hstep_t : ℝ))) +
         (2 * ρ * s * ind ω * ΔZ ω) * ΔX ω) := by
      intro ω
      have h := quad_step_algebra (ind ω) (X (grid k) ω) (X (grid k + hstep_t) ω - X (grid k) ω)
        (Z (grid k) ω) (Z (grid k + hstep_t) ω - Z (grid k) ω) ρ s (grid k : ℝ) (hstep_t : ℝ) hs2
      have hXeq : X (grid k) ω + (X (grid k + hstep_t) ω - X (grid k) ω) = X (grid k + hstep_t) ω := by ring
      have hZeq : Z (grid k) ω + (Z (grid k + hstep_t) ω - Z (grid k) ω) = Z (grid k + hstep_t) ω := by ring
      rw [hXeq, hZeq] at h
      simpa only [Q, Y, ΔX, ΔZ, hgrid_succ, NNReal.coe_add] using h
    simp_rw [hexpand]
    obtain ⟨psi, hpsim, hpsieq⟩ := hind_fn k
    have hΔX_mem2 : MemLp ΔX 2 P := hΔX_law.hasGaussianLaw.memLp_two
    have hΔZ_mem2 : MemLp ΔZ 2 P := hΔZ_law.hasGaussianLaw.memLp_two
    have hΔX_sq_int : Integrable (fun ω => ΔX ω ^ 2) P :=
      (hΔX_mem2.integrable_mul hΔX_mem2).congr (ae_of_all _ fun ω => (sq _).symm)
    have hΔZ_sq_int : Integrable (fun ω => ΔZ ω ^ 2) P :=
      (hΔZ_mem2.integrable_mul hΔZ_mem2).congr (ae_of_all _ fun ω => (sq _).symm)
    have hind_mem2 : ∀ (f : Ω → ℝ), MemLp f 2 P → MemLp (fun ω => ind ω * f ω) 2 P := by
      intro f hf
      refine hf.mono ((hind_aem k).aestronglyMeasurable.mul hf.aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
      rw [norm_mul]
      have h1 : ‖ind ω‖ ≤ 1 := by dsimp only [ind]; split_ifs <;> simp
      exact mul_le_of_le_one_left (norm_nonneg _) h1
    have ht1_int : Integrable (fun ω => (ind ω * (2 * X (grid k) ω + 2 * ρ * Y (grid k) ω)) * ΔX ω) P := by
      have hm2 : MemLp (fun ω => ind ω * (2 * X (grid k) ω + 2 * ρ * Y (grid k) ω)) 2 P :=
        hind_mem2 _ (((hX_mem2 (grid k)).const_mul 2).add ((hY_mem2 (grid k)).const_mul (2 * ρ)))
      exact hm2.integrable_mul hΔX_mem2
    have ht2_int : Integrable (fun ω => (ind ω * (2 * s * Y (grid k) ω)) * ΔZ ω) P := by
      have hm2 : MemLp (fun ω => ind ω * (2 * s * Y (grid k) ω)) 2 P :=
        hind_mem2 _ ((hY_mem2 (grid k)).const_mul (2 * s))
      exact hm2.integrable_mul hΔZ_mem2
    have ht3_int : Integrable (fun ω => (1 + ρ ^ 2) * ind ω * (ΔX ω ^ 2 - (hstep_t : ℝ))) P := by
      have hsq : Integrable (fun ω => ΔX ω ^ 2 - (hstep_t : ℝ)) P := hΔX_sq_int.sub (integrable_const _)
      refine (hsq.const_mul (1 + ρ ^ 2)).mono
        (((hind_aem k).aestronglyMeasurable.const_mul _).mul hsq.aestronglyMeasurable)
        (ae_of_all _ fun ω => ?_)
      rw [mul_assoc, norm_mul, norm_mul, norm_mul]
      have h1 : ‖ind ω‖ ≤ 1 := by dsimp only [ind]; split_ifs <;> simp
      calc ‖1 + ρ ^ 2‖ * (‖ind ω‖ * ‖ΔX ω ^ 2 - (hstep_t : ℝ)‖)
          ≤ ‖1 + ρ ^ 2‖ * (1 * ‖ΔX ω ^ 2 - (hstep_t : ℝ)‖) := by gcongr
        _ = ‖1 + ρ ^ 2‖ * ‖ΔX ω ^ 2 - (hstep_t : ℝ)‖ := by rw [one_mul]
    have ht4_int : Integrable (fun ω => s ^ 2 * ind ω * (ΔZ ω ^ 2 - (hstep_t : ℝ))) P := by
      have hsq : Integrable (fun ω => ΔZ ω ^ 2 - (hstep_t : ℝ)) P := hΔZ_sq_int.sub (integrable_const _)
      refine (hsq.const_mul (s ^ 2)).mono
        (((hind_aem k).aestronglyMeasurable.const_mul _).mul hsq.aestronglyMeasurable)
        (ae_of_all _ fun ω => ?_)
      rw [mul_assoc, norm_mul, norm_mul, norm_mul]
      have h1 : ‖ind ω‖ ≤ 1 := by dsimp only [ind]; split_ifs <;> simp
      calc ‖s ^ 2‖ * (‖ind ω‖ * ‖ΔZ ω ^ 2 - (hstep_t : ℝ)‖)
          ≤ ‖s ^ 2‖ * (1 * ‖ΔZ ω ^ 2 - (hstep_t : ℝ)‖) := by gcongr
        _ = ‖s ^ 2‖ * ‖ΔZ ω ^ 2 - (hstep_t : ℝ)‖ := by rw [one_mul]
    have ht5_int : Integrable (fun ω => (2 * ρ * s * ind ω * ΔZ ω) * ΔX ω) P := by
      have hm2 : MemLp (fun ω => 2 * ρ * s * ind ω * ΔZ ω) 2 P :=
        ((hind_mem2 ΔZ hΔZ_mem2).const_mul (2 * ρ * s)).ae_eq (ae_of_all _ fun ω => by ring)
      exact hm2.integrable_mul hΔX_mem2
    have ht12 : Integrable (fun ω =>
        (ind ω * (2 * X (grid k) ω + 2 * ρ * Y (grid k) ω)) * ΔX ω +
        (ind ω * (2 * s * Y (grid k) ω)) * ΔZ ω) P := ht1_int.add ht2_int
    have ht34 : Integrable (fun ω =>
        (1 + ρ ^ 2) * ind ω * (ΔX ω ^ 2 - (hstep_t : ℝ)) +
        s ^ 2 * ind ω * (ΔZ ω ^ 2 - (hstep_t : ℝ))) P := ht3_int.add ht4_int
    have ht345 : Integrable (fun ω =>
        ((1 + ρ ^ 2) * ind ω * (ΔX ω ^ 2 - (hstep_t : ℝ)) +
         s ^ 2 * ind ω * (ΔZ ω ^ 2 - (hstep_t : ℝ))) +
        (2 * ρ * s * ind ω * ΔZ ω) * ΔX ω) P := ht34.add ht5_int
    rw [integral_add ht12 ht345, integral_add ht1_int ht2_int,
      integral_add ht34 ht5_int, integral_add ht3_int ht4_int]
    -- Show each of the 5 integrals is 0 using independence!
    have hI1 : ∫ ω, (ind ω * (2 * X (grid k) ω + 2 * ρ * Y (grid k) ω)) * ΔX ω ∂P = 0 := by
      let g1 : (Fin (k + 1) → ℝ) × ((Fin (k + 1) → ℝ) × ℝ) → ℝ := fun p =>
        psi (p.1, p.2.1) * (2 * p.1 ⟨k, Nat.lt_succ_self k⟩ +
          2 * ρ * (ρ * p.1 ⟨k, Nat.lt_succ_self k⟩ + s * p.2.1 ⟨k, Nat.lt_succ_self k⟩))
      have hg1m : Measurable g1 := by
        refine (hpsim.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul ?_
        have hpx : Measurable (fun p : (Fin (k + 1) → ℝ) × ((Fin (k + 1) → ℝ) × ℝ) => p.1 ⟨k, Nat.lt_succ_self k⟩) :=
          (measurable_pi_apply _).comp measurable_fst
        have hpz : Measurable (fun p : (Fin (k + 1) → ℝ) × ((Fin (k + 1) → ℝ) × ℝ) => p.2.1 ⟨k, Nat.lt_succ_self k⟩) :=
          (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
        exact (measurable_const.mul hpx).add (measurable_const.mul ((measurable_const.mul hpx).add (measurable_const.mul hpz)))
      have hind1 : IndepFun ΔX (fun ω => ind ω * (2 * X (grid k) ω + 2 * ρ * Y (grid k) ω)) P := by
        simpa only [Function.comp_def, id_eq, g1, pastX, extZ, pastZ, ind, hpsieq, Y, s] using
          hΔX_ind_all.comp measurable_id hg1m
      have hm_g1 : AEStronglyMeasurable (fun ω => ind ω * (2 * X (grid k) ω + 2 * ρ * Y (grid k) ω)) P :=
        (hind_aem k).aestronglyMeasurable.mul
          (((hX.aemeasurable (grid k)).aestronglyMeasurable.const_mul 2).add
            ((hY_mem2 (grid k)).aestronglyMeasurable.const_mul (2 * ρ)))
      rw [hind1.symm.integral_fun_mul_eq_mul_integral hm_g1 hΔX_aem.aestronglyMeasurable, hΔX_mean, mul_zero]
    have hI2 : ∫ ω, (ind ω * (2 * s * Y (grid k) ω)) * ΔZ ω ∂P = 0 := by
      let g2 : (Fin (k + 1) → ℝ) × ((Fin (k + 1) → ℝ) × ℝ) → ℝ := fun p =>
        psi (p.2.1, p.1) * (2 * s * (ρ * p.2.1 ⟨k, Nat.lt_succ_self k⟩ + s * p.1 ⟨k, Nat.lt_succ_self k⟩))
      have hg2m : Measurable g2 := by
        refine (hpsim.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).mul ?_
        have hpx : Measurable (fun p : (Fin (k + 1) → ℝ) × ((Fin (k + 1) → ℝ) × ℝ) => p.2.1 ⟨k, Nat.lt_succ_self k⟩) :=
          (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
        have hpz : Measurable (fun p : (Fin (k + 1) → ℝ) × ((Fin (k + 1) → ℝ) × ℝ) => p.1 ⟨k, Nat.lt_succ_self k⟩) :=
          (measurable_pi_apply _).comp measurable_fst
        exact measurable_const.mul ((measurable_const.mul hpx).add (measurable_const.mul hpz))
      have hind2 : IndepFun ΔZ (fun ω => ind ω * (2 * s * Y (grid k) ω)) P := by
        simpa only [Function.comp_def, id_eq, g2, pastZ, extX, pastX, ind, hpsieq, Y, s] using
          hΔZ_ind_all.comp measurable_id hg2m
      have hm_g2 : AEStronglyMeasurable (fun ω => ind ω * (2 * s * Y (grid k) ω)) P :=
        (hind_aem k).aestronglyMeasurable.mul ((hY_mem2 (grid k)).aestronglyMeasurable.const_mul (2 * s))
      rw [hind2.symm.integral_fun_mul_eq_mul_integral hm_g2 hΔZ_aem.aestronglyMeasurable, hΔZ_mean, mul_zero]
    have hI3 : ∫ ω, (1 + ρ ^ 2) * ind ω * (ΔX ω ^ 2 - (hstep_t : ℝ)) ∂P = 0 := by
      let g3 : (Fin (k + 1) → ℝ) × ((Fin (k + 1) → ℝ) × ℝ) → ℝ := fun p => (1 + ρ ^ 2) * psi (p.1, p.2.1)
      have hg3m : Measurable g3 := measurable_const.mul (hpsim.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
      have hf3m : Measurable (fun x : ℝ => x ^ 2 - (hstep_t : ℝ)) := (measurable_id.pow_const 2).sub measurable_const
      have hind3 : IndepFun (fun ω => ΔX ω ^ 2 - (hstep_t : ℝ)) (fun ω => (1 + ρ ^ 2) * ind ω) P := by
        simpa only [Function.comp_def, g3, pastX, extZ, pastZ, ind, hpsieq] using hΔX_ind_all.comp hf3m hg3m
      have hm_f3 : AEStronglyMeasurable (fun ω => ΔX ω ^ 2 - (hstep_t : ℝ)) P :=
        (hf3m.comp_aemeasurable hΔX_aem).aestronglyMeasurable
      have hm_g3 : AEStronglyMeasurable (fun ω => (1 + ρ ^ 2) * ind ω) P :=
        (hind_aem k).aestronglyMeasurable.const_mul _
      rw [hind3.symm.integral_fun_mul_eq_mul_integral hm_g3 hm_f3,
        integral_sub hΔX_sq_int (integrable_const _),
        hΔX_sq, integral_const, probReal_univ, one_smul, sub_self, mul_zero]
    have hI4 : ∫ ω, s ^ 2 * ind ω * (ΔZ ω ^ 2 - (hstep_t : ℝ)) ∂P = 0 := by
      let g4 : (Fin (k + 1) → ℝ) × ((Fin (k + 1) → ℝ) × ℝ) → ℝ := fun p => s ^ 2 * psi (p.2.1, p.1)
      have hg4m : Measurable g4 := measurable_const.mul (hpsim.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst))
      have hf4m : Measurable (fun x : ℝ => x ^ 2 - (hstep_t : ℝ)) := (measurable_id.pow_const 2).sub measurable_const
      have hind4 : IndepFun (fun ω => ΔZ ω ^ 2 - (hstep_t : ℝ)) (fun ω => s ^ 2 * ind ω) P := by
        simpa only [Function.comp_def, g4, pastZ, extX, pastX, ind, hpsieq] using hΔZ_ind_all.comp hf4m hg4m
      have hm_f4 : AEStronglyMeasurable (fun ω => ΔZ ω ^ 2 - (hstep_t : ℝ)) P :=
        (hf4m.comp_aemeasurable hΔZ_aem).aestronglyMeasurable
      have hm_g4 : AEStronglyMeasurable (fun ω => s ^ 2 * ind ω) P :=
        (hind_aem k).aestronglyMeasurable.const_mul _
      rw [hind4.symm.integral_fun_mul_eq_mul_integral hm_g4 hm_f4,
        integral_sub hΔZ_sq_int (integrable_const _),
        hΔZ_sq, integral_const, probReal_univ, one_smul, sub_self, mul_zero]
    have hI5 : ∫ ω, (2 * ρ * s * ind ω * ΔZ ω) * ΔX ω ∂P = 0 := by
      let g5 : (Fin (k + 1) → ℝ) × ((Fin (k + 1) → ℝ) × ℝ) → ℝ := fun p =>
        2 * ρ * s * psi (p.1, p.2.1) * p.2.2
      have hg5m : Measurable g5 :=
        (measurable_const.mul (hpsim.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).mul
          (measurable_snd.comp measurable_snd)
      have hind5 : IndepFun ΔX (fun ω => 2 * ρ * s * ind ω * ΔZ ω) P := by
        simpa only [Function.comp_def, id_eq, g5, pastX, extZ, pastZ, ind, hpsieq, ΔZ] using
          hΔX_ind_all.comp measurable_id hg5m
      have hm_g5 : AEStronglyMeasurable (fun ω => 2 * ρ * s * ind ω * ΔZ ω) P :=
        ((hind_aem k).aestronglyMeasurable.const_mul _).mul hΔZ_aem.aestronglyMeasurable
      rw [hind5.symm.integral_fun_mul_eq_mul_integral hm_g5 hΔX_aem.aestronglyMeasurable, hΔX_mean, mul_zero]
    rw [hI1, hI2, hI3, hI4, hI5]
    ring

lemma lintegral_hitting_ge_half {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hZ : IsBrownianReal Z P)
    (hXZ : IndepFun (fun ω t => X t ω) (fun ω t => Z t ω) P)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (1 / 2 : ℝ≥0∞) ≤ ∫⁻ ω, hitting X Z ρ ω ∂P := by
  classical
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => ρ * X t ω + Real.sqrt (1 - ρ ^ 2) * Z t ω
  have hY_cont : ∀ᵐ ω ∂P, Continuous (Y · ω) := by
    filter_upwards [hX.cont, hZ.cont] with ω hXc hZc
    exact (continuous_const.mul hXc).add (continuous_const.mul hZc)
  -- Key step: for every M : ℕ (M ≥ 1) and c ∈ (0, 1), c^2 * P(hitting < M) ≤ 2 * ∫⁻ hitting
  have hbound_Mc : ∀ (M : ℕ) (hM : 0 < M) (c : ℝ), 0 < c → c < 1 →
      ENNReal.ofReal (c ^ 2) * P {ω | hitting X Z ρ ω < ((M : ℝ≥0) : ℝ≥0∞)} ≤
        2 * ∫⁻ ω, hitting X Z ρ ω ∂P := by
    intro M hM c hc0 hc1
    let grid : ℕ → ℕ → ℝ≥0 := fun n j => (j : ℝ≥0) * (M : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)
    let hit : ℕ → ℕ → Ω → Prop := fun n j ω => c ≤ |X (grid n j) ω| ∨ c ≤ |Y (grid n j) ω|
    -- AEMeasurability of functions of discStop
    have hstop_aem : ∀ (n : ℕ) (f : ℕ → Ω → ℝ), (∀ j, AEMeasurable (f j) P) →
        AEMeasurable (fun ω => f (discStop (hit n) (n + 1) ω) ω) P := by
      intro n f hf
      suffices h : ∀ m, AEMeasurable (fun ω => f (discStop (hit n) m ω) ω) P from h (n + 1)
      intro m
      induction m with
      | zero => simpa [discStop] using hf 0
      | succ j ih =>
        simp_rw [discStop_succ_apply (hit n) f j]
        have hind_aem : AEMeasurable (fun ω => if ∀ i ≤ j, ¬ hit n i ω then (1 : ℝ) else 0) P := by
          have heq : (fun ω => if ∀ i ≤ j, ¬ hit n i ω then (1 : ℝ) else 0) =
              fun ω => ∏ i : Fin (j + 1),
                if |X (grid n i.1) ω| < c ∧ |Y (grid n i.1) ω| < c then (1 : ℝ) else 0 := by
            ext ω
            by_cases h : ∀ i ≤ j, ¬ hit n i ω
            · rw [if_pos h]
              symm; refine Finset.prod_eq_one fun i _ => ?_
              have hi := h i.1 (Nat.le_of_lt_succ i.2)
              simp only [hit, not_or, not_le] at hi
              simp [hi.1, hi.2]
            · rw [if_neg h]
              push Not at h
              obtain ⟨i, hij, hihit⟩ := h
              symm; refine Finset.prod_eq_zero (i := ⟨i, Nat.lt_succ_of_le hij⟩) (Finset.mem_univ _) ?_
              have hnot : ¬ (|X (grid n i) ω| < c ∧ |Y (grid n i) ω| < c) := by
                intro hb; rcases hihit with hx | hy
                · exact not_lt.mpr hx hb.1
                · exact not_lt.mpr hy hb.2
              simp [hnot]
          rw [heq]
          have hprod_aem : AEMeasurable (fun ω (i : Fin (j + 1)) =>
              if |X (grid n i.1) ω| < c ∧ |Y (grid n i.1) ω| < c then (1 : ℝ) else 0) P := by
            refine aemeasurable_pi_lambda _ fun i => ?_
            have hY_aem : AEMeasurable (Y (grid n i.1)) P :=
              ((hX.toIsPreBrownianReal.aemeasurable _).const_mul _).add
                ((hZ.toIsPreBrownianReal.aemeasurable _).const_mul _)
            have hm : Measurable (fun p : ℝ × ℝ => if |p.1| < c ∧ |p.2| < c then (1 : ℝ) else 0) :=
              Measurable.ite ((measurableSet_lt measurable_fst.abs measurable_const).inter
                (measurableSet_lt measurable_snd.abs measurable_const)) measurable_const measurable_const
            exact hm.comp_aemeasurable ((hX.toIsPreBrownianReal.aemeasurable _).prodMk hY_aem)
          exact (Finset.measurable_prod Finset.univ fun i _ => measurable_pi_apply i).comp_aemeasurable hprod_aem
        exact ih.add (hind_aem.mul ((hf (j + 1)).sub (hf j)))
    -- Define the ENNReal sequences (using measurable versions for Reverse Fatou!)
    let T_raw : ℕ → Ω → ℝ := fun n ω => (grid n (discStop (hit n) (n + 1) ω) : ℝ)
    let L_raw : ℕ → Ω → ℝ := fun n ω => if discStop (hit n) (n + 1) ω < n + 1 then c ^ 2 else 0
    have hT_aem : ∀ n, AEMeasurable (T_raw n) P := fun n =>
      hstop_aem n (fun j _ => (grid n j : ℝ)) (fun _ => aemeasurable_const)
    have hL_aem : ∀ n, AEMeasurable (L_raw n) P := fun n =>
      hstop_aem n (fun j _ => if j < n + 1 then c ^ 2 else 0) (fun _ => aemeasurable_const)
    let T_meas : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal ((hT_aem n).mk (T_raw n) ω)
    let L_meas : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal ((hL_aem n).mk (L_raw n) ω)
    -- Step A: For each n, ∫⁻ L_meas n ≤ 2 * ∫⁻ T_meas n
    have hstep_n : ∀ n, ∫⁻ ω, L_meas n ω ∂P ≤ 2 * ∫⁻ ω, T_meas n ω ∂P := by
      intro n
      have hmart := integral_quad_martingale_discStop hX.toIsPreBrownianReal hZ.toIsPreBrownianReal
        hXZ hρ (M : ℝ≥0) (n + 1) (Nat.succ_pos n) c (n + 1) le_rfl
      dsimp only at hmart
      have hT_int : Integrable (T_raw n) P := by
        refine Integrable.of_bound (hT_aem n).aestronglyMeasurable (M : ℝ) (ae_of_all _ fun ω => ?_)
        dsimp only [T_raw]
        rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
        have hjle : grid n (discStop (hit n) (n + 1) ω) ≤ (M : ℝ≥0) := by
          dsimp only [grid]
          rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos n)), mul_comm (M : ℝ≥0)]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (discStop_le _ _ _)) zero_le
        exact NNReal.coe_le_coe.mpr hjle
      have hL_int : Integrable (L_raw n) P := by
        refine Integrable.of_bound (hL_aem n).aestronglyMeasurable (c ^ 2) (ae_of_all _ fun ω => ?_)
        dsimp only [L_raw]
        split_ifs
        · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg c)]
        · simp [sq_nonneg c]
      have hXY_int : Integrable (fun ω =>
          X (grid n (discStop (hit n) (n + 1) ω)) ω ^ 2 + Y (grid n (discStop (hit n) (n + 1) ω)) ω ^ 2) P := by
        have hY_mem2 : ∀ t, MemLp (Y t) 2 P := fun t =>
          ((hX.isGaussianProcess.hasGaussianLaw_eval t).memLp_two.const_mul ρ).add
            ((hZ.isGaussianProcess.hasGaussianLaw_eval t).memLp_two.const_mul (Real.sqrt (1 - ρ ^ 2)))
        have hQ_aem : AEMeasurable (fun ω =>
            X (grid n (discStop (hit n) (n + 1) ω)) ω ^ 2 + Y (grid n (discStop (hit n) (n + 1) ω)) ω ^ 2) P :=
          hstop_aem n (fun j ω => X (grid n j) ω ^ 2 + Y (grid n j) ω ^ 2) fun j =>
            ((hX.toIsPreBrownianReal.aemeasurable _).pow_const 2).add
              (((hY_mem2 (grid n j)).aestronglyMeasurable.aemeasurable).pow_const 2)
        -- Bounded by finite sum of X(grid n j)^2 + Y(grid n j)^2 over j ≤ n + 1!
        have hdom : Integrable (fun ω => ∑ j ∈ Finset.range (n + 2),
            (X (grid n j) ω ^ 2 + Y (grid n j) ω ^ 2)) P := by
          refine integrable_finsetSum _ fun j _ => ?_
          have h1 : Integrable (fun ω => X (grid n j) ω ^ 2) P :=
            ((hX.isGaussianProcess.hasGaussianLaw_eval (grid n j)).memLp_two.integrable_mul
              (hX.isGaussianProcess.hasGaussianLaw_eval (grid n j)).memLp_two).congr
              (ae_of_all _ fun ω => (sq _).symm)
          have h2 : Integrable (fun ω => Y (grid n j) ω ^ 2) P :=
            ((hY_mem2 (grid n j)).integrable_mul (hY_mem2 (grid n j))).congr
              (ae_of_all _ fun ω => (sq _).symm)
          exact h1.add h2
        refine hdom.mono' hQ_aem.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine Finset.single_le_sum (f := fun j => X (grid n j) ω ^ 2 + Y (grid n j) ω ^ 2)
          (fun _ _ => by positivity) ?_
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (discStop_le _ _ _))
      have hreal_le : ∫ ω, L_raw n ω ∂P ≤ 2 * ∫ ω, T_raw n ω ∂P := by
        have h2T : 2 * ∫ ω, T_raw n ω ∂P =
            ∫ ω, (X (grid n (discStop (hit n) (n + 1) ω)) ω ^ 2 +
              Y (grid n (discStop (hit n) (n + 1) ω)) ω ^ 2) ∂P := by
          rw [integral_sub hXY_int (hT_int.const_mul 2), integral_const_mul] at hmart
          linarith
        rw [h2T]
        refine integral_mono hL_int hXY_int fun ω => ?_
        dsimp only [L_raw]
        split_ifs with hlt
        · have hhit := discStop_hit_of_lt (hit n) hlt
          rcases hhit with hx | hy
          · have hsq : c ^ 2 ≤ |X (grid n (discStop (hit n) (n + 1) ω)) ω| ^ 2 :=
              pow_le_pow_left₀ (le_of_lt hc0) hx 2
            rw [sq_abs] at hsq
            linarith [sq_nonneg (Y (grid n (discStop (hit n) (n + 1) ω)) ω)]
          · have hsq : c ^ 2 ≤ |Y (grid n (discStop (hit n) (n + 1) ω)) ω| ^ 2 :=
              pow_le_pow_left₀ (le_of_lt hc0) hy 2
            rw [sq_abs] at hsq
            linarith [sq_nonneg (X (grid n (discStop (hit n) (n + 1) ω)) ω)]
        · positivity
      have hL_eq : ∫⁻ ω, L_meas n ω ∂P = ENNReal.ofReal (∫ ω, L_raw n ω ∂P) := by
        have hae : L_meas n =ᵐ[P] fun ω => ENNReal.ofReal (L_raw n ω) := by
          filter_upwards [(hL_aem n).ae_eq_mk] with ω hω
          simp [L_meas, hω]
        rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hL_int]
        exact ae_of_all _ fun ω => by dsimp only [L_raw]; split_ifs <;> positivity
      have hT_eq : ∫⁻ ω, T_meas n ω ∂P = ENNReal.ofReal (∫ ω, T_raw n ω ∂P) := by
        have hae : T_meas n =ᵐ[P] fun ω => ENNReal.ofReal (T_raw n ω) := by
          filter_upwards [(hT_aem n).ae_eq_mk] with ω hω
          simp [T_meas, hω]
        rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal hT_int]
        exact ae_of_all _ fun ω => NNReal.coe_nonneg _
      rw [hL_eq, hT_eq, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact ENNReal.ofReal_le_ofReal hreal_le
    -- Step B: Pointwise a.e. liminf of L_meas and limsup of T_meas
    have hae_mk_all : ∀ᵐ ω ∂P, ∀ n, (hT_aem n).mk (T_raw n) ω = T_raw n ω ∧
        (hL_aem n).mk (L_raw n) ω = L_raw n ω := by
      rw [ae_all_iff]
      intro n
      filter_upwards [(hT_aem n).ae_eq_mk, (hL_aem n).ae_eq_mk] with ω h1 h2
      exact ⟨h1.symm, h2.symm⟩
    have hliminf_L : ∀ᵐ ω ∂P,
        (if hitting X Z ρ ω < ((M : ℝ≥0) : ℝ≥0∞) then ENNReal.ofReal (c ^ 2) else 0) ≤
          liminf (fun n => L_meas n ω) atTop := by
      filter_upwards [hX.cont, hY_cont, hae_mk_all] with ω hXc hYc hmk
      split_ifs with hlt
      · -- Since hitting < M, there is t0 < M with |X t0 ω| = 1 or |Y t0 ω| = 1
        rw [hitting, sInf_lt_iff] at hlt
        obtain ⟨r, ⟨t0, ht0_pos, rfl, ht0_hit⟩, hr_lt⟩ := hlt
        have ht0_lt_M : t0 < (M : ℝ≥0) := ENNReal.coe_lt_coe.mp hr_lt
        have hnhds : ∀ᶠ s in 𝓝 t0, c < |X s ω| ∨ c < |Y s ω| := by
          rcases ht0_hit with hx | hy
          · exact (hXc.abs.continuousAt.eventually (lt_mem_nhds (by linarith))).mono fun _ h => Or.inl h
          · exact (hYc.abs.continuousAt.eventually (lt_mem_nhds (by linarith))).mono fun _ h => Or.inr h
        rw [Metric.eventually_nhds_iff] at hnhds
        obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
        obtain ⟨N0, hN0⟩ := exists_nat_gt ((M : ℝ) / δ)
        have hev : ∀ᶠ n in atTop, ENNReal.ofReal (c ^ 2) ≤ L_meas n ω := by
          rw [eventually_atTop]
          refine ⟨N0, fun n hn => ?_⟩
          have hstep_lt : (M : ℝ) / ((n + 1 : ℕ) : ℝ) < δ := by
            have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            rw [div_lt_iff₀ hn1]
            have h1 : (M : ℝ) / δ < ((n + 1 : ℕ) : ℝ) := by
              have : (N0 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
              push_cast; linarith
            exact (div_lt_iff₀ hδ_pos).mp h1 |> fun h => by linarith
          -- Pick j0 = min n ⌊t0 * (n+1) / M⌋ < n+1; dist(grid n j0, t0) < δ
          have hex_hit : ∃ j < n + 1, hit n j ω := by
            let j0 : ℕ := min n (Nat.floor ((t0 : ℝ) * ((n + 1 : ℕ) : ℝ) / (M : ℝ)))
            refine ⟨j0, Nat.lt_succ_of_le (min_le_left _ _), ?_⟩
            have hj0_dist : dist (grid n j0) t0 < δ := by
              rw [NNReal.dist_eq]
              have hgj : (grid n j0 : ℝ) = (j0 : ℝ) * (M : ℝ) / ((n + 1 : ℕ) : ℝ) := by simp [grid]
              rw [hgj]
              have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
              have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
              have ht0_le : (t0 : ℝ) ≤ (M : ℝ) := le_of_lt (NNReal.coe_lt_coe.mpr ht0_lt_M)
              have hfl_nn : 0 ≤ (t0 : ℝ) * ((n + 1 : ℕ) : ℝ) / (M : ℝ) := by positivity
              by_cases hmin : n ≤ Nat.floor ((t0 : ℝ) * ((n + 1 : ℕ) : ℝ) / (M : ℝ))
              · have hj0_eq : j0 = n := min_eq_left hmin
                rw [hj0_eq]
                have hn_le : (n : ℝ) ≤ (t0 : ℝ) * ((n + 1 : ℕ) : ℝ) / (M : ℝ) :=
                  le_trans (Nat.cast_le.mpr hmin) (Nat.floor_le hfl_nn)
                have h1 : (n : ℝ) * (M : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (t0 : ℝ) := by
                  rw [div_le_iff₀ hn1_pos]
                  have := (le_div_iff₀ hM_pos).mp hn_le; linarith
                have h2 : (t0 : ℝ) - (n : ℝ) * (M : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (M : ℝ) / ((n + 1 : ℕ) : ℝ) := by
                  have : (M : ℝ) - (n : ℝ) * (M : ℝ) / ((n + 1 : ℕ) : ℝ) = (M : ℝ) / ((n + 1 : ℕ) : ℝ) := by
                    field_simp [ne_of_gt hn1_pos]; push_cast; ring
                  linarith
                rw [abs_of_nonpos (by linarith)]
                exact lt_of_le_of_lt (by linarith) hstep_lt
              · push Not at hmin
                have hj0_eq : j0 = Nat.floor ((t0 : ℝ) * ((n + 1 : ℕ) : ℝ) / (M : ℝ)) :=
                  min_eq_right (le_of_lt hmin)
                rw [hj0_eq]
                have hfl1 := Nat.floor_le hfl_nn
                have hfl2 := Nat.lt_floor_add_one ((t0 : ℝ) * ((n + 1 : ℕ) : ℝ) / (M : ℝ))
                have h1 : (j0 : ℝ) * (M : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (t0 : ℝ) := by
                  rw [hj0_eq, div_le_iff₀ hn1_pos]
                  have := (le_div_iff₀ hM_pos).mp hfl1; linarith
                have h2 : (t0 : ℝ) - (j0 : ℝ) * (M : ℝ) / ((n + 1 : ℕ) : ℝ) < (M : ℝ) / ((n + 1 : ℕ) : ℝ) := by
                  rw [hj0_eq]
                  have := (div_lt_iff₀ hM_pos).mp hfl2
                  have h3 : (t0 : ℝ) * ((n + 1 : ℕ) : ℝ) -
                      (↑⌊(t0 : ℝ) * ((n + 1 : ℕ) : ℝ) / (M : ℝ)⌋₊ : ℝ) * (M : ℝ) < (M : ℝ) := by nlinarith
                  have h4 : (t0 : ℝ) - (↑⌊(t0 : ℝ) * ((n + 1 : ℕ) : ℝ) / (M : ℝ)⌋₊ : ℝ) * (M : ℝ) / ((n + 1 : ℕ) : ℝ) =
                      ((t0 : ℝ) * ((n + 1 : ℕ) : ℝ) -
                        (↑⌊(t0 : ℝ) * ((n + 1 : ℕ) : ℝ) / (M : ℝ)⌋₊ : ℝ) * (M : ℝ)) / ((n + 1 : ℕ) : ℝ) := by
                    field_simp [ne_of_gt hn1_pos]
                  rw [h4]
                  exact (div_lt_div_iff_of_pos_right hn1_pos).mpr h3
                rw [← hj0_eq, abs_of_nonpos (by linarith)]
                exact lt_trans (by linarith) hstep_lt
            rcases hδ hj0_dist with hx | hy
            · exact Or.inl (le_of_lt hx)
            · exact Or.inr (le_of_lt hy)
          have hstop_lt : discStop (hit n) (n + 1) ω < n + 1 := by
            by_contra hge
            have hjeq : discStop (hit n) (n + 1) ω = n + 1 := le_antisymm (discStop_le _ _ _) (not_lt.mp hge)
            obtain ⟨j0, hj0_lt, hj0_hit⟩ := hex_hit
            exact (discStop_eq_self_iff _ _ _).mp hjeq j0 hj0_lt hj0_hit
          dsimp only [L_meas]
          rw [(hmk n).2]
          dsimp only [L_raw]
          rw [if_pos hstop_lt]
        exact le_liminf_of_le (by isBoundedDefault) hev
      · exact zero_le
    have hlimsup_T : ∀ᵐ ω ∂P, limsup (fun n => T_meas n ω) atTop ≤ hitting X Z ρ ω := by
      filter_upwards [hX.cont, hY_cont, hae_mk_all] with ω hXc hYc hmk
      by_cases hlt : hitting X Z ρ ω < ((M : ℝ≥0) : ℝ≥0∞)
      · refine le_of_forall_pos_le_add fun ε hε => ?_
        by_cases hε_top : ε = ⊤
        · subst hε_top; simp
        have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) hε_top
        have hlt' : hitting X Z ρ ω < min ((M : ℝ≥0) : ℝ≥0∞) (hitting X Z ρ ω + ε) :=
          lt_min hlt (ENNReal.lt_add_right (ne_top_of_lt hlt) (ne_of_gt hε))
        rw [hitting, sInf_lt_iff] at hlt'
        obtain ⟨r, ⟨t0, _, rfl, ht0_hit⟩, hr_lt⟩ := hlt'
        have ht0_lt_M : t0 < (M : ℝ≥0) := ENNReal.coe_lt_coe.mp (lt_of_lt_of_le hr_lt (min_le_left _ _))
        have ht0_lt_eps : (t0 : ℝ≥0∞) < hitting X Z ρ ω + ε := lt_of_lt_of_le hr_lt (min_le_right _ _)
        have hnhds : ∀ᶠ s in 𝓝 t0, c < |X s ω| ∨ c < |Y s ω| := by
          rcases ht0_hit with hx | hy
          · exact (hXc.abs.continuousAt.eventually (lt_mem_nhds (by linarith))).mono fun _ h => Or.inl h
          · exact (hYc.abs.continuousAt.eventually (lt_mem_nhds (by linarith))).mono fun _ h => Or.inr h
        rw [Metric.eventually_nhds_iff] at hnhds
        obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
        obtain ⟨N0, hN0⟩ := exists_nat_gt ((M : ℝ) / δ)
        refine limsup_le_of_le (by isBoundedDefault) ?_
        rw [eventually_atTop]
        refine ⟨N0, fun n hn => ?_⟩
        have hstep_lt : (M : ℝ) / ((n + 1 : ℕ) : ℝ) < δ := by
          have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
          rw [div_lt_iff₀ hn1]
          have h1 : (M : ℝ) / δ < ((n + 1 : ℕ) : ℝ) := by
            have : (N0 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            push_cast; linarith
          exact (div_lt_iff₀ hδ_pos).mp h1 |> fun h => by linarith
        let j0 : ℕ := min n (Nat.floor ((t0 : ℝ) * ((n + 1 : ℕ) : ℝ) / (M : ℝ)))
        have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hfl_nn : 0 ≤ (t0 : ℝ) * ((n + 1 : ℕ) : ℝ) / (M : ℝ) := by positivity
        have hj0_le_t0 : (grid n j0 : ℝ) ≤ (t0 : ℝ) := by
          have hgj : (grid n j0 : ℝ) = (j0 : ℝ) * (M : ℝ) / ((n + 1 : ℕ) : ℝ) := by simp [grid]
          rw [hgj, div_le_iff₀ hn1_pos]
          have hj0_fl : (j0 : ℝ) ≤ (t0 : ℝ) * ((n + 1 : ℕ) : ℝ) / (M : ℝ) :=
            le_trans (Nat.cast_le.mpr (min_le_right _ _)) (Nat.floor_le hfl_nn)
          have := (le_div_iff₀ hM_pos).mp hj0_fl; linarith
        have hj0_dist : dist (grid n j0) t0 < δ := by
          rw [NNReal.dist_eq, abs_of_nonpos (by linarith)]
          have hgj : (grid n j0 : ℝ) = (j0 : ℝ) * (M : ℝ) / ((n + 1 : ℕ) : ℝ) := by simp [grid]
          rw [hgj]
          by_cases hmin : n ≤ Nat.floor ((t0 : ℝ) * ((n + 1 : ℕ) : ℝ) / (M : ℝ))
          · have hj0_eq : j0 = n := min_eq_left hmin
            rw [hj0_eq]
            have ht0_le : (t0 : ℝ) ≤ (M : ℝ) := le_of_lt (NNReal.coe_lt_coe.mpr ht0_lt_M)
            have : (M : ℝ) - (n : ℝ) * (M : ℝ) / ((n + 1 : ℕ) : ℝ) = (M : ℝ) / ((n + 1 : ℕ) : ℝ) := by
              field_simp [ne_of_gt hn1_pos]; push_cast; ring
            linarith
          · push Not at hmin
            have hj0_eq : j0 = Nat.floor ((t0 : ℝ) * ((n + 1 : ℕ) : ℝ) / (M : ℝ)) :=
              min_eq_right (le_of_lt hmin)
            rw [hj0_eq]
            have hfl2 := Nat.lt_floor_add_one ((t0 : ℝ) * ((n + 1 : ℕ) : ℝ) / (M : ℝ))
            have := (div_lt_iff₀ hM_pos).mp hfl2
            have h3 : (t0 : ℝ) * ((n + 1 : ℕ) : ℝ) -
                (↑⌊(t0 : ℝ) * ((n + 1 : ℕ) : ℝ) / (M : ℝ)⌋₊ : ℝ) * (M : ℝ) < (M : ℝ) := by nlinarith
            have h4 : (t0 : ℝ) - (↑⌊(t0 : ℝ) * ((n + 1 : ℕ) : ℝ) / (M : ℝ)⌋₊ : ℝ) * (M : ℝ) / ((n + 1 : ℕ) : ℝ) =
                ((t0 : ℝ) * ((n + 1 : ℕ) : ℝ) -
                  (↑⌊(t0 : ℝ) * ((n + 1 : ℕ) : ℝ) / (M : ℝ)⌋₊ : ℝ) * (M : ℝ)) / ((n + 1 : ℕ) : ℝ) := by
              field_simp [ne_of_gt hn1_pos]
            linarith [(div_lt_div_iff_of_pos_right hn1_pos).mpr h3]
        have hj0_hit : hit n j0 ω := by
          rcases hδ hj0_dist with hx | hy
          · exact Or.inl (le_of_lt hx)
          · exact Or.inr (le_of_lt hy)
        have hstop_le_j0 : discStop (hit n) (n + 1) ω ≤ j0 := by
          by_contra hgt
          push Not at hgt
          exact discStop_not_hit_of_lt (hit n) hgt hj0_hit
        dsimp only [T_meas]
        rw [(hmk n).1]
        dsimp only [T_raw]
        have hgrid_le : (grid n (discStop (hit n) (n + 1) ω) : ℝ) ≤ (t0 : ℝ) := by
          have hmono : grid n (discStop (hit n) (n + 1) ω) ≤ grid n j0 := by
            dsimp only [grid]; gcongr
          exact le_trans (NNReal.coe_le_coe.mpr hmono) hj0_le_t0
        calc ENNReal.ofReal (grid n (discStop (hit n) (n + 1) ω) : ℝ)
            ≤ ENNReal.ofReal (t0 : ℝ) := ENNReal.ofReal_le_ofReal hgrid_le
          _ = (t0 : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
          _ ≤ hitting X Z ρ ω + ε := le_of_lt ht0_lt_eps
      · have hM_le : ((M : ℝ≥0) : ℝ≥0∞) ≤ hitting X Z ρ ω := not_lt.mp hlt
        refine le_trans (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n => ?_)) hM_le
        dsimp only [T_meas]
        rw [(hmk n).1]
        dsimp only [T_raw]
        have hjle : grid n (discStop (hit n) (n + 1) ω) ≤ (M : ℝ≥0) := by
          dsimp only [grid]
          rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos n)), mul_comm (M : ℝ≥0)]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (discStop_le _ _ _)) zero_le
        calc ENNReal.ofReal (grid n (discStop (hit n) (n + 1) ω) : ℝ)
            ≤ ENNReal.ofReal (M : ℝ) := ENNReal.ofReal_le_ofReal (NNReal.coe_le_coe.mpr hjle)
          _ = ((M : ℝ≥0) : ℝ≥0∞) := by simp
    -- Step C: Combine Fatou + Reverse Fatou!
    have hT_meas_m : ∀ n, Measurable (T_meas n) := fun n =>
      ENNReal.measurable_ofReal.comp (hT_aem n).measurable_mk
    have hL_meas_m : ∀ n, Measurable (L_meas n) := fun n =>
      ENNReal.measurable_ofReal.comp (hL_aem n).measurable_mk
    have hT_bound : ∀ n, ∀ᵐ ω ∂P, T_meas n ω ≤ ((M : ℝ≥0) : ℝ≥0∞) := by
      intro n
      filter_upwards [(hT_aem n).ae_eq_mk] with ω hω
      dsimp only [T_meas]
      rw [← hω]
      dsimp only [T_raw]
      have hjle : grid n (discStop (hit n) (n + 1) ω) ≤ (M : ℝ≥0) := by
        dsimp only [grid]
        rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos n)), mul_comm (M : ℝ≥0)]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (discStop_le _ _ _)) zero_le
      calc ENNReal.ofReal (grid n (discStop (hit n) (n + 1) ω) : ℝ)
          ≤ ENNReal.ofReal (M : ℝ) := ENNReal.ofReal_le_ofReal (NNReal.coe_le_coe.mpr hjle)
        _ = ((M : ℝ≥0) : ℝ≥0∞) := by simp
    -- Clean direct chain:
    let A := {ω | ENNReal.ofReal (c ^ 2) ≤ liminf (fun n => L_meas n ω) atTop}
    have hA_meas : MeasurableSet A :=
      measurableSet_le measurable_const (Measurable.liminf hL_meas_m)
    have hsub_A : {ω | hitting X Z ρ ω < ((M : ℝ≥0) : ℝ≥0∞)} ≤ᵐ[P] A := by
      filter_upwards [hliminf_L] with ω hω hlt
      change hitting X Z ρ ω < ((M : ℝ≥0) : ℝ≥0∞) at hlt
      change ENNReal.ofReal (c ^ 2) ≤ liminf (fun n => L_meas n ω) atTop
      rwa [if_pos hlt] at hω
    have hchain1 : ENNReal.ofReal (c ^ 2) * P {ω | hitting X Z ρ ω < ((M : ℝ≥0) : ℝ≥0∞)} ≤
        liminf (fun n => ∫⁻ ω, L_meas n ω ∂P) atTop := by
      have hP_le : P {ω | hitting X Z ρ ω < ((M : ℝ≥0) : ℝ≥0∞)} ≤ P A := measure_mono_ae hsub_A
      calc ENNReal.ofReal (c ^ 2) * P {ω | hitting X Z ρ ω < ((M : ℝ≥0) : ℝ≥0∞)}
          ≤ ENNReal.ofReal (c ^ 2) * P A := by gcongr
        _ = ∫⁻ ω, A.indicator (fun _ => ENNReal.ofReal (c ^ 2)) ω ∂P := by
              rw [lintegral_indicator hA_meas, setLIntegral_const]
        _ ≤ ∫⁻ ω, liminf (fun n => L_meas n ω) atTop ∂P := by
              refine lintegral_mono fun ω => ?_
              by_cases hω : ω ∈ A
              · rw [Set.indicator_of_mem hω]; exact hω
              · simp [Set.indicator_of_notMem hω]
        _ ≤ liminf (fun n => ∫⁻ ω, L_meas n ω ∂P) atTop := lintegral_liminf_le hL_meas_m
    have hchain2 : liminf (fun n => ∫⁻ ω, L_meas n ω ∂P) atTop ≤
        limsup (fun n => 2 * ∫⁻ ω, T_meas n ω ∂P) atTop := by
      refine le_trans (liminf_le_limsup) (limsup_le_limsup (Eventually.of_forall hstep_n))
    have hchain3 : limsup (fun n => 2 * ∫⁻ ω, T_meas n ω ∂P) atTop ≤
        2 * ∫⁻ ω, hitting X Z ρ ω ∂P := by
      have hmul_lim : limsup (fun n => 2 * ∫⁻ ω, T_meas n ω ∂P) atTop ≤
          2 * limsup (fun n => ∫⁻ ω, T_meas n ω ∂P) atTop := by
        refine ENNReal.le_of_forall_pos_le_add fun ε hε htop => ?_
        have hL_ne_top : limsup (fun n => ∫⁻ ω, T_meas n ω ∂P) atTop ≠ ⊤ := by
          intro h; rw [h, ENNReal.mul_top (by norm_num)] at htop; exact lt_irrefl _ htop
        have hε2_pos : ((ε : ℝ≥0∞) / 2) ≠ 0 := by
          exact ne_of_gt (ENNReal.div_pos (ENNReal.coe_ne_zero.mpr (ne_of_gt hε)) (by norm_num))
        have hlt_L : limsup (fun n => ∫⁻ ω, T_meas n ω ∂P) atTop <
            limsup (fun n => ∫⁻ ω, T_meas n ω ∂P) atTop + (ε : ℝ≥0∞) / 2 :=
          ENNReal.lt_add_right hL_ne_top hε2_pos
        have hev : ∀ᶠ n in atTop, ∫⁻ ω, T_meas n ω ∂P <
            limsup (fun n => ∫⁻ ω, T_meas n ω ∂P) atTop + (ε : ℝ≥0∞) / 2 :=
          eventually_lt_of_limsup_lt hlt_L
        have hev2 : ∀ᶠ n in atTop, 2 * ∫⁻ ω, T_meas n ω ∂P ≤
            2 * limsup (fun n => ∫⁻ ω, T_meas n ω ∂P) atTop + (ε : ℝ≥0∞) := by
          refine hev.mono fun n hn => ?_
          calc 2 * ∫⁻ ω, T_meas n ω ∂P
              ≤ 2 * (limsup (fun n => ∫⁻ ω, T_meas n ω ∂P) atTop + (ε : ℝ≥0∞) / 2) := by gcongr
            _ = 2 * limsup (fun n => ∫⁻ ω, T_meas n ω ∂P) atTop + 2 * ((ε : ℝ≥0∞) / 2) := mul_add _ _ _
            _ = 2 * limsup (fun n => ∫⁻ ω, T_meas n ω ∂P) atTop + (ε : ℝ≥0∞) := by
                  rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
        exact limsup_le_of_le (by isBoundedDefault) hev2
      refine le_trans hmul_lim ?_
      gcongr
      have hrf := limsup_lintegral_le (fun _ => ((M : ℝ≥0) : ℝ≥0∞)) hT_meas_m
        hT_bound (by simp)
      exact le_trans hrf (lintegral_mono_ae hlimsup_T)
    exact le_trans (le_trans hchain1 hchain2) hchain3
  -- Pass M → ∞ (using hitting ≤ hitting1D X < ∞ a.e.), then c ↑ 1!
  have hbound_c : ∀ c : ℝ, 0 < c → c < 1 → ENNReal.ofReal (c ^ 2) ≤ 2 * ∫⁻ ω, hitting X Z ρ ω ∂P := by
    intro c hc0 hc1
    have hP_tendsto : Tendsto (fun M : ℕ => P {ω | hitting X Z ρ ω < (((M + 1 : ℕ) : ℝ≥0) : ℝ≥0∞)}) atTop (𝓝 1) := by
      have hunion : (⋃ M : ℕ, {ω | hitting X Z ρ ω < (((M + 1 : ℕ) : ℝ≥0) : ℝ≥0∞)}) =
          {ω | hitting X Z ρ ω < ⊤} := by
        ext ω
        simp only [mem_iUnion, mem_ofPred_eq]
        constructor
        · rintro ⟨M, hM⟩; exact lt_of_lt_of_le hM le_top
        · intro hlt
          obtain ⟨n, hn⟩ := exists_nat_gt (hitting X Z ρ ω).toReal
          refine ⟨n, ?_⟩
          rw [← ENNReal.ofReal_toReal (ne_top_of_lt hlt), ← ENNReal.ofReal_coe_nnreal]
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by push_cast; linarith)
      have hmono : Monotone (fun M : ℕ => {ω | hitting X Z ρ ω < (((M + 1 : ℕ) : ℝ≥0) : ℝ≥0∞)}) := by
        intro a b hab ω hω
        change hitting X Z ρ ω < (((b + 1 : ℕ) : ℝ≥0) : ℝ≥0∞)
        change hitting X Z ρ ω < (((a + 1 : ℕ) : ℝ≥0) : ℝ≥0∞) at hω
        refine lt_of_lt_of_le hω ?_
        exact_mod_cast Nat.add_le_add_right hab 1
      have htend := tendsto_measure_iUnion_atTop (μ := P) hmono
      rw [hunion] at htend
      have hprob1 : P {ω | hitting X Z ρ ω < ⊤} = 1 := by
        rw [← measure_univ (μ := P)]
        refine measure_congr ?_
        filter_upwards [hitting1D_ae_ne_top hX] with ω hω
        have hlt : hitting X Z ρ ω < ⊤ :=
          lt_of_le_of_lt (hitting_le_hitting1D X Z ρ ω) (lt_top_iff_ne_top.mpr hω)
        change (hitting X Z ρ ω < ⊤) = True
        exact propext ⟨fun _ => trivial, fun _ => hlt⟩
      rwa [hprob1] at htend
    have hmul_tendsto : Tendsto
        (fun M : ℕ => ENNReal.ofReal (c ^ 2) * P {ω | hitting X Z ρ ω < (((M + 1 : ℕ) : ℝ≥0) : ℝ≥0∞)})
        atTop (𝓝 (ENNReal.ofReal (c ^ 2) * 1)) :=
      ENNReal.Tendsto.const_mul hP_tendsto (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_one] at hmul_tendsto
    exact le_of_tendsto hmul_tendsto (Eventually.of_forall fun M =>
      hbound_Mc (M + 1) (Nat.succ_pos M) c hc0 hc1)
  have h1_le : (1 : ℝ≥0∞) ≤ 2 * ∫⁻ ω, hitting X Z ρ ω ∂P := by
    let c_seq : ℕ → ℝ := fun m => 1 - 1 / ((m + 2 : ℕ) : ℝ)
    have hc_tendsto : Tendsto (fun m => ENNReal.ofReal ((c_seq m) ^ 2)) atTop (𝓝 1) := by
      rw [← ENNReal.ofReal_one]
      refine (ENNReal.continuous_ofReal.tendsto 1).comp ?_
      have h0 : Tendsto (fun m : ℕ => 1 / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
        have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine hcomp.congr fun m => ?_
        dsimp only [Function.comp_apply]; push_cast; ring
      have hc1 : Tendsto c_seq atTop (𝓝 1) := by
        simpa [c_seq] using tendsto_const_nhds.sub h0
      simpa using hc1.pow 2
    refine le_of_tendsto hc_tendsto (Eventually.of_forall fun m => hbound_c (c_seq m) ?_ ?_)
    · dsimp only [c_seq]
      have h2 : 1 / ((m + 2 : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [one_div_le_one_div (by positivity) (by positivity)]
        exact_mod_cast Nat.le_add_left 2 m
      linarith
    · dsimp only [c_seq]
      have : (0 : ℝ) < 1 / ((m + 2 : ℕ) : ℝ) := by positivity
      linarith
  rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  rwa [mul_comm]

theorem main_proof :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X Z : ℝ≥0 → Ω → ℝ), IsBrownianReal X P → IsBrownianReal Z P →
      IndepFun (fun ω t => X t ω) (fun ω t => Z t ω) P →
      ∀ ρ : ℝ, |ρ| ≤ 1 →
        let mean := ∫⁻ ω, hitting X Z ρ ω ∂P
        (1 / 2 : ℝ≥0∞) ≤ mean ∧ mean ≤ 1 ∧
          (|ρ| = 1 → mean = 1) ∧ (ρ = 0 → mean.toReal = independentMean) := by
  intro Ω _ P _ X Z hX hZ hXZ ρ hρ
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact lintegral_hitting_ge_half hX hZ hXZ hρ
  · exact le_trans (lintegral_mono (hitting_le_hitting1D X Z ρ)) (le_of_eq (lintegral_hitting1D_eq_one hX))
  · intro hρ1
    have heq : hitting X Z ρ = hitting1D X := funext (hitting_eq_hitting1D_of_abs_eq_one X Z hρ1)
    rw [heq]
    exact lintegral_hitting1D_eq_one hX
  · rintro rfl
    exact lintegral_hitting_zero_toReal hX hZ hXZ

end MO91179Work

theorem OMA.solution : type_of% @OMA.S_mo_91179.main := MO91179Work.main_proof
