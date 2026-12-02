import OMAStatements.S_mo_194124
import Mathlib

namespace W254
open ArithmeticFunction

lemma sum_moeb (n : ℕ) : ∑ d ∈ n.divisors, (moebius d : ℝ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun F : ArithmeticFunction ℝ => F n) (coe_moebius_mul_coe_zeta (R := ℝ))
  simp only [coe_mul_zeta_apply, intCoe_apply] at h
  rw [h, ArithmeticFunction.one_apply]

lemma key (f : ℕ+ → ℝ) (hf : Summable (fun c : ℕ+ × ℕ+ => f (c.1 * c.2))) :
    ∑' c : ℕ+ × ℕ+, (moebius (c.2 : ℕ) : ℝ) * f (c.1 * c.2) = f 1 := by
  have hs : Summable (fun c : ℕ+ × ℕ+ => (moebius (c.2 : ℕ) : ℝ) * f (c.1 * c.2)) := by
    refine Summable.of_norm_bounded hf.abs (fun c => ?_)
    have : |(moebius (c.2 : ℕ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    rw [norm_mul]
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (f (c.1 * c.2))]
  rw [← sigmaAntidiagonalEquivProd.tsum_eq]
  have hs2 := sigmaAntidiagonalEquivProd.summable_iff.mpr hs
  have hts := hs2.tsum_sigma
  simp only [Function.comp_apply] at hts
  rw [hts]
  have : ∀ n : ℕ+, ∑' x : Nat.divisorsAntidiagonal n,
      (moebius (sigmaAntidiagonalEquivProd ⟨n, x⟩).2 : ℝ) * f ((sigmaAntidiagonalEquivProd ⟨n, x⟩).1 * (sigmaAntidiagonalEquivProd ⟨n, x⟩).2)
      = if n = 1 then f 1 else 0 := by
    intro n
    rw [tsum_fintype]
    have e : ∀ x : Nat.divisorsAntidiagonal n,
        (moebius (sigmaAntidiagonalEquivProd ⟨n, x⟩).2 : ℝ) * f ((sigmaAntidiagonalEquivProd ⟨n, x⟩).1 * (sigmaAntidiagonalEquivProd ⟨n, x⟩).2)
        = (moebius x.1.2 : ℝ) * f n := by
      intro x
      have h1 := divisorsAntidiagonalFactors_eq x
      simp only [sigmaAntidiagonalEquivProd, Equiv.coe_fn_mk]
      congr 2
      exact PNat.eq (by rw [PNat.mul_coe]; exact h1)
    simp only [e, ← Finset.sum_mul]
    rw [Finset.univ_eq_attach, Finset.sum_attach (Nat.divisorsAntidiagonal n) (fun x => (moebius x.2 : ℝ)),
      Nat.sum_divisorsAntidiagonal' (fun _ y => (moebius y : ℝ)), sum_moeb]
    by_cases hn : n = 1
    · subst hn; simp
    · have : (n : ℕ) ≠ 1 := fun h => hn (PNat.eq h)
      simp [hn, this]
  rw [tsum_congr this, tsum_ite_eq]

end W254

namespace W254
open ArithmeticFunction

lemma part3 (y : ℝ) (hy : 0 < y) :
    HasSum (fun m : ℕ+ => OMA.S_mo_194124.mobiusSeries ((m : ℝ) * y)) (Real.exp (-y)) := by
  set r := Real.exp (-y) with hr
  have hr1 : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hsum : Summable (fun c : ℕ+ × ℕ+ => (fun j : ℕ+ => r ^ (j : ℕ)) (c.1 * c.2)) := by
    have := summable_prod_mul_pow (𝕜 := ℝ) 0 hr1
    simpa [PNat.mul_coe] using this
  have hk := key (fun j : ℕ+ => r ^ (j : ℕ)) hsum
  have hs : Summable (fun c : ℕ+ × ℕ+ => (moebius (c.2 : ℕ) : ℝ) * r ^ ((c.1 * c.2 : ℕ+) : ℕ)) := by
    refine Summable.of_norm_bounded hsum.abs (fun c => ?_)
    have : |(moebius (c.2 : ℕ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    rw [norm_mul]
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (r ^ ((c.1 * c.2 : ℕ+) : ℕ))]
  have h1 := hs.hasSum.prod_fiberwise (fun b => (hs.prod_factor b).hasSum)
  rw [hk] at h1
  simp only [PNat.one_coe, pow_one] at h1
  convert h1 using 1
  funext m
  unfold OMA.S_mo_194124.mobiusSeries
  congr 1
  funext n
  congr 1
  rw [hr, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

end W254

namespace W254
open ArithmeticFunction MeasureTheory Set

lemma gint (s : ℂ) (hs : 0 < s.re) (n : ℕ+) :
    ∫ y : ℝ in Ioi 0, (y : ℂ) ^ (s - 1) * Complex.exp (-((n : ℝ) * y)) =
      (1 / ((n : ℝ) : ℂ)) ^ s * Complex.Gamma s :=
  Complex.integral_cpow_mul_exp_neg_mul_Ioi hs (by positivity)

lemma gint_integrable (s : ℂ) (hs : 0 < s.re) (n : ℕ+) :
    IntegrableOn (fun y : ℝ => (y : ℂ) ^ (s - 1) * Complex.exp (-((n : ℝ) * y))) (Ioi 0) := by
  by_contra h
  have h0 := integral_undef h
  rw [gint s hs n] at h0
  refine mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos hs) h0
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by simp))

lemma gint_norm (s : ℂ) (hs : 0 < s.re) (n : ℕ+) :
    ∫ y : ℝ in Ioi 0, ‖(y : ℂ) ^ (s - 1) * Complex.exp (-((n : ℝ) * y))‖ =
      (1 / (n : ℝ)) ^ s.re * Real.Gamma s.re := by
  rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi hs (by positivity)]
  refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
  congr 1
  rw [Complex.norm_exp]; simp

lemma summable_pnat_rpow (σ : ℝ) (hσ : 1 < σ) : Summable (fun n : ℕ+ => (1 / (n : ℝ)) ^ σ) := by
  have h := (Real.summable_one_div_nat_rpow.mpr hσ).comp_injective PNat.coe_injective
  refine h.congr (fun n => ?_)
  simp only [Function.comp_apply]
  rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow]

lemma mellin_series (s : ℂ) (hs : 1 < s.re) (a : ℕ+ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) :
    ∫ y : ℝ in Ioi 0, ∑' n : ℕ+, a n * ((y : ℂ) ^ (s - 1) * Complex.exp (-((n : ℝ) * y))) =
      ∑' n : ℕ+, a n * ((1 / ((n : ℝ) : ℂ)) ^ s * Complex.Gamma s) := by
  have hs0 : 0 < s.re := by linarith
  rw [← integral_tsum_of_summable_integral_norm]
  · congr 1; funext n
    rw [integral_const_mul, gint s hs0 n]
  · intro n
    exact (gint_integrable s hs0 n).const_mul (a n)
  · have : ∀ n : ℕ+, ∫ y : ℝ in Ioi 0, ‖a n * ((y : ℂ) ^ (s - 1) * Complex.exp (-((n : ℝ) * y)))‖
        = ‖a n‖ * ((1 / (n : ℝ)) ^ s.re * Real.Gamma s.re) := by
      intro n
      simp_rw [norm_mul (a n)]
      rw [integral_const_mul, ← gint_norm s hs0 n]
    simp_rw [this]
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((summable_pnat_rpow s.re hs).mul_right (Real.Gamma s.re))
    exact mul_le_of_le_one_left (by positivity) (ha n)

end W254

namespace W254
open ArithmeticFunction MeasureTheory Set

lemma geom (x : ℝ) (hx : 0 < x) : 1 / (Real.exp x - 1) = ∑' k : ℕ+, Real.exp (-((k : ℝ) * x)) := by
  have hr0 : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
  have hr1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have e : ∀ k : ℕ+, Real.exp (-((k : ℝ) * x)) = Real.exp (-x) ^ (k : ℕ) := by
    intro k; rw [← Real.exp_nat_mul]; congr 1; ring
  simp_rw [e]
  rw [tsum_pnat_eq_tsum_succ (f := fun n => Real.exp (-x) ^ n)]
  simp_rw [pow_succ]
  rw [tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1]
  have h1 : Real.exp x - 1 ≠ 0 := by
    have := Real.add_one_lt_exp hx.ne'; linarith
  have h2 : 1 - Real.exp (-x) ≠ 0 := by linarith
  rw [Real.exp_neg]
  have h3 : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  field_simp

lemma lser (f : ℕ → ℂ) (s : ℂ) :
    ∑' n : ℕ+, f n * ((1 / ((n : ℝ) : ℂ)) ^ s * Complex.Gamma s) = LSeries f s * Complex.Gamma s := by
  rw [LSeries, ← tsum_pnat_eq_tsum_of_eq_zero (LSeries.term_zero f s), ← tsum_mul_right]
  congr 1; funext n
  rw [LSeries.term_of_ne_zero (by simp), Complex.ofReal_natCast, one_div,
    Complex.inv_cpow _ _ (by simp [Real.pi_ne_zero.symm])]
  ring

lemma part1 (s : ℂ) (hs : 1 < s.re) :
    (∫ x : ℝ in Ioi 0, ∫ y : ℝ in Ioi 0,
        ((x * y : ℝ) : ℂ) ^ (s - 1) / (Real.exp x - 1 : ℝ) * OMA.S_mo_194124.mobiusSeries y) =
        Complex.Gamma s ^ 2 := by
  set IM := ∑' n : ℕ+, (moebius (n : ℕ) : ℂ) * ((1 / ((n : ℝ) : ℂ)) ^ s * Complex.Gamma s) with hIM
  have hin : ∀ x ∈ Ioi (0 : ℝ), (∫ y : ℝ in Ioi 0,
        ((x * y : ℝ) : ℂ) ^ (s - 1) / (Real.exp x - 1 : ℝ) * OMA.S_mo_194124.mobiusSeries y) =
        (∑' k : ℕ+, (1 : ℂ) * ((x : ℂ) ^ (s - 1) * Complex.exp (-((k : ℝ) * x)))) * IM := by
    intro x hx
    have hx' : (0 : ℝ) < x := hx
    have e1 : ∀ y ∈ Ioi (0 : ℝ), ((x * y : ℝ) : ℂ) ^ (s - 1) / (Real.exp x - 1 : ℝ) *
        OMA.S_mo_194124.mobiusSeries y =
        ((x : ℂ) ^ (s - 1) / (Real.exp x - 1 : ℝ)) * ∑' n : ℕ+, (moebius (n : ℕ) : ℂ) *
          ((y : ℂ) ^ (s - 1) * Complex.exp (-((n : ℝ) * y))) := by
      intro y hy
      have hy' : (0 : ℝ) < y := hy
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx'.le hy'.le]
      unfold OMA.S_mo_194124.mobiusSeries
      rw [Complex.ofReal_tsum, mul_div_right_comm, mul_assoc, ← tsum_mul_left]
      congr 1; congr 1; funext n
      push_cast; rw [neg_mul]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi e1, integral_const_mul,
      mellin_series s hs _ (fun n => by exact_mod_cast abs_moebius_le_one)]
    congr 1
    rw [div_eq_mul_one_div, ← Complex.ofReal_one, ← Complex.ofReal_div, geom x hx',
      Complex.ofReal_tsum, ← tsum_mul_left]
    congr 1; funext k
    push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hin, integral_mul_const,
    mellin_series s hs _ (fun n => by simp)]
  have h1 := lser 1 s
  have h2 := lser (fun n => (moebius n : ℂ)) s
  simp only [Pi.one_apply] at h1
  rw [h1, hIM, h2]
  have := LSeries_one_mul_Lseries_moebius hs
  linear_combination (Complex.Gamma s) ^ 2 * this

end W254

namespace W254
open ArithmeticFunction MeasureTheory Set

noncomputable def KK : ℝ := ∫ t : ℝ in Ioi 0, Real.exp (-t) * t ^ ((2 : ℝ) - 1)

lemma hbound (a c t : ℝ) (ha : 1 ≤ a) (hc : 0 < c) (ht : 0 < t) :
    Real.exp (-(a * t)) * Real.exp (-(c / t)) / t ≤ (2 / c ^ 2) * (Real.exp (-t) * t ^ ((2 : ℝ) - 1)) := by
  have h1 : Real.exp (-(a * t)) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by nlinarith)
  have h2 : (c / t) ^ 2 / 2 ≤ Real.exp (c / t) := by
    have := Real.quadratic_le_exp_of_nonneg (x := c / t) (by positivity)
    have : 0 ≤ c / t := by positivity
    nlinarith
  have h3 : Real.exp (-(c / t)) ≤ 2 * t ^ 2 / c ^ 2 := by
    rw [Real.exp_neg]
    have hp : 0 < (c / t) ^ 2 / 2 := by positivity
    calc (Real.exp (c / t))⁻¹ ≤ ((c / t) ^ 2 / 2)⁻¹ := inv_anti₀ hp h2
      _ = 2 * t ^ 2 / c ^ 2 := by field_simp
  have e : t ^ ((2 : ℝ) - 1) = t := by norm_num
  rw [e]
  calc Real.exp (-(a * t)) * Real.exp (-(c / t)) / t ≤ Real.exp (-t) * (2 * t ^ 2 / c ^ 2) / t := by
        gcongr
    _ = (2 / c ^ 2) * (Real.exp (-t) * t) := by field_simp

lemma hint (a c : ℝ) (ha : 1 ≤ a) (hc : 0 < c) :
    IntegrableOn (fun t => Real.exp (-(a * t)) * Real.exp (-(c / t)) / t) (Ioi 0) ∧
    ∫ t in Ioi 0, Real.exp (-(a * t)) * Real.exp (-(c / t)) / t ≤ 2 / c ^ 2 * KK := by
  have hG := (Real.GammaIntegral_convergent (s := 2) (by norm_num)).const_mul (2 / c ^ 2)
  have hI : IntegrableOn (fun t => Real.exp (-(a * t)) * Real.exp (-(c / t)) / t) (Ioi 0) := by
    refine Integrable.mono' hG (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (fun t ht => ?_))
    have ht' : (0 : ℝ) < t := ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hbound a c t ha hc ht'
  refine ⟨hI, ?_⟩
  rw [KK, ← integral_const_mul]
  exact setIntegral_mono_on hI hG measurableSet_Ioi (fun t ht => hbound a c t ha hc ht)

noncomputable def gg (c : ℝ) : ℝ := ∫ t in Ioi 0, Real.exp (-t - c / t) / t

lemma gg_eq (c : ℝ) : gg c = ∫ t in Ioi 0, Real.exp (-(1 * t)) * Real.exp (-(c / t)) / t := by
  unfold gg
  congr 1; funext t
  rw [one_mul, ← Real.exp_add]; ring_nf

lemma gg_nonneg (c : ℝ) : 0 ≤ gg c :=
  setIntegral_nonneg measurableSet_Ioi (fun t ht => by have : (0:ℝ) < t := ht; positivity)

lemma int_kn (k n : ℕ+) (u : ℝ) (hu : 0 < u) :
    ∫ x in Ioi 0, Real.exp (-((k : ℝ) * x)) * Real.exp (-((n : ℝ) * u / x)) / x
      = gg (((k * n : ℕ+) : ℕ) * u) := by
  have hk : (0 : ℝ) < k := by positivity
  have := integral_comp_mul_left_Ioi (fun t => Real.exp (-t - ((k * n : ℕ+) : ℕ) * u / t) / t) 0 hk
  rw [mul_zero] at this
  unfold gg
  calc _ = ∫ x in Ioi 0, (k : ℝ) * (fun t => Real.exp (-t - ((k * n : ℕ+) : ℕ) * u / t) / t) ((k : ℝ) * x) := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
        have hx' : (0 : ℝ) < x := hx
        simp only
        rw [show (((k * n : ℕ+) : ℕ) : ℝ) * u / ((k : ℝ) * x) = (n : ℝ) * u / x by
          push_cast; field_simp, sub_eq_add_neg, Real.exp_add]
        field_simp
    _ = (k : ℝ) * ((k : ℝ)⁻¹ • ∫ t in Ioi 0, Real.exp (-t - ((k * n : ℕ+) : ℕ) * u / t) / t) := by
        rw [integral_const_mul, this]
    _ = _ := by rw [smul_eq_mul]; field_simp

end W254

namespace W254
open ArithmeticFunction MeasureTheory Set

lemma sum_bound (u : ℝ) (hu : 0 < u) :
    Summable (fun z : ℕ+ × ℕ+ => 2 / ((((z.1 * z.2 : ℕ+) : ℕ) : ℝ) * u) ^ 2 * KK) := by
  have h1 : Summable (fun k : ℕ+ => 1 / ((k : ℕ) : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective PNat.coe_injective
  have h2 : Summable (fun k : ℕ+ => ‖1 / ((k : ℕ) : ℝ) ^ 2‖) := h1.norm
  have h3 := (summable_mul_of_summable_norm h2 h2).mul_left (2 / u ^ 2 * KK)
  refine h3.congr (fun z => ?_)
  push_cast
  field_simp

lemma geom_sum (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) : Summable (fun k : ℕ+ => r ^ (k : ℕ)) :=
  (summable_geometric_of_lt_one h0 h1).comp_injective PNat.coe_injective

lemma part2 (u : ℝ) (hu : 0 < u) :
    (∫ x : ℝ in Ioi 0, OMA.S_mo_194124.mobiusSeries (u / x) / (Real.exp x - 1) / x) =
      ∫ t : ℝ in Ioi 0, Real.exp (-t - u / t) / t := by
  set F : ℕ+ × ℕ+ → ℝ → ℝ := fun z x => (moebius (z.2 : ℕ) : ℝ) *
    (Real.exp (-((z.1 : ℝ) * x)) * Real.exp (-((z.2 : ℝ) * u / x)) / x) with hF
  have hpt : ∀ x ∈ Ioi (0 : ℝ), OMA.S_mo_194124.mobiusSeries (u / x) / (Real.exp x - 1) / x
      = ∑' z, F z x := by
    intro x hx
    have hx' : (0 : ℝ) < x := hx
    have eA : ∀ k : ℕ+, Real.exp (-((k : ℝ) * x)) = Real.exp (-x) ^ (k : ℕ) := by
      intro k; rw [← Real.exp_nat_mul]; congr 1; ring
    have eB : ∀ n : ℕ+, Real.exp (-(n : ℝ) * (u / x)) = Real.exp (-(u / x)) ^ (n : ℕ) := by
      intro n; rw [← Real.exp_nat_mul]; congr 1; ring
    have hA : Summable (fun k : ℕ+ => ‖Real.exp (-((k : ℝ) * x))‖) := by
      simp_rw [eA]
      exact (geom_sum _ (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))).norm
    have hB : Summable (fun n : ℕ+ => ‖(moebius (n : ℕ) : ℝ) * Real.exp (-(n : ℝ) * (u / x))‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        (geom_sum _ (Real.exp_pos (-(u / x))).le (Real.exp_lt_one_iff.mpr (by
          have : 0 < u / x := by positivity
          linarith)))
      rw [norm_mul, eB]
      simp only [Real.norm_eq_abs]
      rw [abs_of_pos (pow_pos (Real.exp_pos _) _)]
      have : |(moebius (n : ℕ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      exact mul_le_of_le_one_left (by positivity) this
    unfold OMA.S_mo_194124.mobiusSeries
    rw [div_eq_mul_one_div _ (Real.exp x - 1), mul_comm, geom x hx',
      tsum_mul_tsum_of_summable_norm hA hB, ← tsum_div_const]
    congr 1; funext z
    simp only [hF]
    rw [neg_mul, mul_div_assoc]
    ring
  have hint1 : ∀ z : ℕ+ × ℕ+, Integrable (F z) (volume.restrict (Ioi 0)) := by
    intro z
    exact (hint (z.1 : ℝ) ((z.2 : ℝ) * u) (by exact_mod_cast (PNat.one_le z.1)) (by positivity)).1.const_mul _
  have hnorm : ∀ z : ℕ+ × ℕ+, ∫ x in Ioi 0, ‖F z x‖ =
      |(moebius (z.2 : ℕ) : ℝ)| * gg ((((z.1 * z.2 : ℕ+) : ℕ) : ℝ) * u) := by
    intro z
    rw [← int_kn z.1 z.2 u hu, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx' : (0 : ℝ) < x := hx
    simp only [hF]
    rw [norm_mul]
    simp only [Real.norm_eq_abs]
    rw [abs_of_pos (a := Real.exp (-((z.1 : ℝ) * x)) * Real.exp (-((z.2 : ℝ) * u / x)) / x) (by positivity)]
  have hval : ∀ z : ℕ+ × ℕ+, ∫ x in Ioi 0, F z x =
      (moebius (z.2 : ℕ) : ℝ) * gg ((((z.1 * z.2 : ℕ+) : ℕ) : ℝ) * u) := by
    intro z
    rw [← int_kn z.1 z.2 u hu, ← integral_const_mul]
  have gb : ∀ z : ℕ+ × ℕ+, gg ((((z.1 * z.2 : ℕ+) : ℕ) : ℝ) * u) ≤
      2 / ((((z.1 * z.2 : ℕ+) : ℕ) : ℝ) * u) ^ 2 * KK := by
    intro z
    rw [gg_eq]
    exact (hint 1 _ le_rfl (by positivity)).2
  have hsg : Summable (fun z : ℕ+ × ℕ+ => gg ((((z.1 * z.2 : ℕ+) : ℕ) : ℝ) * u)) :=
    Summable.of_nonneg_of_le (fun z => gg_nonneg _) gb (sum_bound u hu)
  have hsum : Summable (fun z : ℕ+ × ℕ+ => ∫ x in Ioi 0, ‖F z x‖) := by
    simp_rw [hnorm]
    refine Summable.of_nonneg_of_le (fun z => mul_nonneg (abs_nonneg _) (gg_nonneg _)) (fun z => ?_) hsg
    have : |(moebius (z.2 : ℕ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    exact mul_le_of_le_one_left (gg_nonneg _) this
  rw [setIntegral_congr_fun measurableSet_Ioi hpt,
    ← integral_tsum_of_summable_integral_norm hint1 hsum]
  simp_rw [hval]
  have hk := key (fun j : ℕ+ => gg (((j : ℕ) : ℝ) * u)) hsg
  rw [hk]
  simp [gg]

end W254

theorem OMA.solution : type_of% @OMA.S_mo_194124.main :=
  ⟨fun s hs => W254.part1 s hs, fun u hu => W254.part2 u hu, fun y hy => W254.part3 y hy⟩
