import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_109_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `RiemannZetaMoments.moment_isEquiv-109.R1.H2.R1.H1`

Proves the exact Conrey–Ghosh amplitude–phase triple-sum expansion and zero-zone excision for
`∫₀ᵀ Re(W(t)³) dt` (`T ≥ 2π`):
1. Splits `((n + 1 : ℕ) : ℂ) ^ (-(1/2 + I * t))` into the real amplitude `(√(n + 1))⁻¹` times the
   oscillatory phase `exp(-I * t * log(n + 1))`.
2. Expands `((W t) ^ 3).re` into the triple sum over `a, b, c < ⌊t / (2π)⌋₊`, combining the real
   divisor/square-root amplitudes and complex exponentials into `tripleSum t`.
3. Proves `IntervalIntegrable` of `((W t) ^ 3).re` on `[0, T]` via piecewise-continuous truncation
   sectors, shows the integral over `[0, 2π]` vanishes since `⌊t / (2π)⌋₊ = 0` on `(0, 2π)`, and
   concludes `∫₀ᵀ Re(W(t)³) dt = ∫_{2π}ᵀ tripleSum t dt`.
-/

namespace OMA.RiemannZetaMomentsTripleSumH1

open Complex Filter Real MeasureTheory Set Topology
open scoped ComplexConjugate

private lemma cpow_neg_half_add_I_mul (n : ℕ) (t : ℝ) :
    ((n + 1 : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) + I * (t : ℂ))) =
      (((Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
        Complex.exp (-I * (t : ℂ) * (Real.log ((n + 1 : ℕ) : ℝ) : ℂ)) := by
  have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hm_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [Complex.cpow_def_of_ne_zero hm_ne, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hm_pos.le]
  have hexp :
      (Real.log ((n + 1 : ℕ) : ℝ) : ℂ) * -((1 / 2 : ℂ) + I * (t : ℂ)) =
        ((-(Real.log ((n + 1 : ℕ) : ℝ) * (1 / 2)) : ℝ) : ℂ) +
          (-I * (t : ℂ) * (Real.log ((n + 1 : ℕ) : ℝ) : ℂ)) := by
    push_cast
    ring
  have hrt :
      Real.exp (-(Real.log ((n + 1 : ℕ) : ℝ) * (1 / 2))) =
        (Real.sqrt ((n + 1 : ℕ) : ℝ))⁻¹ := by
    rw [Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hm_pos]
  rw [hexp, Complex.exp_add, ← Complex.ofReal_exp, hrt]

private lemma cube_term_re (Φ : ℂ) (t : ℝ) (a b c : ℕ) :
    (Φ ^ 3 * ((((a + 1).divisors.card : ℂ) * ((a + 1 : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) + I * (t : ℂ)))) *
      ((((b + 1).divisors.card : ℂ) * ((b + 1 : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) + I * (t : ℂ)))) *
        (((c + 1).divisors.card : ℂ) * ((c + 1 : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) + I * (t : ℂ))))))).re =
      (((a + 1).divisors.card * (b + 1).divisors.card * (c + 1).divisors.card : ℕ) : ℝ) /
        Real.sqrt (((a + 1) * (b + 1) * (c + 1) : ℕ) : ℝ) *
        (Φ ^ 3 * Complex.exp (-I * (t : ℂ) *
          (Real.log (((a + 1) * (b + 1) * (c + 1) : ℕ) : ℝ) : ℂ))).re := by
  let ra : ℝ := ((a + 1 : ℕ) : ℝ)
  let rb : ℝ := ((b + 1 : ℕ) : ℝ)
  let rc : ℝ := ((c + 1 : ℕ) : ℝ)
  have ha : 0 < ra := by positivity
  have hb : 0 < rb := by positivity
  have hc : 0 < rc := by positivity
  have hcast : (((a + 1) * (b + 1) * (c + 1) : ℕ) : ℝ) = ra * rb * rc := by
    dsimp only [ra, rb, rc]
    push_cast
    ring
  have hsqrt : Real.sqrt (((a + 1) * (b + 1) * (c + 1) : ℕ) : ℝ) =
      Real.sqrt ra * Real.sqrt rb * Real.sqrt rc := by
    rw [hcast, Real.sqrt_mul (mul_nonneg ha.le hb.le), Real.sqrt_mul ha.le]
  have hlog : Real.log (((a + 1) * (b + 1) * (c + 1) : ℕ) : ℝ) =
      Real.log ra + Real.log rb + Real.log rc := by
    rw [hcast, Real.log_mul (mul_ne_zero ha.ne' hb.ne') hc.ne', Real.log_mul ha.ne' hb.ne']
  have hexp :
      Complex.exp (-I * (t : ℂ) * (Real.log ra : ℂ)) *
        (Complex.exp (-I * (t : ℂ) * (Real.log rb : ℂ)) *
          Complex.exp (-I * (t : ℂ) * (Real.log rc : ℂ))) =
      Complex.exp (-I * (t : ℂ) *
        (Real.log (((a + 1) * (b + 1) * (c + 1) : ℕ) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, hlog]
    congr 1
    push_cast
    ring
  have hamp :
      (((a + 1).divisors.card : ℝ) * (Real.sqrt ra)⁻¹) *
        ((((b + 1).divisors.card : ℝ) * (Real.sqrt rb)⁻¹) *
          (((c + 1).divisors.card : ℝ) * (Real.sqrt rc)⁻¹)) =
      (((a + 1).divisors.card * (b + 1).divisors.card * (c + 1).divisors.card : ℕ) : ℝ) /
        Real.sqrt (((a + 1) * (b + 1) * (c + 1) : ℕ) : ℝ) := by
    rw [hsqrt, div_eq_mul_inv, mul_inv_rev, mul_inv_rev]
    push_cast
    ring
  rw [cpow_neg_half_add_I_mul a t, cpow_neg_half_add_I_mul b t, cpow_neg_half_add_I_mul c t]
  have hprod :
      Φ ^ 3 * ((((a + 1).divisors.card : ℂ) *
          ((((Real.sqrt ra)⁻¹ : ℝ) : ℂ) * Complex.exp (-I * (t : ℂ) * (Real.log ra : ℂ)))) *
        ((((b + 1).divisors.card : ℂ) *
            ((((Real.sqrt rb)⁻¹ : ℝ) : ℂ) * Complex.exp (-I * (t : ℂ) * (Real.log rb : ℂ)))) *
          (((c + 1).divisors.card : ℂ) *
            ((((Real.sqrt rc)⁻¹ : ℝ) : ℂ) * Complex.exp (-I * (t : ℂ) * (Real.log rc : ℂ)))))) =
      (((((a + 1).divisors.card * (b + 1).divisors.card * (c + 1).divisors.card : ℕ) : ℝ) /
        Real.sqrt (((a + 1) * (b + 1) * (c + 1) : ℕ) : ℝ) : ℝ) : ℂ) *
      (Φ ^ 3 * Complex.exp (-I * (t : ℂ) *
        (Real.log (((a + 1) * (b + 1) * (c + 1) : ℕ) : ℝ) : ℂ))) := by
    rw [← hamp, ← hexp]
    push_cast
    ring
  rw [hprod, Complex.re_ofReal_mul]

private lemma cube_re_eq_tripleSum (t : ℝ) :
    let s := (1 / 2 : ℂ) + I * (t : ℂ)
    let Φ := Gammaℝ s / conj (Gammaℝ s)
    ((Φ * ∑ n ∈ Finset.range ⌊t / (2 * π)⌋₊,
        ((n + 1).divisors.card : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)) ^ 3).re =
      ∑ a ∈ Finset.range ⌊t / (2 * π)⌋₊,
        ∑ b ∈ Finset.range ⌊t / (2 * π)⌋₊,
          ∑ c ∈ Finset.range ⌊t / (2 * π)⌋₊,
            (((a + 1).divisors.card * (b + 1).divisors.card * (c + 1).divisors.card : ℕ) : ℝ) /
              Real.sqrt (((a + 1) * (b + 1) * (c + 1) : ℕ) : ℝ) *
              (Φ ^ 3 * Complex.exp (-I * (t : ℂ) *
                (Real.log (((a + 1) * (b + 1) * (c + 1) : ℕ) : ℝ) : ℂ))).re := by
  dsimp only
  let N := ⌊t / (2 * π)⌋₊
  let s := (1 / 2 : ℂ) + I * (t : ℂ)
  let Φ := Gammaℝ s / conj (Gammaℝ s)
  let f : ℕ → ℂ := fun n => ((n + 1).divisors.card : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)
  have hW : (Φ * ∑ n ∈ Finset.range N, f n) ^ 3 =
      ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, ∑ c ∈ Finset.range N,
        Φ ^ 3 * (f a * (f b * f c)) := by
    rw [mul_pow, pow_three (∑ n ∈ Finset.range N, f n)]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  change ((Φ * ∑ n ∈ Finset.range N, f n) ^ 3).re = _
  rw [hW, Complex.re_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  exact cube_term_re Φ t a b c

private lemma truncation_integrable {F : ℕ → ℝ → ℝ} (hF : ∀ k, Continuous (F k))
    {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => F ⌊t / (2 * π)⌋₊ t) volume 0 T := by
  let n := fun t : ℝ => ⌊t / (2 * π)⌋₊
  have hn : Measurable n := by dsimp [n]; fun_prop
  let B := Finset.range (n T + 1)
  let part := fun k : ℕ => {t : ℝ | n t = k}.indicator (F k)
  have hpart (k : ℕ) : IntervalIntegrable (part k) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    have hk := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).1
      ((hF k).intervalIntegrable (μ := volume) 0 T)
    exact hk.indicator (measurableSet_eq_fun hn measurable_const)
  apply (IntervalIntegrable.sum B (fun k _ => hpart k)).congr
  intro t ht
  rw [uIoc_of_le hT] at ht
  have ht' : n t ∈ B := Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.floor_mono (div_le_div_of_nonneg_right ht.2 (by positivity))))
  rw [Finset.sum_apply, Finset.sum_eq_single (n t)]
  · simp [part, n]
  · intro k _ hk
    simp [part, Ne.symm hk]
  · exact fun h => (h ht').elim

private lemma integral_cube_eq_tripleSum :
    OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H2_R1.H1 := by
  intro T hT
  have hpi2 : (0 : ℝ) ≤ 2 * π := by positivity
  have hT0 : (0 : ℝ) ≤ T := hpi2.trans hT
  let s := fun t : ℝ => (1 / 2 : ℂ) + I * t
  let Wn := fun (N : ℕ) (t : ℝ) =>
    Gammaℝ (s t) / conj (Gammaℝ (s t)) *
      ∑ n ∈ Finset.range N, ((n + 1).divisors.card : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s t)
  let W := fun t : ℝ => Wn ⌊t / (2 * π)⌋₊ t
  have hs : Continuous s := by dsimp [s]; fun_prop
  have hG0 (t : ℝ) : Gammaℝ (s t) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by norm_num [s])
  have hG : Continuous (fun t => Gammaℝ (s t)) := by
    have hi := differentiable_Gammaℝ_inv.continuous.comp hs
    have h := hi.inv₀ (fun t => inv_ne_zero (hG0 t))
    change Continuous (fun t => ((Gammaℝ (s t))⁻¹)⁻¹) at h
    simpa only [inv_inv] using h
  have hw (N : ℕ) : Continuous (Wn N) := by
    apply (hG.div (continuous_conj.comp hG) (fun t => by simpa using hG0 t)).mul
    apply continuous_finsetSum
    intro n _
    apply continuous_const.mul
    exact hs.neg.const_cpow (Or.inl (by exact_mod_cast Nat.succ_ne_zero n))
  have hI : IntervalIntegrable (fun t => ((W t) ^ 3).re) volume 0 T :=
    truncation_integrable (F := fun N t => ((Wn N t) ^ 3).re)
      (fun N => (show Continuous (fun z : ℂ => (z ^ 3).re) by fun_prop).comp (hw N)) hT0
  have hI1 : IntervalIntegrable (fun t => ((W t) ^ 3).re) volume 0 (2 * π) :=
    hI.mono_set (by rw [uIcc_of_le hpi2, uIcc_of_le hT0]; exact Icc_subset_Icc le_rfl hT)
  have hI2 : IntervalIntegrable (fun t => ((W t) ^ 3).re) volume (2 * π) T :=
    hI.mono_set (by rw [uIcc_of_le hT, uIcc_of_le hT0]; exact Icc_subset_Icc hpi2 le_rfl)
  have hzero : (∫ t in (0 : ℝ)..(2 * π), ((W t) ^ 3).re) = 0 := by
    have heq : EqOn (fun t => ((W t) ^ 3).re) (fun _ => (0 : ℝ)) (Ioo 0 (2 * π)) := by
      intro t ht
      have hlt : t / (2 * π) < 1 := (div_lt_one (by positivity)).mpr ht.2
      have hfl : ⌊t / (2 * π)⌋₊ = 0 := Nat.floor_eq_zero.mpr hlt
      simp [W, Wn, hfl]
    rw [intervalIntegral.integral_congr_Ioo_of_le hpi2 heq, intervalIntegral.integral_zero]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
  rw [hzero, zero_add] at hsplit
  change (∫ t in (0 : ℝ)..T, ((W t) ^ 3).re) = _
  rw [← hsplit]
  exact intervalIntegral.integral_congr (fun t _ => cube_re_eq_tripleSum t)

end OMA.RiemannZetaMomentsTripleSumH1

theorem OMA.solution :
    OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H2_R1.H1 :=
  OMA.RiemannZetaMomentsTripleSumH1.integral_cube_eq_tripleSum
