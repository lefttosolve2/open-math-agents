import OMAStatements.S_mo_373562
import Mathlib
open scoped ENNReal

namespace OMA373562

lemma Z1 (t : ℝ) (ht : 1 < t) :
    ENNReal.ofReal (riemannZeta (t : ℂ)).re = ∑' n : ℕ, ENNReal.ofReal ((n : ℝ) ^ (-t)) := by
  have hz := zeta_eq_tsum_one_div_nat_cpow (s := (t : ℂ)) (by simpa using ht)
  have e : ∀ n : ℕ, (1 : ℂ) / (n : ℂ) ^ (t : ℂ) = (((n : ℝ) ^ (-t) : ℝ) : ℂ) := by
    intro n
    rw [Real.rpow_neg (Nat.cast_nonneg n), Complex.ofReal_inv,
      Complex.ofReal_cpow (Nat.cast_nonneg n), one_div]
    simp
  simp only [e] at hz
  rw [hz, ← Complex.ofReal_tsum, Complex.ofReal_re]
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-t)) := Real.summable_nat_rpow.mpr (by linarith)
  exact ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs

lemma neglog_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : -Real.log (1 - x) ≤ 2 * x := by
  have hpos : 0 < 1 - x := by linarith
  have := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at this
  have h2 : (1 - x)⁻¹ - 1 ≤ 2 * x := by
    rw [inv_eq_one_div, div_sub_one hpos.ne', div_le_iff₀ hpos]
    nlinarith
  linarith

lemma Lg (t : ℝ) (ht : 1 < t) :
    ENNReal.ofReal (Real.log (riemannZeta (t : ℂ)).re) =
      ∑' p : ℕ, Set.indicator {p : ℕ | p.Prime}
        (fun p : ℕ => ∑' j : ℕ, ENNReal.ofReal (((p : ℝ) ^ (-t)) ^ (j + 1) / (j + 1))) p := by
  set a : ℕ → ℝ := fun p => -Real.log (1 - (p : ℝ) ^ (-t)) with ha
  have hx : ∀ p : Nat.Primes, 0 ≤ (p : ℝ) ^ (-t) ∧ (p : ℝ) ^ (-t) ≤ 1 / 2 := by
    intro p
    have p2 : (2 : ℝ) ≤ p := by exact_mod_cast p.2.two_le
    refine ⟨by positivity, ?_⟩
    calc (p : ℝ) ^ (-t) ≤ (2 : ℝ) ^ (-t) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) p2 (by linarith)
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by norm_num
  have ha0 : ∀ p : Nat.Primes, 0 ≤ a p := by
    intro p
    obtain ⟨h0, h1⟩ := hx p
    have : Real.log (1 - (p : ℝ) ^ (-t)) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    simp only [ha]; linarith
  have hsum : Summable (fun p : Nat.Primes => a p) := by
    have hs := (Nat.Primes.summable_rpow (r := -t)).mpr (by linarith)
    refine Summable.of_nonneg_of_le ha0 (fun p => ?_) (hs.mul_left 2)
    exact neglog_le _ (hx p).1 (hx p).2
  have hzeta : riemannZeta (t : ℂ) = ((Real.exp (∑' p : Nat.Primes, a p) : ℝ) : ℂ) := by
    rw [← riemannZeta_eulerProduct_exp_log (s := (t : ℂ)) (by simpa using ht)]
    rw [Complex.ofReal_exp, Complex.ofReal_tsum]
    congr 1
    apply tsum_congr
    intro p
    obtain ⟨h0, h1⟩ := hx p
    simp only [ha]
    rw [Complex.ofReal_neg, Complex.ofReal_log (by linarith), Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg _)]
    simp
  rw [hzeta, Complex.ofReal_re, Real.log_exp, ENNReal.ofReal_tsum_of_nonneg ha0 hsum]
  rw [← tsum_subtype {p : ℕ | p.Prime}]
  apply tsum_congr
  intro p
  obtain ⟨h0, h1⟩ := hx p
  have habs : |(p : ℝ) ^ (-t)| < 1 := by rw [abs_of_nonneg h0]; linarith
  have hh := Real.hasSum_pow_div_log_of_abs_lt_one habs
  simp only [ha]
  rw [← hh.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hh.summable]


lemma part2E (t : ℝ) (ht : 1 < t) :
    ∑' n : ℕ, ENNReal.ofReal (ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ t * Real.log n)) =
      ENNReal.ofReal (Real.log (riemannZeta (t : ℂ)).re) := by
  set g : ℕ → ℝ≥0∞ := fun n =>
    ENNReal.ofReal (ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ t * Real.log n)) with hg
  let s : Set (ℕ × ℕ) := {pj | pj.1.Prime}
  let Φ : s → ℕ := fun x => x.1.1 ^ (x.1.2 + 1)
  have hinj : Function.Injective Φ := by
    rintro ⟨⟨p, j⟩, hp⟩ ⟨⟨q, k⟩, hq⟩ h
    obtain ⟨h1, h2⟩ := Nat.Prime.pow_inj hp hq h
    simp only at h1 h2
    subst h1; subst h2; rfl
  have hsupp : Function.support g ⊆ Set.range Φ := by
    intro n hn
    have hΛ : ArithmeticFunction.vonMangoldt n ≠ 0 := by
      intro h0; apply hn; simp [hg, h0]
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
    exact ⟨⟨(p, k - 1), hp⟩, by simp [Φ, Nat.sub_add_cancel hk]⟩
  rw [← hinj.tsum_eq hsupp, tsum_subtype s (fun x => g (x.1 ^ (x.2 + 1))), ENNReal.tsum_prod',
    Lg t ht]
  apply tsum_congr; intro p
  rw [Set.indicator_apply]
  by_cases hp : p.Prime
  · simp only [Set.mem_ofPred_eq, hp, if_true]
    apply tsum_congr; intro j
    rw [Set.indicator_apply, if_pos (show (p, j) ∈ s from hp)]
    simp only [hg]
    congr 1
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
    have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    push_cast
    rw [Real.log_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hp0.le]
    rw [show -t * ((j + 1 : ℕ) : ℝ) = -(((j + 1 : ℕ) : ℝ) * t) by ring, Real.rpow_neg hp0.le]
    have hq : 0 < (p : ℝ) ^ (((j + 1 : ℕ) : ℝ) * t) := by positivity
    push_cast
    field_simp
  · simp only [Set.mem_ofPred_eq, hp, if_false]
    apply ENNReal.tsum_eq_zero.mpr; intro j
    rw [Set.indicator_apply, if_neg (show (p, j) ∉ s from hp)]

lemma g_nonneg (t : ℝ) (n : ℕ) :
    0 ≤ ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ t * Real.log n) :=
  div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (mul_nonneg (by positivity) (Real.log_natCast_nonneg n))

lemma g_le (t : ℝ) (n : ℕ) :
    ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ t * Real.log n) ≤ (n : ℝ) ^ (-t) := by
  rcases eq_or_lt_of_le (Real.log_natCast_nonneg n) with h | h
  · rw [← h, mul_zero, div_zero]; positivity
  · have hn : (1 : ℝ) < n := by
      by_contra hc; push Not at hc
      have := Real.log_nonpos (Nat.cast_nonneg n) hc; linarith
    have hnt : 0 < (n : ℝ) ^ t := by positivity
    rw [div_le_iff₀ (mul_pos hnt h), Real.rpow_neg (by positivity)]
    have := ArithmeticFunction.vonMangoldt_le_log (n := n)
    calc ArithmeticFunction.vonMangoldt n ≤ Real.log n := this
      _ = ((n : ℝ) ^ t)⁻¹ * ((n : ℝ) ^ t * Real.log n) := by field_simp

lemma g_summable (t : ℝ) (ht : 1 < t) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ t * Real.log n)) :=
  Summable.of_nonneg_of_le (g_nonneg t) (g_le t) (Real.summable_nat_rpow.mpr (by linarith))

lemma part2 (t : ℝ) (ht : 1 < t) :
    ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ t * Real.log n) =
      Real.log (riemannZeta (t : ℂ)).re := by
  have h := part2E t ht
  rw [← ENNReal.ofReal_tsum_of_nonneg (g_nonneg t) (g_summable t ht)] at h
  have hz : 1 ≤ (riemannZeta (t : ℂ)).re := by
    have h1 := ENNReal.le_tsum (f := fun n : ℕ => ENNReal.ofReal ((n : ℝ) ^ (-t))) 1
    rw [← Z1 t ht] at h1
    simp only [Nat.cast_one, Real.one_rpow, ENNReal.ofReal_one] at h1
    exact ENNReal.one_le_ofReal.mp h1
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg (g_nonneg t)) (Real.log_nonneg hz)).mp h

open MeasureTheory in
lemma part1 (δ : ℝ) (hδ : 0 < δ) :
    δ * (∫ x in Set.Ioi (1 : ℝ),
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log n)) *
        x ^ (-(δ + 1))) =
      ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ (1 + δ) * Real.log n) := by
  set c : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log n) with hc
  have c0 : ∀ n, 0 ≤ c n := fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (mul_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg n))
  have c01 : ∀ n, n ≤ 1 → c n = 0 := by
    intro n hn
    interval_cases n <;> simp [hc, ArithmeticFunction.vonMangoldt_apply_one]
  set F : ℕ → ℝ → ℝ := fun n x =>
    Set.indicator (Set.Ici (n : ℝ)) (fun x => c n * x ^ (-(δ + 1))) x with hF
  have hpt : Set.EqOn (fun x : ℝ => (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, c n) * x ^ (-(δ + 1)))
      (fun x => ∑' n, F n x) (Set.Ioi 1) := by
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := le_of_lt (lt_trans one_pos hx)
    simp only
    rw [tsum_eq_sum (s := Finset.range (⌊x⌋₊ + 1))]
    · rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), ← Finset.Ico_succ_right_eq_Icc,
        Finset.sum_mul]
      have h0 : F 0 x = 0 := by simp [hF, c01 0 (by omega)]
      rw [h0, zero_add]
      apply Finset.sum_congr rfl
      intro n hn
      have hn' : n ≤ ⌊x⌋₊ := by simp at hn; omega
      have : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0).mp hn'
      simp [hF, Set.indicator_apply, this]
    · intro n hn
      have hn' : ⌊x⌋₊ < n := by simp at hn; omega
      have : x < n := (Nat.floor_lt hx0).mp hn'
      simp [hF, Set.indicator_apply, not_le.mpr this]
  have hF0 : ∀ n x, 0 ≤ F n x := by
    intro n x
    simp only [hF, Set.indicator_apply]
    split_ifs with h
    · have : (0 : ℝ) ≤ x := le_trans (Nat.cast_nonneg n) h
      exact mul_nonneg (c0 n) (Real.rpow_nonneg this _)
    · exact le_rfl
  have hFi : ∀ n, IntegrableOn (F n) (Set.Ioi 1) := by
    intro n
    have := ((integrableOn_Ioi_rpow_of_lt (a := -(δ + 1)) (by linarith) one_pos).const_mul (c n))
    exact this.indicator measurableSet_Ici
  have hint : ∀ n, ∫ x in Set.Ioi 1, F n x = c n * ((n : ℝ) ^ (-δ) / δ) := by
    intro n
    by_cases hn : n ≤ 1
    · simp [hF, c01 n hn]
    · push Not at hn
      have hn2 : (1 : ℝ) < n := by exact_mod_cast hn
      rw [hF, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
        Set.inter_eq_left.mpr (Set.Ici_subset_Ioi.mpr hn2), integral_Ici_eq_integral_Ioi,
        integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by linarith)]
      rw [show -(δ + 1) + 1 = -δ by ring]
      field_simp
  have hterm : ∀ n : ℕ, c n * ((n : ℝ) ^ (-δ) / δ) =
      ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ (1 + δ) * Real.log n) / δ := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hc]
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [hc, Real.rpow_add hn0, Real.rpow_one, Real.rpow_neg hn0.le]
      simp only
      rcases eq_or_lt_of_le (Real.log_natCast_nonneg n) with h | h
      · rw [← h]; simp
      · have : 0 < (n : ℝ) ^ δ := by positivity
        field_simp
  have hsum : Summable (fun n : ℕ => c n * ((n : ℝ) ^ (-δ) / δ)) := by
    simp only [hterm]
    exact (g_summable (1 + δ) (by linarith)).div_const δ
  rw [setIntegral_congr_fun measurableSet_Ioi hpt]
  rw [integral_tsum (fun n => (hFi n).aestronglyMeasurable) ?fin]
  · simp only [hint, hterm]
    rw [tsum_div_const, mul_div_cancel₀ _ hδ.ne']
  · have e : ∀ n, ∫⁻ x in Set.Ioi 1, ‖F n x‖ₑ = ENNReal.ofReal (c n * ((n : ℝ) ^ (-δ) / δ)) := by
      intro n
      rw [← hint n, ofReal_integral_eq_lintegral_ofReal (hFi n) (ae_of_all _ (hF0 n))]
      apply lintegral_congr; intro x
      exact Real.enorm_eq_ofReal (hF0 n x)
    simp only [e]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by have := c0 n; positivity) hsum]
    exact ENNReal.ofReal_ne_top

end OMA373562

theorem OMA.solution : type_of% @OMA.S_mo_373562.main := by
  intro δ hδ
  refine ⟨OMA373562.part1 δ hδ, ?_⟩
  have := OMA373562.part2 (1 + δ) (by linarith)
  simpa [add_comm] using this
