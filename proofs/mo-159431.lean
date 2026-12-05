import OMAStatements.S_mo_159431
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace MLRPOrderStatsCounterexample

open OMA.S_mo_159431 MeasureTheory Filter Topology Real

noncomputable def sig (t : ℝ) : ℝ := (1 + Real.exp (-t))⁻¹

noncomputable def sig' (t : ℝ) : ℝ := Real.exp (-t) * (1 + Real.exp (-t))⁻¹ ^ 2

lemma sig_pos (t : ℝ) : 0 < sig t := by
  unfold sig
  positivity

lemma sig_lt_one (t : ℝ) : sig t < 1 := by
  unfold sig
  rw [inv_lt_one_iff₀]
  right
  have : 0 < Real.exp (-t) := Real.exp_pos (-t)
  linarith

lemma sig_strictMono : StrictMono sig := by
  intro a b hab
  unfold sig
  have ha : 0 < 1 + Real.exp (-a) := by positivity
  have hb : 0 < 1 + Real.exp (-b) := by positivity
  rw [inv_lt_inv₀ ha hb]
  have : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.mpr (neg_lt_neg hab)
  linarith

lemma sig'_pos (t : ℝ) : 0 < sig' t := by
  unfold sig'
  positivity

lemma sig'_even (t : ℝ) : sig' (-t) = sig' t := by
  unfold sig'
  have he : Real.exp (-t) ≠ 0 := Real.exp_ne_zero (-t)
  have h1 : 1 + Real.exp (-t) ≠ 0 := by positivity
  have h2 : 1 + Real.exp (- -t) ≠ 0 := by positivity
  rw [neg_neg, Real.exp_neg]
  field_simp
  ring

lemma hasDerivAt_sig (t : ℝ) : HasDerivAt sig (sig' t) t := by
  have h1 : HasDerivAt (fun s : ℝ => 1 + Real.exp (-s)) (-Real.exp (-t)) t := by
    have h0 := (hasDerivAt_neg t).exp
    simpa using h0.const_add (1 : ℝ)
  have hne : 1 + Real.exp (-t) ≠ 0 := by positivity
  have h2 := h1.inv hne
  have heq : -(-Real.exp (-t)) / (1 + Real.exp (-t)) ^ 2 = sig' t := by
    unfold sig'
    field_simp
  rwa [heq] at h2

lemma hasDerivAt_sig_pow (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s => sig s ^ (k + 1) / (k + 1 : ℝ)) (sig t ^ k * sig' t) t := by
  have h := ((hasDerivAt_sig t).pow (k + 1)).div_const (k + 1 : ℝ)
  simp only [Nat.add_sub_cancel] at h
  have heq : (↑(k + 1) * sig t ^ k * sig' t) / (k + 1 : ℝ) = sig t ^ k * sig' t := by
    have hk : (k + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  rwa [heq] at h

lemma tendsto_sig_atBot : Tendsto sig atBot (𝓝 0) := by
  unfold sig
  have h1 : Tendsto (fun t : ℝ => -t) atBot atTop := tendsto_neg_atBot_atTop
  have h2 : Tendsto (fun t : ℝ => Real.exp (-t)) atBot atTop := Real.tendsto_exp_atTop.comp h1
  have h3 : Tendsto (fun t : ℝ => 1 + Real.exp (-t)) atBot atTop :=
    tendsto_atTop_add_const_left atBot 1 h2
  exact tendsto_inv_atTop_zero.comp h3

lemma tendsto_sig_atTop : Tendsto sig atTop (𝓝 1) := by
  unfold sig
  have h1 : Tendsto (fun t : ℝ => -t) atTop atBot := tendsto_neg_atTop_atBot
  have h2 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp h1
  have h3 : Tendsto (fun t : ℝ => 1 + Real.exp (-t)) atTop (𝓝 (1 + 0)) := h2.const_add 1
  rw [add_zero] at h3
  simpa using h3.inv₀ one_ne_zero

lemma integrable_sig' : Integrable sig' := by
  have hIoi : IntegrableOn sig' (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hasDerivAt_sig x)
      (fun x _ => (sig'_pos x).le) tendsto_sig_atTop
  have hIic : IntegrableOn sig' (Set.Iic 0) := by
    have hcomp : IntegrableOn (fun x => sig' (-x)) (Set.Ici 0) := by
      have h1 : IntegrableOn sig' (Set.Ici 0) := by
        simpa [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici] using hIoi
      exact h1.congr_fun (fun x _ => (sig'_even x).symm) measurableSet_Ici
    have hneg := hcomp.comp_neg
    have hpre : -Set.Ici (0 : ℝ) = Set.Iic 0 := by
      ext x
      simp
    simpa [hpre] using hneg
  have hunion := hIic.union hIoi
  rwa [Set.Iic_union_Ioi, integrableOn_univ] at hunion

lemma integrable_sig_pow (k : ℕ) : Integrable (fun t => sig t ^ k * sig' t) := by
  refine integrable_sig'.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
  · have hc1 : Continuous sig :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_sig t).continuousAt
    have hc2 : Continuous sig' := by
      unfold sig'
      refine (Real.continuous_exp.comp continuous_neg).mul ?_
      exact ((continuous_const.add (Real.continuous_exp.comp continuous_neg)).inv₀
        (fun x => by dsimp; have := Real.exp_pos (-x); linarith)).pow 2
    exact ((hc1.pow k).mul hc2).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (sig_pos t).le k) (sig'_pos t).le)]
    have h1 : sig t ^ k ≤ 1 := pow_le_one₀ (sig_pos t).le (sig_lt_one t).le
    nlinarith [sig'_pos t]

lemma integral_sig_pow (k : ℕ) : ∫ t : ℝ, sig t ^ k * sig' t = 1 / (k + 1 : ℝ) := by
  have h := integral_of_hasDerivAt_of_tendsto (f := fun s => sig s ^ (k + 1) / (k + 1 : ℝ))
    (fun t => hasDerivAt_sig_pow k t) (integrable_sig_pow k)
    (by
      have h0 := (tendsto_sig_atBot.pow (k + 1)).div_const (k + 1 : ℝ)
      simpa [zero_pow (Nat.succ_ne_zero k)] using h0)
    (by
      have h1 := (tendsto_sig_atTop.pow (k + 1)).div_const (k + 1 : ℝ)
      simpa using h1)
  simpa using h

lemma integral_Iic_sig_pow (k : ℕ) (x : ℝ) :
    ∫ t in Set.Iic x, (k + 1 : ℝ) * (sig t ^ k * sig' t) = sig x ^ (k + 1) := by
  have hderiv : ∀ t ∈ Set.Iic x,
      HasDerivAt (fun s => sig s ^ (k + 1)) ((k + 1 : ℝ) * (sig t ^ k * sig' t)) t := by
    intro t _
    have h := (hasDerivAt_sig t).pow (k + 1)
    simp only [Nat.add_sub_cancel] at h
    have heq : ↑(k + 1) * sig t ^ k * sig' t = (k + 1 : ℝ) * (sig t ^ k * sig' t) := by
      push_cast
      ring
    rwa [heq] at h
  have hint : IntegrableOn (fun t => (k + 1 : ℝ) * (sig t ^ k * sig' t)) (Set.Iic x) :=
    ((integrable_sig_pow k).const_mul (k + 1 : ℝ)).integrableOn
  have htend : Tendsto (fun s => sig s ^ (k + 1)) atBot (𝓝 0) := by
    simpa [zero_pow (Nat.succ_ne_zero k)] using tendsto_sig_atBot.pow (k + 1)
  have h := integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa using h

/-- Exponents `a_0 = 17, a_1 = 16, a_2 = 2, a_3 = 1` (shifted by 1: `k_i = a_i - 1`). -/
def expK : Fin 4 → ℕ
  | 0 => 16
  | 1 => 15
  | 2 => 1
  | 3 => 0

/-- Four smooth strictly positive probability densities on `ℝ` (pushforwards of `Beta(a_i, 1)`
under the logit diffeomorphism): `exF i t = (expK i + 1) * sig t ^ (expK i) * sig' t`. -/
noncomputable def exF (i : Fin 4) (t : ℝ) : ℝ :=
  (expK i + 1 : ℝ) * (sig t ^ (expK i) * sig' t)

lemma exF_pos (i : Fin 4) (t : ℝ) : 0 < exF i t := by
  unfold exF
  have h1 : (0 : ℝ) < expK i + 1 := by positivity
  have h2 : 0 < sig t ^ expK i := pow_pos (sig_pos t) _
  have h3 : 0 < sig' t := sig'_pos t
  positivity

lemma exF_integrable (i : Fin 4) : Integrable (exF i) :=
  (integrable_sig_pow (expK i)).const_mul _

lemma exF_integral_one (i : Fin 4) : ∫ t : ℝ, exF i t = 1 := by
  unfold exF
  rw [integral_const_mul, integral_sig_pow]
  have h : (expK i + 1 : ℝ) ≠ 0 := by positivity
  field_simp

lemma exF_cdf (i : Fin 4) (x : ℝ) : cdf (exF i) x = sig x ^ (expK i + 1) :=
  integral_Iic_sig_pow (expK i) x

lemma exF_strictMLRP (i j : Fin 4) (hij : i < j) : StrictMLRP (exF i) (exF j) := by
  intro a b hab
  unfold exF
  have hkj : expK j < expK i := by
    fin_cases i <;> fin_cases j <;> simp [expK] at hij ⊢
  have hsig_lt : sig a < sig b := sig_strictMono hab
  have hsig_pos_a : 0 < sig a := sig_pos a
  have hsig_pos_b : 0 < sig b := sig_pos b
  have hratio_lt : sig a / sig b < 1 := (div_lt_one hsig_pos_b).mpr hsig_lt
  have hratio_pos : 0 < sig a / sig b := div_pos hsig_pos_a hsig_pos_b
  have hpow : (sig a / sig b) ^ expK i < (sig a / sig b) ^ expK j :=
    pow_lt_pow_right_of_lt_one₀ hratio_pos hratio_lt hkj
  have hci : (expK i + 1 : ℝ) ≠ 0 := by positivity
  have hcj : (expK j + 1 : ℝ) ≠ 0 := by positivity
  have hsa' : sig' a ≠ 0 := (sig'_pos a).ne'
  have hsb' : sig' b ≠ 0 := (sig'_pos b).ne'
  have hsb_pos : 0 < sig' a / sig' b := div_pos (sig'_pos a) (sig'_pos b)
  have h1 :
      ((expK i + 1 : ℝ) * (sig a ^ expK i * sig' a)) /
        ((expK i + 1 : ℝ) * (sig b ^ expK i * sig' b)) =
      (sig a / sig b) ^ expK i * (sig' a / sig' b) := by
    rw [div_pow]
    field_simp
  have h2 :
      ((expK j + 1 : ℝ) * (sig a ^ expK j * sig' a)) /
        ((expK j + 1 : ℝ) * (sig b ^ expK j * sig' b)) =
      (sig a / sig b) ^ expK j * (sig' a / sig' b) := by
    rw [div_pow]
    field_simp
  rw [h1, h2]
  exact mul_lt_mul_of_pos_right hpow hsb_pos

lemma int_one_sub (c : ℝ) (a b : ℕ) :
    ∫ t : ℝ, c * (sig t ^ a * sig' t) * (1 - sig t ^ b) =
      c * (1 / (a + 1 : ℝ) - 1 / (a + b + 1 : ℝ)) := by
  have hfun : (fun t => c * (sig t ^ a * sig' t) * (1 - sig t ^ b)) =
      (fun t => c * (sig t ^ a * sig' t) - c * (sig t ^ (a + b) * sig' t)) := by
    funext t
    rw [pow_add]
    ring
  rw [hfun, integral_sub ((integrable_sig_pow a).const_mul c) ((integrable_sig_pow (a + b)).const_mul c),
    integral_const_mul, integral_const_mul, integral_sig_pow, integral_sig_pow]
  push_cast
  ring

lemma int_two_sub (c : ℝ) (a b₁ b₂ : ℕ) :
    ∫ t : ℝ, c * (sig t ^ a * sig' t) * ((1 - sig t ^ b₁) * (1 - sig t ^ b₂)) =
      c * (1 / (a + 1 : ℝ) - 1 / (a + b₁ + 1 : ℝ) - 1 / (a + b₂ + 1 : ℝ) +
        1 / (a + b₁ + b₂ + 1 : ℝ)) := by
  have hfun : (fun t => c * (sig t ^ a * sig' t) * ((1 - sig t ^ b₁) * (1 - sig t ^ b₂))) =
      (fun t =>
        ((c * (sig t ^ a * sig' t) - c * (sig t ^ (a + b₁) * sig' t)) -
          c * (sig t ^ (a + b₂) * sig' t)) +
          c * (sig t ^ (a + b₁ + b₂) * sig' t)) := by
    funext t
    rw [pow_add, pow_add, pow_add]
    ring
  have i0 : Integrable (fun x => c * (sig x ^ a * sig' x)) := (integrable_sig_pow a).const_mul c
  have i1 : Integrable (fun x => c * (sig x ^ (a + b₁) * sig' x)) :=
    (integrable_sig_pow (a + b₁)).const_mul c
  have i2 : Integrable (fun x => c * (sig x ^ (a + b₂) * sig' x)) :=
    (integrable_sig_pow (a + b₂)).const_mul c
  have i3 : Integrable (fun x => c * (sig x ^ (a + b₁ + b₂) * sig' x)) :=
    (integrable_sig_pow (a + b₁ + b₂)).const_mul c
  have i01 : Integrable (fun x => c * (sig x ^ a * sig' x) - c * (sig x ^ (a + b₁) * sig' x)) :=
    i0.sub i1
  have i012 : Integrable (fun x =>
      (c * (sig x ^ a * sig' x) - c * (sig x ^ (a + b₁) * sig' x)) -
        c * (sig x ^ (a + b₂) * sig' x)) := i01.sub i2
  rw [hfun, integral_add i012 i3, integral_sub i01 i2, integral_sub i0 i1,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sig_pow, integral_sig_pow, integral_sig_pow, integral_sig_pow]
  push_cast
  ring

lemma rankProb_2_1 : rankProb exF 2 1 = 191 / 1995 := by
  unfold rankProb
  have hset : (Finset.univ.erase (2 : Fin 4)).powersetCard ((1 : Fin 4) : ℕ) =
      {{0}, {1}, {3}} := by decide
  rw [hset]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    (by decide : ({0} : Finset (Fin 4)) ≠ {1}), (by decide : ({0} : Finset (Fin 4)) ≠ {3}),
    (by decide : ({1} : Finset (Fin 4)) ≠ {3}), not_false_eq_true, or_self]
  have hd0 : (Finset.univ.erase (2 : Fin 4)) \ {0} = {1, 3} := by decide
  have hd1 : (Finset.univ.erase (2 : Fin 4)) \ {1} = {0, 3} := by decide
  have hd3 : (Finset.univ.erase (2 : Fin 4)) \ {3} = {0, 1} := by decide
  rw [hd0, hd1, hd3]
  have t0 : (∫ x : ℝ, exF 2 x * (∏ k ∈ ({0} : Finset (Fin 4)), (1 - cdf (exF k) x)) *
      (∏ l ∈ ({1, 3} : Finset (Fin 4)), cdf (exF l) x)) = 2 * (1 / 19 - 1 / 36) := by
    have h := int_one_sub 2 18 17
    convert h using 2
    · ext x
      simp only [Finset.prod_singleton, Finset.prod_pair (by decide : (1 : Fin 4) ≠ 3),
        exF, exF_cdf, expK]
      norm_num
      ring
    · norm_num
  have t1 : (∫ x : ℝ, exF 2 x * (∏ k ∈ ({1} : Finset (Fin 4)), (1 - cdf (exF k) x)) *
      (∏ l ∈ ({0, 3} : Finset (Fin 4)), cdf (exF l) x)) = 2 * (1 / 20 - 1 / 36) := by
    have h := int_one_sub 2 19 16
    convert h using 2
    · ext x
      simp only [Finset.prod_singleton, Finset.prod_pair (by decide : (0 : Fin 4) ≠ 3),
        exF, exF_cdf, expK]
      norm_num
      ring
    · norm_num
  have t3 : (∫ x : ℝ, exF 2 x * (∏ k ∈ ({3} : Finset (Fin 4)), (1 - cdf (exF k) x)) *
      (∏ l ∈ ({0, 1} : Finset (Fin 4)), cdf (exF l) x)) = 2 * (1 / 35 - 1 / 36) := by
    have h := int_one_sub 2 34 1
    convert h using 2
    · ext x
      simp only [Finset.prod_singleton, Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1),
        exF, exF_cdf, expK]
      norm_num
      ring
    · norm_num
  rw [t0, t1, t3]
  norm_num

lemma rankProb_2_2 : rankProb exF 2 2 = 6283 / 11970 := by
  unfold rankProb
  have hset : (Finset.univ.erase (2 : Fin 4)).powersetCard ((2 : Fin 4) : ℕ) =
      {{0, 1}, {0, 3}, {1, 3}} := by decide
  rw [hset]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    (by decide : ({0, 1} : Finset (Fin 4)) ≠ {0, 3}),
    (by decide : ({0, 1} : Finset (Fin 4)) ≠ {1, 3}),
    (by decide : ({0, 3} : Finset (Fin 4)) ≠ {1, 3}), not_false_eq_true, or_self]
  have hd01 : (Finset.univ.erase (2 : Fin 4)) \ {0, 1} = {3} := by decide
  have hd03 : (Finset.univ.erase (2 : Fin 4)) \ {0, 3} = {1} := by decide
  have hd13 : (Finset.univ.erase (2 : Fin 4)) \ {1, 3} = {0} := by decide
  rw [hd01, hd03, hd13]
  have t01 : (∫ x : ℝ, exF 2 x * (∏ k ∈ ({0, 1} : Finset (Fin 4)), (1 - cdf (exF k) x)) *
      (∏ l ∈ ({3} : Finset (Fin 4)), cdf (exF l) x)) = 2 * (1 / 3 - 1 / 20 - 1 / 19 + 1 / 36) := by
    have h := int_two_sub 2 2 17 16
    convert h using 2
    · ext x
      simp only [Finset.prod_singleton, Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1),
        exF, exF_cdf, expK]
      norm_num
      ring
    · norm_num
  have t03 : (∫ x : ℝ, exF 2 x * (∏ k ∈ ({0, 3} : Finset (Fin 4)), (1 - cdf (exF k) x)) *
      (∏ l ∈ ({1} : Finset (Fin 4)), cdf (exF l) x)) = 2 * (1 / 18 - 1 / 35 - 1 / 19 + 1 / 36) := by
    have h := int_two_sub 2 17 17 1
    convert h using 2
    · ext x
      simp only [Finset.prod_singleton, Finset.prod_pair (by decide : (0 : Fin 4) ≠ 3),
        exF, exF_cdf, expK]
      norm_num
      ring
    · norm_num
  have t13 : (∫ x : ℝ, exF 2 x * (∏ k ∈ ({1, 3} : Finset (Fin 4)), (1 - cdf (exF k) x)) *
      (∏ l ∈ ({0} : Finset (Fin 4)), cdf (exF l) x)) = 2 * (1 / 19 - 1 / 35 - 1 / 20 + 1 / 36) := by
    have h := int_two_sub 2 18 16 1
    convert h using 2
    · ext x
      simp only [Finset.prod_singleton, Finset.prod_pair (by decide : (1 : Fin 4) ≠ 3),
        exF, exF_cdf, expK]
      norm_num
      ring
    · norm_num
  rw [t01, t03, t13]
  norm_num

lemma rankProb_3_1 : rankProb exF 3 1 = 236 / 4845 := by
  unfold rankProb
  have hset : (Finset.univ.erase (3 : Fin 4)).powersetCard ((1 : Fin 4) : ℕ) =
      {{0}, {1}, {2}} := by decide
  rw [hset]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    (by decide : ({0} : Finset (Fin 4)) ≠ {1}), (by decide : ({0} : Finset (Fin 4)) ≠ {2}),
    (by decide : ({1} : Finset (Fin 4)) ≠ {2}), not_false_eq_true, or_self]
  have hd0 : (Finset.univ.erase (3 : Fin 4)) \ {0} = {1, 2} := by decide
  have hd1 : (Finset.univ.erase (3 : Fin 4)) \ {1} = {0, 2} := by decide
  have hd2 : (Finset.univ.erase (3 : Fin 4)) \ {2} = {0, 1} := by decide
  rw [hd0, hd1, hd2]
  have t0 : (∫ x : ℝ, exF 3 x * (∏ k ∈ ({0} : Finset (Fin 4)), (1 - cdf (exF k) x)) *
      (∏ l ∈ ({1, 2} : Finset (Fin 4)), cdf (exF l) x)) = 1 / 19 - 1 / 36 := by
    have h := int_one_sub 1 18 17
    convert h using 2
    · ext x
      simp only [Finset.prod_singleton, Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2),
        exF, exF_cdf, expK]
      norm_num
      ring
    · norm_num
  have t1 : (∫ x : ℝ, exF 3 x * (∏ k ∈ ({1} : Finset (Fin 4)), (1 - cdf (exF k) x)) *
      (∏ l ∈ ({0, 2} : Finset (Fin 4)), cdf (exF l) x)) = 1 / 20 - 1 / 36 := by
    have h := int_one_sub 1 19 16
    convert h using 2
    · ext x
      simp only [Finset.prod_singleton, Finset.prod_pair (by decide : (0 : Fin 4) ≠ 2),
        exF, exF_cdf, expK]
      norm_num
      ring
    · norm_num
  have t2 : (∫ x : ℝ, exF 3 x * (∏ k ∈ ({2} : Finset (Fin 4)), (1 - cdf (exF k) x)) *
      (∏ l ∈ ({0, 1} : Finset (Fin 4)), cdf (exF l) x)) = 1 / 34 - 1 / 36 := by
    have h := int_one_sub 1 33 2
    convert h using 2
    · ext x
      simp only [Finset.prod_singleton, Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1),
        exF, exF_cdf, expK]
      norm_num
      ring
    · norm_num
  rw [t0, t1, t2]
  norm_num

lemma rankProb_3_2 : rankProb exF 3 2 = 913 / 3420 := by
  unfold rankProb
  have hset : (Finset.univ.erase (3 : Fin 4)).powersetCard ((2 : Fin 4) : ℕ) =
      {{0, 1}, {0, 2}, {1, 2}} := by decide
  rw [hset]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    (by decide : ({0, 1} : Finset (Fin 4)) ≠ {0, 2}),
    (by decide : ({0, 1} : Finset (Fin 4)) ≠ {1, 2}),
    (by decide : ({0, 2} : Finset (Fin 4)) ≠ {1, 2}), not_false_eq_true, or_self]
  have hd01 : (Finset.univ.erase (3 : Fin 4)) \ {0, 1} = {2} := by decide
  have hd02 : (Finset.univ.erase (3 : Fin 4)) \ {0, 2} = {1} := by decide
  have hd12 : (Finset.univ.erase (3 : Fin 4)) \ {1, 2} = {0} := by decide
  rw [hd01, hd02, hd12]
  have t01 : (∫ x : ℝ, exF 3 x * (∏ k ∈ ({0, 1} : Finset (Fin 4)), (1 - cdf (exF k) x)) *
      (∏ l ∈ ({2} : Finset (Fin 4)), cdf (exF l) x)) = 1 / 3 - 1 / 20 - 1 / 19 + 1 / 36 := by
    have h := int_two_sub 1 2 17 16
    convert h using 2
    · ext x
      simp only [Finset.prod_singleton, Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1),
        exF, exF_cdf, expK]
      norm_num
      ring
    · norm_num
  have t02 : (∫ x : ℝ, exF 3 x * (∏ k ∈ ({0, 2} : Finset (Fin 4)), (1 - cdf (exF k) x)) *
      (∏ l ∈ ({1} : Finset (Fin 4)), cdf (exF l) x)) = 1 / 17 - 1 / 34 - 1 / 19 + 1 / 36 := by
    have h := int_two_sub 1 16 17 2
    convert h using 2
    · ext x
      simp only [Finset.prod_singleton, Finset.prod_pair (by decide : (0 : Fin 4) ≠ 2),
        exF, exF_cdf, expK]
      norm_num
      ring
    · norm_num
  have t12 : (∫ x : ℝ, exF 3 x * (∏ k ∈ ({1, 2} : Finset (Fin 4)), (1 - cdf (exF k) x)) *
      (∏ l ∈ ({0} : Finset (Fin 4)), cdf (exF l) x)) = 1 / 18 - 1 / 34 - 1 / 20 + 1 / 36 := by
    have h := int_two_sub 1 17 16 2
    convert h using 2
    · ext x
      simp only [Finset.prod_singleton, Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2),
        exF, exF_cdf, expK]
      norm_num
      ring
    · norm_num
  rw [t01, t02, t12]
  norm_num

end MLRPOrderStatsCounterexample

/-- Disproof of MathOverflow 159431: four independent smooth strictly positive densities on `ℝ`
(pushforwards of `Beta(17,1), Beta(16,1), Beta(2,1), Beta(1,1)` under the logit map) satisfy
strict MLRP everywhere, yet for variables `2 < 3` and ranks `1 < 2` (2nd vs 3rd place),
`P(O_2 = 2) / P(O_2 = 3) = 1146 / 6283 < 2832 / 15521 = P(O_3 = 2) / P(O_3 = 3)`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159431.main) := by
  intro h
  have hmlrp := h 4 MLRPOrderStatsCounterexample.exF
    MLRPOrderStatsCounterexample.exF_pos
    MLRPOrderStatsCounterexample.exF_integrable
    MLRPOrderStatsCounterexample.exF_integral_one
    MLRPOrderStatsCounterexample.exF_strictMLRP
    2 3 (by decide) 1 2 (by decide)
  rw [MLRPOrderStatsCounterexample.rankProb_2_1,
      MLRPOrderStatsCounterexample.rankProb_2_2,
      MLRPOrderStatsCounterexample.rankProb_3_1,
      MLRPOrderStatsCounterexample.rankProb_3_2] at hmlrp
  norm_num at hmlrp
