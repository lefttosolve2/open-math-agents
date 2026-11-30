import OMAStatements.S_mo_474696
import Mathlib

-- mo-474696 (MathOverflow 474696): dimension-free dyadic approximation of weighted Gaussian shares.
-- AI-assisted (Claude). Credit @timlantin
-- Idea: pointwise in x, with s = sum p_j x_j^2, the elementary bounds
--   sum_{k<=K} 2^(k-1) exp(-2^k s) <= 1/s <= 1 + sum_{k<K} 2^k exp(-2^k s) + exp(-2^K s)/s
-- are integrated termwise against the product Gaussian, using
--   E[x_i^2 exp(-t s)] = kernel(t)  and  E[exp(-t s)] = prod_j (1+2 p_j t)^(-1/2).

namespace OMA.P474696

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

lemma pdf_tilt (c : ℝ) (hc : 0 ≤ c) (x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (-(c * x ^ 2))
      = (√(1 + 2 * c))⁻¹ *
        gaussianPDFReal 0 ((1 + 2 * c)⁻¹).toNNReal x := by
  have h1 : (0:ℝ) < 1 + 2 * c := by linarith
  simp only [gaussianPDFReal, NNReal.coe_one, Real.coe_toNNReal _ (inv_pos.mpr h1).le, sub_zero,
    mul_one]
  have hs : 0 < √(1 + 2 * c) := Real.sqrt_pos.mpr h1
  have hpi : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2 * Real.pi) ((1 + 2 * c)⁻¹), Real.sqrt_inv, mul_assoc, ← Real.exp_add]
  have e : -x ^ 2 / 2 + -(c * x ^ 2) = -x ^ 2 / (2 * (1 + 2 * c)⁻¹) := by
    field_simp
    ring
  rw [e]
  field_simp

lemma tilt_integral (c : ℝ) (hc : 0 ≤ c) (g : ℝ → ℝ) :
    ∫ x, g x * Real.exp (-(c * x ^ 2)) ∂gaussianReal 0 1
      = (√(1 + 2 * c))⁻¹ *
        ∫ x, g x ∂gaussianReal 0 ((1 + 2 * c)⁻¹).toNNReal := by
  have hv : ((1 + 2 * c)⁻¹).toNNReal ≠ 0 := by
    have h1 : (0:ℝ) < (1 + 2 * c)⁻¹ := inv_pos.mpr (by linarith)
    exact (Real.toNNReal_pos.mpr h1).ne'
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul hv, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul]
  have h := pdf_tilt c hc x
  linear_combination (g x) * h

lemma int0 (c : ℝ) (hc : 0 ≤ c) :
    ∫ x, Real.exp (-(c * x ^ 2)) ∂gaussianReal 0 1 = (√(1 + 2 * c))⁻¹ := by
  have h := tilt_integral c hc (fun _ => 1)
  simpa [Measure.real] using h

lemma int2 (c : ℝ) (hc : 0 ≤ c) :
    ∫ x, x ^ 2 * Real.exp (-(c * x ^ 2)) ∂gaussianReal 0 1
      = (1 + 2 * c)⁻¹ * (√(1 + 2 * c))⁻¹ := by
  rw [tilt_integral c hc (fun x => x ^ 2)]
  have hvar := variance_fun_id_gaussianReal (μ := 0)
    (v := ((1 + 2 * c)⁻¹).toNNReal)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  simp only [sub_zero, Real.coe_toNNReal _ (inv_pos.mpr (by linarith : (0:ℝ) < 1 + 2 * c)).le] at hvar
  rw [hvar]
  ring

lemma intB {n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (t : ℝ) (ht : 0 ≤ t) :
    ∫ x : Fin n → ℝ, Real.exp (-(t * ∑ j, p j * (x j) ^ 2))
      ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)
      = ∏ j, (√(1 + 2 * p j * t))⁻¹ := by
  have e : ∀ x : Fin n → ℝ, Real.exp (-(t * ∑ j, p j * (x j) ^ 2))
      = ∏ j, Real.exp (-((p j * t) * (x j) ^ 2)) := by
    intro x
    have e1 : t * ∑ j, p j * (x j) ^ 2 = ∑ j, (p j * t) * (x j) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [e1, ← Real.exp_sum, Finset.sum_neg_distrib]
  refine (integral_congr_ae (ae_of_all _ e)).trans ?_
  rw [integral_fintype_prod_eq_prod (fun j y => Real.exp (-((p j * t) * y ^ 2)))]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [int0 _ (mul_nonneg (hp j) ht), show 1 + 2 * p j * t = 1 + 2 * (p j * t) by ring]

lemma intA {n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (i : Fin n) (t : ℝ) (ht : 0 ≤ t) :
    ∫ x : Fin n → ℝ, (x i) ^ 2 * Real.exp (-(t * ∑ j, p j * (x j) ^ 2))
      ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)
      = OMA.S_mo_474696.kernel p i t := by
  have e : ∀ x : Fin n → ℝ, (x i) ^ 2 * Real.exp (-(t * ∑ j, p j * (x j) ^ 2))
      = ∏ j, ((if j = i then (x j) ^ 2 else 1) * Real.exp (-((p j * t) * (x j) ^ 2))) := by
    intro x
    have e1 : t * ∑ j, p j * (x j) ^ 2 = ∑ j, (p j * t) * (x j) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [e1, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]
    simp
  refine (integral_congr_ae (ae_of_all _ e)).trans ?_
  rw [integral_fintype_prod_eq_prod
    (fun j y => (if j = i then y ^ 2 else 1) * Real.exp (-((p j * t) * y ^ 2)))]
  have e2 : ∀ j, ∫ y, (if j = i then y ^ 2 else 1) * Real.exp (-((p j * t) * y ^ 2))
        ∂gaussianReal 0 1
      = (if j = i then (1 + 2 * p j * t)⁻¹ else 1) * (√(1 + 2 * p j * t))⁻¹ := by
    intro j
    have hc : 0 ≤ p j * t := mul_nonneg (hp j) ht
    rw [show 1 + 2 * p j * t = 1 + 2 * (p j * t) by ring]
    by_cases h : j = i
    · simp only [h, if_true]
      rw [← h]
      exact int2 _ hc
    · simp only [h, if_false, one_mul]
      exact int0 _ hc
  rw [Finset.prod_congr rfl (fun j _ => e2 j), Finset.prod_mul_distrib]
  simp [OMA.S_mo_474696.kernel]

lemma kernel_pos {n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (i : Fin n) (t : ℝ) (ht : 0 ≤ t) :
    0 < OMA.S_mo_474696.kernel p i t := by
  have h : ∀ j, (0:ℝ) < 1 + 2 * p j * t := fun j => by
    have := mul_nonneg (hp j) ht
    linarith
  unfold OMA.S_mo_474696.kernel
  exact mul_pos (inv_pos.mpr (h i))
    (Finset.prod_pos fun j _ => inv_pos.mpr (Real.sqrt_pos.mpr (h j)))

lemma integrable_of_integral_pos {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (h : 0 < ∫ x, f x ∂μ) : Integrable f μ := by
  by_contra hf
  rw [integral_undef hf] at h
  exact lt_irrefl _ h

lemma core (u : ℝ) : u * Real.exp (-(2 * u)) ≤ Real.exp (-u) - Real.exp (-(2 * u)) := by
  have h1 : Real.exp (-(2 * u)) = Real.exp (-u) * Real.exp (-u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (-u) * Real.exp u = 1 := by
    rw [← Real.exp_add]
    simp
  have h3 := Real.add_one_le_exp u
  have h4 := Real.exp_pos (-u)
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_left h3 (mul_pos h4 h4).le]

lemma low_scalar (s : ℝ) (hs : 0 < s) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (2:ℝ) ^ k / 2 * Real.exp (-((2:ℝ) ^ k * s)) ≤ 1 / s := by
  have key : ∀ k : ℕ, (2:ℝ) ^ k / 2 * Real.exp (-((2:ℝ) ^ k * s))
      ≤ (Real.exp (-((2:ℝ) ^ k / 2 * s)) - Real.exp (-((2:ℝ) ^ (k + 1) / 2 * s))) / s := by
    intro k
    have e1 : 2 * ((2:ℝ) ^ k / 2 * s) = (2:ℝ) ^ k * s := by ring
    have e2 : (2:ℝ) ^ (k + 1) / 2 * s = (2:ℝ) ^ k * s := by
      rw [pow_succ]
      ring
    have h := core ((2:ℝ) ^ k / 2 * s)
    rw [e1] at h
    rw [le_div_iff₀ hs, e2]
    linarith
  refine (Finset.sum_le_sum fun k _ => key k).trans ?_
  rw [← Finset.sum_div,
    Finset.sum_range_sub' (fun k : ℕ => Real.exp (-((2:ℝ) ^ k / 2 * s)))]
  apply div_le_div_of_nonneg_right _ hs.le
  have h1 : Real.exp (-((2:ℝ) ^ 0 / 2 * s)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ (2:ℝ) ^ 0 / 2 * s := by positivity
    linarith
  have h2 := Real.exp_pos (-((2:ℝ) ^ (K + 1) / 2 * s))
  linarith

lemma up_scalar (s : ℝ) (hs : 0 < s) (K : ℕ) :
    1 / s ≤ 1 + ∑ k ∈ Finset.range K, (2:ℝ) ^ k * Real.exp (-((2:ℝ) ^ k * s))
      + Real.exp (-((2:ℝ) ^ K * s)) / s := by
  have h1 : 1 - Real.exp (-((2:ℝ) ^ 0 * s)) ≤ s := by
    have := Real.add_one_le_exp (-s)
    simp only [pow_zero, one_mul]
    linarith
  have h2 : ∀ k : ℕ, Real.exp (-((2:ℝ) ^ k * s)) - Real.exp (-((2:ℝ) ^ (k + 1) * s))
      ≤ (2:ℝ) ^ k * Real.exp (-((2:ℝ) ^ k * s)) * s := by
    intro k
    have e : (2:ℝ) ^ (k + 1) * s = (2:ℝ) ^ k * s + (2:ℝ) ^ k * s := by
      rw [pow_succ]
      ring
    have h3 := Real.add_one_le_exp (-((2:ℝ) ^ k * s))
    have h4 := Real.exp_pos (-((2:ℝ) ^ k * s))
    rw [e, neg_add, Real.exp_add]
    nlinarith [mul_le_mul_of_nonneg_left h3 h4.le]
  have h5 := Finset.sum_le_sum (s := Finset.range K) (fun k _ => h2 k)
  rw [Finset.sum_range_sub' (fun k : ℕ => Real.exp (-((2:ℝ) ^ k * s))), ← Finset.sum_mul] at h5
  rw [div_le_iff₀ hs]
  have e : (1 + ∑ k ∈ Finset.range K, (2:ℝ) ^ k * Real.exp (-((2:ℝ) ^ k * s))
      + Real.exp (-((2:ℝ) ^ K * s)) / s) * s
      = s + (∑ k ∈ Finset.range K, (2:ℝ) ^ k * Real.exp (-((2:ℝ) ^ k * s))) * s
        + Real.exp (-((2:ℝ) ^ K * s)) := by
    rw [add_mul, add_mul, one_mul, div_mul_cancel₀ _ hs.ne']
  rw [e]
  linarith

lemma sqrt_le_exp (q : ℝ) (_hq : 0 ≤ q) : √(1 + 2 * q) ≤ Real.exp q := by
  rw [Real.sqrt_le_iff]
  refine ⟨(Real.exp_pos q).le, ?_⟩
  have h := Real.add_one_le_exp (q + q)
  rw [Real.exp_add] at h
  nlinarith

lemma const_bound : 3 * Real.exp 1 + 4 ≤ Real.exp 3 + 7 := by
  have h1 : (2:ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp 1
    linarith
  have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h2]
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ Real.exp 1 - 2) (by linarith : (0:ℝ) ≤ Real.exp 1 - 2),
    mul_nonneg (by linarith : (0:ℝ) ≤ Real.exp 1) (mul_nonneg (by linarith : (0:ℝ) ≤ Real.exp 1 - 2) (by linarith : (0:ℝ) ≤ Real.exp 1 - 2))]

end OMA.P474696

open MeasureTheory ProbabilityTheory in
open scoped BigOperators in
theorem OMA.solution : type_of% @OMA.S_mo_474696.main := by
  intro n p i hp hsum
  refine ⟨?_, ?_, ?_⟩
  · intro h
    simp [OMA.S_mo_474696.share, h]
  · intro h
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (1 / p i) (by norm_num : (1:ℝ) < 2)
    exact ⟨K, ((div_lt_iff₀' h).mp hK).le⟩
  intro K hK
  have hpi : 0 < p i := by
    rcases (hp i).lt_or_eq with h | h
    · exact h
    · rw [← h] at hK
      norm_num at hK
  have hpi1 : p i ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
  have hSnn : ∀ x : Fin n → ℝ, 0 ≤ ∑ j, p j * (x j) ^ 2 := fun x =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hp j) (sq_nonneg _)
  have haS : ∀ x : Fin n → ℝ, p i * (x i) ^ 2 ≤ ∑ j, p j * (x j) ^ 2 := fun x =>
    Finset.single_le_sum (f := fun j => p j * (x j) ^ 2)
      (fun j _ => mul_nonneg (hp j) (sq_nonneg _)) (Finset.mem_univ i)
  have hann : ∀ x : Fin n → ℝ, 0 ≤ p i * (x i) ^ 2 := fun x => mul_nonneg (hp i) (sq_nonneg _)
  have hAi : ∀ t : ℝ, 0 ≤ t → Integrable
      (fun x : Fin n → ℝ => (x i) ^ 2 * Real.exp (-(t * ∑ j, p j * (x j) ^ 2)))
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := fun t ht =>
    OMA.P474696.integrable_of_integral_pos
      (by rw [OMA.P474696.intA p hp i t ht]; exact OMA.P474696.kernel_pos p hp i t ht)
  have hBi : ∀ t : ℝ, 0 ≤ t → Integrable
      (fun x : Fin n → ℝ => Real.exp (-(t * ∑ j, p j * (x j) ^ 2)))
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := fun t ht =>
    OMA.P474696.integrable_of_integral_pos
      (by rw [OMA.P474696.intB p hp t ht]
          exact Finset.prod_pos fun j _ => inv_pos.mpr (Real.sqrt_pos.mpr
            (by have := mul_nonneg (hp j) ht; linarith)))
  have hFm : Measurable (fun x : Fin n → ℝ => p i * (x i) ^ 2 / ∑ j, p j * (x j) ^ 2) := by
    fun_prop
  have hFnn : ∀ x : Fin n → ℝ, 0 ≤ p i * (x i) ^ 2 / ∑ j, p j * (x j) ^ 2 := fun x =>
    div_nonneg (hann x) (hSnn x)
  have hFi : Integrable (fun x : Fin n → ℝ => p i * (x i) ^ 2 / ∑ j, p j * (x j) ^ 2)
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := by
    refine Integrable.mono' (integrable_const (1:ℝ)) hFm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (hFnn x)]
    exact div_le_one_of_le₀ (haS x) (hSnn x)
  have hT : ∀ k : ℕ, 0 ≤ (2:ℝ) ^ k * OMA.S_mo_474696.kernel p i ((2:ℝ) ^ k) := fun k =>
    mul_nonneg (by positivity) (OMA.P474696.kernel_pos p hp i _ (by positivity)).le
  constructor
  · -- lower bound
    have hpt : ∀ x : Fin n → ℝ,
        ∑ k ∈ Finset.range (K + 1), p i * ((2:ℝ) ^ k / 2 *
          ((x i) ^ 2 * Real.exp (-((2:ℝ) ^ k * ∑ j, p j * (x j) ^ 2))))
        ≤ p i * (x i) ^ 2 / ∑ j, p j * (x j) ^ 2 := by
      intro x
      rcases (hSnn x).lt_or_eq with hs | hs
      · have e : ∑ k ∈ Finset.range (K + 1), p i * ((2:ℝ) ^ k / 2 *
            ((x i) ^ 2 * Real.exp (-((2:ℝ) ^ k * ∑ j, p j * (x j) ^ 2))))
            = p i * (x i) ^ 2 * ∑ k ∈ Finset.range (K + 1), (2:ℝ) ^ k / 2 *
              Real.exp (-((2:ℝ) ^ k * ∑ j, p j * (x j) ^ 2)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun k _ => by ring)
        rw [e, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (OMA.P474696.low_scalar _ hs K) (hann x)
      · have h0 : p i * (x i) ^ 2 = 0 := le_antisymm (hs ▸ haS x) (hann x)
        have hxi : x i = 0 := by
          rcases mul_eq_zero.mp h0 with h | h
          · exact absurd h hpi.ne'
          · exact pow_eq_zero_iff (two_ne_zero) |>.mp h
        rw [← hs]
        simp [hxi]
    have hint : ∫ x : Fin n → ℝ, ∑ k ∈ Finset.range (K + 1), p i * ((2:ℝ) ^ k / 2 *
          ((x i) ^ 2 * Real.exp (-((2:ℝ) ^ k * ∑ j, p j * (x j) ^ 2))))
        ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)
        = OMA.S_mo_474696.approximate p i K / 2 := by
      rw [integral_finsetSum _ (fun k _ => ((hAi _ (by positivity)).const_mul _).const_mul _)]
      unfold OMA.S_mo_474696.approximate
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [integral_const_mul, integral_const_mul, OMA.P474696.intA p hp i _ (by positivity)]
      ring
    rw [← hint]
    unfold OMA.S_mo_474696.share
    exact integral_mono
      (integrable_finsetSum _ (fun k _ => ((hAi _ (by positivity)).const_mul _).const_mul _))
      hFi hpt
  · -- upper bound
    have hpt : ∀ x : Fin n → ℝ,
        p i * (x i) ^ 2 / ∑ j, p j * (x j) ^ 2
        ≤ p i * ((x i) ^ 2 * Real.exp (-(0 * ∑ j, p j * (x j) ^ 2)))
          + ∑ k ∈ Finset.range K, p i * ((2:ℝ) ^ k *
            ((x i) ^ 2 * Real.exp (-((2:ℝ) ^ k * ∑ j, p j * (x j) ^ 2))))
          + Real.exp (-((2:ℝ) ^ K * ∑ j, p j * (x j) ^ 2)) := by
      intro x
      have hsum0 : 0 ≤ ∑ k ∈ Finset.range K, p i * ((2:ℝ) ^ k *
            ((x i) ^ 2 * Real.exp (-((2:ℝ) ^ k * ∑ j, p j * (x j) ^ 2)))) :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hp i)
          (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))
      have hE := Real.exp_pos (-((2:ℝ) ^ K * ∑ j, p j * (x j) ^ 2))
      rcases (hSnn x).lt_or_eq with hs | hs
      · have e : ∑ k ∈ Finset.range K, p i * ((2:ℝ) ^ k *
            ((x i) ^ 2 * Real.exp (-((2:ℝ) ^ k * ∑ j, p j * (x j) ^ 2))))
            = p i * (x i) ^ 2 * ∑ k ∈ Finset.range K, (2:ℝ) ^ k *
              Real.exp (-((2:ℝ) ^ k * ∑ j, p j * (x j) ^ 2)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun k _ => by ring)
        have h1 := mul_le_mul_of_nonneg_left (OMA.P474696.up_scalar _ hs K) (hann x)
        have h2 : p i * (x i) ^ 2 *
            (Real.exp (-((2:ℝ) ^ K * ∑ j, p j * (x j) ^ 2)) / ∑ j, p j * (x j) ^ 2)
            ≤ Real.exp (-((2:ℝ) ^ K * ∑ j, p j * (x j) ^ 2)) := by
          rw [mul_div_assoc', div_le_iff₀ hs]
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (haS x) hE.le
        rw [e, div_eq_mul_one_div]
        simp only [zero_mul, neg_zero, Real.exp_zero, mul_one]
        rw [mul_add, mul_add, mul_one] at h1
        linarith
      · rw [← hs]
        simp only [div_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
        have := hann x
        rw [← hs] at hsum0
        simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at hsum0
        linarith
    have hI1 : Integrable (fun x : Fin n → ℝ =>
        p i * ((x i) ^ 2 * Real.exp (-(0 * ∑ j, p j * (x j) ^ 2))))
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) := (hAi 0 le_rfl).const_mul _
    have hI2 : Integrable (fun x : Fin n → ℝ =>
        ∑ k ∈ Finset.range K, p i * ((2:ℝ) ^ k *
            ((x i) ^ 2 * Real.exp (-((2:ℝ) ^ k * ∑ j, p j * (x j) ^ 2)))))
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) :=
      integrable_finsetSum _ (fun k _ => ((hAi _ (by positivity)).const_mul _).const_mul _)
    have hI3 := hBi ((2:ℝ) ^ K) (by positivity)
    have hle := integral_mono_of_nonneg (ae_of_all _ hFnn) ((hI1.add hI2).add hI3) (ae_of_all _ hpt)
    rw [integral_add' (hI1.add hI2) hI3, integral_add' hI1 hI2, integral_const_mul,
      OMA.P474696.intA p hp i 0 le_rfl, OMA.P474696.intB p hp _ (by positivity),
      integral_finsetSum _ (fun k _ => ((hAi _ (by positivity)).const_mul _).const_mul _)] at hle
    have e3 : ∑ k ∈ Finset.range K, ∫ x : Fin n → ℝ, p i * ((2:ℝ) ^ k *
            ((x i) ^ 2 * Real.exp (-((2:ℝ) ^ k * ∑ j, p j * (x j) ^ 2))))
          ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)
        = p i * ∑ k ∈ Finset.range K, (2:ℝ) ^ k * OMA.S_mo_474696.kernel p i ((2:ℝ) ^ k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [integral_const_mul, integral_const_mul, OMA.P474696.intA p hp i _ (by positivity)]
    rw [e3] at hle
    -- numeric assembly
    have hS0 : (2:ℝ) ^ 0 * OMA.S_mo_474696.kernel p i ((2:ℝ) ^ 0)
        ≤ ∑ k ∈ Finset.range (K + 1), (2:ℝ) ^ k * OMA.S_mo_474696.kernel p i ((2:ℝ) ^ k) :=
      Finset.single_le_sum (f := fun k : ℕ => (2:ℝ) ^ k * OMA.S_mo_474696.kernel p i ((2:ℝ) ^ k))
        (fun k _ => hT k) (Finset.mem_range.mpr (Nat.succ_pos K))
    have hSgs : ∑ k ∈ Finset.range (K + 1), (2:ℝ) ^ k * OMA.S_mo_474696.kernel p i ((2:ℝ) ^ k)
        = ∑ k ∈ Finset.range K, (2:ℝ) ^ k * OMA.S_mo_474696.kernel p i ((2:ℝ) ^ k)
          + (2:ℝ) ^ K * OMA.S_mo_474696.kernel p i ((2:ℝ) ^ K) := Finset.sum_range_succ _ _
    have hk0 : OMA.S_mo_474696.kernel p i 0 = 1 := by
      simp [OMA.S_mo_474696.kernel]
    -- kernel at 1 is at least 1/(3e)
    have hk1 : 1 ≤ 3 * Real.exp 1 * OMA.S_mo_474696.kernel p i ((2:ℝ) ^ 0) := by
      have hprod : ∏ j, √(1 + 2 * p j * 1) ≤ Real.exp 1 := by
        calc ∏ j, √(1 + 2 * p j * 1) ≤ ∏ j, Real.exp (p j) :=
              Finset.prod_le_prod (fun j _ => Real.sqrt_nonneg _)
                (fun j _ => by rw [mul_one]; exact OMA.P474696.sqrt_le_exp _ (hp j))
          _ = Real.exp 1 := by rw [← Real.exp_sum, hsum]
      have hprod0 : 0 < ∏ j, √(1 + 2 * p j * 1) :=
        Finset.prod_pos fun j _ => Real.sqrt_pos.mpr (by have := hp j; linarith)
      unfold OMA.S_mo_474696.kernel
      rw [pow_zero, Finset.prod_inv_distrib, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have h3 : 1 + 2 * p i * 1 ≤ 3 := by linarith
      calc 1 * ((1 + 2 * p i * 1) * ∏ j, √(1 + 2 * p j * 1))
          = (1 + 2 * p i * 1) * ∏ j, √(1 + 2 * p j * 1) := one_mul _
        _ ≤ 3 * Real.exp 1 := mul_le_mul h3 hprod hprod0.le (by norm_num)
    -- tail term
    have htail : ∏ j, (√(1 + 2 * p j * (2:ℝ) ^ K))⁻¹
        ≤ 3 * (p i * ((2:ℝ) ^ K * OMA.S_mo_474696.kernel p i ((2:ℝ) ^ K))) := by
      have hpos : 0 < ∏ j, (√(1 + 2 * p j * (2:ℝ) ^ K))⁻¹ :=
        Finset.prod_pos fun j _ => inv_pos.mpr (Real.sqrt_pos.mpr
          (by have := mul_nonneg (hp j) (by positivity : (0:ℝ) ≤ (2:ℝ) ^ K); linarith))
      have h1 : (0:ℝ) < 1 + 2 * p i * (2:ℝ) ^ K := by nlinarith
      unfold OMA.S_mo_474696.kernel
      have e : 3 * (p i * ((2:ℝ) ^ K * ((1 + 2 * p i * (2:ℝ) ^ K)⁻¹ *
          ∏ j, (√(1 + 2 * p j * (2:ℝ) ^ K))⁻¹)))
          = (3 * (p i * (2:ℝ) ^ K) / (1 + 2 * p i * (2:ℝ) ^ K)) *
            ∏ j, (√(1 + 2 * p j * (2:ℝ) ^ K))⁻¹ := by
        field_simp
      rw [e]
      have h2 : 1 ≤ 3 * (p i * (2:ℝ) ^ K) / (1 + 2 * p i * (2:ℝ) ^ K) := by
        rw [le_div_iff₀ h1]
        nlinarith
      nlinarith
    have hpk0 := mul_le_mul_of_nonneg_left hk1 hpi.le
    have hSgnn : 0 ≤ ∑ k ∈ Finset.range K, (2:ℝ) ^ k * OMA.S_mo_474696.kernel p i ((2:ℝ) ^ k) :=
      Finset.sum_nonneg fun k _ => hT k
    have hTK := hT K
    have hc := OMA.P474696.const_bound
    have he1 := Real.exp_pos 1
    unfold OMA.S_mo_474696.approximate
    unfold OMA.S_mo_474696.share
    rw [hk0] at hle
    rw [pow_zero, one_mul] at hS0
    rw [pow_zero] at hk1
    set S1 := ∑ k ∈ Finset.range (K + 1), (2:ℝ) ^ k * OMA.S_mo_474696.kernel p i ((2:ℝ) ^ k)
    set S0 := ∑ k ∈ Finset.range K, (2:ℝ) ^ k * OMA.S_mo_474696.kernel p i ((2:ℝ) ^ k)
    set TK := (2:ℝ) ^ K * OMA.S_mo_474696.kernel p i ((2:ℝ) ^ K)
    set k1 := OMA.S_mo_474696.kernel p i 1
    have hA1 : p i * 1 ≤ 3 * Real.exp 1 * (p i * S1) := by
      have := mul_le_mul_of_nonneg_left hS0 (by positivity : (0:ℝ) ≤ 3 * Real.exp 1 * p i)
      nlinarith
    have hA2 : p i * S0 ≤ p i * S1 := mul_le_mul_of_nonneg_left (by linarith) hpi.le
    have hA3 : 3 * (p i * TK) ≤ 3 * (p i * S1) := by
      have := mul_le_mul_of_nonneg_left (by linarith : TK ≤ S1) hpi.le
      linarith
    have hS1 : 0 ≤ p i * S1 := mul_nonneg hpi.le (by linarith)
    have := mul_le_mul_of_nonneg_right hc hS1
    linarith
