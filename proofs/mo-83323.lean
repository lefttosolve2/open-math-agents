import OMAStatements.S_mo_83323
import Mathlib

/-! E[(XᵀAX)(XᵀBX)/‖X‖²] for X ~ N(0, I_d): write 1/‖x‖² = ∫₀^∞ e^{-t‖x‖²} dt, swap the integrals,
factor the inner Gaussian integral over coordinates (fourth moments), and integrate in t. -/

open MeasureTheory ProbabilityTheory Matrix Real Finset

namespace OMA.P_mo_83323

noncomputable def ef (v : ℝ) (t : ℝ) : ℝ := rexp (v * t ^ 2 / 2)

lemma hd0 (v t : ℝ) : HasDerivAt (ef v) (v * t * ef v t) t := by
  have h := (((hasDerivAt_pow 2 t).const_mul v).div_const 2).exp
  unfold ef
  convert h using 1
  push_cast
  ring

lemma hdp (v : ℝ) (p p' : ℝ → ℝ) (t : ℝ) (hp : HasDerivAt p (p' t) t) :
    HasDerivAt (fun s => p s * ef v s) ((p' t + v * t * p t) * ef v t) t := by
  exact (hp.mul (hd0 v t)).congr_deriv (by ring)

lemma d1 (v : ℝ) : deriv (ef v) = fun t => v * t * ef v t := by
  funext t; exact (hd0 v t).deriv

lemma d2 (v : ℝ) : deriv (fun t => v * t * ef v t) = fun t => (v + v ^ 2 * t ^ 2) * ef v t := by
  funext t
  have := hdp v (fun s => v * s) (fun _ => v) t ((hasDerivAt_id t).const_mul v |>.congr_deriv (by simp))
  rw [this.deriv]; ring

lemma d3 (v : ℝ) : deriv (fun t => (v + v ^ 2 * t ^ 2) * ef v t) =
    fun t => (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * ef v t := by
  funext t
  have hp : HasDerivAt (fun s => v + v ^ 2 * s ^ 2) (v ^ 2 * (2 * t)) t := by
    exact (((hasDerivAt_pow 2 t).const_mul (v ^ 2)).const_add v).congr_deriv (by norm_num)
  rw [(hdp v _ (fun t => v ^ 2 * (2 * t)) t hp).deriv]; ring

lemma d4 (v : ℝ) : deriv (fun t => (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * ef v t) =
    fun t => (3 * v ^ 2 + 6 * v ^ 3 * t ^ 2 + v ^ 4 * t ^ 4) * ef v t := by
  funext t
  have hp : HasDerivAt (fun s => 3 * v ^ 2 * s + v ^ 3 * s ^ 3) (3 * v ^ 2 + v ^ 3 * (3 * t ^ 2)) t := by
    exact (((hasDerivAt_id t).const_mul (3 * v ^ 2)).add
      ((hasDerivAt_pow 3 t).const_mul (v ^ 3))).congr_deriv (by norm_num)
  rw [(hdp v _ (fun t => 3 * v ^ 2 + v ^ 3 * (3 * t ^ 2)) t hp).deriv]; ring

lemma mgf_eq (v : NNReal) : mgf (fun x => x) (gaussianReal 0 v) = ef v := by
  rw [mgf_fun_id_gaussianReal]; funext t; simp [ef]

lemma mom_eq (v : NNReal) (n : ℕ) :
    ∫ y, y ^ n ∂(gaussianReal 0 v) = iteratedDeriv n (ef v) 0 := by
  rw [← mgf_eq, iteratedDeriv_mgf_zero] <;> simp

/-- Moments of `N(0, v)` up to order four. -/
noncomputable def gm (v : ℝ) : ℕ → ℝ
  | 0 => 1
  | 2 => v
  | 4 => 3 * v ^ 2
  | _ => 0

lemma mom (v : NNReal) (n : ℕ) (hn : n ≤ 4) : ∫ y, y ^ n ∂(gaussianReal 0 v) = gm v n := by
  rw [mom_eq]
  interval_cases n
  · simp [gm, ef]
  · simp [gm, d1]
  · rw [iteratedDeriv_succ, iteratedDeriv_one, d1, d2]; simp [gm, ef]
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, d1, d2, d3]; simp [gm]
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, d1, d2, d3, d4]
    simp [gm, ef]


/-! Weighted one-dimensional moments. -/

lemma wmom (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    ∫ y, y ^ n * rexp (-(t * (y * y))) ∂(gaussianReal 0 1) =
      √((1 + 2 * t)⁻¹) * ∫ y, y ^ n ∂(gaussianReal 0 (Real.toNNReal ((1 + 2 * t)⁻¹))) := by
  have hb : 0 < 1 + 2 * t := by linarith
  have hc : 0 < (1 + 2 * t)⁻¹ := inv_pos.mpr hb
  have hcN : Real.toNNReal ((1 + 2 * t)⁻¹) ≠ 0 := by simpa using hc
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul hcN, ← integral_const_mul]
  congr 1
  funext y
  simp only [gaussianPDFReal_def, smul_eq_mul, sub_zero, NNReal.coe_one, mul_one,
    Real.coe_toNNReal _ hc.le]
  have he : rexp (-y ^ 2 / (2 * (1 + 2 * t)⁻¹)) = rexp (-y ^ 2 / 2) * rexp (-(t * (y * y))) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have hs : 0 < √((1 + 2 * t)⁻¹) := Real.sqrt_pos.mpr hc
  rw [he, Real.sqrt_mul (by positivity) ((1 + 2 * t)⁻¹)]
  field_simp

/-! Products over coordinates. -/

def nf {d : ℕ} (i j k l : Fin d) (p : Fin d) : ℕ :=
  (if p = i then 1 else 0) + (if p = j then 1 else 0) + (if p = k then 1 else 0) +
    (if p = l then 1 else 0)

lemma nf_le {d : ℕ} (i j k l p : Fin d) : nf i j k l p ≤ 4 := by
  unfold nf; split_ifs <;> simp

lemma prod_form {d : ℕ} (i j k l : Fin d) (x : Fin d → ℝ) (t : ℝ) :
    x i * x j * x k * x l * rexp (-(t * (x ⬝ᵥ x))) =
      ∏ p, (x p ^ nf i j k l p * rexp (-(t * (x p * x p)))) := by
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  simp only [nf, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero,
    Finset.prod_ite_eq', Finset.mem_univ, if_true]

def δ {d : ℕ} (a b : Fin d) : ℝ := if a = b then 1 else 0

lemma key {d : ℕ} (m : ℕ → ℝ) (c : ℝ) (h0 : m 0 = 1) (h1 : m 1 = 0) (h2 : m 2 = c)
    (h3 : m 3 = 0) (h4 : m 4 = 3 * c ^ 2) (i j k l : Fin d) :
    ∏ p, m (nf i j k l p) = c ^ 2 * (δ i j * δ k l + δ i k * δ j l + δ i l * δ j k) := by
  by_cases hij : i = j
  · subst hij
    by_cases hik : i = k
    · subst hik
      by_cases hil : i = l
      · subst hil
        rw [Fintype.prod_eq_single i (fun p hp => by simp [nf, hp, h0])]
        simp [nf, δ, h4]; ring
      · rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [nf, hil, h3])]
        simp [δ, hil]
    · by_cases hil : i = l
      · subst hil
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [nf, hik, h3])]
        simp [δ, hik, Ne.symm hik]
      · by_cases hkl : k = l
        · subst hkl
          rw [Fintype.prod_eq_mul i k hik (fun p hp => by simp [nf, hp.1, hp.2, h0])]
          have e1 : nf i i k k i = 2 := by simp [nf, hik]
          have e2 : nf i i k k k = 2 := by simp [nf, Ne.symm hik]
          rw [e1, e2, h2]; simp only [δ, if_neg hik, if_neg (Ne.symm hik), ↓reduceIte]; ring
        · rw [Finset.prod_eq_zero (Finset.mem_univ k)
            (by simp [nf, Ne.symm hik, hkl, h1])]
          simp [δ, hik, hkl, hil]
  · by_cases hik : i = k
    · subst hik
      by_cases hil : i = l
      · subst hil
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [nf, hij, h3])]
        simp [δ, hij, Ne.symm hij]
      · by_cases hjl : j = l
        · subst hjl
          rw [Fintype.prod_eq_mul i j hij (fun p hp => by simp [nf, hp.1, hp.2, h0])]
          have e1 : nf i j i j i = 2 := by simp [nf, hij]
          have e2 : nf i j i j j = 2 := by simp [nf, Ne.symm hij]
          rw [e1, e2, h2]; simp only [δ, if_neg hij, if_neg (Ne.symm hij), ↓reduceIte]; ring
        · rw [Finset.prod_eq_zero (Finset.mem_univ j)
            (by simp [nf, Ne.symm hij, hjl, h1])]
          simp [δ, hij, hjl, hil]
    · by_cases hil : i = l
      · subst hil
        by_cases hjk : j = k
        · subst hjk
          rw [Fintype.prod_eq_mul i j hij (fun p hp => by simp [nf, hp.1, hp.2, h0])]
          have e1 : nf i j j i i = 2 := by simp [nf, hij]
          have e2 : nf i j j i j = 2 := by simp [nf, Ne.symm hij]
          rw [e1, e2, h2]; simp only [δ, if_neg hij, if_neg (Ne.symm hij), ↓reduceIte]; ring
        · rw [Finset.prod_eq_zero (Finset.mem_univ j)
            (by simp [nf, Ne.symm hij, hjk, h1])]
          simp [δ, hij, hjk, hik]
      · rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [nf, hij, hik, hil, h1])]
        simp [δ, hij, hik, hil]

lemma sum_delta {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (hB : B.IsSymm) :
    ∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l * (δ i j * δ k l + δ i k * δ j l + δ i l * δ j k) =
      A.trace * B.trace + 2 * (A * B).trace := by
  have T1 : ∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l * (δ i j * δ k l) = A.trace * B.trace := by
    simp only [Matrix.trace, Matrix.diag, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [δ, Ne.symm hj]) (by simp)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k (fun l _ hl => by simp [δ, Ne.symm hl]) (by simp)]
    simp [δ]
  have T2 : ∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l * (δ i k * δ j l) = ∑ i, ∑ j, A i j * B i j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [δ, Ne.symm hk]) (by simp)]
    rw [Finset.sum_eq_single j (fun l _ hl => by simp [δ, Ne.symm hl]) (by simp)]
    simp [δ]
  have T3 : ∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l * (δ i l * δ j k) = ∑ i, ∑ j, A i j * B j i := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [δ, Ne.symm hk]) (by simp)]
    rw [Finset.sum_eq_single i (fun l _ hl => by simp [δ, Ne.symm hl]) (by simp)]
    simp [δ]
  have hsplit : ∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l * (δ i j * δ k l + δ i k * δ j l + δ i l * δ j k) =
      ∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l * (δ i j * δ k l) +
      ∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l * (δ i k * δ j l) +
      ∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l * (δ i l * δ j k) := by
    simp only [mul_add, Finset.sum_add_distrib]
  have htr : (A * B).trace = ∑ i, ∑ j, A i j * B j i := by
    simp [Matrix.trace, Matrix.mul_apply]
  have hsym : ∑ i, ∑ j, A i j * B i j = ∑ i, ∑ j, A i j * B j i :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hB.apply i j]
  rw [hsplit, T1, T2, T3, htr, hsym]; ring

/-! The weighted fourth moments of the product Gaussian. -/

noncomputable abbrev γ (d : ℕ) : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d => gaussianReal 0 1

lemma wmom' (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (hn : n ≤ 4) :
    ∫ y, y ^ n * rexp (-(t * (y * y))) ∂(gaussianReal 0 1) =
      √((1 + 2 * t)⁻¹) * gm ((1 + 2 * t)⁻¹) n := by
  have hc : 0 ≤ (1 + 2 * t)⁻¹ := by positivity
  rw [wmom t ht n, mom _ n hn, Real.coe_toNNReal _ hc]

lemma int1 (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    Integrable (fun y : ℝ => y ^ n * rexp (-(t * (y * y)))) (gaussianReal 0 1) := by
  have hX : (0 : ℝ) ∈ interior (integrableExpSet (fun x : ℝ => x) (gaussianReal 0 1)) := by
    simp
  refine (integrable_pow_of_mem_interior_integrableExpSet hX n).mul_bdd (c := 1)
    (by fun_prop) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg ht (mul_self_nonneg y)

lemma hterm {d : ℕ} (t : ℝ) (ht : 0 ≤ t) (i j k l : Fin d) :
    ∫ x, x i * x j * x k * x l * rexp (-(t * (x ⬝ᵥ x))) ∂(γ d) =
      √((1 + 2 * t)⁻¹) ^ d * ((1 + 2 * t)⁻¹ ^ 2 * (δ i j * δ k l + δ i k * δ j l + δ i l * δ j k)) := by
  simp_rw [prod_form i j k l]
  rw [integral_fintype_prod_eq_prod (f := fun p y => y ^ nf i j k l p * rexp (-(t * (y * y))))]
  simp_rw [wmom' t ht _ (nf_le i j k l _)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  exact key _ _ (by simp [gm]) (by simp [gm]) (by simp [gm]) (by simp [gm]) (by simp [gm]) i j k l

lemma hint {d : ℕ} (t : ℝ) (ht : 0 ≤ t) (i j k l : Fin d) :
    Integrable (fun x : Fin d → ℝ => x i * x j * x k * x l * rexp (-(t * (x ⬝ᵥ x)))) (γ d) := by
  simp_rw [prod_form i j k l]
  exact Integrable.fintype_prod (f := fun p y => y ^ nf i j k l p * rexp (-(t * (y * y))))
    (fun p => int1 t ht _)

lemma quad {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    x ⬝ᵥ A *ᵥ x = ∑ i, ∑ j, A i j * (x i * x j) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma expand {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    (x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x) = ∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l * (x i * x j * x k * x l) := by
  rw [quad, quad, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [Finset.sum_mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => by ring

lemma inner {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (hB : B.IsSymm) (t : ℝ) (ht : 0 ≤ t) :
    ∫ x, (x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x) * rexp (-(t * (x ⬝ᵥ x))) ∂(γ d) =
      √((1 + 2 * t)⁻¹) ^ d * (1 + 2 * t)⁻¹ ^ 2 * (A.trace * B.trace + 2 * (A * B).trace) := by
  have hpt : ∀ x : Fin d → ℝ, (x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x) * rexp (-(t * (x ⬝ᵥ x))) =
      ∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l * (x i * x j * x k * x l * rexp (-(t * (x ⬝ᵥ x)))) := by
    intro x
    rw [expand]
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  simp_rw [hpt]
  have hI : ∀ i j k l, Integrable (fun x : Fin d → ℝ =>
      A i j * B k l * (x i * x j * x k * x l * rexp (-(t * (x ⬝ᵥ x))))) (γ d) :=
    fun i j k l => (hint t ht i j k l).const_mul _
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hI i j k l]
  rw [← sum_delta A B hB, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun l _ => hI i j k l, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hI i j k l,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => hI i j k l, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul, hterm t ht]
  ring

/-! The Laplace identity `1 / q = ∫₀^∞ e^{-tq} dt` and the `t`-integral. -/

lemma lap (a q : ℝ) (hq : 0 ≤ q) : ∫ t in Set.Ioi 0, a * rexp (-(t * q)) = a / q := by
  rcases hq.eq_or_lt with h | h
  · subst h; simp [measureReal_def, Real.volume_Ioi]
  · rw [integral_const_mul]
    have := integral_exp_mul_Ioi (neg_lt_zero.mpr h) 0
    simp_rw [show ∀ t : ℝ, -(t * q) = -q * t from fun t => by ring]
    rw [this]
    simp only [mul_zero, Real.exp_zero]
    field_simp

lemma tint (d : ℕ) : ∫ t in Set.Ioi (0 : ℝ), (1 + 2 * t) ^ (-((d : ℝ) / 2 + 2)) = 1 / ((d : ℝ) + 2) := by
  have hd : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  let g : ℝ → ℝ := fun t => -(1 + 2 * t) ^ (-((d : ℝ) / 2 + 1)) / ((d : ℝ) + 2)
  have hder : ∀ t : ℝ, 0 ≤ t → HasDerivAt g ((1 + 2 * t) ^ (-((d : ℝ) / 2 + 2))) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => 1 + 2 * s) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).const_add 1
    have h2 := ((h1.rpow_const (p := -((d : ℝ) / 2 + 1)) (Or.inl (by positivity))).neg).div_const
      ((d : ℝ) + 2)
    have h3 : HasDerivAt g (-(2 * -((d : ℝ) / 2 + 1) * (1 + 2 * t) ^ (-((d : ℝ) / 2 + 1) - 1)) /
        ((d : ℝ) + 2)) t := h2
    refine h3.congr_deriv ?_
    rw [show -((d : ℝ) / 2 + 1) - 1 = -((d : ℝ) / 2 + 2) by ring]
    field_simp
  have hlim : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun t : ℝ => 1 + 2 * t) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ 1 (Filter.tendsto_id.const_mul_atTop two_pos)
    have h2 := ((tendsto_rpow_neg_atTop (y := (d : ℝ) / 2 + 1) (by positivity)).comp h1).neg.div_const
      ((d : ℝ) + 2)
    have h3 : Filter.Tendsto g Filter.atTop (nhds (-0 / ((d : ℝ) + 2))) := h2
    rwa [neg_zero, zero_div] at h3
  rw [integral_Ioi_of_hasDerivAt_of_nonneg ((hder 0 le_rfl).continuousAt.continuousWithinAt)
    (fun t ht => hder t (le_of_lt ht))
    (fun t ht => Real.rpow_nonneg (by have : (0 : ℝ) < t := ht; linarith) _) hlim]
  simp [g]
  ring

lemma weight (d : ℕ) (b : ℝ) (hb : 0 < b) :
    √(b⁻¹) ^ d * (b⁻¹) ^ 2 = b ^ (-((d : ℝ) / 2 + 2)) := by
  have h1 : √(b⁻¹) = b ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.inv_rpow hb.le, Real.rpow_neg hb.le]
  have h2 : (b⁻¹) ^ 2 = b ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg hb.le, inv_pow, Real.rpow_two]
  rw [h1, h2, ← Real.rpow_natCast, ← Real.rpow_mul hb.le, ← Real.rpow_add hb]
  congr 1; ring

/-! Fubini. -/

lemma Q_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun p _ => mul_self_nonneg (x p)

lemma qbound {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    |x ⬝ᵥ A *ᵥ x| ≤ (∑ i, ∑ j, |A i j|) * (x ⬝ᵥ x) := by
  have hxi : ∀ i, |x i| ≤ √(x ⬝ᵥ x) := fun i => Real.abs_le_sqrt (by
    rw [sq]
    exact Finset.single_le_sum (f := fun p => x p * x p) (fun p _ => mul_self_nonneg (x p))
      (Finset.mem_univ i))
  have hxx : ∀ i j, |x i * x j| ≤ x ⬝ᵥ x := fun i j => by
    rw [abs_mul]
    calc |x i| * |x j| ≤ √(x ⬝ᵥ x) * √(x ⬝ᵥ x) :=
          mul_le_mul (hxi i) (hxi j) (abs_nonneg _) (Real.sqrt_nonneg _)
      _ = x ⬝ᵥ x := Real.mul_self_sqrt (Q_nonneg x)
  calc |x ⬝ᵥ A *ᵥ x| = |∑ i, ∑ j, A i j * (x i * x j)| := by rw [quad]
    _ ≤ ∑ i, |∑ j, A i j * (x i * x j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |A i j * (x i * x j)| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |A i j| * (x ⬝ᵥ x) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hxx i j) (abs_nonneg _)
    _ = (∑ i, ∑ j, |A i j|) * (x ⬝ᵥ x) := by
        rw [Finset.sum_mul]; simp_rw [Finset.sum_mul]

lemma intQ (d : ℕ) : Integrable (fun x : Fin d → ℝ => x ⬝ᵥ x) (γ d) := by
  have : ∀ p : Fin d, Integrable (fun x : Fin d → ℝ => x p * x p) (γ d) := by
    intro p
    have h := Integrable.fintype_prod (μ := fun _ : Fin d => gaussianReal 0 1)
      (f := fun q (y : ℝ) => if q = p then y ^ 2 * rexp (-(0 * (y * y))) else 1) (fun q => by
        split_ifs
        · exact int1 0 le_rfl 2
        · exact integrable_const _)
    refine h.congr (ae_of_all _ fun x => ?_)
    simp [Finset.prod_ite_eq', sq]
  simpa [dotProduct] using integrable_finsetSum _ fun p _ => this p

theorem final (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℝ) (hB : B.IsSymm) :
    ∫ x, (x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x) / (x ⬝ᵥ x) ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1)
      = (A.trace * B.trace + 2 * (A * B).trace) / ((d : ℝ) + 2) := by
  set F : (Fin d → ℝ) → ℝ := fun x => (x ⬝ᵥ A *ᵥ x) * (x ⬝ᵥ B *ᵥ x) with hFdef
  set K := A.trace * B.trace + 2 * (A * B).trace
  have hFc : Continuous F := by
    simp only [hFdef]
    exact (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).mul
      (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id))
  have hQc : Continuous fun x : Fin d → ℝ => x ⬝ᵥ x := continuous_id.dotProduct continuous_id
  have hF0 : ∀ x : Fin d → ℝ, x ⬝ᵥ x = 0 → F x = 0 := by
    intro x hx
    have := qbound A x
    rw [hx, mul_zero] at this
    simp [hFdef, abs_nonpos_iff.mp this]
  have hFb : ∀ x : Fin d → ℝ, |F x| ≤ (∑ i, ∑ j, |A i j|) * (∑ i, ∑ j, |B i j|) *
      ((x ⬝ᵥ x) * (x ⬝ᵥ x)) := by
    intro x
    simp only [hFdef, abs_mul]
    calc |x ⬝ᵥ A *ᵥ x| * |x ⬝ᵥ B *ᵥ x| ≤ ((∑ i, ∑ j, |A i j|) * (x ⬝ᵥ x)) *
        ((∑ i, ∑ j, |B i j|) * (x ⬝ᵥ x)) :=
          mul_le_mul (qbound A x) (qbound B x) (abs_nonneg _)
            (mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
              (Q_nonneg x))
      _ = _ := by ring
  let G : (Fin d → ℝ) → ℝ → ℝ := fun x t => F x * rexp (-(t * (x ⬝ᵥ x)))
  have hGi : Integrable (Function.uncurry G) ((γ d).prod (volume.restrict (Set.Ioi 0))) := by
    have hm : AEStronglyMeasurable (Function.uncurry G) ((γ d).prod (volume.restrict (Set.Ioi 0))) := by
      have : Continuous fun p : (Fin d → ℝ) × ℝ => F p.1 * rexp (-(p.2 * (p.1 ⬝ᵥ p.1))) :=
        (hFc.comp continuous_fst).mul (Real.continuous_exp.comp
          ((continuous_snd.mul (hQc.comp continuous_fst)).neg))
      exact this.aestronglyMeasurable
    rw [integrable_prod_iff hm]
    refine ⟨ae_of_all _ fun x => ?_, ?_⟩
    · rcases (Q_nonneg x).eq_or_lt with h | h
      · simp [Function.uncurry, G, hF0 x h.symm]
      · have h2 : IntegrableOn (fun t => F x * rexp (-(x ⬝ᵥ x) * t)) (Set.Ioi 0) :=
          (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h) 0).const_mul (F x)
        refine h2.congr_fun (fun t _ => ?_) measurableSet_Ioi
        simp only [Function.uncurry, G]; ring_nf
    · have hn : ∀ x, ∫ t in Set.Ioi 0, ‖Function.uncurry G (x, t)‖ = |F x| / (x ⬝ᵥ x) := fun x => by
        simp only [Function.uncurry, G, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact lap _ _ (Q_nonneg x)
      simp_rw [hn]
      refine Integrable.mono' ((intQ d).const_mul
        ((∑ i, ∑ j, |A i j|) * (∑ i, ∑ j, |B i j|)))
        ((hFc.abs.measurable.div hQc.measurable).aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_div, abs_abs, abs_of_nonneg (Q_nonneg x)]
      rcases (Q_nonneg x).eq_or_lt with h | h
      · rw [← h, div_zero, mul_zero]
      · rw [div_le_iff₀ h]
        calc |F x| ≤ _ := hFb x
          _ = _ := by ring
  calc ∫ x, F x / (x ⬝ᵥ x) ∂(γ d) = ∫ x, (∫ t in Set.Ioi 0, G x t) ∂(γ d) := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [G]; rw [lap _ _ (Q_nonneg x)]
    _ = ∫ t in Set.Ioi 0, ∫ x, G x t ∂(γ d) := integral_integral_swap hGi
    _ = ∫ t in Set.Ioi (0 : ℝ), K * (1 + 2 * t) ^ (-((d : ℝ) / 2 + 2)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        simp only [G, hFdef]
        rw [inner A B hB t (le_of_lt ht), weight d (1 + 2 * t) (by have : (0:ℝ) < t := ht; linarith)]
        ring
    _ = K / ((d : ℝ) + 2) := by rw [integral_const_mul, tint, mul_one_div]

end OMA.P_mo_83323

theorem OMA.solution : type_of% @OMA.S_mo_83323.main := fun d A B _ hB =>
  OMA.P_mo_83323.final d A B hB
