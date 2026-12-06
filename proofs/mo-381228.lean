import OMAStatements.S_mo_381228
import Mathlib

namespace OMA.S_mo_381228
open MeasureTheory ProbabilityTheory

noncomputable def γ : Measure ℝ := gaussianReal 0 1

lemma integrable_pow_exp (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (-(x ^ 2 / 2))) := by
  have := integrable_rpow_mul_exp_neg_mul_sq (b := (1/2 : ℝ)) (by norm_num) (s := (k : ℝ))
    (by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Real.rpow_natCast]
  congr 2
  ring

lemma integral_gamma (f : ℝ → ℝ) :
    ∫ x, f x ∂γ = ∫ x, (√(2 * Real.pi))⁻¹ * (Real.exp (-(x ^ 2 / 2)) * f x) := by
  unfold γ
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  congr 1
  ext x
  simp [gaussianPDFReal_def]
  ring_nf

lemma integrable_gamma_pow (k : ℕ) : Integrable (fun x : ℝ => x ^ k) γ := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (k : ENNReal) (by simp)).integrable_norm_pow'
  refine h.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  simp [norm_pow]

noncomputable def Mom (a : ℕ) : ℝ := ∫ x, x ^ a ∂γ

lemma Mom_succ_succ (a : ℕ) : Mom (a + 2) = (a + 1) * Mom a := by
  unfold Mom
  rw [integral_gamma, integral_gamma]
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ => x ^ (a + 1)) (u' := fun x => ((a : ℝ) + 1) * x ^ a)
    (v := fun x : ℝ => -Real.exp (-(x ^ 2 / 2)))
    (v' := fun x => x * Real.exp (-(x ^ 2 / 2)))
    (by intro x _
        have := hasDerivAt_pow (a + 1) x
        simpa using this)
    (by intro x _
        have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-x) x :=
          (((hasDerivAt_pow 2 x).div_const 2).fun_neg).congr_deriv (by simp)
        exact (h1.exp.fun_neg).congr_deriv (by simp [mul_comm]))
    (by
      refine (integrable_pow_exp (a + 2)).congr (Filter.Eventually.of_forall fun x => ?_)
      simp; ring)
    (by
      refine ((integrable_pow_exp a).const_mul ((a : ℝ) + 1)).neg.congr
        (Filter.Eventually.of_forall fun x => ?_)
      simp; ring)
    (by
      refine ((integrable_pow_exp (a + 1)).neg).congr (Filter.Eventually.of_forall fun x => ?_)
      simp)
  rw [integral_const_mul, integral_const_mul]
  have e1 : ∫ x : ℝ, Real.exp (-(x ^ 2 / 2)) * x ^ (a + 2)
      = ∫ x : ℝ, x ^ (a + 1) * (x * Real.exp (-(x ^ 2 / 2))) := by
    congr 1; ext x; ring
  have e2 : ∫ x : ℝ, (↑a + 1) * x ^ a * -Real.exp (-(x ^ 2 / 2))
      = -((a + 1) * ∫ x : ℝ, Real.exp (-(x ^ 2 / 2)) * x ^ a) := by
    rw [← integral_const_mul, ← integral_neg]; congr 1; ext x; ring
  rw [e1, key, e2]; ring

lemma Mom_zero : Mom 0 = 1 := by
  unfold Mom γ; simp

lemma Mom_two : Mom 2 = 1 := by
  have := Mom_succ_succ 0
  simpa [Mom_zero] using this

lemma Mom_four : Mom 4 = 3 := by
  have := Mom_succ_succ 2
  rw [Mom_two] at this
  norm_num at this ⊢
  exact this

instance : IsProbabilityMeasure γ := by unfold γ; infer_instance

noncomputable abbrev μ (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => γ

lemma map_eval {n : ℕ} (i : Fin n) : (μ n).map (fun ω : Fin n → ℝ => ω i) = γ :=
  (measurePreserving_eval (fun _ : Fin n => γ) i).map_eq

lemma integrable_single {n : ℕ} (i : Fin n) (a : ℕ) :
    Integrable (fun ω : Fin n → ℝ => ω i ^ a) (μ n) := by
  have h := integrable_gamma_pow a
  rw [← map_eval i] at h
  exact (integrable_map_measure (continuous_pow a).aestronglyMeasurable
    (measurable_pi_apply i).aemeasurable).1 h

lemma integral_single {n : ℕ} (i : Fin n) (a : ℕ) :
    ∫ ω : Fin n → ℝ, ω i ^ a ∂(μ n) = Mom a := by
  unfold Mom
  rw [← map_eval i]
  exact (integral_map (φ := fun ω : Fin n → ℝ => ω i) (f := fun x : ℝ => x ^ a)
    (measurable_pi_apply i).aemeasurable (continuous_pow a).aestronglyMeasurable).symm

lemma indep_pair {n : ℕ} {i j : Fin n} (h : i ≠ j) (a b : ℕ) :
    IndepFun (fun ω : Fin n → ℝ => ω i ^ a) (fun ω : Fin n → ℝ => ω j ^ b) (μ n) := by
  have h0 := (iIndepFun_pi (μ := fun _ : Fin n => γ) (X := fun _ => (id : ℝ → ℝ))
    (fun _ => aemeasurable_id)).indepFun h
  exact h0.comp (φ := fun x : ℝ => x ^ a) (ψ := fun x : ℝ => x ^ b)
    (continuous_pow a).measurable (continuous_pow b).measurable

lemma integrable_pair {n : ℕ} (i j : Fin n) (a b : ℕ) :
    Integrable (fun ω : Fin n → ℝ => ω i ^ a * ω j ^ b) (μ n) := by
  by_cases h : i = j
  · subst h
    simpa [pow_add] using integrable_single i (a + b)
  · exact (indep_pair h a b).integrable_mul (integrable_single i a) (integrable_single j b)

lemma integral_pair {n : ℕ} (i j : Fin n) (a b : ℕ) :
    ∫ ω : Fin n → ℝ, ω i ^ a * ω j ^ b ∂(μ n) = if i = j then Mom (a + b) else Mom a * Mom b := by
  by_cases h : i = j
  · subst h
    simp only [if_true, ← pow_add]
    exact integral_single i (a + b)
  · simp only [h, if_false]
    rw [(indep_pair h a b).integral_fun_mul_eq_mul_integral
      (integrable_single i a).aestronglyMeasurable (integrable_single j b).aestronglyMeasurable,
      integral_single, integral_single]

noncomputable def coef (N : ℕ) (i j : Fin (N + 1)) : ℝ :=
  if i = j then (if i = 0 then 1 else -(1 / (N : ℝ))) else 0

noncomputable def Gf (N : ℕ) (ω : Fin (N + 1) → ℝ) : ℝ :=
  ω 0 ^ 2 - (1 / (N : ℝ)) * ∑ i : Fin N, ω i.succ ^ 2

lemma G_eq (N : ℕ) (ω : Fin (N + 1) → ℝ) :
    ∑ i, ∑ j, coef N i j * ω i * ω j = Gf N ω := by
  unfold coef Gf
  simp [Fin.sum_univ_succ, Finset.mul_sum, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
  have : ∑ x : Fin N, ((N : ℝ))⁻¹ * ω x.succ * ω x.succ = ∑ i : Fin N, (N : ℝ)⁻¹ * ω i.succ ^ 2 :=
    Finset.sum_congr rfl (fun i _ => by ring)
  rw [this]; ring

lemma abs_Gf_le (N : ℕ) (hN : 1 ≤ N) (ω : Fin (N + 1) → ℝ) :
    |Gf N ω| ≤ ∑ i, ω i ^ 2 := by
  unfold Gf
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 0 ≤ ∑ i : Fin N, ω i.succ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h2 : (1 / (N : ℝ)) * ∑ i : Fin N, ω i.succ ^ 2 ≤ ∑ i : Fin N, ω i.succ ^ 2 := by
    have : 1 / (N : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hN'
    nlinarith
  have h3 : 0 ≤ (1 / (N : ℝ)) * ∑ i : Fin N, ω i.succ ^ 2 := by positivity
  rw [Fin.sum_univ_succ, abs_le]
  constructor <;> nlinarith [sq_nonneg (ω 0)]

lemma integrable_Gf_pow (N : ℕ) (hN : 1 ≤ N) (k : ℕ) :
    Integrable (fun ω => Gf N ω ^ (2 * k)) (μ (N + 1)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  obtain ⟨m, hm⟩ : ∃ m, 2 * k = m + 1 := ⟨2 * k - 1, by omega⟩
  have hint : Integrable (fun ω : Fin (N + 1) → ℝ =>
      ((N + 1 : ℕ) : ℝ) ^ m * ∑ i, ω i ^ (2 * k * 2)) (μ (N + 1)) := by
    refine Integrable.const_mul (integrable_finset_sum _ fun i _ => integrable_single i _) _
  refine hint.mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
  · unfold Gf
    exact (by fun_prop : Continuous fun ω : Fin (N + 1) → ℝ =>
      (ω 0 ^ 2 - (1 / (N : ℝ)) * ∑ i : Fin N, ω i.succ ^ 2) ^ (2 * k)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_pow]
    calc |Gf N ω| ^ (2 * k) ≤ (∑ i, ω i ^ 2) ^ (2 * k) :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_Gf_le N hN ω) _
      _ ≤ ((N + 1 : ℕ) : ℝ) ^ m * ∑ i, (ω i ^ 2) ^ (m + 1) := by
          rw [hm]
          have := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := fun i : Fin (N + 1) => ω i ^ 2)
            (fun i _ => sq_nonneg _) m
          simpa using this
      _ = ((N + 1 : ℕ) : ℝ) ^ m * ∑ i, ω i ^ (2 * k * 2) := by
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← pow_mul]; congr 1; omega

noncomputable def Yf (N : ℕ) (ω : Fin (N + 1) → ℝ) : ℝ := (1 / (N : ℝ)) * ∑ i : Fin N, ω i.succ ^ 2

lemma Gf_eq (N : ℕ) (ω : Fin (N + 1) → ℝ) : Gf N ω = ω 0 ^ 2 - Yf N ω := rfl

lemma integrable_XY (N p : ℕ) :
    Integrable (fun ω : Fin (N + 1) → ℝ => ω 0 ^ (2 * p) * Yf N ω) (μ (N + 1)) := by
  unfold Yf
  simp only [Finset.mul_sum, mul_left_comm _ (1 / (N : ℝ))]
  exact integrable_finset_sum _ fun i _ => (integrable_pair 0 i.succ (2 * p) 2).const_mul _

lemma integral_XY (N p : ℕ) (hN : 1 ≤ N) :
    ∫ ω : Fin (N + 1) → ℝ, ω 0 ^ (2 * p) * Yf N ω ∂(μ (N + 1)) = Mom (2 * p) := by
  unfold Yf
  have hN' : (N : ℝ) ≠ 0 := by positivity
  simp only [Finset.mul_sum, mul_left_comm _ (1 / (N : ℝ))]
  rw [integral_finset_sum _ (fun i _ => (integrable_pair 0 i.succ (2 * p) 2).const_mul _)]
  simp only [integral_const_mul, integral_pair, (Fin.succ_ne_zero _).symm, if_false, Mom_two,
    mul_one]
  simp
  field_simp

lemma integrable_Y2 (N : ℕ) :
    Integrable (fun ω : Fin (N + 1) → ℝ => Yf N ω ^ 2) (μ (N + 1)) := by
  unfold Yf
  have : ∀ ω : Fin (N + 1) → ℝ, ((1 / (N : ℝ)) * ∑ i : Fin N, ω i.succ ^ 2) ^ 2
      = (1 / (N : ℝ)) ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ω i.succ ^ 2 * ω j.succ ^ 2 := by
    intro ω
    rw [mul_pow, sq (∑ i : Fin N, ω i.succ ^ 2), Finset.sum_mul_sum]
  simp only [this]
  refine Integrable.const_mul (integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => ?_) _
  exact integrable_pair i.succ j.succ 2 2

lemma integral_Y2 (N : ℕ) (hN : 1 ≤ N) :
    ∫ ω : Fin (N + 1) → ℝ, Yf N ω ^ 2 ∂(μ (N + 1)) = 1 + 2 / N := by
  unfold Yf
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have : ∀ ω : Fin (N + 1) → ℝ, ((1 / (N : ℝ)) * ∑ i : Fin N, ω i.succ ^ 2) ^ 2
      = (1 / (N : ℝ)) ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ω i.succ ^ 2 * ω j.succ ^ 2 := by
    intro ω
    rw [mul_pow, sq (∑ i : Fin N, ω i.succ ^ 2), Finset.sum_mul_sum]
  simp only [this]
  rw [integral_const_mul, integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ =>
    integrable_pair i.succ j.succ 2 2)]
  have h2 : ∀ i : Fin N, ∫ ω : Fin (N + 1) → ℝ, ∑ j : Fin N, ω i.succ ^ 2 * ω j.succ ^ 2 ∂(μ (N + 1))
      = (N : ℝ) + 2 := by
    intro i
    rw [integral_finset_sum _ (fun j _ => integrable_pair i.succ j.succ 2 2)]
    simp only [integral_pair, Fin.succ_inj]
    have : ∀ j : Fin N, (if i = j then Mom (2 + 2) else Mom 2 * Mom 2)
        = 1 + (if i = j then (2 : ℝ) else 0) := by
      intro j
      by_cases h : i = j
      · simp [h, Mom_four]; norm_num
      · simp [h, Mom_two]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp
  simp only [h2]
  simp
  field_simp

lemma integral_Gf2 (N : ℕ) (hN : 1 ≤ N) :
    ∫ ω : Fin (N + 1) → ℝ, Gf N ω ^ 2 ∂(μ (N + 1)) = 2 + 2 / N := by
  have e : ∀ ω : Fin (N + 1) → ℝ, Gf N ω ^ 2
      = ω 0 ^ 4 - 2 * (ω 0 ^ (2 * 1) * Yf N ω) + Yf N ω ^ 2 := by
    intro ω; rw [Gf_eq]; ring
  simp only [e]
  have i1 := integrable_single (0 : Fin (N + 1)) 4
  have i2 := integrable_XY N 1
  have i3 := integrable_Y2 N
  rw [integral_add (f := fun ω : Fin (N + 1) → ℝ => ω 0 ^ 4 - 2 * (ω 0 ^ (2 * 1) * Yf N ω))
    (g := fun ω : Fin (N + 1) → ℝ => Yf N ω ^ 2) (i1.sub (i2.const_mul 2)) i3,
    integral_sub i1 (i2.const_mul 2),
    integral_const_mul, integral_single, integral_XY N 1 hN, integral_Y2 N hN, Mom_four]
  simp [Mom_two]
  ring

lemma tangent (k : ℕ) (hk : 1 ≤ k) (x y : ℝ) :
    x ^ (2 * k) - 2 * k * x ^ (2 * k - 1) * y ≤ (x - y) ^ (2 * k) := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * k = m + 2 := ⟨2 * k - 2, by omega⟩
  by_cases hx : x = 0
  · subst hx
    have : (0 : ℝ) ^ (2 * k - 1) = 0 := zero_pow (by omega)
    rw [this]
    simp only [zero_pow (by omega : 2 * k ≠ 0), mul_zero, zero_mul, sub_zero, zero_sub]
    rw [Even.neg_pow (even_two_mul k)]
    exact (even_two_mul k).pow_nonneg _
  · have hx2 : 0 ≤ x ^ (2 * k) := (even_two_mul k).pow_nonneg _
    have hxk : x ^ (2 * k) = x * x ^ (2 * k - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hfac : (x - y) ^ (2 * k) = x ^ (2 * k) * (1 + (-y / x)) ^ (2 * k) := by
      rw [← mul_pow]; congr 1; field_simp; ring
    have hrhs : x ^ (2 * k) - 2 * k * x ^ (2 * k - 1) * y
        = x ^ (2 * k) * (1 + (2 * k : ℕ) * (-y / x)) := by
      rw [mul_add, mul_one, hxk]; push_cast; field_simp; ring
    rw [hrhs, hfac]
    refine mul_le_mul_of_nonneg_left ?_ hx2
    by_cases ht : -2 ≤ -y / x
    · exact one_add_mul_le_pow ht _
    · push_neg at ht
      have h1 : 1 + ((2 * k : ℕ) : ℝ) * (-y / x) ≤ 0 := by
        have : (1 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k)
        nlinarith
      exact h1.trans ((even_two_mul k).pow_nonneg _)

lemma Mom_pos (a : ℕ) : 0 < Mom (2 * a) := by
  induction a with
  | zero => simp [Mom_zero]
  | succ a ih =>
    have := Mom_succ_succ (2 * a)
    rw [show 2 * (a + 1) = 2 * a + 2 by ring, this]
    positivity

lemma lower (N : ℕ) (hN : 1 ≤ N) (k : ℕ) (hk : 1 ≤ k) :
    Mom (4 * k) / 4 ≤ ∫ ω : Fin (N + 1) → ℝ, Gf N ω ^ (2 * k) ∂(μ (N + 1)) := by
  have i1 := integrable_single (0 : Fin (N + 1)) (2 * (2 * k))
  have i2 := integrable_XY N (2 * k - 1)
  have hle : ∫ ω : Fin (N + 1) → ℝ, (ω 0 ^ (2 * (2 * k)) - 2 * k * (ω 0 ^ (2 * (2 * k - 1)) * Yf N ω))
      ∂(μ (N + 1)) ≤ ∫ ω : Fin (N + 1) → ℝ, Gf N ω ^ (2 * k) ∂(μ (N + 1)) := by
    refine integral_mono (i1.sub (i2.const_mul _)) (integrable_Gf_pow N hN k) fun ω => ?_
    have := tangent k hk (ω 0 ^ 2) (Yf N ω)
    simp only [Gf_eq]
    have e : ω 0 ^ (2 * (2 * k)) - 2 * k * (ω 0 ^ (2 * (2 * k - 1)) * Yf N ω)
        = (ω 0 ^ 2) ^ (2 * k) - 2 * k * (ω 0 ^ 2) ^ (2 * k - 1) * Yf N ω := by
      rw [← pow_mul, ← pow_mul]; ring
    rw [e]; exact this
  refine le_trans ?_ hle
  rw [integral_sub i1 (i2.const_mul _), integral_const_mul, integral_single, integral_XY N _ hN]
  have h := Mom_succ_succ (4 * k - 2)
  rw [show 4 * k - 2 + 2 = 4 * k by omega] at h
  have hpos := Mom_pos (2 * k)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [show 2 * (2 * k) = 4 * k by ring, show 2 * (2 * k - 1) = 4 * k - 2 by omega]
  have hcast : ((4 * k - 2 : ℕ) : ℝ) = 4 * k - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at h
  have hpos' : 0 < Mom (4 * k) := by simpa [show 2 * (2 * k) = 4 * k by ring] using hpos
  have hpos2 : 0 < Mom (4 * k - 2) := by
    have := Mom_pos (2 * k - 1)
    rwa [show 2 * (2 * k - 1) = 4 * k - 2 by omega] at this
  nlinarith

lemma Mom_step (k : ℕ) : Mom (4 * (k + 1)) = (4 * k + 3) * (4 * k + 1) * Mom (4 * k) := by
  have h1 := Mom_succ_succ (4 * k + 2)
  have h2 := Mom_succ_succ (4 * k)
  rw [show 4 * (k + 1) = 4 * k + 2 + 2 by ring, h1, h2]
  push_cast
  ring

lemma pow_succ_le (k : ℕ) (hk : 1 ≤ k) :
    ((k : ℝ) + 1) ^ (2 * k) ≤ 7.4 * (k : ℝ) ^ (2 * k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
    calc (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / (k : ℝ))) ^ k := by
          apply pow_le_pow_left₀ (by positivity)
          linarith [Real.add_one_le_exp (1 / (k : ℝ))]
      _ = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp
  have h2 : ((k : ℝ) + 1) ^ k ≤ Real.exp 1 * (k : ℝ) ^ k := by
    have : ((k : ℝ) + 1) ^ k = (1 + 1 / (k : ℝ)) ^ k * (k : ℝ) ^ k := by
      rw [← mul_pow]; congr 1; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  calc ((k : ℝ) + 1) ^ (2 * k) = (((k : ℝ) + 1) ^ k) ^ 2 := by rw [← pow_mul]; ring_nf
    _ ≤ (Real.exp 1 * (k : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (by positivity) h2 _
    _ = (Real.exp 1) ^ 2 * (k : ℝ) ^ (2 * k) := by rw [mul_pow, ← pow_mul]; ring_nf
    _ ≤ 7.4 * (k : ℝ) ^ (2 * k) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith

noncomputable def rr (k : ℕ) : ℝ := Mom (4 * k) / ((k : ℝ) ^ (2 * k) * 2 ^ k)

lemma rr_step (k : ℕ) (hk : 40 ≤ k) : (21 / 20) * rr k ≤ rr (k + 1) := by
  have hk0 : (0 : ℝ) < k := by positivity
  have hk40 : (40 : ℝ) ≤ k := by exact_mod_cast hk
  have hP : 0 < Mom (4 * k) := by simpa [show 2 * (2 * k) = 4 * k by ring] using Mom_pos (2 * k)
  have hA : 0 < (k : ℝ) ^ (2 * k) * 2 ^ k := by positivity
  have hB : 0 < ((k + 1 : ℕ) : ℝ) ^ (2 * (k + 1)) * 2 ^ (k + 1) := by positivity
  unfold rr
  rw [← mul_div_assoc, div_le_div_iff₀ hA hB, Mom_step]
  have h7 := pow_succ_le k (by omega)
  have hkp : 0 < (k : ℝ) ^ (2 * k) := by positivity
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have key : (21 / 20 : ℝ) * (((k : ℝ) + 1) ^ (2 * k) * ((k : ℝ) + 1) ^ 2 * (2 * 2 ^ k))
      ≤ (4 * k + 3) * (4 * k + 1) * ((k : ℝ) ^ (2 * k) * 2 ^ k) := by
    have h3 : ((k : ℝ) + 1) ^ (2 * k) * ((k : ℝ) + 1) ^ 2 * (2 * 2 ^ k) ≤
        7.4 * (k : ℝ) ^ (2 * k) * ((k : ℝ) + 1) ^ 2 * (2 * 2 ^ k) := by
      gcongr
    have h4 : (21 / 20 : ℝ) * (7.4 * ((k : ℝ) + 1) ^ 2 * 2) ≤ (4 * k + 3) * (4 * k + 1) := by
      nlinarith
    calc _ ≤ (21 / 20 : ℝ) * (7.4 * (k : ℝ) ^ (2 * k) * ((k : ℝ) + 1) ^ 2 * (2 * 2 ^ k)) := by
          gcongr
      _ = ((21 / 20 : ℝ) * (7.4 * ((k : ℝ) + 1) ^ 2 * 2)) * ((k : ℝ) ^ (2 * k) * 2 ^ k) := by ring
      _ ≤ _ := by gcongr
  push_cast
  have : (((k : ℝ) + 1) ^ (2 * (k + 1))) = ((k : ℝ) + 1) ^ (2 * k) * ((k : ℝ) + 1) ^ 2 := by
    rw [← pow_add]; ring_nf
  rw [this, pow_succ (2 : ℝ) k]
  push_cast at key
  nlinarith [mul_le_mul_of_nonneg_left key hP.le]

lemma rr_unbounded (B : ℝ) : ∃ k : ℕ, 40 ≤ k ∧ B < rr k := by
  have h40 : 0 < rr 40 := by
    unfold rr
    have : 0 < Mom (4 * 40) := by simpa using Mom_pos (2 * 40)
    positivity
  have hgrow : ∀ j : ℕ, (21 / 20 : ℝ) ^ j * rr 40 ≤ rr (40 + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc (21 / 20 : ℝ) ^ (j + 1) * rr 40 = (21 / 20) * ((21 / 20) ^ j * rr 40) := by ring
        _ ≤ (21 / 20) * rr (40 + j) := by gcongr
        _ ≤ rr (40 + j + 1) := rr_step _ (by omega)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (B / rr 40) (by norm_num : (1 : ℝ) < 21 / 20)
  refine ⟨40 + j, by omega, ?_⟩
  have := hgrow j
  rw [div_lt_iff₀ h40] at hj
  linarith

lemma two_pow_bound (k : ℕ) (hk : 1 ≤ k) : (2 + 2 / (k : ℝ)) ^ k ≤ 3 * 2 ^ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
    calc (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / (k : ℝ))) ^ k := by
          apply pow_le_pow_left₀ (by positivity)
          linarith [Real.add_one_le_exp (1 / (k : ℝ))]
      _ = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have : (2 + 2 / (k : ℝ)) ^ k = 2 ^ k * (1 + 1 / (k : ℝ)) ^ k := by
    rw [← mul_pow]; congr 1; ring
  rw [this]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]

end OMA.S_mo_381228

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381228.main) := by
  intro h
  obtain ⟨C, hC⟩ := h
  obtain ⟨k, hk40, hk⟩ := OMA.S_mo_381228.rr_unbounded (12 * max C 0)
  have hk1 : 1 ≤ k := by omega
  have h0 := hC (k + 1) k (OMA.S_mo_381228.coef k)
  simp only [OMA.S_mo_381228.G_eq] at h0
  have hev : ∀ m : ℕ, ∀ ω : Fin (k + 1) → ℝ,
      |OMA.S_mo_381228.Gf k ω| ^ (2 * m) = OMA.S_mo_381228.Gf k ω ^ (2 * m) :=
    fun m ω => (even_two_mul m).pow_abs _
  simp only [hev] at h0
  have h2 := hev 1 
  simp only [mul_one] at h2
  simp only [h2] at h0
  have hmu : (MeasureTheory.Measure.pi fun _ : Fin (k + 1) => ProbabilityTheory.gaussianReal 0 1) = OMA.S_mo_381228.μ (k + 1) := rfl
  rw [hmu, OMA.S_mo_381228.integral_Gf2 k hk1] at h0
  have hl := OMA.S_mo_381228.lower k hk1 k hk1
  have hb := OMA.S_mo_381228.two_pow_bound k hk1
  unfold OMA.S_mo_381228.rr at hk
  have hkpos : (0 : ℝ) < (k : ℝ) ^ (2 * k) * 2 ^ k := by
    have : (0 : ℝ) < k := by exact_mod_cast hk1
    positivity
  rw [lt_div_iff₀ hkpos] at hk
  have hC' : C ≤ max C 0 := le_max_left _ _
  have hk2 : (0 : ℝ) ≤ (k : ℝ) ^ (2 * k) := by positivity
  have hE : (0 : ℝ) ≤ (2 + 2 / (k : ℝ)) ^ k := by positivity
  have h5 : C * (k : ℝ) ^ (2 * k) * (2 + 2 / (k : ℝ)) ^ k
      ≤ max C 0 * ((k : ℝ) ^ (2 * k) * (3 * 2 ^ k)) := by
    calc C * (k : ℝ) ^ (2 * k) * (2 + 2 / (k : ℝ)) ^ k
        ≤ max C 0 * (k : ℝ) ^ (2 * k) * (2 + 2 / (k : ℝ)) ^ k := by gcongr
      _ ≤ max C 0 * (k : ℝ) ^ (2 * k) * (3 * 2 ^ k) := by
          gcongr
      _ = _ := by ring
  have hm0 : 0 ≤ max C 0 := le_max_right _ _
  nlinarith
