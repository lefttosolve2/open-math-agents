import OMAStatements.S_mo_491488
import Mathlib

open MeasureTheory ProbabilityTheory Finset
open scoped unitInterval

lemma binom_sum' (n : ℕ) (p q : ℝ) (h : p + q = 1) :
    ∑ k ∈ range (n+1), (n.choose k : ℝ) * p^k * q^(n-k) = 1 := by
  have := add_pow p q n
  rw [h, one_pow] at this
  rw [this]
  refine sum_congr rfl fun k _ => ?_
  ring

lemma recip_sum' (n : ℕ) (p q : ℝ) (h : p + q = 1) :
    ((n:ℝ)+1) * p * ∑ k ∈ range (n+1), (n.choose k : ℝ) * p^k * q^(n-k) / (1 + (k:ℝ))
      = 1 - q^(n+1) := by
  have h1 := add_pow p q (n+1)
  rw [h, one_pow, sum_range_succ'] at h1
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, Nat.sub_zero] at h1
  have h2 : ∑ k ∈ range (n+1), p ^ (k+1) * q ^ (n + 1 - (k+1)) * ((n+1).choose (k+1) : ℝ)
      = 1 - q^(n+1) := by linarith
  rw [← h2, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have e : ((n:ℝ)+1) * (n.choose k : ℝ) = ((n+1).choose (k+1) : ℝ) * ((k:ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  have hk' : n + 1 - (k + 1) = n - k := by omega
  rw [hk']
  have hpos : (1 + (k:ℝ)) ≠ 0 := by positivity
  field_simp
  linear_combination (p ^ (k+1) * q ^ (n-k)) * e

lemma exp_le' (t : ℝ) (k : ℕ) :
    Real.exp (t / (1 + (k:ℝ))) ≤ 1 + (Real.exp t - 1) / (1 + (k:ℝ)) := by
  have hk : (0:ℝ) < 1 + k := by positivity
  have := convexOn_exp.2 (Set.mem_univ t) (Set.mem_univ 0)
    (show (0:ℝ) ≤ 1/(1+(k:ℝ)) by positivity) (show (0:ℝ) ≤ (k:ℝ)/(1+(k:ℝ)) by positivity)
    (show 1/(1+(k:ℝ)) + (k:ℝ)/(1+(k:ℝ)) = 1 by field_simp)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at this
  have e1 : t / (1 + (k:ℝ)) = 1 / (1 + (k:ℝ)) * t := by ring
  have e2 : 1 + (Real.exp t - 1) / (1 + (k:ℝ)) =
      1 / (1 + (k:ℝ)) * Real.exp t + (k:ℝ) / (1 + (k:ℝ)) := by field_simp; ring
  rw [e1, e2]; exact this

theorem OMA.solution : type_of% @OMA.S_mo_491488.main := by
  intro Ω _ P X n p hX t m a
  have hR : Finset.Iic n = Finset.range (n+1) := by
    ext k; simp
  have hm : m = ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * (p : ℝ)^k *
      (1 - (p : ℝ))^(n-k) * Real.exp (t / (1 + (k : ℝ))) := by
    have := hX.integral_comp (f := fun k : ℕ => Real.exp (t / (1 + (k:ℝ))))
      (Measurable.of_discrete).aestronglyMeasurable
    rw [Function.comp_def] at this
    simp only [m]
    rw [this, integral_binomial, hR]
    simp [smul_eq_mul]
  refine ⟨hm, ?_⟩
  have hS : ∑ k ∈ range (n+1), (n.choose k : ℝ) * (p:ℝ)^k * (1 - (p:ℝ))^(n-k) / (1 + (k:ℝ))
      = a := by
    by_cases hp : (p:ℝ) = 0
    · simp only [a, if_pos hp]
      rw [sum_range_succ']
      simp [hp]
    · simp only [a, if_neg hp]
      rw [eq_div_iff (mul_ne_zero (by positivity) hp)]
      have := recip_sum' n p (1 - p) (by ring)
      linarith
  have hw : ∀ k ∈ range (n+1), (0:ℝ) ≤ (n.choose k : ℝ) * (p:ℝ)^k * (1 - (p:ℝ))^(n-k) := by
    intro k _
    have h0 : (0:ℝ) ≤ p := p.2.1
    have h1 : (p:ℝ) ≤ 1 := p.2.2
    have : (0:ℝ) ≤ 1 - p := by linarith
    positivity
  rw [hm]
  calc _ ≤ ∑ k ∈ range (n+1), (n.choose k : ℝ) * (p:ℝ)^k * (1 - (p:ℝ))^(n-k) *
        (1 + (Real.exp t - 1) / (1 + (k:ℝ))) :=
        sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (exp_le' t k) (hw k hk)
    _ = ∑ k ∈ range (n+1), (n.choose k : ℝ) * (p:ℝ)^k * (1 - (p:ℝ))^(n-k) +
        (Real.exp t - 1) * ∑ k ∈ range (n+1),
          (n.choose k : ℝ) * (p:ℝ)^k * (1 - (p:ℝ))^(n-k) / (1 + (k:ℝ)) := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun k _ => ?_
        ring
    _ = 1 + (Real.exp t - 1) * a := by
        rw [binom_sum' n p (1 - p) (by ring), hS]
