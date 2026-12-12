import OMAReductions.R_arxiv_2603_29973_R1_H1_R1

/-!
# A geometric bound for a generalized central trinomial coefficient

Replacing the negative constant term by its absolute value majorizes every
coefficient of every power. Evaluation at one then bounds each coefficient
of the polynomial with nonnegative coefficients.
-/

-- Step arxiv-2603.29973.R1.H1.R1.H2: hypothesis H2 of reduction arxiv-2603.29973.R1.H1.R1
-- Credit: @shayan621993

open scoped BigOperators
open Polynomial

private lemma abs_coeff_mul_le (p q r s : ℤ[X])
    (hp : ∀ i, |p.coeff i| ≤ q.coeff i) (hr : ∀ i, |r.coeff i| ≤ s.coeff i)
    (n : ℕ) : |(p * r).coeff n| ≤ (q * s).coeff n := by
  rw [coeff_mul, coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]
  exact mul_le_mul (hp i.1) (hr i.2) (abs_nonneg _) ((abs_nonneg _).trans (hp i.1))

private lemma abs_coeff_pow_mul_le_eval (p q : ℤ[X])
    (h : ∀ i, |p.coeff i| ≤ q.coeff i) (x : ℤ) (hx : 0 ≤ x) (n j : ℕ) :
    |(p ^ n).coeff j| * x ^ j ≤ q.eval x ^ n := by
  have hpowers (k : ℕ) : ∀ i, |(p ^ k).coeff i| ≤ (q ^ k).coeff i := by
    induction k with
    | zero =>
        intro i
        simp only [pow_zero, coeff_one]
        split_ifs <;> decide
    | succ k ih =>
        intro i
        rw [pow_succ, pow_succ]
        exact abs_coeff_mul_le _ _ _ _ ih h i
  have hterms (i : ℕ) : 0 ≤ (q ^ n).coeff i * x ^ i :=
    mul_nonneg ((abs_nonneg _).trans (hpowers n i)) (pow_nonneg hx i)
  have hcoeff := mul_le_mul_of_nonneg_right (hpowers n j) (pow_nonneg hx j)
  rw [← eval_pow, eval_eq_sum, sum_def]
  by_cases hj : j ∈ (q ^ n).support
  · exact hcoeff.trans (Finset.single_le_sum (fun i _ => hterms i) hj)
  · have hj0 : (q ^ n).coeff j = 0 := notMem_support_iff.mp hj
    rw [hj0, zero_mul] at hcoeff
    exact hcoeff.trans (Finset.sum_nonneg fun i _ => hterms i)

theorem OMA.solution : OMA.R_arxiv_2603_29973_R1_H1_R1.H2 := by
  intro k
  have h (i : ℕ) :
      |((X ^ 2 + C 8 * X + C (-3) : ℤ[X]).coeff i)| ≤
        (X ^ 2 + C 8 * X + C 3 : ℤ[X]).coeff i := by
    simp only [coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
    split_ifs <;> norm_num at *
  have heval : (X ^ 2 + C 8 * X + C 3 : ℤ[X]).eval 1 = 12 := by norm_num
  have hb := abs_coeff_pow_mul_le_eval _ _ h 1 (by decide) (2 * k) (2 * k)
  rw [heval, one_pow, mul_one] at hb
  change |((OMA.S_arxiv_2603_29973.trinomial (2 * k) 8 (-3) : ℤ) : ℝ)| ≤ _
  exact_mod_cast hb

