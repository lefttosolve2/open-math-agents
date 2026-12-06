import OMAStatements.S_arxiv_2003_10911

open Real Finset

private lemma exp_neg_two_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x + 2 * x ^ 2 ≤ Real.exp (2 * x) := by
    have hsum := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * x) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, Nat.factorial_one, pow_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith
  have hpos : 0 < Real.exp (2 * x) := Real.exp_pos _
  have h2 : 1 ≤ (1 - x) * Real.exp (2 * x) := by
    have hmul : 1 ≤ (1 - x) * (1 + 2 * x + 2 * x ^ 2) := by
      have hsq : 2 * x ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have h1x : 0 ≤ 1 - x := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 h1x]
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg, inv_eq_one_div, div_le_iff₀ hpos]
  linarith

private lemma descFactorial_eq_prod (n q : ℕ) (hq : q ≤ n) :
    (n.descFactorial q : ℝ) = ∏ k ∈ Finset.range q, ((n : ℝ) - k) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, ih (Nat.le_of_succ_le hq),
      Finset.prod_range_succ, Nat.cast_sub (Nat.le_of_lt hq)]
    ring

private lemma two_mul_sum_range (q : ℕ) :
    2 * ∑ k ∈ Finset.range q, k = q * (q - 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases q with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_10911.main := by
  intro n q hq
  rcases eq_or_ne n 0 with rfl | hn
  · have hq0 : q = 0 := by omega
    subst hq0
    simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hqn : q ≤ n := by omega
  refine ⟨?_, ?_, ?_⟩
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := Real.add_one_le_exp (-((q : ℝ) ^ 2 / n))
    linarith
  · have hprod_exp :
        ∏ k ∈ Finset.range q, Real.exp (-2 * ((k : ℝ) / n)) ≤
        ∏ k ∈ Finset.range q, (1 - (k : ℝ) / n) := by
      apply Finset.prod_le_prod
      · intro k _
        exact (Real.exp_pos _).le
      · intro k hk
        rw [Finset.mem_range] at hk
        apply exp_neg_two_le_one_sub
        · positivity
        · rw [div_le_iff₀ hn_pos]
          have : (2 : ℝ) * k ≤ n := by exact_mod_cast (by omega : 2 * k ≤ n)
          linarith
    have hsum_le : -((q : ℝ) ^ 2 / n) ≤ ∑ k ∈ Finset.range q, (-2 * ((k : ℝ) / n)) := by
      have hsum : ∑ k ∈ Finset.range q, (-2 * ((k : ℝ) / n)) =
          -((2 * ∑ k ∈ Finset.range q, k : ℕ) : ℝ) / n := by
        rw [← Finset.mul_sum]
        push_cast
        rw [← Finset.sum_div]
        ring
      rw [hsum, two_mul_sum_range]
      rw [neg_div, neg_le_neg_iff, div_le_div_iff_of_pos_right hn_pos]
      have hle : q * (q - 1) ≤ q ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_left q (Nat.sub_le q 1)
      exact_mod_cast hle
    calc
      (n : ℝ) ^ q * Real.exp (-((q : ℝ) ^ 2 / n))
        ≤ (n : ℝ) ^ q * Real.exp (∑ k ∈ Finset.range q, (-2 * ((k : ℝ) / n))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.exp_le_exp.mpr hsum_le
      _ = (n : ℝ) ^ q * ∏ k ∈ Finset.range q, Real.exp (-2 * ((k : ℝ) / n)) := by
          rw [Real.exp_sum]
      _ ≤ (n : ℝ) ^ q * ∏ k ∈ Finset.range q, (1 - (k : ℝ) / n) := by
          exact mul_le_mul_of_nonneg_left hprod_exp (by positivity)
      _ = (∏ _k ∈ Finset.range q, (n : ℝ)) * ∏ k ∈ Finset.range q, (1 - (k : ℝ) / n) := by
          rw [Finset.prod_const, Finset.card_range]
      _ = ∏ k ∈ Finset.range q, ((n : ℝ) * (1 - (k : ℝ) / n)) := by
          rw [← Finset.prod_mul_distrib]
      _ = ∏ k ∈ Finset.range q, ((n : ℝ) - k) := by
          apply Finset.prod_congr rfl
          intro k _
          field_simp [hn_pos.ne']
      _ = (n.descFactorial q : ℝ) := (descFactorial_eq_prod n q hqn).symm
  · exact_mod_cast Nat.descFactorial_le_pow n q
