import OMAStatements.S_arxiv_2107_08947

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_08947.main := by
  intro K _ _ _ p q a x hqp haq hap hx hroot
  let S : K := ∑ i ∈ range (p - q + 1), (a (q + i) / a q) ^ 2
  have hS1 : (1 : K) ≤ S := by
    have h0 : (a (q + 0) / a q) ^ 2 ≤ S :=
      Finset.single_le_sum (f := fun i => (a (q + i) / a q) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.succ_pos _))
    simpa [div_self haq] using h0
  have hp1 : 1 ≤ p := by
    by_contra hp0
    have hpz : p = 0 := by omega
    have hqz : q = 0 := by omega
    subst hpz; subst hqz
    simp at hroot
    exact haq hroot
  have hden_pos : (0 : K) < (p + 1 : K) * S := by
    have hp_pos : (0 : K) < (p + 1 : K) := by positivity
    exact mul_pos hp_pos (lt_of_lt_of_le zero_lt_one hS1)
  rw [inv_lt_iff_one_lt_mul₀' hden_pos]
  by_cases hx1 : 1 ≤ |x|
  · have hp_ge : (2 : K) ≤ (p + 1 : K) := by
      have : (1 : K) ≤ (p : K) := by exact_mod_cast hp1
      linarith
    have hprod : (2 : K) ≤ (p + 1 : K) * S := by nlinarith
    nlinarith
  · push Not at hx1
    have hdiv : ∑ i ∈ range (p - q + 1), (a (q + i) / a q) * x ^ i = 0 := by
      have hfac : ∑ i ∈ range (p - q + 1), a (q + i) * x ^ (q + i) =
          (a q * x ^ q) * ∑ i ∈ range (p - q + 1), (a (q + i) / a q) * x ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_add]
        field_simp
      rw [hfac] at hroot
      exact (mul_eq_zero.mp hroot).resolve_left (mul_ne_zero haq (pow_ne_zero q hx))
    rw [Finset.sum_range_succ'] at hdiv
    simp only [add_zero, pow_zero, mul_one, div_self haq] at hdiv
    have h1eq : (1 : K) = - ∑ i ∈ range (p - q), (a (q + (i + 1)) / a q) * x ^ (i + 1) := by
      linarith
    have h1le : (1 : K) ≤ |x| * ∑ i ∈ range (p - q), |a (q + (i + 1)) / a q| := by
      calc (1 : K) = |-(∑ i ∈ range (p - q), (a (q + (i + 1)) / a q) * x ^ (i + 1))| := by
            rw [← h1eq, abs_one]
        _ = |∑ i ∈ range (p - q), (a (q + (i + 1)) / a q) * x ^ (i + 1)| := abs_neg _
        _ ≤ ∑ i ∈ range (p - q), |(a (q + (i + 1)) / a q) * x ^ (i + 1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ range (p - q), |a (q + (i + 1)) / a q| * |x| := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, abs_pow]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc |x| ^ (i + 1) = |x| ^ i * |x| := pow_succ |x| i
              _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right
                  (pow_le_one₀ (abs_nonneg x) (le_of_lt hx1)) (abs_nonneg x)
              _ = |x| := one_mul _
        _ = |x| * ∑ i ∈ range (p - q), |a (q + (i + 1)) / a q| := by
            rw [← Finset.sum_mul, mul_comm]
    have hsum_bound : ∑ i ∈ range (p - q), |a (q + (i + 1)) / a q| ≤
        (p - q : ℕ) + (S - 1) := by
      have hSsplit : S = (∑ i ∈ range (p - q), (a (q + (i + 1)) / a q) ^ 2) + 1 := by
        simp only [S]
        rw [Finset.sum_range_succ']
        simp [div_self haq]
      have hterm : ∀ i ∈ range (p - q),
          |a (q + (i + 1)) / a q| ≤ 1 + (a (q + (i + 1)) / a q) ^ 2 := by
        intro i _
        nlinarith [sq_nonneg (|a (q + (i + 1)) / a q| - 1), sq_abs (a (q + (i + 1)) / a q)]
      calc ∑ i ∈ range (p - q), |a (q + (i + 1)) / a q|
          ≤ ∑ i ∈ range (p - q), (1 + (a (q + (i + 1)) / a q) ^ 2) := Finset.sum_le_sum hterm
        _ = (p - q : ℕ) + ∑ i ∈ range (p - q), (a (q + (i + 1)) / a q) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        _ = (p - q : ℕ) + (S - 1) := by linarith
    have hpq_le : ((p - q : ℕ) : K) ≤ (p : K) := by exact_mod_cast Nat.sub_le p q
    have hstrict : ∑ i ∈ range (p - q), |a (q + (i + 1)) / a q| < (p + 1 : K) * S := by
      have hp0 : (0 : K) ≤ (p : K) := Nat.cast_nonneg p
      nlinarith
    have hx_pos : (0 : K) < |x| := abs_pos.mpr hx
    have hmul_lt := mul_lt_mul_of_pos_left hstrict hx_pos
    rw [mul_comm] at hmul_lt
    linarith
