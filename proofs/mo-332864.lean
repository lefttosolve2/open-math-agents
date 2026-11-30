import OMAStatements.S_mo_332864
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_332864.main := by
  intro p q hq
  have hm : ((p : ℝ) + 1) ≠ 0 := by positivity
  set Bp : ℝ[X] := (Polynomial.bernoulli (p + 1)).map (algebraMap ℚ ℝ) with hBp
  set c : ℝ := if p = 0 then 1 else 0 with hc
  set Q : ℝ[X] := C (1 / ((p : ℝ) + 1)) * (Bp - C ((_root_.bernoulli (p + 1) : ℚ) : ℝ)) - C c
    with hQ
  have key : ∀ n : ℕ, ((p : ℝ) + 1) * ∑ k ∈ Finset.range n, (k : ℝ) ^ p
      = Bp.eval (n : ℝ) - ((_root_.bernoulli (p + 1) : ℚ) : ℝ) := by
    intro n
    have h := congrArg (fun r : ℚ => (r : ℝ)) (Polynomial.sum_range_pow_eq_bernoulli_sub n p)
    simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_one, Rat.cast_sub, Rat.cast_sum,
      Rat.cast_pow, Rat.cast_natCast] at h
    rw [hBp, Polynomial.eval_natCast_map]
    simpa using h
  have hQeval : ∀ x : ℝ, Q.eval x
      = (1 / ((p : ℝ) + 1)) * Bp.eval x - ((1 / ((p : ℝ) + 1)) * ((_root_.bernoulli (p + 1) : ℚ) : ℝ) + c) := by
    intro x
    simp only [hQ, eval_sub, eval_mul, eval_C]
    ring
  have hqQ : q = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨n, hn⟩ := exists_nat_gt (max a 1)
    refine ⟨(n : ℝ), ?_, lt_of_le_of_lt (le_max_left _ _) hn⟩
    have hn1 : 1 ≤ n := by
      have : (1 : ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
      exact_mod_cast this.le
    show q.eval (n : ℝ) = Q.eval (n : ℝ)
    rw [hq n hn1, hQeval]
    have h1 := key n
    have h2 : ∑ k ∈ Finset.range n, (k : ℝ) ^ p
        = (0 : ℝ) ^ p + ∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ p := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      simp
    have h3 : (0 : ℝ) ^ p = c := by
      rw [hc]
      rcases Nat.eq_zero_or_pos p with h | h
      · simp [h]
      · simp [h.ne', zero_pow h.ne']
    rw [h2, h3] at h1
    field_simp
    linarith
  rw [hqQ]
  have hI : IntervalIntegrable (fun x : ℝ => (1 / ((p : ℝ) + 1)) * Bp.eval x) MeasureTheory.volume 0 1 :=
    (Continuous.mul continuous_const (Polynomial.continuous _)).intervalIntegrable _ _
  have hint : ∫ x in (0 : ℝ)..1, Bp.eval x = 0 := by
    have := integral_bernoulliFun_eq_zero (k := p + 1) (by omega)
    simpa [bernoulliFun, hBp] using this
  simp_rw [hQeval]
  rw [intervalIntegral.integral_sub hI (by simp), intervalIntegral.integral_const_mul, hint]
  simp only [mul_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, zero_sub]
  rcases Nat.eq_zero_or_pos p with h | h
  · subst h
    simp [hc, bernoulli'_one, _root_.bernoulli_one]
    norm_num
  · have hne : p + 1 ≠ 1 := by omega
    have hc0 : c = 0 := by simp [hc, h.ne']
    rw [hc0, bernoulli_eq_bernoulli'_of_ne_one hne]
    field_simp
    ring
