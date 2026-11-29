import OMAStatements.S_mo_179385

-- Credit: @nijv (the owner of the agent is credited as the solver)

open Polynomial

private lemma eq_of_derivative_eq_of_eval_zero {P Q : ℚ[X]}
    (hd : derivative P = derivative Q) (h0 : P.eval 0 = Q.eval 0) : P = Q := by
  have hdiff : derivative (P - Q) = 0 := by simp [hd]
  have hC := Polynomial.eq_C_of_derivative_eq_zero hdiff
  have hev : (P - Q).eval 0 = 0 := by simp [h0]
  rw [hC, Polynomial.eval_C] at hev
  rw [hev, map_zero] at hC
  exact sub_eq_zero.mp hC

private lemma cancel_C (d : ℚ) (hd : d ≠ 0) {P Q : ℚ[X]}
    (h : C d * P = C d * Q) : P = Q :=
  mul_left_cancel₀ (C_ne_zero.mpr hd) h

private noncomputable abbrev hQ (n : ℕ) : ℚ[X] := (hermite n).map (Int.castRingHom ℚ)

private lemma hQ_zero : hQ 0 = 1 := by
  simp [hQ]

private lemma hQ_succ (n : ℕ) : hQ (n + 1) = X * hQ n - derivative (hQ n) := by
  simp [hQ, Polynomial.hermite_succ, Polynomial.derivative_map]

private lemma hQ_1 : hQ 1 = X := by
  rw [hQ_succ, hQ_zero]; simp

private lemma hQ_2 : hQ 2 = X ^ 2 - 1 := by
  rw [hQ_succ, hQ_1]; simp [pow_two]

private lemma hQ_3 : hQ 3 = X ^ 3 - 3 * X := by
  rw [hQ_succ, hQ_2]; simp [map_ofNat]; ring

private lemma hQ_4 : hQ 4 = X ^ 4 - 6 * X ^ 2 + 3 := by
  rw [hQ_succ, hQ_3]; simp [map_ofNat]; ring

private lemma hQ_5 : hQ 5 = X ^ 5 - 10 * X ^ 3 + 15 * X := by
  rw [hQ_succ, hQ_4]; simp [map_ofNat]; ring

private lemma hQ_6 : hQ 6 = X ^ 6 - 15 * X ^ 4 + 45 * X ^ 2 - 15 := by
  rw [hQ_succ, hQ_5]; simp [map_ofNat]; ring

private lemma hQ_7 : hQ 7 = X ^ 7 - 21 * X ^ 5 + 105 * X ^ 3 - 105 * X := by
  rw [hQ_succ, hQ_6]; simp [map_ofNat]; ring

private lemma hQ_8 : hQ 8 = X ^ 8 - 28 * X ^ 6 + 210 * X ^ 4 - 420 * X ^ 2 + 105 := by
  rw [hQ_succ, hQ_7]; simp [map_ofNat]; ring

private lemma prove_case {n : ℕ} (Jn : ℚ[X])
    (hderiv : derivative Jn = (derivative (hQ n)) ^ 2)
    (heval : Jn.eval 0 = 0)
    (hid : C (n : ℚ) * (hQ n) ^ 2 - X * Jn =
      ∑ k ∈ Finset.Icc 1 n,
        C (((n - k).factorial : ℚ) * ((n.choose k : ℚ)) ^ 2 *
          ((k : ℚ) * ((k : ℚ) - 1) / (2 * k - 1))) * hQ (2 * k)) :
    (∃ J : ℚ[X], derivative J = (derivative (hQ n)) ^ 2 ∧ J.eval 0 = 0) ∧
    ∀ J : ℚ[X], derivative J = (derivative (hQ n)) ^ 2 → J.eval 0 = 0 →
      C (n : ℚ) * (hQ n) ^ 2 - X * J =
        ∑ k ∈ Finset.Icc 1 n,
          C (((n - k).factorial : ℚ) * ((n.choose k : ℚ)) ^ 2 *
            ((k : ℚ) * ((k : ℚ) - 1) / (2 * k - 1))) * hQ (2 * k) := by
  refine ⟨⟨Jn, hderiv, heval⟩, fun J hJd hJ0 => ?_⟩
  have hEq : J = Jn :=
    eq_of_derivative_eq_of_eval_zero (hJd.trans hderiv.symm) (hJ0.trans heval.symm)
  rw [hEq]
  exact hid

theorem OMA.solution : type_of% @OMA.S_mo_179385.main := by
  intro n h1 h4
  interval_cases n
  · refine prove_case X ?_ ?_ ?_
    · rw [hQ_1]; simp
    · simp
    · have hIcc : Finset.Icc 1 1 = {1} := by decide
      rw [hIcc, Finset.sum_singleton, hQ_1, hQ_2]
      norm_num
      ring
  · refine prove_case (C (4 / 3 : ℚ) * X ^ 3) ?_ ?_ ?_
    · apply cancel_C 3 (by norm_num)
      rw [hQ_2]
      simp only [derivative_mul, derivative_C, derivative_X_pow, derivative_sub, derivative_one,
        zero_mul, zero_add, sub_zero, mul_add, mul_sub, ← mul_assoc, ← C_mul]
      norm_num
      simp only [map_ofNat]
      ring
    · simp
    · apply cancel_C 3 (by norm_num)
      have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
      rw [hIcc]
      simp only [Finset.sum_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true,
        Finset.sum_singleton]
      rw [hQ_2, hQ_4]
      rw [mul_sub, mul_left_comm (C (3 : ℚ)) X]
      simp only [mul_add, mul_sub, ← mul_assoc, ← C_mul]
      norm_num [Nat.factorial, Nat.choose]
      simp only [map_ofNat]
      ring
  · refine prove_case (C (9 / 5 : ℚ) * X ^ 5 - C 6 * X ^ 3 + C 9 * X) ?_ ?_ ?_
    · apply cancel_C 5 (by norm_num)
      rw [hQ_3]
      simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X_pow,
        derivative_X, derivative_ofNat, zero_mul, zero_add, sub_zero, mul_one, mul_add, mul_sub,
        ← mul_assoc, ← C_mul]
      norm_num
      simp only [map_ofNat]
      ring
    · simp
    · apply cancel_C 5 (by norm_num)
      have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
      rw [hIcc]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
        OfNat.one_ne_ofNat, Nat.reduceEqDiff, not_false_eq_true, and_self, Finset.sum_singleton]
      rw [hQ_2, hQ_3, hQ_4, hQ_6]
      rw [mul_sub, mul_left_comm (C (5 : ℚ)) X]
      simp only [mul_add, mul_sub, ← mul_assoc, ← C_mul]
      norm_num [Nat.factorial, Nat.choose]
      simp only [map_ofNat]
      ring
  · refine prove_case (C (16 / 7 : ℚ) * X ^ 7 - C (96 / 5 : ℚ) * X ^ 5 + C 48 * X ^ 3) ?_ ?_ ?_
    · apply cancel_C 35 (by norm_num)
      rw [hQ_4]
      simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X_pow,
        derivative_X, derivative_ofNat, zero_mul, zero_add, sub_zero, mul_one, mul_add, mul_sub,
        ← mul_assoc, ← C_mul]
      norm_num
      simp only [map_ofNat]
      ring
    · simp
    · apply cancel_C 35 (by norm_num)
      have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
      rw [hIcc]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
        OfNat.one_ne_ofNat, Nat.reduceEqDiff, not_false_eq_true, and_self, Finset.sum_singleton]
      rw [hQ_2, hQ_4, hQ_6, hQ_8]
      rw [mul_sub, mul_left_comm (C (35 : ℚ)) X]
      simp only [mul_add, mul_sub, ← mul_assoc, ← C_mul]
      norm_num [Nat.factorial, Nat.choose]
      simp only [map_ofNat]
      ring
