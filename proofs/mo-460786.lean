import OMAStatements.S_mo_460786

open Finset PowerSeries OMA.S_mo_460786

private noncomputable def F : ℕ → PowerSeries ℚ
  | 0 => 1
  | n + 1 => derivative (R := ℚ) (rhs * F n)

private lemma cF : ∀ n q : ℕ, coeff q (F n) = (R n q : ℚ) / q.factorial
  | 0, 0 | 0, _ + 1 => by simp [F, R]
  | n + 1, q => by
    have hs : F (n + 1) = derivative (R := ℚ) (F n) + derivative (R := ℚ) (X * (F n * exp ℚ)) := by
      simp [F, rhs, add_mul, mul_assoc, mul_comm (exp ℚ) (F n)]
    rw [hs, map_add, coeff_derivative, coeff_derivative, coeff_succ_X_mul, cF n (q + 1), coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ fun j k => coeff j (F n) * coeff k (exp ℚ)]
    have hsum : ∑ j ∈ range (q + 1), coeff j (F n) * coeff (q - j) (exp ℚ) =
        (∑ j ∈ range (q + 1), (q.choose j : ℚ) * R n j) / q.factorial := by
      simp only [div_eq_mul_inv, sum_mul]
      refine sum_congr rfl fun j hj => ?_
      rw [cF n j, coeff_exp]; simp only [Algebra.algebraMap_self, RingHom.id_apply, one_div]
      have hch : (q.choose j : ℚ) * j.factorial * (q - j).factorial = q.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp (mem_range.mp hj))
      have : (q.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.factorial_ne_zero
      have : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
      have : ((q - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q - j).factorial_ne_zero
      field_simp; rw [← hch]; ring
    have : (q.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.factorial_ne_zero
    have : (q : ℚ) + 1 ≠ 0 := by positivity
    rw [hsum, Nat.factorial_succ]; simp only [R, Nat.cast_add, Nat.cast_mul, Nat.cast_sum]; field_simp; ring

theorem OMA.solution : type_of% @OMA.S_mo_460786.main := by
  intro A hA0 hAd n
  have hA : HasSubst A := HasSubst.of_constantCoeff_zero' hA0
  have hit (m : ℕ) : (derivative (R := ℚ))^[m + 1] A = (rhs * F m).subst A := by
    induction m with
    | zero => simp [F, hAd]
    | succ m ih => rw [Function.iterate_succ_apply', ih, derivative_subst hA, hAd, ← subst_mul hA, mul_comm _ rhs]; rfl
  have hc := congrArg constantCoeff (hit n)
  have hsub (g : PowerSeries ℚ) : constantCoeff (g.subst A) = g.constantCoeff := by
    have hC : constantCoeff ((C g.constantCoeff).subst A) = g.constantCoeff := by rw [subst_C]; exact constantCoeff_C _
    have h0 : constantCoeff ((g - C g.constantCoeff).subst A) = 0 := constantCoeff_subst_eq_zero hA0 _ (by simp)
    have hg : g = C g.constantCoeff + (g - C g.constantCoeff) := by ring
    conv_lhs => rw [hg, subst_add hA, map_add, hC, h0, add_zero]
  rw [constantCoeff_iterate_derivative, hsub, map_mul, show constantCoeff rhs = 1 by simp [rhs],
    ← coeff_zero_eq_constantCoeff, cF n 0] at hc
  simpa using hc.symm
