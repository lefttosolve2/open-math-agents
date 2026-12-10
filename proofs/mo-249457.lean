import OMAStatements.S_mo_249457

open OMA.S_mo_249457

namespace OMA.P_mo_249457

lemma hasDeriv_u (m : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => (1 - x) ^ (m + 2) - (1 - x) ^ (m + 3))
      (((m : ℝ) + 3) * (1 - x) ^ (m + 2) - ((m : ℝ) + 2) * (1 - x) ^ (m + 1)) x := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have h2 := (h1.pow (m + 2)).sub (h1.pow (m + 3))
  have h3 : ((m + 2 : ℕ) : ℝ) * (1 - x) ^ (m + 2 - 1) * -1 - ((m + 3 : ℕ) : ℝ) * (1 - x) ^ (m + 3 - 1) * -1
      = ((m : ℝ) + 3) * (1 - x) ^ (m + 2) - ((m : ℝ) + 2) * (1 - x) ^ (m + 1) := by
    rw [show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega]
    push_cast
    ring
  exact h2.congr_deriv h3

lemma deriv_u (m : ℕ) :
    deriv (fun x : ℝ => (1 - x) ^ (m + 2) - (1 - x) ^ (m + 3)) =
      fun x => ((m : ℝ) + 3) * (1 - x) ^ (m + 2) - ((m : ℝ) + 2) * (1 - x) ^ (m + 1) :=
  funext fun x => (hasDeriv_u m x).deriv

lemma integral_g (m : ℕ) :
    (∫ t in (0 : ℝ)..1, ((t ^ (m + 2) - t ^ (m + 3)) ^ 2 +
        (((m : ℝ) + 3) * t ^ (m + 2) - ((m : ℝ) + 2) * t ^ (m + 1)) ^ 2)) =
      (2 * (m : ℝ) ^ 3 + 17 * (m : ℝ) ^ 2 + 49 * m + 45) /
        (((m : ℝ) + 3) * (2 * m + 3) * (2 * m + 5) * (2 * m + 7)) := by
  have hp : ∀ t : ℝ, (t ^ (m + 2) - t ^ (m + 3)) ^ 2 +
        (((m : ℝ) + 3) * t ^ (m + 2) - ((m : ℝ) + 2) * t ^ (m + 1)) ^ 2 =
      ((m : ℝ) + 2) ^ 2 * t ^ (2 * m + 2) + (-2 * ((m : ℝ) + 3) * ((m : ℝ) + 2)) * t ^ (2 * m + 3)
        + (1 + ((m : ℝ) + 3) ^ 2) * t ^ (2 * m + 4) + (-2) * t ^ (2 * m + 5)
        + 1 * t ^ (2 * m + 6) := by
    intro t; ring
  simp_rw [hp]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_add]
  · simp only [intervalIntegral.integral_const_mul, integral_pow]
    push_cast
    field_simp
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma sobolev_u (m : ℕ) :
    sobolevSq (fun x : ℝ => (1 - x) ^ (m + 2) - (1 - x) ^ (m + 3)) =
      (2 * (m : ℝ) ^ 3 + 17 * (m : ℝ) ^ 2 + 49 * m + 45) /
        (((m : ℝ) + 3) * (2 * m + 3) * (2 * m + 5) * (2 * m + 7)) := by
  unfold sobolevSq
  rw [deriv_u]
  have := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => (t ^ (m + 2) - t ^ (m + 3)) ^ 2 +
        (((m : ℝ) + 3) * t ^ (m + 2) - ((m : ℝ) + 2) * t ^ (m + 1)) ^ 2) (a := 0) (b := 1) 1
  simp only [sub_self, sub_zero] at this
  rw [this, integral_g]

end OMA.P_mo_249457

theorem OMA.solution : type_of% @OMA.S_mo_249457.main := by
  rintro ⟨C, hC⟩
  obtain ⟨m, hm⟩ := exists_nat_gt C
  have key := hC (fun x : ℝ => (1 - x) ^ (m + 2) - (1 - x) ^ (m + 3)) (by fun_prop)
    (by simp) (by simp)
  rw [OMA.P_mo_249457.sobolev_u, OMA.P_mo_249457.deriv_u] at key
  simp only [sub_zero, sub_self, one_pow, mul_one] at key
  rw [zero_pow (show m + 2 ≠ 0 by omega), zero_pow (show m + 1 ≠ 0 by omega),
    show ((m : ℝ) + 3 - ((m : ℝ) + 2)) ^ 2 + (((m : ℝ) + 3) * 0 - ((m : ℝ) + 2) * 0) ^ 2 = 1
      by ring] at key
  have hx : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hQ : (0 : ℝ) < ((m : ℝ) + 3) * (2 * m + 3) * (2 * m + 5) * (2 * m + 7) := by positivity
  have hP : (0 : ℝ) ≤ 2 * (m : ℝ) ^ 3 + 17 * (m : ℝ) ^ 2 + 49 * m + 45 := by positivity
  have hS : (0 : ℝ) ≤ (2 * (m : ℝ) ^ 3 + 17 * (m : ℝ) ^ 2 + 49 * m + 45) /
        (((m : ℝ) + 3) * (2 * m + 3) * (2 * m + 5) * (2 * m + 7)) := div_nonneg hP hQ.le
  have h1 : C * ((2 * (m : ℝ) ^ 3 + 17 * (m : ℝ) ^ 2 + 49 * m + 45) /
        (((m : ℝ) + 3) * (2 * m + 3) * (2 * m + 5) * (2 * m + 7))) ≤
      (m : ℝ) * ((2 * (m : ℝ) ^ 3 + 17 * (m : ℝ) ^ 2 + 49 * m + 45) /
        (((m : ℝ) + 3) * (2 * m + 3) * (2 * m + 5) * (2 * m + 7))) :=
    mul_le_mul_of_nonneg_right hm.le hS
  have h2 : (m : ℝ) * ((2 * (m : ℝ) ^ 3 + 17 * (m : ℝ) ^ 2 + 49 * m + 45) /
        (((m : ℝ) + 3) * (2 * m + 3) * (2 * m + 5) * (2 * m + 7))) < 1 := by
    rw [mul_div_assoc', div_lt_one hQ]
    nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4]
  linarith
