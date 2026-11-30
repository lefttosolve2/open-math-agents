import OMAStatements.S_mo_296708

open Set MeasureTheory ArithmeticFunction OMA.S_mo_296708

private theorem phase_bound (s t : ℝ) :
    ‖Complex.exp (Complex.I * s) - Complex.exp (Complex.I * t)‖ ≤ |s - t| := by
  have he : Complex.exp (Complex.I * s) - Complex.exp (Complex.I * t) =
      Complex.exp (Complex.I * t) * (Complex.exp (Complex.I * ((s - t : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    push_cast
    ring_nf
  rw [he, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  simpa [Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := s - t))

private theorem expSum_bound (X : ℕ) (s t : ℝ) :
    |‖expSum X s‖ - ‖expSum X t‖| ≤ slopeBound X * |s - t| := by
  calc
    _ ≤ ‖expSum X s - expSum X t‖ := abs_norm_sub_norm_le _ _
    _ ≤ slopeBound X * |s - t| := by
      unfold expSum slopeBound
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h := phase_bound (2 * Real.pi * n * s) (2 * Real.pi * n * t)
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * (n : ℝ))] at h
      simpa only [← mul_assoc] using mul_le_mul_of_nonneg_left h (abs_nonneg (vonMangoldt n))

private theorem quadrature (X N : ℕ) (hN : 0 < N) :
    |(∫ t in (0 : ℝ)..1, ‖expSum X t‖) -
       (∑ j ∈ Finset.range N, ‖expSum X ((j : ℝ) / N)‖) / N| ≤ slopeBound X / N := by
  let f (t : ℝ) := ‖expSum X t‖
  let z (j : ℕ) : ℝ := j / (N : ℝ)
  let L := slopeBound X
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => by positivity
  have hf : Continuous f := by unfold f expSum; fun_prop
  have hz (j : ℕ) : z (j + 1) - z j = 1 / N := by
    unfold z
    push_cast
    ring
  have hstep (j : ℕ) : z j ≤ z (j + 1) := by
    have := hz j
    linarith [one_div_pos.mpr hN']
  have hint (j : ℕ) :
      |(∫ t in z j..z (j+1), f t) - (1 / N) * f (z j)| ≤ (L / N) * (1 / N) := by
    have heq : (∫ t in z j..z (j+1), f t) - (1 / N) * f (z j) =
        ∫ t in z j..z (j+1), f t - f (z j) := by
      rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_const, hz, smul_eq_mul]
    rw [heq, ← Real.norm_eq_abs, ← abs_of_nonneg (one_div_pos.mpr hN').le, ← hz j]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le (hstep j)] at ht
    rw [Real.norm_eq_abs]
    refine (expSum_bound X t (z j)).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le), div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left ((sub_le_sub_right ht.2 _).trans_eq (hz j)) hL
  have hsum : (∫ t in (0 : ℝ)..1, f t) =
      ∑ j ∈ Finset.range N, ∫ t in z j..z (j+1), f t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hf.intervalIntegrable (z k) (z (k + 1)))]
    simp [z, hN'.ne']
  change |(∫ t in (0 : ℝ)..1, f t) - (∑ j ∈ Finset.range N, f (z j)) / N| ≤ L / N
  rw [hsum, div_eq_inv_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range N, |(∫ t in z j..z (j+1), f t) - (N : ℝ)⁻¹ * f (z j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range N, (L / N) * (1 / N) :=
      Finset.sum_le_sum fun j _ => by simpa [one_div] using hint j
    _ = L / N := by
      simp [hN'.ne', div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]


theorem OMA.solution : type_of% @OMA.S_mo_296708.main := by
  classical
  intro X N inst
  refine ⟨?_, quadrature X N (Nat.pos_of_ne_zero (NeZero.ne N))⟩
  intro j
  rw [ZMod.dft_apply, expSum]
  simp only [coefficients, mul_neg, neg_neg, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hcast : (n : ZMod N) * (j : ZMod N) = (↑((n : ℤ) * j) : ZMod N) := by
    push_cast
    rfl
  rw [hcast, ZMod.stdAddChar_coe, mul_comm]
  congr 2
  push_cast
  ring
