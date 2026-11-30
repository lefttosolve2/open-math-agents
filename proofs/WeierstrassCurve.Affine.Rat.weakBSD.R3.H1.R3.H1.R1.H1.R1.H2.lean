import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H1.R1.H1.R1.H2:
-- hypothesis H2 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H1.R1.H1.R1
-- Credit: @meat-daemon-404

/-!
# Chebyshev recurrence bound for second-order linear recurrences
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H2

lemma chebyshev_unit_bound (u : ℝ) (hu : |u| ≤ 2) (y : ℕ → ℝ) (hy0 : y 0 = 1) (hy1 : y 1 = u)
    (hrec : ∀ k : ℕ, y (k + 2) = u * y (k + 1) - y k) : ∀ k : ℕ, |y k| ≤ k + 1 := by
  let z : ℂ := ((u : ℂ) + Complex.I * (Real.sqrt (4 - u ^ 2) : ℂ)) / 2
  have h4u : 0 ≤ 4 - u ^ 2 := by
    have hsq : u ^ 2 ≤ 4 := by
      have hab := abs_le.mp hu
      nlinarith
    linarith
  have hnormSq : Complex.normSq z = 1 := by
    have hz_re : z.re = u / 2 := by simp [z]
    have hz_im : z.im = Real.sqrt (4 - u ^ 2) / 2 := by simp [z]
    rw [Complex.normSq_apply, hz_re, hz_im]
    have hsq : Real.sqrt (4 - u ^ 2) * Real.sqrt (4 - u ^ 2) = 4 - u ^ 2 := Real.mul_self_sqrt h4u
    nlinarith
  have hz_sum : z + z⁻¹ = (u : ℂ) := by
    have hz_conj : z⁻¹ = starRingEnd ℂ z := by
      rw [Complex.inv_def, hnormSq]
      simp
    rw [hz_conj]
    simp only [z, map_div₀, map_add, Complex.conj_ofReal, map_mul, Complex.conj_I, map_ofNat]
    ring
  have hz_norm : ‖z‖ = 1 := by
    have h1 : ‖z‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, hnormSq]
    nlinarith [norm_nonneg z]
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; norm_num)
  let S : ℕ → ℂ := fun k ↦ ∑ j ∈ Finset.range (k + 1), z ^ j * (z⁻¹) ^ (k - j)
  have hS_eq : ∀ k : ℕ, (y k : ℂ) = S k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with _ | _ | k
      · simp [S, hy0]
      · simp only [S, hy1, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, one_mul, pow_one, mul_one, Nat.sub_zero, Nat.sub_self]
        rw [add_comm]
        exact hz_sum.symm
      · have hk1 := ih (k + 1) (by omega)
        have hk0 := ih k (by omega)
        rw [hrec k, Complex.ofReal_sub, Complex.ofReal_mul, hk1, hk0, ← hz_sum]
        have hzS : z * S (k + 1) = ∑ j ∈ Finset.range (k + 2), z ^ (j + 1) * (z⁻¹) ^ (k + 1 - j) := by
          simp only [S, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← mul_assoc, ← pow_succ']
        have hziS : z⁻¹ * S (k + 1) = ∑ j ∈ Finset.range (k + 2), z ^ j * (z⁻¹) ^ (k + 2 - j) := by
          simp only [S, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjle : j ≤ k + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
          rw [mul_left_comm, ← pow_succ', show k + 1 - j + 1 = k + 2 - j by omega]
        have hSk_eq : S k = ∑ j ∈ Finset.range (k + 1), z ^ (j + 1) * (z⁻¹) ^ (k + 1 - j) := by
          simp only [S]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjle : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
          rw [show k + 1 - j = (k - j) + 1 by omega]
          calc z ^ j * (z⁻¹) ^ (k - j)
              = z ^ j * (z * z⁻¹) * (z⁻¹) ^ (k - j) := by rw [mul_inv_cancel₀ hz_ne, mul_one]
            _ = z ^ (j + 1) * (z⁻¹) ^ ((k - j) + 1) := by rw [pow_succ, pow_succ]; ring
        have hdrop : ∑ j ∈ Finset.range (k + 2), z ^ (j + 1) * (z⁻¹) ^ (k + 1 - j) =
            S k + z ^ (k + 2) := by
          rw [Finset.sum_range_succ, hSk_eq]
          simp
        have hS2 : S (k + 2) =
            (∑ j ∈ Finset.range (k + 2), z ^ j * (z⁻¹) ^ (k + 2 - j)) + z ^ (k + 2) := by
          simp only [S, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
        rw [add_mul, hzS, hziS, hdrop, show k + 1 + 1 = k + 2 by rfl, hS2]
        ring
  intro k
  calc |y k| = ‖(y k : ℂ)‖ := (Complex.norm_real (y k)).symm
    _ = ‖S k‖ := by rw [hS_eq k]
    _ ≤ ∑ _j ∈ Finset.range (k + 1), ‖z‖ ^ _j * ‖z⁻¹‖ ^ (k - _j) := by
        refine (norm_sum_le _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_mul, norm_pow, norm_pow]
    _ = (k : ℝ) + 1 := by simp [hz_norm]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1.H2 := by
  intro a s x hs ha hx0 hx1 hrec k
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have ha0 : a = 0 := by simpa using ha
    have hx_zero : ∀ j : ℕ, 1 ≤ j → x j = 0 := by
      intro j hj
      induction j using Nat.strong_induction_on with
      | h j ih =>
        rcases j with _ | _ | j
        · omega
        · simp [hx1, ha0]
        · rw [hrec j, ha0]
          simp
    rcases k with _ | k
    · simp [hx0]
    · rw [hx_zero (k + 1) (Nat.succ_pos k)]
      simp
  · let y : ℕ → ℝ := fun j ↦ x j / s ^ j
    have hy0 : y 0 = 1 := by simp [y, hx0]
    have hy1 : y 1 = a / s := by simp [y, hx1]
    have hu : |a / s| ≤ 2 := by
      rw [abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos]
      exact ha
    have hyrec : ∀ j : ℕ, y (j + 2) = (a / s) * y (j + 1) - y j := by
      intro j
      simp only [y, hrec j]
      have hsp : s ^ j ≠ 0 := pow_ne_zero j hs_pos.ne'
      field_simp [hs_pos.ne', hsp]
      ring
    have hyb := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H2.chebyshev_unit_bound
      (a / s) hu y hy0 hy1 hyrec k
    have hsp : 0 < s ^ k := pow_pos hs_pos k
    have hxk : |x k| = |y k| * s ^ k := by
      simp only [y, abs_div, abs_of_pos hsp]
      field_simp [hsp.ne']
    rw [hxk]
    exact mul_le_mul_of_nonneg_right hyb (le_of_lt hsp)
