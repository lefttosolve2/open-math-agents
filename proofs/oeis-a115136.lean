import OMAStatements.S_oeis_a115136

namespace OMA.A115136Proof

open PowerSeries Finset OMA.S_oeis_a115136

private noncomputable def R : PowerSeries ℚ := 2 * cat
private noncomputable def T (j : ℕ) : PowerSeries ℚ := PowerSeries.mk (t j)
private noncomputable def H (j : ℕ) : PowerSeries ℚ := C (1/2 : ℚ) * (R - 2) * R^(j+1)

private theorem half_mul_two : C (1/2 : ℚ) * 2 = (1 : PowerSeries ℚ) := by
  rw [← map_ofNat (C : ℚ →+* PowerSeries ℚ) 2, ← map_mul]
  norm_num

private theorem root_eq : R - X * R^2 = 2 := by
  have h := congrArg (fun p => rescale (2:ℚ) (PowerSeries.map (Nat.castRingHom ℚ) p))
    catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_one, map_X, rescale_X] at h
  have hc : C (2:ℚ) = (2 : PowerSeries ℚ) := map_ofNat C 2
  rw [hc] at h
  unfold R cat
  linear_combination -2 * h

private theorem coeffX (p : PowerSeries ℚ) (k : ℕ) :
    coeff (k+1) (X*p) = coeff k p := by
  rw [← pow_one (X : PowerSeries ℚ), coeff_X_pow_mul]

private theorem diag_mul : (1+X) * diagonal = R - 1 := by
  unfold diagonal R
  rw [mul_comm, mul_assoc, mul_comm _ (1+X), PowerSeries.mul_inv_cancel _ (by simp), mul_one]

private theorem root_constant : constantCoeff R = 2 := by
  rw [← coeff_zero_eq_constantCoeff]
  norm_num [R, cat, two_mul, coeff_rescale, coeff_map, catalanSeries_coeff, catalan_zero,
    ← coeff_zero_eq_constantCoeff]

private theorem t_zero (j : ℕ) : t j 0 = 1 := by
  cases j with
  | zero =>
    rw [t]
    have h := congrArg (constantCoeff : PowerSeries ℚ →+* ℚ) diag_mul
    rw [coeff_zero_eq_constantCoeff]
    norm_num [root_constant] at h
    exact h
  | succ j => rw [t]

private theorem T_constant (j : ℕ) : constantCoeff (T j) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, T, coeff_mk, t_zero]

private theorem T_step (j : ℕ) : T (j+1) = X * T (j+2) + 2 * T j - 1 := by
  ext k
  cases k with
  | zero =>
    norm_num [two_mul, T_constant]
  | succ k =>
    simp only [map_sub, map_add, coeffX, two_mul, coeff_mk, T, coeff_one, Nat.succ_ne_zero,
      if_false, sub_zero]
    rw [t]
    ring

-- Compare the column series coefficient by coefficient, starting at the main diagonal.
private theorem row_series (j : ℕ) : (1+X) * T j = 1 + (R-2)*R^j := by
  let E := fun j => (1+X) * T j - (1 + (R-2)*R^j)
  have e0 : E 0 = 0 := by
    change (1+X) * T 0 - _ = _
    have ht : T 0 = diagonal := by
      ext k
      simp only [T, coeff_mk]
      rw [t]
    rw [ht, diag_mul]
    ring
  have es (j : ℕ) : E (j+1) = X * E (j+2) + 2 * E j := by
    dsimp [E]
    rw [T_step, pow_succ' R (j+1), pow_succ' R j]
    linear_combination -((R-2)*R^j) * root_eq
  have ec (k : ℕ) (j : ℕ) : coeff k (E j) = 0 := by
    induction k generalizing j with
    | zero =>
      rw [coeff_zero_eq_constantCoeff]
      norm_num [E, root_constant, T_constant, map_ofNat constantCoeff 2]
    | succ k ih =>
      induction j with
      | zero => simp [e0]
      | succ j hj => simp only [es j, map_add, coeffX, two_mul, ih, hj, add_zero]
  apply sub_eq_zero.mp
  ext k
  simpa [E] using ec k j

-- This difference telescopes when summed along a row.
private theorem H_tel (j : ℕ) : H j - X * H (j+1) = (R-2)*R^j := by
  unfold H
  rw [pow_succ' R (j+1), pow_succ' R j]
  linear_combination (C (1/2 : ℚ) * (R-2)*R^j) * root_eq + ((R-2)*R^j) * half_mul_two

private noncomputable def diagSum (F : ℕ → PowerSeries ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ range (n+1), coeff (n-j) (F j)

private theorem diagSum_X (F : ℕ → PowerSeries ℚ) (n : ℕ) :
    diagSum (fun j => X * F j) (n+1) = diagSum F n := by
  unfold diagSum
  rw [sum_range_succ]
  simp only [Nat.sub_self, coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul, add_zero]
  apply sum_congr rfl
  intro j hj
  rw [show n+1-j = (n-j)+1 by have := mem_range.mp hj; omega, coeffX]

private theorem diagSum_shift (F : ℕ → PowerSeries ℚ) (n : ℕ) :
    diagSum F (n+1) = coeff (n+1) (F 0) + diagSum (fun j => F (j+1)) n := by
  unfold diagSum
  rw [sum_range_succ']
  simp [Nat.add_sub_add_right, add_comm]

private theorem diagSum_T (n : ℕ) : diagSum T n = a n := by
  unfold diagSum a
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  simp only [T, coeff_mk]
  congr 1; omega

private theorem diagSum_one (n : ℕ) : diagSum (fun _ => (1 : PowerSeries ℚ)) n = 1 := by
  unfold diagSum
  rw [sum_range_succ]
  simp only [Nat.sub_self, coeff_one]
  rw [sum_eq_zero]
  · simp
  · intro j hj
    rw [if_neg (by have := mem_range.mp hj; omega)]

private theorem a_pair (n : ℕ) : a (n+1) + a n = 1 + coeff (n+1) (H 0) := by
  have h := congrArg (fun F => diagSum F (n+1)) (funext fun j => row_series j)
  simp only [one_add_mul, ← H_tel] at h
  have hs := diagSum_shift H n
  simp only [diagSum, map_add, map_sub, sum_add_distrib, sum_sub_distrib] at h
  change diagSum T (n+1) + diagSum (fun j => X * T j) (n+1) =
    diagSum (fun _ => 1) (n+1) +
      (diagSum H (n+1) - diagSum (fun j => X * H (j+1)) (n+1)) at h
  rw [diagSum_X, diagSum_X, diagSum_T, diagSum_T, diagSum_one, hs] at h
  linear_combination h

private theorem H_coeff (k : ℕ) : coeff k (H 0) = coeff (k+1) cat - 2 * coeff k cat := by
  have hx : X * H 0 = cat - 1 - X * R := by
    simp only [H, zero_add, pow_one]
    have hr : C (1/2 : ℚ) * R = cat := by
      rw [R, ← mul_assoc, half_mul_two, one_mul]
    linear_combination -C (1/2 : ℚ) * root_eq + hr -
      (X * R + 1) * half_mul_two
  have h := congrArg (coeff (k+1) : PowerSeries ℚ →ₗ[ℚ] ℚ) hx
  simpa only [coeffX, map_sub, coeff_one, Nat.add_one_ne_zero, if_false, sub_zero, R,
    two_mul, map_add] using h

private theorem cat_step (k : ℕ) :
    coeff (k+1) cat = (8*(k:ℚ)+4) / ((k:ℚ)+2) * coeff k cat := by
  have h := Nat.succ_mul_centralBinom_succ k
  rw [← succ_mul_catalan_eq_centralBinom, ← succ_mul_catalan_eq_centralBinom] at h
  have hq : ((k:ℚ)+1) * (((k:ℚ)+1+1) * (catalan (k+1):ℚ)) =
      2 * (2*(k:ℚ)+1) * (((k:ℚ)+1) * (catalan k:ℚ)) := by exact_mod_cast h
  have h₁ : (k:ℚ)+1 ≠ 0 := by positivity
  have h₂ : (k:ℚ)+2 ≠ 0 := by positivity
  simp only [cat, coeff_rescale, coeff_map, catalanSeries_coeff, pow_succ]
  change 2^k * 2 * (catalan (k+1):ℚ) =
    (8*(k:ℚ)+4) / ((k:ℚ)+2) * (2^k * (catalan k:ℚ))
  have hc : ((k:ℚ)+2) * (catalan (k+1):ℚ) =
      2 * (2*(k:ℚ)+1) * (catalan k:ℚ) := by
    apply mul_left_cancel₀ h₁
    linear_combination hq
  rw [div_mul_eq_mul_div, eq_div_iff h₂]
  linear_combination 2 * (2:ℚ)^k * hc

private theorem a_gap (k : ℕ) : a (k+2) - a k =
    coeff (k+3) cat - 3 * coeff (k+2) cat + 2 * coeff (k+1) cat := by
  have h₀ := a_pair k
  have h₁ := a_pair (k+1)
  rw [H_coeff] at h₀ h₁
  linear_combination h₁ - h₀

private theorem recurrence (m : ℕ) :
    ((m:ℚ)+7)*(a (m+5)-a (m+3)) +
    (-11*(m:ℚ)-59)*(a (m+4)-a (m+2)) +
    (26*(m:ℚ)+90)*(a (m+3)-a (m+1)) +
    (-16*(m:ℚ)-24)*(a (m+2)-a m) = 0 := by
  rw [a_gap (m+3), a_gap (m+2), a_gap (m+1), a_gap m]
  rw [cat_step (m+5), cat_step (m+4), cat_step (m+3), cat_step (m+2), cat_step (m+1)]
  push_cast
  field_simp
  ring

private theorem result : Statement := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 5 m]
  have h₁ : m+5-1 = m+4 := by omega
  have h₂ : m+5-2 = m+3 := by omega
  have h₃ : m+5-3 = m+2 := by omega
  have h₄ : m+5-4 = m+1 := by omega
  have h₅ : m+5-5 = m := by omega
  rw [h₁, h₂, h₃, h₄, h₅]
  push_cast
  linear_combination recurrence m

end OMA.A115136Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a115136.main :=
  OMA.A115136Proof.result
