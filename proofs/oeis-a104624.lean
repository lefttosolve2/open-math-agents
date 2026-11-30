import OMAStatements.S_oeis_a104624

open PowerSeries

lemma a1_d2 (S : ℚ⟦X⟧) (h : S ^ 2 = 1 + 4 * X ^ 2) :
    2 * S * derivative ℚ S = 8 * X := by
  have h1 : derivative ℚ (S ^ 2) = derivative ℚ (1 + 4 * X ^ 2) := by rw [h]
  have e4 : (4 : ℚ⟦X⟧) = C (4 : ℚ) := (map_ofNat C 4).symm
  rw [e4, sq, sq, map_add, Derivation.map_one_eq_zero, Derivation.leibniz, Derivation.leibniz,
    Derivation.leibniz, derivative_C, derivative_X] at h1
  simp only [smul_eq_mul] at h1
  rw [← (map_ofNat C 8 : C (8:ℚ) = 8)]
  have e8 : C (8 : ℚ) = C 4 * 2 := by rw [← map_ofNat C 2, ← map_mul]; norm_num
  rw [e8]
  linear_combination h1

lemma a1_key (S : ℚ⟦X⟧) (h : S ^ 2 = 1 + 4 * X ^ 2) :
    (1 + 4 * X ^ 2) * (2 * derivative ℚ S) = 8 * X * S := by
  rw [← h]
  linear_combination S * a1_d2 S h

lemma a1_key3 (S : ℚ⟦X⟧) (h : S ^ 2 = 1 + 4 * X ^ 2) :
    (2:ℚ) • derivative ℚ S + (8:ℚ) • (X ^ 2 * derivative ℚ S) = (8:ℚ) • (X * S) := by
  rw [smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, map_ofNat C 2, map_ofNat C 8]
  linear_combination a1_key S h

lemma a1_rec (S : ℚ⟦X⟧) (h : S ^ 2 = 1 + 4 * X ^ 2) (k : ℕ) :
    ((k:ℚ) + 2) * coeff (k + 2) S + 4 * ((k:ℚ) - 1) * coeff k S = 0 := by
  have := congrArg (coeff (k + 1)) (a1_key3 S h)
  rcases k with _ | j
  · simp only [map_add, coeff_smul, smul_eq_mul, coeff_derivative, coeff_X_pow_mul',
      coeff_succ_X_mul] at this
    norm_num at this ⊢
    linarith
  · simp only [map_add, coeff_smul, smul_eq_mul, coeff_succ_X_mul, coeff_derivative] at this
    rw [show j + 1 + 1 = j + 2 by ring, coeff_X_pow_mul, coeff_derivative] at this
    rw [show j + 1 + 2 = j + 2 + 1 by ring]
    push_cast at this ⊢
    linarith

lemma a1_c2 (k : ℕ) : coeff k (2 * X : ℚ⟦X⟧) = if k = 1 then 2 else 0 := by
  rw [← map_ofNat C 2, coeff_C_mul, coeff_X]
  split_ifs <;> simp

theorem OMA.solution : type_of% @OMA.S_oeis_a104624.main := by
  intro S G h h0 hG n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have r1 : ((m:ℚ) + 3) * coeff (m + 3) S + 4 * (m:ℚ) * coeff (m + 1) S = 0 := by
    have := a1_rec S h (m + 1)
    rw [show m + 1 + 2 = m + 3 by ring] at this
    push_cast at this
    linarith
  have r0 := a1_rec S h m
  have hz1 : 4 * (m:ℚ) * (if m = 0 then (2:ℚ) else 0) = 0 := by
    split_ifs with hh
    · simp [hh]
    · simp
  have hz2 : 4 * ((m:ℚ) - 1) * (if m = 1 then (2:ℚ) else 0) = 0 := by
    split_ifs with hh
    · subst hh; norm_num
    · simp
  subst hG
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
    show m + 3 - 3 = m by omega, map_sub, map_sub, map_sub, map_sub, a1_c2, a1_c2, a1_c2, a1_c2]
  simp only [show m + 3 ≠ 1 by omega, show m + 2 ≠ 1 by omega, if_false]
  push_cast
  linear_combination r1 + r0 - hz1 - hz2
