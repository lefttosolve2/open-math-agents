import OMAStatements.S_oeis_a091699


namespace A091699Proof

open OMA.S_oeis_a091699 Polynomial

theorem q4 (n : ℕ) : triangle n n = 1 := by
  unfold triangle
  rw [Finset.sum_eq_single n]
  · simp
  · intro j hj hne
    have h := Finset.mem_range.mp hj
    simp [Nat.choose_eq_zero_of_lt (show j < n by omega)]
  · simp

theorem qj (n k : ℕ) (h : n < k) : triangle n k = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  have h' := Finset.mem_range.mp hj
  simp [Nat.choose_eq_zero_of_lt (show j < k by omega)]

theorem qi (n k : ℕ) (h : n < k) : inverseEntry n k = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [inverseEntry, if_neg (by omega : n ≠ k)]
    have hz : (∑ i : Fin n, triangle n i.val * inverseEntry i.val k) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [ih i.val i.isLt (lt_trans i.isLt h), mul_zero]
    rw [hz, sub_zero]

theorem qc (n k : ℕ) :
    (∑ i ∈ Finset.range (n + 1), triangle n i * inverseEntry i k) =
      (if n = k then 1 else 0) := by
  rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range, q4, one_mul]
  conv_lhs => rhs; rw [inverseEntry]
  abel

theorem qn (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), triangle n i * a i) = 1 := by
  have pad (i : ℕ) (hi : i ≤ n) :
      a i = ∑ k ∈ Finset.range (n + 1), inverseEntry i k := by
    apply Finset.sum_subset (Finset.range_mono (by omega : i + 1 ≤ n + 1))
    intro k _ hk
    apply qi
    simp only [Finset.mem_range] at hk
    omega
  calc
    _ = ∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
          triangle n i * inverseEntry i k := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [pad i (by have := Finset.mem_range.mp hi; omega), Finset.mul_sum]
    _ = ∑ k ∈ Finset.range (n + 1), (if n = k then (1 : ℤ) else 0) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => qc n k
    _ = 1 := by simp

abbrev P := Polynomial ℤ

noncomputable def q : P := X + 1

def q0 (n j : ℕ) : ℤ := if j ≤ n then (j.choose (n - j) : ℤ) else 0

theorem qm (n j : ℕ) :
    q0 (n + 2) (j + 1) = q0 (n + 1) j + q0 n j := by
  by_cases h : j ≤ n
  · have h₁ : n + 2 - (j + 1) = (n - j) + 1 := by omega
    have h₂ : n + 1 - j = (n - j) + 1 := by omega
    simp [q0, h, show j + 1 ≤ n + 2 by omega, show j ≤ n + 1 by omega,
      h₁, h₂, Nat.choose_succ_succ, add_comm]
  · by_cases he : j = n + 1
    · subst j; simp [q0]
    · simp [q0, h, show ¬ j + 1 ≤ n + 2 by omega, show ¬ j ≤ n + 1 by omega]

noncomputable def row (n : ℕ) : P :=
  ∑ j ∈ Finset.range (n + 1), C (q0 n j) * q ^ j

theorem q9 : row 0 = 1 := by simp [row, q0]

theorem qd : row 1 = q := by simp [row, q0, Finset.sum_range_succ]

theorem q3 (n : ℕ) : row (n + 2) = q * (row (n + 1) + row n) := by
  have extend : (∑ j ∈ Finset.range (n + 2), C (q0 n j) * q ^ j) = row n := by
    rw [Finset.sum_range_succ]
    simp [row, q0]
  conv_lhs => unfold row; rw [Finset.sum_range_succ']
  have hz : q0 (n + 2) 0 = 0 := by simp [q0]
  rw [hz]
  simp only [map_zero, zero_mul, add_zero]
  rw [← extend]
  change _ = q * ((∑ j ∈ Finset.range (n + 2), C (q0 (n + 1) j) * q ^ j) + _)
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [qm, map_add, pow_succ]
  ring

theorem qo (n k : ℕ) : (row n).coeff k = triangle n k := by
  unfold row triangle
  rw [finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j hj
  simp [q, coeff_X_add_one_pow, q0, Nat.le_of_lt_succ (Finset.mem_range.mp hj)]

theorem q7 (n : ℕ) :
    row n = ∑ k ∈ Finset.range (n + 1), C (triangle n k) * X ^ k := by
  ext k
  rw [qo, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases h : k < n + 1
  · simp [h]
  · simp [h, qj n k (by omega)]

noncomputable def q6 : P →ₗ[ℤ] ℤ :=
  Polynomial.lsum fun k => a k • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)

theorem qg (k : ℕ) : q6 (X ^ k) = a k := by
  rw [← monomial_one_right_eq_X_pow]
  simp [q6, Polynomial.lsum_apply, sum_monomial_index]

theorem q2 (L : P →ₗ[ℤ] ℤ) (z : ℤ) (p : P) :
    L (C z * p) = z * L p := by
  rw [← Polynomial.smul_eq_C_mul, map_smul]
  rfl

theorem q8 (n : ℕ) : q6 (row n) = 1 := by
  rw [q7, map_sum]
  simpa only [q2, qg] using qn n

noncomputable def b (n : ℕ) : ℤ := q6 (q * row n)

noncomputable def c (n : ℕ) : ℤ := q6 (q ^ 2 * row n)

theorem qh (n : ℕ) : b (n + 1) + b n = 1 := by
  simpa only [q3, mul_add, map_add, b] using q8 (n + 2)

theorem c_step (n : ℕ) : c (n + 1) + c n = b (n + 2) := by
  unfold b c
  rw [← map_add, q3]
  congr 1
  ring

theorem qb (n : ℕ) : 2 * c n + (2 * (n : ℤ) + 1) * b n = n + 1 := by
  have hb₀ : b 0 = 1 := by rw [b, q9, mul_one, ← qd, q8]
  induction n with
  | zero =>
    have hc₀ : c 0 = b 1 := by simp only [b, c, q9, qd, mul_one, pow_two]
    have hb₁ := qh 0
    rw [hc₀, hb₀]
    norm_num at hb₁ ⊢
    omega
  | succ n ih =>
    have hb : b (n + 1) = 1 - b n := by linarith only [qh n]
    have hc : c (n + 1) = b n - c n := by
      linarith only [c_step n, qh n, qh (n + 1)]
    rw [hc, hb]
    push_cast
    linear_combination -ih

theorem qa : derivative q = 1 := by simp [q]

theorem qe (n : ℕ) :
    q * (q + 4) * derivative (row n) =
      (n + 1 : P) * row (n + 1) + (2 * (n : P) - q) * row n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [q9, qd]
  | one =>
    rw [show (1 : ℕ) + 1 = 0 + 2 by decide, q3, qd, q9, qa]
    push_cast
    ring
  | more n h₀ h₁ =>
    rw [q3 n] at h₁
    rw [q3 (n + 1), q3 n, derivative_mul, qa, map_add]
    push_cast at h₁ ⊢
    linear_combination q * h₀ + q * h₁

noncomputable def q1 : P →ₗ[ℤ] P :=
  (LinearMap.mulLeft ℤ ((2 * q - 1) * (q * (q + 4)))).comp derivative +
    LinearMap.mulLeft ℤ (4 * q ^ 2 + 2 * q - 2)

theorem q5 (p : P) :
    q1 p = (2 * q - 1) * (q * (q + 4) * derivative p) +
      (4 * q ^ 2 + 2 * q - 2) * p := by
  simp only [q1, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  ring

noncomputable def qf : P →ₗ[ℤ] ℤ := q6.comp q1

theorem qk (n : ℕ) : qf (row n) = 0 := by
  have h : q1 (row n) =
      C (2 * ((n : ℤ) + 1)) * (q * row (n + 1)) - C ((n : ℤ) + 1) * row (n + 1) +
      C (2 : ℤ) * (q ^ 2 * row n) + C (4 * (n : ℤ) + 3) * (q * row n) -
      C (2 * (n : ℤ) + 2) * row n := by
    rw [q5, qe]
    simp only [map_add, map_mul, map_ofNat, map_natCast, map_one]
    ring
  change q6 (q1 (row n)) = 0
  rw [h, map_sub, map_add, map_add, map_sub]
  simp only [q2, q8, mul_one]
  change 2 * ((n : ℤ) + 1) * b (n + 1) - ((n : ℤ) + 1) + 2 * c n +
    (4 * (n : ℤ) + 3) * b n - (2 * (n : ℤ) + 2) = 0
  have hb : b (n + 1) = 1 - b n := by linarith only [qh n]
  rw [hb]
  linear_combination qb n

theorem ql (n : ℕ) : qf (X ^ n) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := qk n
    rw [q7, map_sum, Finset.sum_range_succ] at h
    simp only [q2, q4, one_mul] at h
    have hz : (∑ k ∈ Finset.range n, triangle n k * qf (X ^ k)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [ih k (Finset.mem_range.mp hk), mul_zero]
    simpa only [hz, zero_add] using h

theorem recurrence (m : ℕ) :
    2 * ((m : ℤ) + 3) * a (m + 3) + (13 * ((m : ℤ) + 3) - 16) * a (m + 2) +
      4 * (4 * ((m : ℤ) + 3) - 7) * a (m + 1) + 5 * (((m : ℤ) + 3) - 2) * a m = 0 := by
  have h : q1 (X ^ (m + 1)) =
      C (2 * ((m : ℤ) + 3)) * X ^ (m + 3) +
      C (13 * ((m : ℤ) + 3) - 16) * X ^ (m + 2) +
      C (4 * (4 * ((m : ℤ) + 3) - 7)) * X ^ (m + 1) +
      C (5 * (((m : ℤ) + 3) - 2)) * X ^ m := by
    rw [q5, derivative_X_pow_succ]
    simp only [q, map_sub, map_add, map_mul, map_ofNat, map_natCast, map_one, pow_succ]
    ring
  have hz := ql (m + 1)
  change q6 (q1 (X ^ (m + 1))) = 0 at hz
  simpa only [h, map_add, q2, qg] using hz

end A091699Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a091699.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.add_sub_cancel,
    show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega] using
    A091699Proof.recurrence m
