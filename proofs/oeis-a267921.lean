import OMAStatements.S_oeis_a267921

-- Credit: @DavidHallgren

open OMA.S_oeis_a267921 PowerSeries

theorem R0 : ∀ l c r, rule l c r = (l || !c) := by decide

/-- At time n+1 the unique off cell is at position n on the full integer line. -/
theorem R1 (n : ℕ) (x : ℤ) : state (n+1) x = decide (x ≠ n) := by
  induction n generalizing x with
  | zero => by_cases h : x = 0 <;> simp [state, step, initial, R0, h]
  | succ n ih =>
    change rule _ _ _ = _
    rw [R0, ih, ih]
    by_cases h : x = n + 1 <;> simp [h] <;> omega

theorem R2 (g : Row) (l : ℤ) (m : ℕ)
    (h : ∀ i : ℕ, i < m → g (l + i)) : encode g l m + 1 = 2^m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have := ih fun i hi => h i (by omega)
    simp only [encode, h k (by omega), bit, if_true, pow_succ]
    omega

/-- The cropped binary word consists of 2n+1 ones followed by 01 at time n+1. -/
theorem R3 (n : ℕ) : a (n+1) + 3 = 8 * 4^n := by
  have := R2 (state (n+1)) (-(n+1 : ℕ)) (2*n+1) fun i hi => by simp [R1]; omega
  have h : state (n+1) (-(n+1 : ℕ) + (2*n+1 : ℕ)) = false := by simp [R1]; omega
  have h' : state (n+1) (-(n+1 : ℕ) + (2*n+1+1 : ℕ)) := by simp [R1]; omega
  change encode (state (n+1)) _ (2*n+1+1+1) + 3 = _
  rw [encode, encode]
  simp only [h, h', bit, if_true, Bool.false_eq_true, if_false]
  have : 2^(2*n+1) = 2*4^n := by rw [pow_succ, pow_mul]; ring
  omega

theorem R4 (n : ℕ) (hn : 2 < n) :
    (a n : ℤ) = 5*(a (n-1) : ℤ) - 4*(a (n-2) : ℤ) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3,by omega⟩
  have h (j : ℕ) : (a (j+1) : ℤ) + 3 = 8 * 4^j := by exact_mod_cast R3 j
  have := h k
  have h1 := h (k+1)
  have h2 := h (k+2)
  rw [pow_succ] at h1
  rw [pow_succ, pow_succ] at h2
  change (a (k+3) : ℤ) = 5*a (k+2) - 4*a (k+1)
  linarith

theorem R5 : series * ((1-X)*(1-4*X)) = 1 + 8*X^2 := by
  rw [show series * ((1-X)*(1-4*X)) = series - C 5 * (series * X) + C 4 * (series * X^2) by
    simp only [map_ofNat]; ring, ← map_ofNat C 8]
  ext n
  simp only [map_add, map_sub]
  rw [coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_one]
  have : a 0 = 1 := by decide
  have : a 1 = 5 := by decide
  have : a 2 = 29 := by decide
  rcases n with _ | _ | _ | k
  · norm_num [coeff_zero_mul_X, series, *]
  · norm_num [coeff_succ_mul_X, series, *]
  · norm_num [coeff_succ_mul_X, series, *]
  have := R4 (k+3) (by omega)
  simp [coeff_succ_mul_X, series] at this ⊢
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a267921.main := ⟨R4, R5⟩
