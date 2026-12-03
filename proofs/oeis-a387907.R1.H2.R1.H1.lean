import OMAReductions.R_oeis_a387907_R1_H2_R1
/-! The last six digits of `2^n` are periodic in `n ≥ 6` with period `12500`; for each class the
explicit tail `2^r mod 10^6` has an odd digit, which is a digit of `2^n`. -/
private lemma s (m : ℕ) (hm : 6 ≤ m) : 2 ^ (m + 12500) % 1000000 = 2 ^ m % 1000000 := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 6 := ⟨m - 6, by omega⟩
  have h : 2 ^ 12506 % 1000000 = 64 := by decide +kernel
  rw [show t + 6 + 12500 = t + 12506 by omega, pow_add, Nat.mul_mod, h, pow_add, Nat.mul_mod]
  norm_num

private lemma p (q r : ℕ) (hr : 6 ≤ r) : 2 ^ (12500 * q + r) % 1000000 = 2 ^ r % 1000000 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 12500 * (q + 1) + r = (12500 * q + r) + 12500 by ring, s _ (by omega), ih]

private lemma d (x : ℕ) (h : Odd (x / 10 ^ 5 % 10)) :
    ∃ d ∈ Nat.digits 10 x, Odd d := by
  have h5 : 5 < (Nat.digits 10 x).length := by
    rw [Nat.lt_digits_length_iff (by norm_num)]
    by_contra hlt
    rw [Nat.div_eq_of_lt (by omega), Nat.zero_mod] at h
    obtain ⟨k, hk⟩ := h
    omega
  refine ⟨(Nat.digits 10 x)[5], List.getElem_mem h5, ?_⟩
  rwa [List.getElem_eq_getD 0, Nat.getD_digits _ _ (by norm_num)]

private lemma c (n r : ℕ) (h : n % 12500 = r) (hr : 6 ≤ r) (hd : Odd (2 ^ r / 10 ^ 5 % 10)) :
    ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d := by
  have ht : 2 ^ n % 1000000 = 2 ^ r % 1000000 := by
    rw [show n = 12500 * (n / 12500) + r by omega, p _ _ (by omega)]
  apply d
  rw [show 2 ^ n / 10 ^ 5 % 10 = 2 ^ r / 10 ^ 5 % 10 by omega]
  exact hd

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a387907_R1_H2_R1.H1 := by
  intro n _ hr
  simp at hr
  repeat' rcases hr with h | hr
  all_goals exact c n _ (by assumption) (by norm_num) (by decide +kernel)
