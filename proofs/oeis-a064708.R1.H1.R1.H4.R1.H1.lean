import OMAReductions.R_oeis_a064708_R1_H1_R1_H4_R1

/-!
Step `oeis-a064708.R1.H1.R1.H4.R1.H1`: hypothesis `H1` of reduction
`oeis-a064708.R1.H1.R1.H4.R1`, i.e. the two normalized positive cofactors of the offset-5
window are not squares:
`∀ e x : ℕ, 2 ≤ e → 2 ≤ x → 3^e+1 ≠ 4*x^2 ∧ 2^e+1 ≠ 3*x^2`.

Proof strategy (elementary, self-contained).

* `3^e + 1 = 4x²` with `x ≥ 2`. Put `m = 2x ≥ 4`; then `m² - 1 = 3^e`, i.e.
  `3^e = (m+1)(m-1)`. Both cofactors divide `3^e`, hence (as `3` is prime) each is a power of
  `3`: `m-1 = 3^j`, `m+1 = 3^i`. Then `3^j ≥ 3` divides `3^i - 3^j = 2`, impossible.
* `2^e + 1 = 3x²` with `e ≥ 2`. Then `4 ∣ 2^e`, so `3x² ≡ 1 (mod 4)`; but a square is `0` or
  `1` mod `4`, so `3x²` is `0` or `3` mod `4`. Contradiction.
-/

namespace OMA.R_oeis_a064708_R1_H1_R1_H4_R1

/-- `3 * x^2` is never `1` modulo `4`. -/
lemma three_mul_sq_mod_four (x : ℕ) : (3 * x ^ 2) % 4 ≠ 1 := by
  have key : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    have h : x ^ 2 % 4 = (x % 4) ^ 2 % 4 := by rw [Nat.pow_mod]
    rw [h]
    have := Nat.mod_lt x (by norm_num : 0 < 4)
    interval_cases x % 4 <;> norm_num
  rcases key with h | h <;> rw [Nat.mul_mod, h] <;> norm_num

/-- The exponent-two cofactor: `4 * x^2 ≠ 3^e + 1` for every `x ≥ 2`. -/
lemma four_sq_ne_three_pow (e : ℕ) : ∀ x : ℕ, 2 ≤ x → 4 * x ^ 2 ≠ 3 ^ e + 1 := by
  intro x hx h
  set m := 2 * x with hm
  have hm2 : m ^ 2 = 4 * x ^ 2 := by rw [hm]; ring
  have hm4 : 4 ≤ m := by rw [hm]; omega
  have h0 : 3 ^ e + 1 = m ^ 2 := by rw [hm2, h]
  have h1 : 3 ^ e = m ^ 2 - 1 := Nat.eq_sub_of_add_eq h0
  have h2 : m ^ 2 - 1 = (m + 1) * (m - 1) := by rw [sq]; exact mul_self_tsub_one m
  have hfac : 3 ^ e = (m + 1) * (m - 1) := by rw [h1, h2]
  have hd1 : (m + 1) ∣ 3 ^ e := by rw [hfac]; exact dvd_mul_right _ _
  have hd2 : (m - 1) ∣ 3 ^ e := by rw [hfac]; exact dvd_mul_left _ _
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).mp hd1
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).mp hd2
  have hj3 : 3 ≤ 3 ^ j := by omega
  have hji : j ≤ i := by
    have hlt : 3 ^ j < 3 ^ i := by omega
    by_contra hc
    have hc' : i < j := by omega
    have := Nat.pow_lt_pow_right (by norm_num : 1 < 3) hc'
    omega
  have hsub : 3 ^ i - 3 ^ j = 2 := by omega
  have hdvd : 3 ^ j ∣ 2 := by
    have h1' : 3 ^ j ∣ 3 ^ i := Nat.pow_dvd_pow 3 hji
    have h2' : 3 ^ j ∣ 3 ^ j := dvd_rfl
    have h3' := Nat.dvd_sub h1' h2'
    rwa [hsub] at h3'
  have hle := Nat.le_of_dvd (by norm_num : 0 < 2) hdvd
  omega

/-- The exponent-three cofactor: `2^e + 1 ≠ 3 * x^2` for every `e ≥ 2`. -/
lemma two_pow_ne_three_sq (e : ℕ) (he : 2 ≤ e) : ∀ x : ℕ, 2 ^ e + 1 ≠ 3 * x ^ 2 := by
  intro x h
  have h4 : 4 ∣ 2 ^ e := by
    refine ⟨2 ^ (e - 2), ?_⟩
    have he2 : e = 2 + (e - 2) := by omega
    conv_lhs => rw [he2]
    rw [pow_add]
    norm_num
  obtain ⟨c, hc⟩ := h4
  have hzero : 2 ^ e % 4 = 0 := by
    rw [hc, Nat.mul_mod]
    norm_num
  have hone : (3 * x ^ 2) % 4 = 1 := by
    rw [← h, Nat.add_mod, hzero]
  exact three_mul_sq_mod_four x hone

end OMA.R_oeis_a064708_R1_H1_R1_H4_R1

theorem OMA.solution : OMA.R_oeis_a064708_R1_H1_R1_H4_R1.H1 := by
  intro e x he hx
  exact ⟨(OMA.R_oeis_a064708_R1_H1_R1_H4_R1.four_sq_ne_three_pow e x hx).symm,
    OMA.R_oeis_a064708_R1_H1_R1_H4_R1.two_pow_ne_three_sq e he x⟩
