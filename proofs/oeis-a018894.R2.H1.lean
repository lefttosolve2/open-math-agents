import OMAReductions.R_oeis_a018894_R2

/-!
Step oeis-a018894.R2.H1: for a prime `p` and `n > 0`, `ratio (p * n) ≤ ratio p * ratio n`,
where `ratio k = σ k / φ k` in `ℚ`.

Write `n = p ^ e * m` with `p ∤ m`. Both `σ` and `φ` are multiplicative, so `ratio` is
multiplicative on coprime factors, and the claim reduces to
`ratio (p ^ (e + 1)) ≤ ratio p * ratio (p ^ e)` (then multiply by `ratio m ≥ 0`).
For `e = 0` this is an equality. For `e = b + 1` we use `σ (p ^ (e + 1)) = p σ (p ^ e) + 1`,
`φ (p ^ (b + 2)) = p ^ (b + 1) (p - 1)`, `φ (p ^ (b + 1)) = p ^ b (p - 1)` and
`ratio p = (p + 1) / (p - 1)`. Clearing the (positive) denominators, the difference of the two
sides is `p ^ b (p - 1) (2 p S - p + 1)` with `S = σ (p ^ e) ≥ 1`, which is nonnegative.
-/

open ArithmeticFunction OMA.S_oeis_a018894

/-- `ratio` is multiplicative on coprime arguments (as in the reduction's coprime lemma). -/
private lemma a018894_ratio_mul {a b : ℕ} (hc : Nat.Coprime a b) :
    ratio (a * b) = ratio a * ratio b := by
  unfold ratio
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, Nat.totient_mul hc]
  push_cast
  ring

private lemma a018894_ratio_nonneg (k : ℕ) : 0 ≤ ratio k := by
  unfold ratio
  positivity

/-- `σ (p ^ (a + 1)) = p σ (p ^ a) + 1`. -/
private lemma a018894_sigma_succ {p : ℕ} (hp : p.Prime) (a : ℕ) :
    sigma 1 (p ^ (a + 1)) = p * sigma 1 (p ^ a) + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, Finset.sum_range_succ',
    Finset.mul_sum, pow_zero]
  congr 1
  exact Finset.sum_congr rfl (fun k _ => by ring)

/-- The rational inequality behind the prime-power step, with `P = p` and `S = σ (p ^ (b + 1))`. -/
private lemma a018894_key (P S : ℚ) (b : ℕ) (hP : 2 ≤ P) (hS : 1 ≤ S) :
    (P * S + 1) / (P ^ (b + 1) * (P - 1)) ≤ (P + 1) / (P - 1) * (S / (P ^ b * (P - 1))) := by
  have hP0 : 0 < P := by linarith
  have hP1 : 0 < P - 1 := by linarith
  have hd1 : 0 < P ^ (b + 1) * (P - 1) := mul_pos (pow_pos hP0 _) hP1
  have hd2 : 0 < (P - 1) * (P ^ b * (P - 1)) := mul_pos hP1 (mul_pos (pow_pos hP0 _) hP1)
  rw [div_mul_div_comm, div_le_div_iff₀ hd1 hd2]
  have key : (P + 1) * S * (P ^ (b + 1) * (P - 1)) - (P * S + 1) * ((P - 1) * (P ^ b * (P - 1)))
      = P ^ b * (P - 1) * (2 * P * S - P + 1) := by
    ring
  have hPS : P * 1 ≤ P * S := mul_le_mul_of_nonneg_left hS hP0.le
  have hnn : 0 ≤ P ^ b * (P - 1) * (2 * P * S - P + 1) :=
    mul_nonneg (mul_nonneg (pow_nonneg hP0.le _) hP1.le) (by linarith)
  linarith

/-- The prime-power step: `ratio (p ^ (e + 1)) ≤ ratio p * ratio (p ^ e)`. -/
private lemma a018894_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ratio (p ^ (e + 1)) ≤ ratio p * ratio (p ^ e) := by
  rcases e with _ | b
  · simp [ratio, sigma_one]
  · have hσp : sigma 1 p = p + 1 := by
      have h := a018894_sigma_succ hp 0
      rw [zero_add, pow_one, pow_zero, sigma_one, mul_one] at h
      exact h
    have hS1 : 1 ≤ sigma 1 (p ^ (b + 1)) := by
      rw [a018894_sigma_succ hp b]
      exact Nat.le_add_left 1 _
    have hS : (1 : ℚ) ≤ (sigma 1 (p ^ (b + 1)) : ℚ) := by exact_mod_cast hS1
    have hP : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
    have hsub : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := Nat.cast_pred hp.pos
    have h := a018894_key (p : ℚ) _ b hP hS
    unfold ratio
    rw [a018894_sigma_succ hp (b + 1), Nat.totient_prime_pow_succ hp (b + 1),
      Nat.totient_prime_pow_succ hp b, hσp, Nat.totient_prime hp]
    push_cast [hsub]
    exact h

theorem OMA.solution : OMA.R_oeis_a018894_R2.H1 := by
  intro p n hp hn
  obtain ⟨e, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.one_lt.ne'
  have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpm
  have hpn : p * (p ^ e * m) = p ^ (e + 1) * m := by ring
  rw [hpn, a018894_ratio_mul (Nat.Coprime.pow_left (e + 1) hcop),
    a018894_ratio_mul (Nat.Coprime.pow_left e hcop)]
  calc ratio (p ^ (e + 1)) * ratio m ≤ (ratio p * ratio (p ^ e)) * ratio m :=
        mul_le_mul_of_nonneg_right (a018894_pow_succ hp e) (a018894_ratio_nonneg m)
    _ = ratio p * (ratio (p ^ e) * ratio m) := mul_assoc _ _ _
