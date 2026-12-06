import OMAStatements.S_oeis_a117436

/-!
# Proof of OEIS A117436 Conjecture

Since the `k`-th column has exponential generating function `(x^k / k!) * sec(2*x)`, we have
`T(k + d, k) = (k + d)! / k! * [x^d] sec(2*x)`.
Meanwhile,
`binomial(-(k + 1), d) = (∏_{i=0}^{d-1} (-(k + 1) - i)) / d! = (-1)^d * (k + d)! / (k! * d!)`.
Hence `T(k + d, k) = C_d * binomial(-(k + 1), d)` with proportionality constant
`C_d = (-1)^d * d! * [x^d] sec(2*x)`, independent of `k`.
-/

namespace OMA.A117436Proof

open OMA.S_oeis_a117436

private lemma sec2xSeries_mul_cos2xSeries : sec2xSeries * cos2xSeries = 1 := by
  unfold sec2xSeries
  have hconst : PowerSeries.constantCoeff cos2xSeries ≠ 0 := by
    simp [cos2xSeries]
  exact PowerSeries.inv_mul_cancel cos2xSeries hconst

private lemma prod_neg_succ (k d : ℕ) :
    (∏ i ∈ Finset.range d, (-((k + 1 : ℕ) : ℚ) - (i : ℚ))) =
      (-1 : ℚ) ^ d * (((k + d).factorial : ℚ) / (k.factorial : ℚ)) := by
  induction d with
  | zero =>
    have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    simp [div_self hk]
  | succ d ih =>
    rw [Finset.prod_range_succ, ih]
    have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfac : ((k + (d + 1)).factorial : ℚ) =
        ((k + d + 1 : ℕ) : ℚ) * ((k + d).factorial : ℚ) := by
      rw [show k + (d + 1) = (k + d) + 1 by omega, Nat.factorial_succ]
      push_cast; ring
    rw [hfac, pow_succ]
    have hterm : -((k + 1 : ℕ) : ℚ) - (d : ℚ) = -((k + d + 1 : ℕ) : ℚ) := by
      push_cast; ring
    rw [hterm]
    field_simp [hk]

theorem main_proof :
    ∀ d : ℕ, ∃ C : ℚ, ∀ k : ℕ,
      a117436 (k + d) k = C * generalizedBinom (-((k + 1 : ℕ) : ℚ)) d := by
  intro d
  refine ⟨(-1 : ℚ) ^ d * (d.factorial : ℚ) * PowerSeries.coeff d sec2xSeries, fun k => ?_⟩
  unfold a117436 generalizedBinom
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [prod_neg_succ]
  have hd : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hneg2 : (-1 : ℚ) ^ (d * 2) = 1 := by
    rw [mul_comm, pow_mul]; norm_num
  field_simp [hd, hk]
  ring_nf
  rw [hneg2]
  ring

end OMA.A117436Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a117436.main :=
  OMA.A117436Proof.main_proof
