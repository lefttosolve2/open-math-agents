import OMAStatements.S_oeis_a370237

-- Credit: @gw2dzs2c2b-oss
-- Computer-assisted argument and verifier: https://gist.github.com/gw2dzs2c2b-oss/ccdc0f40fd7238438ad94dab4db51da2

namespace OMA.R_oeis_a370237_R1

open OMA.S_oeis_a370237
open PowerSeries
open scoped BigOperators

set_option maxHeartbeats 2000000 in
private theorem combine (a : ℕ → ℕ) :
    (∀ k ≥ 7, coeff k
    (mk (fun m => (a (m + 8) : ℚ)) *
      (mk (fun m : ℕ => ((2 * m + 16).factorial : ℚ) * (8 : ℕ).factorial /
        ((m + 8).factorial * (16 : ℕ).factorial * (m.factorial : ℚ))))⁻¹) = 0) →
    (∀ k : Fin 7, a ((k : ℕ) + 8) =
    (![1, 94, 2620, 45430, 600655, 6633484, 64336844] : Fin 7 → ℕ) k) →
    ∀ n : ℕ, 8 ≤ n →
      (a n : ℚ) =
        (1 / (2 ^ 13 * 3 ^ 4 * 5 * 7)) *
          ((35 * (n : ℚ) ^ 6 - 819 * n ^ 5 + 7589 * n ^ 4 - 36009 * n ^ 3 + 93464 * n ^ 2
              - 129060 * n + 95040) /
            ((2 * n - 11) * (2 * n - 9) * (2 * n - 7) * (2 * n - 5) * (2 * n - 3) * (2 * n - 1))) *
          (1 / ((n - 8).factorial : ℚ)) * (((2 * n).factorial : ℚ) / (n.factorial : ℚ)) := by
  intro hDegree hInit
  let q (j : Fin 7) : ℚ :=
    ![1, 60, -66, -130, 1065, -2262, 1738] j

  let polynomial (n : ℚ) : ℚ :=
    35 * n ^ 6 - 819 * n ^ 5 + 7589 * n ^ 4 - 36009 * n ^ 3 +
      93464 * n ^ 2 - 129060 * n + 95040

  let base (n : ℕ) : ℚ :=
    ((2 * n + 16).factorial : ℚ) * (8 : ℕ).factorial /
      ((n + 8).factorial * (16 : ℕ).factorial * (n.factorial : ℚ))

  have base_succ (n : ℕ) :
      base (n + 1) = ((4 * (n : ℚ) + 34) / ((n : ℚ) + 1)) * base n := by
    unfold base
    rw [show 2 * (n + 1) + 16 = (2 * n + 16 + 1) + 1 by omega,
      show (n + 1) + 8 = (n + 8) + 1 by omega,
      Nat.factorial_succ (2 * n + 16 + 1), Nat.factorial_succ (2 * n + 16),
      Nat.factorial_succ (n + 8), Nat.factorial_succ n]
    push_cast
    field_simp
    ring

  let predicted (n : ℕ) : ℚ :=
    ∑ j : Fin 7, q j * if (j : ℕ) ≤ n - 8 then base (n - 8 - j) else 0

  let oddProduct (n : ℚ) : ℚ :=
    (2 * n - 11) * (2 * n - 9) * (2 * n - 7) * (2 * n - 5) * (2 * n - 3) * (2 * n - 1)

  have base_add (k j : ℕ) :
      base (k + j) = (∏ i ∈ Finset.range j, (4 * ((k : ℚ) + i) + 34) / ((k : ℚ) + i + 1)) * base k := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.add_succ, base_succ, ih, Finset.prod_range_succ]
      push_cast
      ring

  have predicted_ratio (n : ℕ) (hn : 8 ≤ n) :
      predicted n = base (n - 8) * (715 * polynomial n / (32 * oddProduct n)) := by
    by_cases hs : n < 14
    · interval_cases n <;> decide +kernel
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 14 := ⟨n - 14, by omega⟩
    have hsub : k + 14 - 8 = k + 6 := by omega
    have hbound (j : Fin 7) : (j : ℕ) ≤ k + 6 := by omega
    have hidx (j : Fin 7) : k + 6 - (j : ℕ) = k + (6 - (j : ℕ)) := by omega
    simp only [predicted, hsub, if_pos (hbound _), hidx, base_add]
    simp [Fin.sum_univ_succ, q, Finset.prod_range_succ, polynomial, oddProduct]
    generalize base k = b
    have hk : (0 : ℚ) ≤ k := by positivity
    field_simp (disch := first | positivity | linarith)
    ring

  let closed (n : ℕ) : ℚ :=
    (1 / (2 ^ 13 * 3 ^ 4 * 5 * 7)) * (polynomial n / oddProduct n) *
      (1 / ((n - 8).factorial : ℚ)) * (((2 * n).factorial : ℚ) / (n.factorial : ℚ))

  have predicted_eq_closed (n : ℕ) (hn : 8 ≤ n) : predicted n = closed n := by
    rw [predicted_ratio n hn]
    unfold base closed
    rw [show 2 * (n - 8) + 16 = 2 * n by omega, show n - 8 + 8 = n by omega]
    simp only [div_eq_mul_inv, mul_inv_rev]
    norm_num
    ring

  let binomialFactor : PowerSeries ℚ := mk base

  let numeratorSeries : PowerSeries ℚ :=
    ∑ j : Fin 7, C (q j) * X ^ (j : ℕ)

  have numerator_high (n : ℕ) (hn : 7 ≤ n) : coeff n numeratorSeries = 0 := by
    unfold numeratorSeries
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [coeff_C_mul_X_pow, if_neg]
    omega

  have coeff_shift (B : PowerSeries ℚ) (n j : ℕ) :
      coeff n (X ^ j * B) = if j ≤ n then coeff (n - j) B else 0 := by
    split_ifs with h
    · rw [← coeff_X_pow_mul B j (n - j), Nat.sub_add_cancel h]
    · rw [coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨i, k⟩ hik
      have := Finset.mem_antidiagonal.mp hik
      rw [coeff_X_pow, if_neg (by simp; omega), zero_mul]

  have coeff_numerator_times_factor (n : ℕ) :
      coeff n (numeratorSeries * binomialFactor) = predicted (n + 8) := by
    unfold numeratorSeries predicted
    rw [Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_assoc, coeff_C_mul, coeff_shift, Nat.add_sub_cancel]
    simp [binomialFactor]

  have eq_of_normalized_high_coeffs (A B Q : PowerSeries ℚ)
      (hB : constantCoeff B ≠ 0)
      (hA : ∀ n ≥ 7, coeff n (A * B⁻¹) = 0)
      (hQ : ∀ n ≥ 7, coeff n Q = 0)
      (hLow : ∀ n < 7, coeff n A = coeff n (Q * B)) : A = Q * B := by
    have hCancel : (Q * B) * B⁻¹ = Q := by
      rw [mul_assoc, PowerSeries.mul_inv_cancel B hB, mul_one]
    have hNorm : A * B⁻¹ = Q := by
      ext n
      by_cases hn : 7 ≤ n
      · rw [hA n hn, hQ n hn]
      · rw [← hCancel, coeff_mul, coeff_mul]
        apply Finset.sum_congr rfl
        rintro ⟨i, j⟩ hij
        have := Finset.mem_antidiagonal.mp hij
        rw [hLow i (by omega)]
    have h := congrArg (· * B) hNorm
    simpa only [mul_assoc, PowerSeries.inv_mul_cancel B hB, mul_one] using h

  have predicted_initial (k : Fin 7) :
      predicted ((k : ℕ) + 8) = (![1, 94, 2620, 45430, 600655, 6633484, 64336844] : Fin 7 → ℚ) k := by
    fin_cases k <;> decide +kernel

  have closed_of_degree_and_initial_values (a : ℕ → ℕ)
      (hDegree : ∀ k ≥ 7, coeff k (mk (fun m => (a (m + 8) : ℚ)) * binomialFactor⁻¹) = 0)
      (hInit : ∀ k : Fin 7, a ((k : ℕ) + 8) = (![1, 94, 2620, 45430, 600655, 6633484, 64336844] : Fin 7 → ℕ) k) :
      ∀ n ≥ 8, (a n : ℚ) = closed n := by
    have hB : constantCoeff binomialFactor ≠ 0 := by
      rw [show constantCoeff binomialFactor = base 0 from rfl]
      decide +kernel
    have hLow (k : ℕ) (hk : k < 7) :
        coeff k (mk fun m => (a (m + 8) : ℚ)) = coeff k (numeratorSeries * binomialFactor) := by
      rw [coeff_numerator_times_factor, coeff_mk]
      rw [show a (k + 8) = _ from hInit ⟨k, hk⟩, show predicted (k + 8) = _ from predicted_initial ⟨k, hk⟩]
      generalize (⟨k, hk⟩ : Fin 7) = j
      fin_cases j <;> rfl
    have h := eq_of_normalized_high_coeffs _ _ _ hB hDegree numerator_high hLow
    intro n hn
    have hc := congrArg (coeff (n - 8)) h
    rw [coeff_mk, coeff_numerator_times_factor, Nat.sub_add_cancel hn, predicted_eq_closed n hn] at hc
    exact hc
  exact closed_of_degree_and_initial_values a hDegree hInit

/-- The shifted counting series times the inverse of the binomial factor has degree at most six. -/
def H1 : Prop :=
  ∀ k ≥ 7, coeff k
    (mk (fun m => (a (m + 8) : ℚ)) *
      (mk (fun m : ℕ => ((2 * m + 16).factorial : ℚ) * (8 : ℕ).factorial /
        ((m + 8).factorial * (16 : ℕ).factorial * (m.factorial : ℚ))))⁻¹) = 0

/-- The seven initial genus-three counts, starting at size eight. -/
def H2 : Prop :=
  ∀ k : Fin 7, a ((k : ℕ) + 8) =
    (![1, 94, 2620, 45430, 600655, 6633484, 64336844] : Fin 7 → ℕ) k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a370237.main := by
  exact combine a

end OMA.R_oeis_a370237_R1

