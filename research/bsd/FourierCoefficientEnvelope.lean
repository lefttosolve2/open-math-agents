-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# A linear envelope for elliptic Fourier coefficients

The prime-power Hasse bound extends by multiplicativity to
`|a n| ≤ τ(n) √n`. Divisor pairing gives the bound `|a n| ≤ 2n` used in
the Mellin quadrature and its Fourier tail.
-/

open Finset

namespace LeftToSolve.BSD

/-- Each positive divisor pairs with a divisor at most the integer square root. -/
theorem cardinality_divisors_le_twice_sqrt (n : ℕ) :
    n.divisors.card ≤ 2 * n.sqrt := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  let small := n.divisors.filter (· ≤ n.sqrt)
  have hcover : n.divisors ⊆ small ∪ small.image (n / ·) := by
    intro d hd
    rw [mem_union]
    by_cases h : d ≤ n.sqrt
    · exact Or.inl (mem_filter.mpr ⟨hd, h⟩)
    · right
      let e := n / d
      have hdvd := (Nat.mem_divisors.mp hd).1
      have hde : d * e = n := Nat.mul_div_cancel' hdvd
      have hepos : 0 < e := by
        apply Nat.pos_of_ne_zero
        intro he
        exact hn (by simpa only [he, mul_zero] using hde.symm)
      have h_le : e ≤ n.sqrt := by
        by_contra! he
        have hprod : (n.sqrt + 1) * (n.sqrt + 1) ≤ d * e :=
          Nat.mul_le_mul (by omega) (by omega)
        exact (not_le_of_gt (Nat.lt_succ_sqrt n)) (hde ▸ hprod)
      have he_dvd : e ∣ n := ⟨d, by simpa [mul_comm] using hde.symm⟩
      have he_mem : e ∈ small :=
        mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨he_dvd, hn⟩, h_le⟩
      have he_div : n / e = d := by
        rw [← hde, Nat.mul_div_cancel _ hepos]
      exact mem_image.mpr ⟨e, he_mem, he_div⟩
  have hsmall : small.card ≤ n.sqrt := by
    calc
      small.card ≤ (Icc 1 n.sqrt).card := card_le_card (by
        intro d hd
        obtain ⟨hd, hle⟩ := mem_filter.mp hd
        have hpos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero hn)
        exact mem_Icc.mpr ⟨hpos, hle⟩)
      _ = n.sqrt := by simp
  have himage : (small.image (n / ·)).card ≤ small.card := card_image_le
  calc
    n.divisors.card ≤ (small ∪ small.image (n / ·)).card := card_le_card hcover
    _ ≤ small.card + (small.image (n / ·)).card := card_union_le _ _
    _ ≤ 2 * n.sqrt := by omega

private theorem sqrt_power {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    Real.sqrt (x ^ k) = Real.sqrt x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx _), ih]

/-- The local bounds propagate over the prime-power factorization of the index. -/
theorem abs_coefficient_le_divisor_count_mul_sqrt {a : ArithmeticFunction ℤ}
    (hm : a.IsMultiplicative)
    (ha : ∀ p : ℕ, p.Prime → ∀ k : ℕ,
      |(a (p ^ k) : ℝ)| ≤ (k + 1 : ℝ) * Real.sqrt (p : ℝ) ^ k)
    (n : ℕ) : |(a n : ℝ)| ≤ (n.divisors.card : ℝ) * Real.sqrt n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    rw [Nat.divisors_prime_pow hp, card_map, card_range, Nat.cast_add, Nat.cast_one,
      Nat.cast_pow, sqrt_power (Nat.cast_nonneg p)]
    exact ha p hp k
  | coprime m n _ _ hmn hm' hn' =>
    rw [hm.map_mul_of_coprime hmn, Int.cast_mul, abs_mul, hmn.card_divisors_mul,
      Nat.cast_mul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m)]
    calc
      _ ≤ ((m.divisors.card : ℝ) * Real.sqrt m) * ((n.divisors.card : ℝ) * Real.sqrt n) :=
        mul_le_mul hm' hn' (abs_nonneg _) (by positivity)
      _ = _ := by ring

/-- The global bound required by the 234446.a1 quadrature follows from the local Hasse bounds. -/
theorem abs_coefficient_le_twice_index {a : ArithmeticFunction ℤ}
    (hm : a.IsMultiplicative)
    (ha : ∀ p : ℕ, p.Prime → ∀ k : ℕ,
      |(a (p ^ k) : ℝ)| ≤ (k + 1 : ℝ) * Real.sqrt (p : ℝ) ^ k)
    (n : ℕ) : |(a n : ℝ)| ≤ 2 * n := by
  have hsqrt : (n.sqrt : ℝ) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n)
  have hcount : (n.divisors.card : ℝ) ≤ 2 * Real.sqrt n :=
    (by exact_mod_cast cardinality_divisors_le_twice_sqrt n :
      (n.divisors.card : ℝ) ≤ 2 * (n.sqrt : ℝ)).trans (by gcongr)
  calc
    _ ≤ (n.divisors.card : ℝ) * Real.sqrt n := abs_coefficient_le_divisor_count_mul_sqrt hm ha n
    _ ≤ (2 * Real.sqrt n) * Real.sqrt n := mul_le_mul_of_nonneg_right hcount (Real.sqrt_nonneg _)
    _ = 2 * n := by rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-- The same envelope for the complex coefficients in the Mellin integral. -/
theorem norm_coefficient_le_twice_index {a : ArithmeticFunction ℤ}
    (hm : a.IsMultiplicative)
    (ha : ∀ p : ℕ, p.Prime → ∀ k : ℕ,
      |(a (p ^ k) : ℝ)| ≤ (k + 1 : ℝ) * Real.sqrt (p : ℝ) ^ k)
    (n : ℕ) : ‖(a n : ℂ)‖ ≤ 2 * n := by
  rw [Complex.norm_intCast]
  exact abs_coefficient_le_twice_index hm ha n

end LeftToSolve.BSD
