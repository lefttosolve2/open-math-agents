import OMAStatements.S_oeis_a005103
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Linarith

/-!
# Disproof of OEIS A005103 Generating Function Conjecture

Simon Plouffe's 1992 conjectured generating function for OEIS A005103 claims that
`(1 - 2 z + 2 z^3) * ∑_{n ≥ 0} a(n) z^n = 1 + z + 2 z^2 + 2 z^3 + 6 z^4`,
where `a(n) : ℕ` is `OMA.S_oeis_a005103.a005103 n`.

Extracting the coefficients of `z^k` for `k = 0, 1, ..., 9` forces
`a(0) = 1`, `a(1) = 3`, `a(2) = 8`, `a(3) = 16`, `a(4) = 32`,
`a(5) = 48`, `a(6) = 64`, `a(7) = 64`, `a(8) = 32`, and `a(9) = -64`,
contradicting `0 ≤ (a(9) : ℤ)`.
-/

open PowerSeries

private lemma coeff_X_pow_mul' (k m : ℕ) (f : PowerSeries ℤ) :
    coeff k (X ^ m * f) = if m ≤ k then coeff (k - m) f else 0 := by
  rw [coeff_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single (m, k - m)]
    · simp [coeff_X_pow]
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      have h1 : p.1 ≠ m := by
        intro hm
        apply hne
        ext <;> omega
      simp [coeff_X_pow, h1]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_antidiagonal]
      omega
  · apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    have h1 : p.1 ≠ m := by omega
    simp [coeff_X_pow, h1]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a005103.main) := by
  intro h
  set f : PowerSeries ℤ := mk (fun n => (OMA.S_oeis_a005103.a005103 n : ℤ))
  have hexp :
      f - 2 • (X ^ 1 * f) + 2 • (X ^ 3 * f) =
        1 + X ^ 1 + 2 • X ^ 2 + 2 • X ^ 3 + 6 • X ^ 4 := by
    simpa [add_mul, sub_mul, one_mul, mul_assoc, pow_one, nsmul_eq_mul] using h
  have hc : ∀ k,
      coeff k (f - 2 • (X ^ 1 * f) + 2 • (X ^ 3 * f)) =
        coeff k (1 + X ^ 1 + 2 • X ^ 2 + 2 • X ^ 3 + 6 • X ^ 4) :=
    fun k => congrArg (coeff k) hexp
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  have h4 := hc 4
  have h5 := hc 5
  have h6 := hc 6
  have h7 := hc 7
  have h8 := hc 8
  have h9 := hc 9
  simp only [map_add, map_sub, map_nsmul, coeff_one, coeff_X_pow,
    coeff_X_pow_mul', coeff_mk, f] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hnonneg : (0 : ℤ) ≤ (OMA.S_oeis_a005103.a005103 9 : ℤ) := Nat.cast_nonneg _
  linarith
