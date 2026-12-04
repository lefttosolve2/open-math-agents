import OMAStatements.S_arxiv_2110_07001
import Mathlib

/-!
Rewrite the recursion as X * (C (n+1) * P) + X * P' - X * (X * P') and read off the coefficient of
X^(j+1); the coefficient of X^j in X * P' is j times the j-th coefficient of P. The constant term
vanishes since everything is a multiple of X, and the degree bound follows by induction from the
coefficient formula.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2110_07001.main := by
  have hrec : ∀ n, OMA.S_arxiv_2110_07001.numerator (n + 1) =
      X * (C ((n : ℂ) + 1) * OMA.S_arxiv_2110_07001.numerator n) +
        X * derivative (OMA.S_arxiv_2110_07001.numerator n) -
        X * (X * derivative (OMA.S_arxiv_2110_07001.numerator n)) := by
    intro n
    rw [OMA.S_arxiv_2110_07001.numerator, map_add, map_natCast, map_one]
    ring
  have hXd : ∀ (p : ℂ[X]) (j : ℕ), (X * derivative p).coeff j = p.coeff j * j := by
    intro p j
    cases j with
    | zero => simp
    | succ m =>
      rw [coeff_X_mul, coeff_derivative]
      push_cast
      ring
  have hcoef : ∀ n j, (OMA.S_arxiv_2110_07001.numerator (n + 1)).coeff (j + 1) =
      ((n : ℂ) + 1) * (OMA.S_arxiv_2110_07001.numerator n).coeff j +
        (OMA.S_arxiv_2110_07001.numerator n).coeff (j + 1) * (j + 1) -
        (OMA.S_arxiv_2110_07001.numerator n).coeff j * j := by
    intro n j
    rw [hrec, coeff_sub, coeff_add, coeff_X_mul, coeff_X_mul, coeff_X_mul, coeff_C_mul,
      coeff_derivative, hXd]
  intro n
  refine ⟨?_, ?_, ?_⟩
  · induction n with
    | zero =>
      rw [OMA.S_arxiv_2110_07001.numerator]
      exact natDegree_X_le
    | succ m ih =>
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
      have h1 : (OMA.S_arxiv_2110_07001.numerator m).coeff j = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      have h2 : (OMA.S_arxiv_2110_07001.numerator m).coeff (j + 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hcoef, h1, h2]
      ring
  · cases n with
    | zero =>
      rw [OMA.S_arxiv_2110_07001.numerator]
      exact coeff_X_zero
    | succ m =>
      rw [hrec]
      simp
  · intro i hi1 hi2
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [hcoef, show n + 2 - (j + 1) = n + 1 - j by omega, Nat.cast_sub (by omega : j ≤ n + 1),
      Nat.add_sub_cancel]
    push_cast
    ring
