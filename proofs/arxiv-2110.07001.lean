import OMAStatements.S_arxiv_2110_07001
import Mathlib

open OMA.S_arxiv_2110_07001

open Polynomial

theorem OMA.coeff_step (n m : ℕ) (hm : m ≤ n) :
    (numerator (n + 1)).coeff (m + 1) =
      ((m + 1 : ℕ) : ℂ) * (numerator n).coeff (m + 1) +
      ((n + 2 - (m + 1) : ℕ) : ℂ) * (numerator n).coeff m := by
  set p := numerator n with hp
  have h : numerator (n + 1) =
      C ((n : ℂ) + 1) * (X * p) + X * derivative p - X * (X * derivative p) := by
    rw [numerator, ← hp]
    simp only [map_add, map_natCast, map_one]
    ring
  rw [h, coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul, coeff_X_mul, coeff_X_mul,
    coeff_derivative]
  have h2 : ((n + 2 - (m + 1) : ℕ) : ℂ) = (n : ℂ) + 1 - m := by
    rw [show n + 2 - (m + 1) = (n + 1) - m by omega, Nat.cast_sub (by omega)]
    push_cast; ring
  rw [h2]
  rcases m with _ | k
  · simp [coeff_X_zero]
    ring
  · rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_07001.main := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · induction n with
    | zero => simp [numerator]
    | succ k ih =>
      rw [numerator]
      have hd : (derivative (numerator k)).natDegree ≤ k :=
        (natDegree_derivative_le _).trans (by omega)
      have h1 : ((k + 1 : ℂ[X]) * X * numerator k).natDegree ≤ k + 2 := by
        refine (natDegree_mul_le).trans ?_
        have : ((k + 1 : ℂ[X]) * X).natDegree ≤ 1 := by
          refine (natDegree_mul_le).trans ?_
          have a : ((k + 1 : ℂ[X])).natDegree = 0 := by
            rw [show ((k + 1 : ℂ[X])) = C ((k:ℂ) + 1) by simp]; exact natDegree_C _
          have b : (X : ℂ[X]).natDegree ≤ 1 := natDegree_X_le
          omega
        omega
      have h2 : ((X : ℂ[X]) * (1 - X) * derivative (numerator k)).natDegree ≤ k + 2 := by
        refine (natDegree_mul_le).trans ?_
        have : ((X : ℂ[X]) * (1 - X)).natDegree ≤ 2 := by
          refine (natDegree_mul_le).trans ?_
          have b : (X : ℂ[X]).natDegree ≤ 1 := natDegree_X_le
          have c : ((1 : ℂ[X]) - X).natDegree ≤ 1 := by
            refine (natDegree_sub_le _ _).trans ?_
            simp
          omega
        omega
      exact (natDegree_add_le _ _).trans (max_le h1 h2)
  · cases n with
    | zero => simp [numerator]
    | succ k =>
      rw [numerator]
      simp
  · intro i hi1 hi2
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have := OMA.coeff_step n m (by omega)
    simpa using this
