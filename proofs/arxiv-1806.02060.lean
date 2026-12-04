import OMAStatements.S_arxiv_1806_02060
import Mathlib

/-!
Induction on m starting at 1. Multiplying by X + C (m+1) gives
coeff_j = coeff_(j-1) + (m+1) coeff_j, so the bound B grows to (m+2) B,
and (m+2) 2^(m-1) m! is at most 2^m (m+1)!.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_1806_02060.main := by
  have key : ∀ n j : ℕ,
      (OMA.S_arxiv_1806_02060.rising (n + 1)).coeff j ≤ 2 ^ n * (n + 1).factorial := by
    intro n
    induction n with
    | zero =>
      intro j
      rw [OMA.S_arxiv_1806_02060.rising.eq_2, OMA.S_arxiv_1806_02060.rising.eq_1, one_mul,
        coeff_add, coeff_X, coeff_C]
      simp only [pow_zero, zero_add, Nat.factorial_one, mul_one]
      split_ifs <;> omega
    | succ n ih =>
      intro j
      rw [OMA.S_arxiv_1806_02060.rising.eq_2, mul_add, coeff_add, coeff_mul_C]
      have hB : 2 ^ (n + 1) * (n + 1 + 1).factorial
          = 2 ^ n * (n + 1).factorial * (2 * (n + 2)) := by
        rw [Nat.factorial_succ (n + 1), pow_succ]
        ring
      rw [hB]
      have h1 : (OMA.S_arxiv_1806_02060.rising (n + 1) * X).coeff j
          ≤ 2 ^ n * (n + 1).factorial := by
        cases j with
        | zero => rw [coeff_mul_X_zero]; exact Nat.zero_le _
        | succ k => rw [coeff_mul_X]; exact ih k
      have h2 := Nat.mul_le_mul_right (n + 1 + 1) (ih j)
      nlinarith [Nat.zero_le (2 ^ n * (n + 1).factorial * (n + 1))]
  intro m hm j
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact key n j
