import Mathlib

/-!
# The block matrix H-hat has spectral radius smaller than 1

Source: https://mathoverflow.net/questions/317311
Credit: @zarnab222-dev

The question considers a pN x pN matrix H-hat made of p x p blocks of size N x N (N written
N-hat in the source), given by a picture: up to the factor 1/(N+1), block (i, i+1) has the
column (1, 2, ..., N) as its first column, block (i, i-1) has the column (N, ..., 2, 1) as its
last column, and all other entries are 0. The asker notes that the infinity norm is 1 and asks:
how do I prove the spectral radius of this matrix is smaller than 1? This file states that the
spectral radius is smaller than 1, for all p and all N >= 1, in the form: every complex
eigenvalue mu of H-hat (H v = mu v for some nonzero complex vector v) has |mu| < 1. Rows and
columns are indexed by pairs (block, position) in Fin p x Fin N, positions counted from 0, so
row r of block i has the entry (r+1)/(N+1) in column (i+1, 0) and (N-r)/(N+1) in column
(i-1, N-1), whenever those blocks exist.
-/

namespace OMA.S_mo_317311

/-- The entry of H-hat in row `k` and column `l`. -/
noncomputable def Hhat (p N : ℕ) (k l : Fin p × Fin N) : ℝ :=
  ((if (l.1 : ℕ) = (k.1 : ℕ) + 1 ∧ (l.2 : ℕ) = 0 then ((k.2 : ℕ) : ℝ) + 1 else 0) +
    (if (l.1 : ℕ) + 1 = (k.1 : ℕ) ∧ (l.2 : ℕ) + 1 = N then (N : ℝ) - ((k.2 : ℕ) : ℝ) else 0)) /
    ((N : ℝ) + 1)

theorem main : ∀ p N : ℕ, 1 ≤ N → ∀ (μ : ℂ) (v : Fin p × Fin N → ℂ), v ≠ 0 →
    (∀ k, ∑ l, (Hhat p N k l : ℂ) * v l = μ * v k) → ‖μ‖ < 1 := by
  sorry

end OMA.S_mo_317311
