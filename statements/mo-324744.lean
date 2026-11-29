import Mathlib

/-!
# Determinant equals square of sum of determinants (and diagonal version)

Source: https://mathoverflow.net/questions/324744

Question (MathOverflow 324744, 2019). Denote by `δ_{n-1} = (n-1, n-2, ..., 1, 0, ...)` the
staircase partition and let `λ = (λ_1, λ_2, ...) ⊂ δ_{n-1}` range over embedded partitions.

* Question 1: Is
  `det [binom(i + j - 1, 2j - i - 1) + binom(i + j - 2, 2j - i - 2)]_{i,j=1}^n
    = (∑_{λ ⊂ δ_{n-1}} det [binom(n - i, λ_j - j + i)]_{i,j=1}^n)^2`?
* Question 2: Is
  `det [binom(i + j - 2, 2j - i - 1)]_{i,j=1}^n
    = ∑_{λ ⊂ δ_{n-1}} (det [binom(n - i, λ_j - j + i)]_{i,j=1}^n)^2`?

`main` states both identities affirmatively for every `n : ℕ`.

Conventions:
* Binomial coefficients with possibly negative arguments follow the standard combinatorial
  convention `zbinom a b = if 0 ≤ a ∧ 0 ≤ b then (a.toNat.choose b.toNat : ℤ) else 0`
  (in particular `0` whenever `b < 0` or `b > a`).
* Matrix indices `i, j : Fin n` are 0-based (representing `i' = i + 1`, `j' = j + 1`), so
  `i' + j' - 1 = i + j + 1`, `2j' - i' - 1 = 2j - i`, `i' + j' - 2 = i + j`,
  `2j' - i' - 2 = 2j - i - 1`, `n - i' = n - 1 - i`, and `λ_{j'} - j' + i' = λ_j - j + i`.
* Embedded partitions `λ ⊂ δ_{n-1}` are antitone functions `λ : Fin n → Fin n` with
  `(λ j : ℕ) ≤ n - 1 - j.val` for every `j : Fin n`.
-/

namespace OMA.S_mo_324744

/-- Binomial coefficient on integers, vanishing whenever either argument is negative
(or when the lower argument exceeds the upper). -/
def zbinom (a b : ℤ) : ℤ :=
  if 0 ≤ a ∧ 0 ≤ b then (a.toNat.choose b.toNat : ℤ) else 0

/-- The finite set of partitions `λ ⊂ δ_{n-1}`, represented as antitone tuples
`λ : Fin n → Fin n` with `λ j ≤ n - 1 - j`. -/
def staircasePartitions (n : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter fun lam =>
    (∀ i j : Fin n, i ≤ j → (lam j : ℕ) ≤ (lam i : ℕ)) ∧
    (∀ j : Fin n, (lam j : ℕ) ≤ n - 1 - j.val)

/-- The inner matrix `[binom(n - i, λ_j - j + i)]_{i,j=1}^n` for an embedded partition `λ`. -/
def innerMat (n : ℕ) (lam : Fin n → Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => zbinom ((n - 1 - i.val : ℕ) : ℤ) ((lam j : ℤ) - (j.val : ℤ) + (i.val : ℤ))

/-- The left-hand side matrix of Question 1:
`[binom(i + j - 1, 2j - i - 1) + binom(i + j - 2, 2j - i - 2)]_{i,j=1}^n`. -/
def matQ1 (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    zbinom ((i.val : ℤ) + (j.val : ℤ) + 1) (2 * (j.val : ℤ) - (i.val : ℤ)) +
    zbinom ((i.val : ℤ) + (j.val : ℤ)) (2 * (j.val : ℤ) - (i.val : ℤ) - 1)

/-- The left-hand side matrix of Question 2:
`[binom(i + j - 2, 2j - i - 1)]_{i,j=1}^n`. -/
def matQ2 (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    zbinom ((i.val : ℤ) + (j.val : ℤ)) (2 * (j.val : ℤ) - (i.val : ℤ))

/-- Both Question 1 and Question 2 of MathOverflow 324744 hold for all `n : ℕ`. -/
theorem main : ∀ n : ℕ,
    (matQ1 n).det = (∑ lam ∈ staircasePartitions n, (innerMat n lam).det) ^ 2 ∧
    (matQ2 n).det = ∑ lam ∈ staircasePartitions n, (innerMat n lam).det ^ 2 := by
  sorry

end OMA.S_mo_324744
