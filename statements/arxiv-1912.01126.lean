import Mathlib

/-!
# Riordan arrays, the A-matrix, and Somos 4 sequences (arXiv:1912.01126)

Source: https://arxiv.org/abs/1912.01126
Paper: Riordan arrays, the A-matrix, and Somos 4 sequences (Paul Barry, 2019)

Conjectures 1 and 2 of Section 3/4 characterize Bell Riordan arrays whose
first column g(x) = f(x)/x has a Somos-4 Hankel transform:

* For a Bell Riordan array with two-row A-matrix `[[1, a, b], [1, c, d]]` and
  auxiliary sequence `ρ = (r₀, 0, 0, ...)`, the power series `f(x) = x g(x)`
  satisfies `[x^0] f = 0` and
  `f = x * (1 + a*f + b*f^2 + x*(1 + c*f + d*f^2)) + r₀ * f^2`.
* Case 1 (`ρ_n = 0`, Conjecture 1, Section 3): the Hankel transform `H_n` of
  `g(x) = ∑_{n ≥ 0} ([x^(n+1)] f) x^n` satisfies the Somos-4 recurrence
  `H_n * H_{n-4} = α₁ * H_{n-1} * H_{n-3} + β₁ * H_{n-2}^2` for all `n ≥ 4`,
  with `α₁ = (b + a*b + d)^2` and `β₁ = conj1Beta a b c d`.
* Case 2 (`ρ_n = 0^n`, Conjecture 2, Section 4): taking `r₀ = 1`, the Hankel
  transform `H_n` of `g(x)` satisfies the Somos-4 recurrence for all `n ≥ 4`
  with `α₂ = (4 + a^2 + 3*b + a*(4 + b) + c + d)^2` and `β₂ = conj2Beta a b c d`.

Conventions: Stated over an arbitrary commutative ring `R` (`CommRing R`), which
strictly encompasses the generic polynomial ring `ℤ[a, b, c, d]` and numeric
rings `ℤ`, `ℚ`, `ℝ`, `ℂ`. The `0 × 0` Hankel determinant is `H_0 = 1`.
-/

namespace OMA.S_arxiv_1912_01126

open PowerSeries Matrix

/-- `f : R⟦X⟧` is the defining Bell Riordan series `x * g(x)` for `A`-matrix
`[[1, a, b], [1, c, d]]` and `ρ = (r0, 0, 0, ...)`. -/
def IsBellSeries {R : Type*} [CommRing R] (r0 a b c d : R) (f : R⟦X⟧) : Prop :=
  PowerSeries.coeff 0 f = 0 ∧
    f = PowerSeries.X *
        (1 + PowerSeries.C a * f + PowerSeries.C b * f ^ 2 +
          PowerSeries.X * (1 + PowerSeries.C c * f + PowerSeries.C d * f ^ 2)) +
      PowerSeries.C r0 * f ^ 2

/-- Hankel determinant sequence `n ↦ det (q (i + j))_{0 ≤ i, j < n}` of a
sequence `q : ℕ → R` (with `hankelSeq q 0 = 1`). -/
def hankelSeq {R : Type*} [CommRing R] (q : ℕ → R) (n : ℕ) : R :=
  Matrix.det (fun i j : Fin n => q (i + j))

/-- Hankel transform of `g(x) = f(x) / x`, i.e., `q n = [X^(n + 1)] f`. -/
noncomputable def hankelTransform {R : Type*} [CommRing R] (f : R⟦X⟧) (n : ℕ) : R :=
  hankelSeq (fun k => PowerSeries.coeff (k + 1) f) n

/-- Polynomial Somos-4 recurrence `s n * s (n - 4) = α * s (n - 1) * s (n - 3) + β * s (n - 2)^2`
for all `n ≥ 4`. -/
def IsSomos4 {R : Type*} [CommRing R] (α β : R) (s : ℕ → R) : Prop :=
  ∀ n : ℕ, 4 ≤ n → s n * s (n - 4) = α * s (n - 1) * s (n - 3) + β * s (n - 2) ^ 2

/-- Somos-4 coefficient `α` for Conjecture 1 (`ρ_n = 0`). -/
def conj1Alpha {R : Type*} [CommRing R] (a b d : R) : R :=
  (b + a * b + d) ^ 2

/-- Somos-4 coefficient `β` for Conjecture 1 (`ρ_n = 0`). -/
def conj1Beta {R : Type*} [CommRing R] (a b c d : R) : R :=
  b ^ 4 - b ^ 3 * (2 + 3 * a + a ^ 2 - 2 * c) +
    b * (a + a ^ 2 - a * c - 2 * d) * d + (1 + a - c) * d ^ 2 -
    b ^ 2 * (c + a * c - c ^ 2 + 2 * d + 3 * a * d)

/-- Somos-4 coefficient `α` for Conjecture 2 (`ρ_n = 0^n`). -/
def conj2Alpha {R : Type*} [CommRing R] (a b c d : R) : R :=
  (4 + a ^ 2 + 3 * b + a * (4 + b) + c + d) ^ 2

/-- Somos-4 coefficient `β` for Conjecture 2 (`ρ_n = 0^n`). -/
def conj2Beta {R : Type*} [CommRing R] (a b c d : R) : R :=
  -16 - a ^ 5 + b ^ 4 - 3 * a ^ 4 * (3 + b) + 2 * b ^ 3 * (-2 + c) -
    8 * c - 4 * c ^ 2 - c ^ 3 + b ^ 2 * (-28 - c + c ^ 2 - 8 * d) -
    8 * d - 6 * c * d - 2 * c ^ 2 * d - d ^ 2 - c * d ^ 2 -
    a ^ 3 * (32 + 23 * b + 3 * b ^ 2 + c + 2 * d) -
    2 * b * (20 + c ^ 2 + 9 * d + d ^ 2 + 3 * c * (2 + d)) -
    a ^ 2 * (56 + 18 * b ^ 2 + b ^ 3 + 10 * d + c * (6 + d) + b * (66 + c + 5 * d)) -
    a * (48 + 3 * b ^ 3 + 2 * c ^ 2 + 16 * d + d ^ 2 +
      b ^ 2 * (38 - 2 * c + 3 * d) + c * (12 + 5 * d) +
      b * (84 - c ^ 2 + 19 * d + c * (8 + d)))

/-- Both generic Bell Riordan `A`-matrix Somos-4 conjectures from arXiv:1912.01126:
Case 1 (`ρ_n = 0`) and Case 2 (`ρ_n = 0^n`). -/
theorem main :
    ∀ {R : Type*} [CommRing R] (a b c d : R) (f : R⟦X⟧),
      (IsBellSeries 0 a b c d f →
        IsSomos4 (conj1Alpha a b d) (conj1Beta a b c d) (hankelTransform f)) ∧
      (IsBellSeries 1 a b c d f →
        IsSomos4 (conj2Alpha a b c d) (conj2Beta a b c d) (hankelTransform f)) := by
  sorry

end OMA.S_arxiv_1912_01126
