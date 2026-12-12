import Mathlib

/-!
# Possible values of hyperbolic quadratic forms

Source: https://mathoverflow.net/questions/403657
Credit: @zhoubobby

Question (Mathieu Dutour Sikirić): given an integral quadratic form `q` of signature `(n-1,1)` and a value
`λ ∈ ℤ`, is there an algorithm that determines whether there exists `x ∈ ℤ^n` with `q(x) = λ`?
(The second part, "are there known implementations?", is not a mathematical statement and is not formalized.)

Conventions.
* As in the question, an integral quadratic form is given by its symmetric Gram matrix `G` with integer entries,
  `q(x) = xᵀ G x = ∑ i, ∑ j, G i j * x i * x j`.
* Signature `(n-1,1)` means `n ≥ 1` and `G` is congruent over `ℝ` to `diag(-1, 1, …, 1)`
  (nondegenerate with `n-1` positive and one negative square), i.e. `Pᵀ G P = diag(-1,1,…,1)` for an invertible
  real matrix `P` (Sylvester's law of inertia).
* "There is an algorithm" is formalized as one Mathlib `Computable` function `Bool`-valued on the input
  `(n, entries, λ)`, where `entries` lists the `n * n` entries of `G` row by row (the dimension is part of the
  input, so the algorithm is uniform in `n`). It must answer correctly on every valid input (exactly `n * n`
  entries forming a symmetric integer matrix of signature `(n-1,1)`); its value on other inputs is irrelevant.
-/

namespace OMA.S_mo_403657

/-- The `n × n` integer matrix whose entries are listed row by row in `l` (entry `(i,j)` is `l[i*n+j]`). -/
def gram (n : ℕ) (l : List ℤ) : Fin n → Fin n → ℤ :=
  fun i j => l.getD ((i : ℕ) * n + (j : ℕ)) 0

/-- `G` is a symmetric integer matrix whose real quadratic form has signature `(n-1,1)`. -/
def IsHyperbolicGram (n : ℕ) (G : Fin n → Fin n → ℤ) : Prop :=
  0 < n ∧ (∀ i j, G i j = G j i) ∧
    ∃ P : Matrix (Fin n) (Fin n) ℝ, IsUnit P ∧
      P.transpose * Matrix.of (fun i j => (G i j : ℝ)) * P =
        Matrix.diagonal (fun i : Fin n => if (i : ℕ) = 0 then (-1 : ℝ) else 1)

/-- The value `q(x) = xᵀ G x` of the integral quadratic form with Gram matrix `G`. -/
def qform {n : ℕ} (G : Fin n → Fin n → ℤ) (x : Fin n → ℤ) : ℤ :=
  ∑ i, ∑ j, G i j * x i * x j

/-- There is an algorithm deciding, for an integral quadratic form `q` of signature `(n-1,1)` and `λ ∈ ℤ`,
whether `q(x) = λ` has a solution `x ∈ ℤ^n`. -/
theorem main :
    ∃ f : ℕ × List ℤ × ℤ → Bool, Computable f ∧
      ∀ (n : ℕ) (l : List ℤ) (lam : ℤ), l.length = n * n → IsHyperbolicGram n (gram n l) →
        (f (n, l, lam) = true ↔ ∃ x : Fin n → ℤ, qform (gram n l) x = lam) := by
  sorry

end OMA.S_mo_403657
