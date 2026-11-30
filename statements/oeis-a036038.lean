import Mathlib

/-!
# A036038: Triangle T(n,k) read by rows: multinomial coefficients for the partitions of n listed in Abramowitz-Stegun order, 1 <= k <= A000041(n)

Source: https://oeis.org/A036038
Credit: @Lilmill2000

The statement formalized is Tom Copeland's comment of Nov 26 2016 (which settles his comment of
Nov 24 2014, "these seem ... to be the coefficients of the Jack polynomial J(x;k,alpha=0)"):

> The conjecture on the Jack polynomials of zero order is true as evident from equation a) on p. 80
> of the Stanley reference [...]. Using Stanley's convention, these Jack polynomials are the umbral
> extensions of the multinomial expansion of (s_1*x_1 + s_2*x_2 + ... + s_(n+1)*x_(n+1))^n in which
> the subscripts of the (s_k)^j in the symmetric monomial expansions are finally ignored and the
> exponent dropped to give s_j(alpha) = j-th row polynomial of A094638 or |A008276| in ascending
> powers of alpha. [...]

Conventions (R. P. Stanley, "Some combinatorial properties of Jack symmetric functions",
Adv. Math. 77 (1989) 76-115, http://www-math.mit.edu/~rstan/pubs/pubfiles/73.pdf):

* Jack symmetric functions `J_λ(x; α)` are defined by Stanley's Theorem 1.1 (p. 77): they are the
  unique symmetric functions over `ℚ(α)` with (P1) `⟨J_λ, J_μ⟩ = 0` for `λ ≠ μ`, where
  `⟨p_λ, p_μ⟩ = δ_{λμ} z_λ α^{ℓ(λ)}` (eq. (3)); (P2) `J_λ = ∑_μ v_{λμ}(α) m_μ` with
  `v_{λμ}(α) = 0` unless `μ ≤ λ` in dominance order; (P3) `v_{λ,1ⁿ} = n!` for `|λ| = n`.
* "These Jack polynomials" are the one-row functions `J_n = J_{(n)}` (Stanley's Proposition 2.2;
  the example `J(3,alpha)` in the FORMULA section of the entry), and equation a) on p. 80 is
  `J_n = ∑_{λ ⊢ n} (n choose λ₁, λ₂, …) (∏_i P_{λ_i}(α)) m_λ`,
  `P_k(α) = 1·(1 + α)(1 + 2α)⋯(1 + (k-1)α)`. Copeland's `s_j(alpha)` is this `P_j(α)`
  (the entry's example has `s_3(alpha) = (1+alpha)*(1+2*alpha)`, `s_2(alpha) = 1+alpha`,
  `s_1(alpha) = 1`; these are the row polynomials of A094638).
* "Zero order" means `α = 0`. The scalar product (3) degenerates at `α = 0`, so `J_{(n)}(x; 0)` is
  read in the standard way: each coefficient `v_{(n),μ}(α)` is a polynomial in `α` (this is part of
  what `main` asserts), evaluated at `0`.
* Finitely many variables: the entry uses `n + 1` variables and remarks that "the number of
  indeterminates can be increased indefinitely [...] yet the expansion coefficients remain the
  same". Below the number `N` of variables is any `N ≥ n`; for such `N` the power sums `p_ν`
  (`ν ⊢ n`) and the monomial symmetric polynomials `m_μ` (`μ ⊢ n`) in `N` variables are linearly
  independent, so the coefficient functions `a`, `v` of `IsJack` are those of the symmetric
  functions.

`main` says: for every `n ≥ 1` and every `k` with `1 ≤ k ≤ A000041(n)`, if `μ` is the `k`-th
partition of `n` in Abramowitz-Stegun order, then the coefficient of `m_μ` in `J_{(n)}(x; α)` is
(1) a polynomial in `α` whose value at `α = 0` is `T(n,k)` (the zero-order conjecture), and
(2) equal to `T(n,k) * ∏_i s_{μ_i}(α)` (the umbral extension, i.e. Stanley's equation a)).
-/

open MvPolynomial

namespace OMA.S_oeis_a036038

/-- The nondecreasing lists of `len` integers, each `≥ m`, with sum `n`, in lexicographic order. -/
def nondecLists : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, n => if n = 0 then [[]] else []
  | len + 1, m, n =>
    ((List.range (n + 1)).filter (m ≤ ·)).flatMap fun a => (nondecLists len a (n - a)).map (a :: ·)

/-- The partitions of `n` in Abramowitz-Stegun order: "first by length and then lexicographically
(arranging the parts in nondecreasing order)" (T. D. Noe's comment in A036038). -/
def asRow (n : ℕ) : List (List ℕ) :=
  (List.range (n + 1)).flatMap fun len => nondecLists len 1 n

/-- The multinomial coefficient `(λ₁ + λ₂ + ⋯)! / (λ₁! λ₂! ⋯)` of a list of parts. -/
def multinomial (l : List ℕ) : ℕ := l.sum.factorial / (l.map Nat.factorial).prod

/-- A036038: `T n k` for `n ≥ 1`, `1 ≤ k ≤ A000041(n)` is the multinomial coefficient of the `k`-th
partition of `n` in Abramowitz-Stegun order (and `0` for `k` outside this range). -/
def T (n k : ℕ) : ℕ :=
  if k = 0 then 0 else (((asRow n)[k - 1]?).map multinomial).getD 0

/-- Stanley's `z_λ = (1^{m₁} 2^{m₂} ⋯) m₁! m₂! ⋯`, where `λ` has `m_i` parts equal to `i`. -/
def z {n : ℕ} (lam : n.Partition) : ℕ :=
  ∏ i ∈ lam.parts.toFinset, i ^ lam.parts.count i * (lam.parts.count i).factorial

/-- Dominance order `μ ≤ λ` on partitions of `n`: `μ₁ + ⋯ + μ_k ≤ λ₁ + ⋯ + λ_k` for all `k`,
the parts being arranged in weakly decreasing order. -/
def Dominated {n : ℕ} (mu lam : n.Partition) : Prop :=
  ∀ k : ℕ, ((mu.parts.sort (· ≥ ·)).take k).sum ≤ ((lam.parts.sort (· ≥ ·)).take k).sum

/-- The partition `1ⁿ = (1, 1, …, 1)` of `n`. -/
def ones (n : ℕ) : n.Partition := Nat.Partition.ofSums n (Multiset.replicate n 1) (by simp)

/-- Stanley's Theorem 1.1, in degree `n` and `N ≥ n` variables, over `ℚ(α) = RatFunc ℚ` with
`α = RatFunc.X`: `J lam` is the Jack polynomial `J_λ(x₁, …, x_N; α)` for every `λ ⊢ n`,
`a lam nu` is its coefficient on the power sum `p_ν` and `v lam mu` its coefficient `v_{λμ}(α)` on
the monomial symmetric polynomial `m_μ`. The last three clauses are (P1), (P2), (P3). -/
def IsJack (n N : ℕ) (J : n.Partition → MvPolynomial (Fin N) (RatFunc ℚ))
    (a v : n.Partition → n.Partition → RatFunc ℚ) : Prop :=
  (∀ lam, J lam = ∑ nu, a lam nu • psumPart (Fin N) (RatFunc ℚ) nu) ∧
  (∀ lam, J lam = ∑ mu, v lam mu • msymm (Fin N) (RatFunc ℚ) mu) ∧
  (∀ lam mu, lam ≠ mu →
    ∑ nu, a lam nu * a mu nu * ((z nu : RatFunc ℚ) * RatFunc.X ^ nu.parts.card) = 0) ∧
  (∀ lam mu, v lam mu ≠ 0 → Dominated mu lam) ∧
  (∀ lam, v lam (ones n) = (n.factorial : RatFunc ℚ))

/-- `s_j(α) = P_j(α) = 1·(1 + α)(1 + 2α)⋯(1 + (j-1)α)`. -/
noncomputable def s (j : ℕ) : RatFunc ℚ := ∏ i ∈ Finset.range j, (1 + (i : RatFunc ℚ) * RatFunc.X)

theorem main : ∀ n N : ℕ, 1 ≤ n → n ≤ N →
    ∀ (J : n.Partition → MvPolynomial (Fin N) (RatFunc ℚ))
      (a v : n.Partition → n.Partition → RatFunc ℚ), IsJack n N J a v →
    ∀ (k : ℕ) (l : List ℕ), 1 ≤ k → (asRow n)[k - 1]? = some l →
    ∀ mu : n.Partition, mu.parts = (l : Multiset ℕ) →
      (∃ q : Polynomial ℚ,
        v (Nat.Partition.indiscrete n) mu = algebraMap (Polynomial ℚ) (RatFunc ℚ) q ∧
          q.eval 0 = (T n k : ℚ)) ∧
      v (Nat.Partition.indiscrete n) mu = (T n k : RatFunc ℚ) * (mu.parts.map s).prod := by
  sorry

end OMA.S_oeis_a036038
