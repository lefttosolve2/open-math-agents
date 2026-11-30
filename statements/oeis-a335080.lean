import Mathlib

/-!
# A335080: First elements of maximal isospectral chains of length 1

Source: https://oeis.org/A335080
Credit: @grokbotmath

Conjecture (comment in A335080, "Isospectral Chain Conjecture"): "There exist isospectral chains of
any positive length."

Definitions from the entry (following G. Sobczyk, "The Missing Spectral Basis in Algebra and
Number Theory", Amer. Math. Monthly 108 (2001)):
* The spectral basis of `N = p₁^a₁ ⋯ p_r^a_r` consists of the idempotents of `ℤ/Nℤ` attached to
  the prime power factors: for each `i`, the unique residue `0 ≤ e < N` with
  `e ≡ 1 (mod pᵢ^aᵢ)` and `e ≡ 0 (mod N / pᵢ^aᵢ)`. Example from the entry: the spectral basis
  of `6` is `{3, 4}`.
* For `N` with at least two prime factors the spectral sum (sum of the spectral basis) has the
  form `k*N + 1` with `k` a positive integer, and `index(N) = k`.
* Two integers are isospectral if they have the same spectral basis. An isospectral chain of length
  `n` is a sequence `N₁, …, Nₙ` of integers with the same spectral basis such that
  `N₁ = 2*N₂ = … = n*Nₙ` and `index(N_k) = k`.

We read "integers with at least two prime factors" as positive integers with at least two distinct
prime factors (the spectral basis has one element per distinct prime factor, and the entry's
example `6 = 2*3` has index 1), and `index(N_k) = k` as: the spectral sum of `N_k` equals
`k * N_k + 1`. (With these definitions the starting points `N₁ < 1000` of chains of length at
least 2 are exactly the listed terms 84, 228, 280, …, 984 of A335081.)
-/

namespace OMA.S_oeis_a335080

/-- The spectral basis of `N`: the residues `0 ≤ e < N` that are `≡ 1` modulo the full power
`p ^ v_p(N)` of some prime factor `p` of `N` and `≡ 0` modulo the complementary factor. -/
def spectralBasis (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun e =>
    ∃ p ∈ N.primeFactors, e % p ^ N.factorization p = 1 ∧ N / p ^ N.factorization p ∣ e

/-- The spectral sum of `N`: the sum of its spectral basis. -/
def spectralSum (N : ℕ) : ℕ := ∑ e ∈ spectralBasis N, e

/-- `N` has at least two prime factors and index `k`: its spectral sum is `k * N + 1`. -/
def HasIndex (N k : ℕ) : Prop := 2 ≤ N.primeFactors.card ∧ spectralSum N = k * N + 1

/-- An isospectral chain of length `n` starting at `N₁`: for every `1 ≤ k ≤ n`, `N_k = N₁ / k`
is an integer (`N₁ = k * N_k`), has the same spectral basis as `N₁`, and has index `k`. -/
def IsIsospectralChain (N₁ n : ℕ) : Prop :=
  0 < N₁ ∧ ∀ k ∈ Finset.Icc 1 n, k ∣ N₁ ∧
    spectralBasis (N₁ / k) = spectralBasis N₁ ∧ HasIndex (N₁ / k) k

/-- Isospectral Chain Conjecture: there exist isospectral chains of any positive length. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ N₁ : ℕ, IsIsospectralChain N₁ n := by
  sorry

end OMA.S_oeis_a335080
