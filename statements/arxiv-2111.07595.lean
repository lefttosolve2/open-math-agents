import Mathlib

/-!
# He's first conjecture: a supercongruence modulo `p⁴`

Source: https://arxiv.org/abs/2111.07595
Credit: @Gibewevi

The abstract of C. Wei, *q-Supercongruences from Gasper and Rahman's summation formula*
(arXiv:2111.07595), recalls that B. He [Proc. Amer. Math. Soc. 145 (2017), 501–508] proposed two
conjectures on truncated hypergeometric series, and that the first one was still open. The paper
states it as equation (1.5): for every prime `p ≡ 3 (mod 4)`,

  `∑_{k=0}^{p-1} (6k+1) (1/2)_k³ (1/4)_k / (k!⁴ 4ᵏ) ≡ 0 (mod p⁴)`,

where `(x)_k = Γ(x+k)/Γ(x) = x (x+1) ⋯ (x+k-1)` is the shifted factorial.

Conventions.
* `(x)_k` is `shiftedFactorial x k = ∏_{i<k} (x + i)`, which equals `(ascPochhammer ℚ k).eval x`;
  in particular `(x)_0 = 1`.
* The sum is a rational number. Its denominator divides a product of powers of `2` and of
  factorials `k!` with `k < p`, so it is a `p`-adic integer, and the congruence modulo `p⁴` is
  meant in `ℤ_(p)`: the sum equals `p⁴ · a / b` for some integers `a, b` with `p ∤ b`.
* `p ≡ 3 (mod 4)` is `p % 4 = 3`.

Status: Wei proves the stronger Corollary 1.2 (modulo `p^(r+3)` whenever `p^r ≡ 3 (mod 4)`); its
case `r = 1` is exactly (1.5), the statement below. The stronger form is not stated here.
For `p ≡ 1 (mod 4)` the sum is in general only divisible by `p` (e.g. `p = 5, 13, 17`), so the
congruence condition on `p` cannot be dropped.
-/

namespace OMA.S_arxiv_2111_07595

/-- The shifted factorial `(x)_k = x (x+1) ⋯ (x+k-1)`, with `(x)_0 = 1`
(equal to `(ascPochhammer ℚ k).eval x`). -/
def shiftedFactorial (x : ℚ) (k : ℕ) : ℚ :=
  ∏ i ∈ Finset.range k, (x + (i : ℚ))

/-- The `k`-th term `(6k+1) (1/2)_k³ (1/4)_k / (k!⁴ 4ᵏ)` of He's truncated series. -/
def heTerm (k : ℕ) : ℚ :=
  (6 * (k : ℚ) + 1) * shiftedFactorial (1 / 2) k ^ 3 * shiftedFactorial (1 / 4) k /
    ((k.factorial : ℚ) ^ 4 * 4 ^ k)

/-- He's first conjecture, equation (1.5) of arXiv:2111.07595: for every prime `p ≡ 3 (mod 4)`,
`∑_{k=0}^{p-1} (6k+1) (1/2)_k³ (1/4)_k / (k!⁴ 4ᵏ) ≡ 0 (mod p⁴)`, the congruence holding in the
`p`-adic integers: the sum equals `p⁴ · a / b` with `a, b ∈ ℤ` and `p ∤ b`. -/
theorem main : ∀ p : ℕ, p.Prime → p % 4 = 3 →
    ∃ a b : ℤ, ¬ (p : ℤ) ∣ b ∧
      ∑ k ∈ Finset.range p, heTerm k = (p : ℚ) ^ 4 * ((a : ℚ) / (b : ℚ)) := by
  sorry

end OMA.S_arxiv_2111_07595
