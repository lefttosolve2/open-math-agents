import OMAReductions.R_OeisA245212_conjecture_R1
import Mathlib
/-!
# A245212, step `OeisA245212.conjecture.R1.H2`: the case `n = 2^k p`
The step asks that `a(2^k m) ≠ σ(2^k m)` for odd `m > 1`. Since `a(n) = 2 n τ(n) - Σ_{d ∣ n} d τ(d)`
and both `Σ_{d ∣ n} d τ(d)` and `σ` are multiplicative, the case `m = p` prime is explicit:
`a(2^k p) - σ(2^k p) = p (2^{k+1} - 1) - 2^{k+1} (k + 1)`, which never vanishes because
`2^{k+1} - 1` is coprime to `2^{k+1}` and exceeds `k + 1`.
* `H1`: `m` an odd prime;
* `H2`: `m` odd, composite (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_OeisA245212_conjecture_R1_H2_R1

open scoped ArithmeticFunction.sigma

/-- The odd part is a prime. -/
def H1 : Prop :=
  ∀ k m : ℕ, 1 ≤ k → Odd m → m.Prime →
    OeisA245212.a (2 ^ k * m) ≠ (σ 1 (2 ^ k * m) : ℤ)

/-- The odd part is composite. -/
def H2 : Prop :=
  ∀ k m : ℕ, 1 ≤ k → Odd m → 1 < m → ¬ m.Prime →
    OeisA245212.a (2 ^ k * m) ≠ (σ 1 (2 ^ k * m) : ℤ)

theorem main : H1 → H2 → OMA.R_OeisA245212_conjecture_R1.H2 := by
  intro h1 h2 k m hk hm hm1
  by_cases hp : m.Prime
  · exact h1 k m hk hm hp
  · exact h2 k m hk hm hm1 hp

end OMA.R_OeisA245212_conjecture_R1_H2_R1
