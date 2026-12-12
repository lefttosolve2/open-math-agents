import OMAStatements.S_oeis_a339907

/-!
# Reduction oeis-a339907.R1: Lehmer's totient problem, even and non-squarefree cases

Even composite `n` are settled here: `n > 2`, so `φ(n)` is even and so is `k·φ(n)`, while `n - 1` is odd.
For odd composite `n` the classical argument splits by squarefreeness (if `p^2 ∣ n` then `p ∣ φ(n)` but
`p ∤ n - 1`), so:

* `H1`: odd composite `n` that are not squarefree;
* `H2`: odd squarefree composite `n` (the core of Lehmer's problem).
-/

namespace OMA.R_oeis_a339907_R1

/-- Odd, composite, not squarefree. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 < n → ¬ n.Prime → Odd n → ¬ Squarefree n → k * Nat.totient n ≠ n - 1

/-- Odd, composite, squarefree. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 < n → ¬ n.Prime → Odd n → Squarefree n → k * Nat.totient n ≠ n - 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a339907.main := by
  intro h1 h2 n k hn hp
  rcases Nat.even_or_odd n with he | ho
  · have h2n : 2 < n := by
      rcases (by omega : n = 2 ∨ 2 < n) with rfl | h
      · exact absurd Nat.prime_two hp
      · exact h
    intro h
    have e1 : Even (k * Nat.totient n) := (Nat.totient_even h2n).mul_left k
    rw [h] at e1
    obtain ⟨a, ha⟩ := e1
    obtain ⟨b, hb⟩ := he
    omega
  · by_cases hs : Squarefree n
    · exact h2 n k hn hp ho hs
    · exact h1 n k hn hp ho hs

end OMA.R_oeis_a339907_R1
