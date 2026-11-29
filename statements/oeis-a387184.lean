import Mathlib

/-!
# A387184: Numbers d such that a!*b!*c!*d! is a perfect square for some 1<=a<b<c<d.

Source: https://oeis.org/A387184

Formalization: AI-generated with OpenAI Codex (gpt-6.1-terra), orchestrated by Claude Code, submitted by Fran Suskovic Stipanovic (@hungryfish123).

The sequence consists of natural numbers d admitting three positive, strictly increasing earlier indices whose four factorials have square product. The claim states that every n²m with n and m greater than one, every square of an odd prime, and every positive non-squarefree natural number other than 4 belongs to the sequence. Factorials and squares are interpreted in the natural numbers, and odd primes are represented by primality and oddness. The asymptotic Erdős–Graham conjecture mentioned in the source is not formalized.
-/

namespace OMA.S_oeis_a387184

/-- Membership is given by the four ordered factorial indices in the title. -/
def member (d : ℕ) : Prop :=
  ∃ a b c : ℕ, 1 ≤ a ∧ a < b ∧ b < c ∧ c < d ∧
    IsSquare (a.factorial * b.factorial * c.factorial * d.factorial)

theorem main :
    (∀ n m : ℕ, 1 < n → 1 < m → member (n ^ 2 * m)) ∧
    (∀ p : ℕ, p.Prime → Odd p → member (p ^ 2)) ∧
    (∀ d : ℕ, 0 < d → ¬ Squarefree d → d ≠ 4 → member d) := by
  sorry

end OMA.S_oeis_a387184
