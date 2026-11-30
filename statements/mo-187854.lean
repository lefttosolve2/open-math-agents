import Mathlib

/-!
# A family of binomial-sum reductions

The question asks when a sum of binomial coefficients can be reduced to
fewer terms. As an infinite family extending its Pascal example, the
hockey-stick identity reduces the n+1 displayed coefficients to one.
The resulting binomial coefficient is positive, so a zero-term sum cannot
represent it.

Source: https://mathoverflow.net/questions/187854
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_187854

theorem main : ∀ n k : ℕ,
    (∑ i ∈ Finset.range (n+1), Nat.choose (i+k) k) = Nat.choose (n+k+1) (k+1) ∧
    0 < Nat.choose (n+k+1) (k+1) := by sorry

end OMA.S_mo_187854