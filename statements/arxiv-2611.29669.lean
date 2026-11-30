import Mathlib

/-!
# Coprime counts under divisibility

Source: https://arxiv.org/abs/2611.29669, Lemma 4.2, final assertion.
Jing Zhang and Yuan Li prove that if Q divides x, then the number of integers
between 1 and m coprime to x is at most the corresponding number coprime to Q.
This formalizes that final assertion, not the asymptotic estimate in the lemma.
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_arxiv_2611_29669

/-- Count positive integers up to m that are coprime to q. -/
def coprimeCount (m q : ℕ) : ℕ :=
  ((Finset.Icc 1 m).filter fun d => Nat.Coprime d q).card

theorem main : ∀ m Q x : ℕ, Q ∣ x → coprimeCount m x ≤ coprimeCount m Q := by
  sorry

end OMA.S_arxiv_2611_29669