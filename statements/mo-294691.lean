import Mathlib

/-!
# Countably generated subfields of ℂ need not embed into ℚ_p

Source: https://mathoverflow.net/questions/294691
Credit: @marcusbuffett

A finitely generated subfield of ℂ embeds into ℚ_p for some prime p (Cassels). The question
asks whether the same holds for countably generated subfields K = ℚ(x_1, x_2, …) of ℂ: is
there a prime p such that K injects into ℚ_p?

The statement refutes this: not every countably generated subfield of ℂ admits an injective
ring homomorphism into ℚ_p for some prime p.
-/

namespace OMA.S_mo_294691

theorem main : ¬ ∀ K : Subfield ℂ, (∃ s : Set ℂ, s.Countable ∧ K = Subfield.closure s) →
    ∃ p : ℕ, ∃ _ : Fact p.Prime, ∃ f : K →+* ℚ_[p], Function.Injective f := by
  sorry

end OMA.S_mo_294691
