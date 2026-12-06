import Mathlib

/-!
# Probability that a graph and its complement are connected

Source: MathManiac5772, [MathOverflow 389701](https://mathoverflow.net/q/389701).
For the uniform labeled random graph (the G(n,1/2) model), the probability of
simultaneous connectivity is twice the ordinary connectivity probability minus one.
This gives the probability exactly in terms of the classical connected-graph count.
The theorem uses the equivalent integer equality before division by the number
of labeled graphs. The vertex count must be positive.
-/

namespace OMA.S_mo_389701
open SimpleGraph
open scoped Classical

def Claim : Prop := ∀ n : ℕ, 0 < n →
  Fintype.card {G : SimpleGraph (Fin n) // G.Connected ∧ Gᶜ.Connected} +
  Fintype.card (SimpleGraph (Fin n)) =
  2 * Fintype.card {G : SimpleGraph (Fin n) // G.Connected}

theorem main : Claim := by sorry
end OMA.S_mo_389701
