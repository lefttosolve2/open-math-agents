import Mathlib

/-!
# The Kruskal-Katona theorem

The question looks for a Kruskal-Katona theorem for sets containing a transversal of a partition, and
starts from the classical statement: among families of `m` many `k`-element subsets of `[n]`, the
shadow is smallest for the first `m` sets in the squashed (colex) order. Formalized here: that
classical theorem: if `𝒜` is a family of `k`-sets of `Fin n` and `𝒞` is an initial segment of colex
with `|𝒞| ≤ |𝒜|`, then the shadow of `𝒞` is no larger than the shadow of `𝒜`.

Source: https://mathoverflow.net/questions/492637
-/

namespace OMA.S_mo_492637

theorem main : ∀ (n k : ℕ) (A C : Finset (Finset (Fin n))), (A : Set (Finset (Fin n))).Sized k → C.card ≤ A.card →
    Finset.Colex.IsInitSeg C k → (Finset.shadow C).card ≤ (Finset.shadow A).card := by
  sorry

end OMA.S_mo_492637
