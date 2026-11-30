import Mathlib

/-!
# Counting possible facet families

The question notes the crude upper bound n^((d+1)N) obtained by counting
labelled simplicial complexes with N facets of size d+1. This formalizes
the counting step: there are exactly choose(choose(n,d+1),N) such facet
families, and that number is at most the stated bound. Every pure
simplicial complex with these parameters is determined by its facet family.

Source: https://mathoverflow.net/questions/463360
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_463360

theorem main : ∀ n d N : ℕ,
    (((Finset.univ : Finset (Fin n)).powersetCard (d+1)).powersetCard N).card =
      (n.choose (d+1)).choose N ∧
    (n.choose (d+1)).choose N ≤ n ^ ((d+1)*N) := by sorry

end OMA.S_mo_463360