import Mathlib

/-!
# The derived subgroup of an unrestricted direct product

Source: https://mathoverflow.net/questions/35397
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

Question: for groups `G i` and `G` their unrestricted (external) direct product, "A more precise
characterization of the derived subgroup seems to be: the set of those elements for which there
exists some finite number c (depending on the element) such that every coordinate can be expressed
as a product of at most c commutators in its coordinate group G_i. Is this characterization
correct?" The answer says yes.

`main` formalises this: for every family of groups `G i` (over an arbitrary index type, so
countable families are included) and every element `g` of the product `∀ i, G i`, `g` lies in the
commutator subgroup of the product iff there is a bound `c` such that each coordinate `g i` is a
product of at most `c` commutators `a * b * a⁻¹ * b⁻¹` (Mathlib's `⁅a, b⁆`) of elements of `G i`. A product of
at most `c` commutators is a list of at most `c` pairs, multiplied in order.
-/

namespace OMA.S_mo_35397

theorem main : ∀ {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)] (g : ∀ i, G i),
    g ∈ commutator (∀ i, G i) ↔
      ∃ c : ℕ, ∀ i, ∃ l : List (G i × G i), l.length ≤ c ∧
        g i = (l.map fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹).prod := by sorry

end OMA.S_mo_35397
