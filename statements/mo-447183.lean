import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Largest prime factor of the order of finite simple groups

For every sufficiently large finite simple group G, either G is isomorphic to an
alternating group A_n, or the largest prime factor p(G) of |G| satisfies p(G) > log_2(|G|),
equivalently |G| < 2^p for some prime divisor p of |G|.

Source: https://mathoverflow.net/questions/447183
-/

namespace OMA.S_mo_447183

/-- Every sufficiently large finite simple group is either isomorphic to an alternating group
or has a prime divisor p of its order satisfying |G| < 2^p. -/
theorem main :
    ∃ N : ℕ, ∀ (G : Type) [Group G] [Finite G],
      IsSimpleGroup G → N ≤ Nat.card G →
        (∃ n : ℕ, Nonempty (G ≃* alternatingGroup (Fin n))) ∨
        (∃ p : ℕ, p.Prime ∧ p ∣ Nat.card G ∧ Nat.card G < 2 ^ p) := by
  sorry

end OMA.S_mo_447183
