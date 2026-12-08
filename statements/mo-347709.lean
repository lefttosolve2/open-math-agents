import Mathlib

/-!
# Complements of central cyclic normal subgroups of a finite p-group
Source: https://mathoverflow.net/questions/347709
The asker wants sufficient conditions for an abelian normal subgroup `A` of a finite `p`-group `G`
to have a complement; they know Gaschuetz's criterion `A ∩ Φ(G) = 1` (which for central `A` of
exponent `p` is also necessary).  Here we give a sharp (necessary and sufficient) condition when
`A = ⟨a⟩` is a central cyclic subgroup of arbitrary order `p^n`:
`A` has a complement in `G` iff `a^(p^(n-1))` is not of the form `c * g^(p^n)` with `c` in the
commutator subgroup `G'` and `g ∈ G`.  (Equivalently `A ∩ G' = 1` and the image of `A` is a pure
subgroup of the abelianization `G/G'`.)  For `n = 1` this is the central case of Gaschuetz's
criterion, for `n ≥ 2` it is new relative to the criteria recalled in the question.
-/

namespace OMA.S_mo_347709

theorem main : ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime], IsPGroup p G →
    ∀ (a : G) (n : ℕ), 0 < n → orderOf a = p ^ n → a ∈ Subgroup.center G →
      ((∃ H : Subgroup G, Subgroup.IsComplement' H (Subgroup.zpowers a)) ↔
        ¬ ∃ c ∈ commutator G, ∃ g : G, a ^ (p ^ (n - 1)) = c * g ^ (p ^ n)) := by
  sorry

end OMA.S_mo_347709
