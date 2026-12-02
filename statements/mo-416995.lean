import Mathlib

/-!
Proof of Frobenius' p-nilpotency criterion

Let G be a finite group and p be a prime. Suppose that for every nontrivial
p-subgroup H of G, the quotient N_G(H) / C_G(H) is a p-group. Then G is
p-nilpotent: for every Sylow p-subgroup P of G, there exists a normal
subgroup K of G that is a complement to P.

Source: https://mathoverflow.net/questions/416995
Credit: @thechendev-tech
-/

namespace OMA.S_mo_416995

theorem main :
    ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime],
      (∀ (H : Subgroup G), IsPGroup p H → H ≠ ⊥ →
        IsPGroup p (Subgroup.normalizer (H : Set G) ⧸
          (Subgroup.centralizer (H : Set G)).subgroupOf (Subgroup.normalizer (H : Set G)))) →
      ∀ (P : Sylow p G), ∃ K : Subgroup G, K.Normal ∧ Subgroup.IsComplement' K (P : Subgroup G) := by
  sorry

end OMA.S_mo_416995
