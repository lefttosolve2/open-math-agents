import Mathlib

/-! # Counting points of parabolic Springer fibers
https://mathoverflow.net/questions/420541

Finite-group class-intersection formula. In GL over a finite field use
G = GL_n(F_q), P the block upper triangular subgroup, and U the block
unitriangular subgroup. The intersection count on the right is computable
by enumerating the free off-diagonal blocks and testing similarity to x.
-/
namespace OMA.S_mo_420541

def fiber {G : Type*} [Group G] (P U : Subgroup G) (x : G) : Set (G ⧸ P) :=
  {c | ∃ g : G, (g : G ⧸ P) = c ∧ g⁻¹ * x * g ∈ U}

theorem main : ∀ (G : Type*) [Group G] [Finite G] (P U : Subgroup G),
    U ≤ P → P ≤ Subgroup.normalizer (U : Set G) → ∀ x : G,
    Nat.card (fiber P U x) =
      Nat.card (Subgroup.centralizer ({x} : Set G)) *
      Nat.card {u : U // IsConj x (u : G)} / Nat.card P := by
  sorry
end OMA.S_mo_420541
