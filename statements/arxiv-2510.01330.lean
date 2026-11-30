import Mathlib

/-!
# The unique full-order cyclic subgroup of an even dihedral group

Paweł Borówka, Juan Carlos Naranjo, Angela Ortega and Anatoli Shatsila,
*Finiteness and injectivity of Prym maps for cyclic coverings*,
the group-theoretic assertion in the proof of Theorem 3.5.
https://arxiv.org/abs/2510.01330

For q at least three the rotations form the unique cyclic subgroup of order
2q in the dihedral group of order 4q. This identifies the cyclic covering
subgroup inside the recovered dihedral automorphism group.
-/

namespace OMA.S_arxiv_2510_01330

theorem main : ∀ (q : ℕ), 3 ≤ q →
    IsCyclic (Subgroup.zpowers (DihedralGroup.r (1 : ZMod (2 * q)))) ∧
    Nat.card (Subgroup.zpowers (DihedralGroup.r (1 : ZMod (2 * q)))) = 2 * q ∧
    ∀ K : Subgroup (DihedralGroup (2 * q)), IsCyclic K → Nat.card K = 2 * q →
      K = Subgroup.zpowers (DihedralGroup.r (1 : ZMod (2 * q))) := by
  sorry

end OMA.S_arxiv_2510_01330
