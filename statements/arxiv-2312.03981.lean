import Mathlib

/-!
# Residual finiteness and passage to finite index

Cécile Gachet, Zhining Liu and Joaquín Moraga, *Fundamental groups of log Calabi-Yau surfaces*,
Lemma 2.23.
https://arxiv.org/abs/2312.03981

Residual finiteness descends to finite-index subgroups and ascends to the ambient group
from any residually finite subgroup of finite index. The two assertions are stated as an
equivalence for a fixed finite-index subgroup.
-/

namespace OMA.S_arxiv_2312_03981

theorem main : ∀ {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex],
    Group.ResiduallyFinite G ↔ Group.ResiduallyFinite H := by
  sorry

end OMA.S_arxiv_2312_03981
