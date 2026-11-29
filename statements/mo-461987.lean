import Mathlib

/-!
# Finite-index subgroups whose derived subgroup lies in a finite-index subgroup of `G'`

Source: https://mathoverflow.net/questions/461987
Credit: @marcusbuffett

Question (MathOverflow 461987, 2024). Let `G` be a group and let `H` be a normal subgroup of
finite index in the derived subgroup `G'`. Is there always a subgroup of finite index in `G`
whose derived subgroup is contained in `H`?

`main` states the negative answer: there is a group `G` and a subgroup `H ≤ G'`, normal and of
finite index in `G'`, such that no finite-index subgroup `K` of `G` has `[K, K] ≤ H`.

Conventions:
* `G'` is Mathlib's `commutator G`, and `[K, K]` is `⁅K, K⁆`.
* "`H` is a normal subgroup of finite index in `G'`" is expressed by `H ≤ commutator G`
  together with normality and finite index of `H.subgroupOf (commutator G)` inside the group
  `commutator G`.
-/

namespace OMA.S_mo_461987

/-- It is not true that for every group `G` and every normal subgroup `H` of finite index in
the derived subgroup `G'`, some finite-index subgroup `K` of `G` has derived subgroup contained
in `H`. -/
theorem main :
    ¬ ∀ (G : Type) [Group G] (H : Subgroup G), H ≤ commutator G →
      (H.subgroupOf (commutator G)).Normal → (H.subgroupOf (commutator G)).FiniteIndex →
      ∃ K : Subgroup G, K.FiniteIndex ∧ ⁅K, K⁆ ≤ H := by
  sorry

end OMA.S_mo_461987
