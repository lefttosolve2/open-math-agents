import Mathlib

/-!
# Consensus clustering using set union: the case k = 3, all parts of size 2
Source: https://mathoverflow.net/questions/13364

Three partitions P, Q, R of an n-element set into p parts are given and one wants permutations
pi, sigma minimising the sum over i of |P_i u Q_{pi i} u R_{sigma i}|.  The asker treats the case
where every part has exactly two elements and no two parts (of the three partitions) are equal,
notes the lower bound 3p+1 and says he does not know whether it is tight.

Claim, in the `Fin` model with n = 2p points and parts indexed by `Fin p`:
 (1) for every such triple of partitions and every pair of permutations the sum is at least
     (7p+1)/2 = ceil(7p/2), which is larger than 3p+1 as soon as p >= 3;
 (2) for every p >= 2 there is such a triple of partitions and a pair of permutations for which
     the sum equals exactly ceil(7p/2).
So the optimum over all admissible inputs is exactly ceil(7p/2) and the bound 3p+1 is tight only
for p = 2.
-/

namespace OMA.S_mo_13364

/-- `P` is a partition of `Fin (2*p)` into the `p` parts `P i`, each of size two. -/
def IsPairing {p : ℕ} (P : Fin p → Finset (Fin (2 * p))) : Prop :=
  (∀ i, (P i).card = 2) ∧ (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧ (∀ v, ∃ i, v ∈ P i)

/-- Three partitions into pairs such that no part of one partition equals a part of another. -/
def Valid {p : ℕ} (P Q R : Fin p → Finset (Fin (2 * p))) : Prop :=
  IsPairing P ∧ IsPairing Q ∧ IsPairing R ∧
    (∀ i j, P i ≠ Q j) ∧ (∀ i j, P i ≠ R j) ∧ (∀ i j, Q i ≠ R j)

/-- The objective `sum_i |P_i u Q_{pi i} u R_{sigma i}|`. -/
def cost {p : ℕ} (P Q R : Fin p → Finset (Fin (2 * p))) (π σ : Equiv.Perm (Fin p)) : ℕ :=
  ∑ i, (P i ∪ Q (π i) ∪ R (σ i)).card

theorem main :
    (∀ (p : ℕ) (P Q R : Fin p → Finset (Fin (2 * p))), Valid P Q R →
      ∀ π σ : Equiv.Perm (Fin p), (7 * p + 1) / 2 ≤ cost P Q R π σ) ∧
    (∀ p : ℕ, 2 ≤ p → ∃ P Q R : Fin p → Finset (Fin (2 * p)), Valid P Q R ∧
      ∃ π σ : Equiv.Perm (Fin p), cost P Q R π σ = (7 * p + 1) / 2) := by
  sorry

end OMA.S_mo_13364
