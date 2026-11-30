import Mathlib

/-!
# Sharp lower bound on the cost of restoring security after aggregation

MathOverflow question 508440 and its answer, citing Proposition 5 of
The Cost of Secure Restaking vs. Proof-of-Stake.
https://mathoverflow.net/questions/508440
https://arxiv.org/abs/2505.24440

The construction is on a complete bipartite graph with m validators and m
services of value one. The relative repair cost approaches m - 1 from below.
The construction also works with the weak attack threshold in the question.
-/

namespace OMA.S_mo_508440

open Finset
open scoped BigOperators

def aggregate {m : ℕ} (stake : Fin m → Fin m → ℝ) (v : Fin m) : ℝ :=
  ∑ s, stake s v

def secureServices {m : ℕ} (stake : Fin m → Fin m → ℝ) (threshold : ℝ) : Prop :=
  ∀ (s : Fin m) (attackers : Finset (Fin m)),
    threshold * (∑ v, stake s v) ≤ ∑ v ∈ attackers, stake s v →
    1 ≤ ∑ v ∈ attackers, stake s v

def secureAggregate {m : ℕ} (w : Fin m → ℝ) (threshold : ℝ) : Prop :=
  ∀ (attackers targets : Finset (Fin m)),
    (∀ s ∈ targets, threshold * (∑ v, w v) ≤ ∑ v ∈ attackers, w v) →
    (targets.card : ℝ) ≤ ∑ v ∈ attackers, w v

theorem main : ∀ (m : ℕ), 2 ≤ m → ∀ ε : ℝ, 0 < ε →
    ∃ (stake : Fin m → Fin m → ℝ) (threshold : ℝ),
      (∀ s v, 0 < stake s v) ∧ 0 < threshold ∧ threshold ≤ 1 ∧
      secureServices stake threshold ∧
      (∃ w, (∀ v, aggregate stake v ≤ w v) ∧ secureAggregate w threshold) ∧
      ∀ w, (∀ v, aggregate stake v ≤ w v) → secureAggregate w threshold →
        (m : ℝ) - 1 - ε ≤ ((∑ v, w v) - ∑ v, aggregate stake v) /
          (∑ v, aggregate stake v) := by
  sorry

end OMA.S_mo_508440
