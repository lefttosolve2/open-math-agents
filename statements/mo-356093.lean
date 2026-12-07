import Mathlib

open Filter
open scoped Topology

namespace OMA.S_mo_356093

/-- An undirected multigraph is specified by the endpoints of each labelled
edge. Distinct labels can join the same pair of vertices. -/
def ConnectedBy {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (S : Finset (Fin m)) (a b : Fin n) : Prop :=
  Relation.ReflTransGen (fun u v =>
    ∃ e ∈ S, ends e = (u, v) ∨ ends e = (v, u)) a b

noncomputable def bridgeCount {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (S : Finset (Fin m)) (a b : Fin n) : ℕ := by
  classical
  exact (S.filter fun e => ConnectedBy ends S a b ∧
    ¬ ConnectedBy ends (S.erase e) a b).card

/-- Independent sampling with probability one half is uniform on edge subsets. -/
noncomputable def expectedBridgeCount {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (a b : Fin n) : ℝ :=
  (∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
    (bridgeCount ends S a b : ℝ)) / (2 : ℝ) ^ m

/-- The first quantitative bound proposed in MathOverflow 356093, with constant one. -/
def squareRootBound : Prop :=
  ∀ (n m : ℕ) (ends : Fin m → Fin n × Fin n) (a b : Fin n),
    expectedBridgeCount ends a b ≤ Real.sqrt (n : ℝ)

/-- The second quantitative bound proposed there, with constant one.
Cubing both sides expresses the bound using an integer exponent. A
[computer-assisted counterexample](https://github.com/mohui666/math/blob/63f5a7d74f81862cc2a9873a8dfb13fa895818de/preprints/en/BridgeCubeRoot.pdf)
uses iterated edge replacement on a 213-edge graph. -/
def cubeRootBound : Prop :=
  ∀ (n m : ℕ) (ends : Fin m → Fin n × Fin n) (a b : Fin n),
    (expectedBridgeCount ends a b)^3 ≤ (n : ℝ)

/-- The qualitative question in [MathOverflow 356093](https://mathoverflow.net/questions/356093).
The source also asks about the specific rates in `squareRootBound` and `cubeRootBound`. -/
theorem main :
    ∃ g : ℕ → ℝ, Tendsto (fun n : ℕ => g n / (n : ℝ)) atTop (𝓝 0) ∧
      ∀ (n m : ℕ) (ends : Fin m → Fin n × Fin n) (a b : Fin n),
        expectedBridgeCount ends a b ≤ g n := by
  sorry

end OMA.S_mo_356093
