import Mathlib

/-!
# Existence of $n$-connected topological groups with $m$-dimensional action extending that of $GL(m)$ on $\mathbb{R}^m$

Source: https://mathoverflow.net/questions/151069 (Igor Khavkine; CC BY-SA).
Credit: @SirMacke

The boxed question: for positive integers `m` and `n` with `m < n + 2`, does there exist a
topological group `G` that is `n`-connected (`π_i(G) = 0` for `0 ≤ i ≤ n`) with a continuous
action on an `m`-dimensional topological manifold `F` extending the standard action of `GL(m)`
on `ℝ^m`: there is an inclusion `GL(m) ⊂ G` such that the action of `G` on `F` restricts to the
action of `GL(m)` on `ℝ^m`, identified with an open subset of `F`?

Conventions:
* `GL(m)` is the real general linear group `Matrix.GeneralLinearGroup (Fin m) ℝ` with its
  topology as units of the matrix ring, acting on `ℝ^m = Fin m → ℝ` by `Matrix.mulVec`.
* `π_0(G) = 0` means `G` is path-connected; `π_i(G) = 0` for `1 ≤ i ≤ n` means every homotopy
  group `HomotopyGroup.Pi i G x` is trivial (at every basepoint).
* An `m`-dimensional topological manifold is a Hausdorff, second-countable space with a
  `ChartedSpace` structure modelled on `EuclideanSpace ℝ (Fin m)`.
* The inclusion `GL(m) ⊂ G` is a group homomorphism `ι` that is a topological embedding.
* The identification of `ℝ^m` with an open subset of `F` is an open embedding `e`, and
  "restricts to the standard action" means `ι A • e v = e (A v)` for all `A` and `v`.
The question is stated as the claim that the answer is yes for every such pair `(m, n)`.
The comments' relaxation (replacing `GL(m)` by its identity component) is not stated here.
-/

namespace OMA.S_mo_151069

open Topology

/-- `G` is `n`-connected: path-connected and `π_i(G, x)` trivial for `1 ≤ i ≤ n`. -/
def IsNConnected (n : ℕ) (G : Type) [TopologicalSpace G] : Prop :=
  PathConnectedSpace G ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ x : G, Subsingleton (HomotopyGroup.Pi i G x)

theorem main :
    ∀ m n : ℕ, 0 < m → 0 < n → m < n + 2 →
      ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
        (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanSpace ℝ (Fin m)) F)
        (_ : MulAction G F)
        (ι : Matrix.GeneralLinearGroup (Fin m) ℝ →* G) (e : (Fin m → ℝ) → F),
        IsNConnected n G ∧ T2Space F ∧ SecondCountableTopology F ∧ ContinuousSMul G F ∧
          IsEmbedding ι ∧ IsOpenEmbedding e ∧
          ∀ (A : Matrix.GeneralLinearGroup (Fin m) ℝ) (v : Fin m → ℝ),
            ι A • e v = e ((A : Matrix (Fin m) (Fin m) ℝ).mulVec v) := by
  sorry

end OMA.S_mo_151069
