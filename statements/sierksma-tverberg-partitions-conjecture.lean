import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Partition.Finpartition
import Mathlib.SetTheory.Cardinal.Finite

/-!
Sierksma's conjecture on the number of Tverberg partitions.
Catalogue: https://lefttosolve.com/p/sierksma-tverberg-partitions-conjecture
Source: https://arxiv.org/html/2604.18485v1#S1 (Conjecture 1).
-/

namespace OMA.S_sierksma_tverberg_partitions_conjecture

/-- A `Finpartition` stores an unordered family of nonempty blocks. -/
def IsTverbergPartition {n d : ℕ} (points : Fin n → Fin d → ℝ) (r : ℕ)
    (partition : Finpartition (Finset.univ : Finset (Fin n))) : Prop :=
  partition.parts.card = r ∧
  (∃ x : Fin d → ℝ, ∀ block ∈ partition.parts, x ∈ convexHull ℝ (points '' (block : Set (Fin n))))

/-- Every point set of the Tverberg size has at least `((r - 1)!)^d` such partitions. -/
theorem main :
    ∀ (r d : ℕ), 0 < r → 0 < d →
      ∀ points : Fin ((r - 1) * (d + 1) + 1) ↪ (Fin d → ℝ),
        Nat.factorial (r - 1) ^ d ≤ Nat.card {p // IsTverbergPartition points r p} := by
  sorry

end OMA.S_sierksma_tverberg_partitions_conjecture
