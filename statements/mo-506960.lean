import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Geodesic rays and the Martin boundary of a finitely generated group

The random walk is given by a finitely supported nonnegative real probability
mass function in the monoid algebra. Convolution powers give transition
probabilities for steps by right multiplication. Irreducibility and transience
are expressed by eventual reachability with positive probability and summability
of the transition probabilities. They ensure all Green values are finite and the
normalizing values at the identity are strictly positive.

The word metric is the distance of a connected Cayley graph for a finite set of
generators, with edges in both directions. A geodesic ray is isometric on the
natural numbers. The Martin compactification uses the pointwise closure of the
normalized Green kernels. Convergence to its boundary requires pointwise
convergence to a function outside the image of the group.

Source question on [MathOverflow](https://mathoverflow.net/questions/506960).
-/

namespace OMA.S_mo_506960

open Filter
open scoped BigOperators Topology

universe u

def wordGraph {G : Type u} [Group G] (S : Finset G) : SimpleGraph G where
  Adj x y := x ≠ y ∧ (x⁻¹ * y ∈ S ∨ y⁻¹ * x ∈ S)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable def transition {G : Type u} [Group G]
    (law : MonoidAlgebra ℝ G) (n : ℕ) (x y : G) : ℝ :=
  (law ^ n).coeff (x⁻¹ * y)

noncomputable def green {G : Type u} [Group G]
    (law : MonoidAlgebra ℝ G) (x y : G) : ℝ :=
  ∑' n : ℕ, transition law n x y

noncomputable def martinKernel {G : Type u} [Group G]
    (law : MonoidAlgebra ℝ G) (y : G) : G → ℝ :=
  fun x => green law x y / green law 1 y

theorem main :
    ∀ (G : Type u) [Group G] (S : Finset G) (law : MonoidAlgebra ℝ G),
      (wordGraph S).Connected →
      (∀ g, 0 ≤ law.coeff g) →
      (∑ g ∈ law.coeff.support, law.coeff g) = 1 →
      (∀ x y, ∃ n, 0 < transition law n x y) →
      (∀ x y, Summable (fun n => transition law n x y)) →
      ∀ ray : ℕ → G,
        (∀ m n, m ≤ n → (wordGraph S).dist (ray m) (ray n) = n - m) →
        ∃ K : G → ℝ, Tendsto (fun n => martinKernel law (ray n)) atTop (𝓝 K) ∧
          K ∉ Set.range (martinKernel law) := by
  sorry

end OMA.S_mo_506960
