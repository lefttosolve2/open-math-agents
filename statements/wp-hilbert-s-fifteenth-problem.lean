import Mathlib

/-!
# Hilbert's fifteenth problem

Source: https://en.wikipedia.org/wiki/Hilbert%27s_fifteenth_problem
Credit: @theopavlove

Wikipedia: *"Put Schubert calculus on a rigorous foundation."* Concretely, Schubert's enumerative
calculus counts the subspaces of a vector space that satisfy incidence conditions with a fixed
family of flags, and Hilbert asked for a justification of those counts.

The foundation on which the calculus rests is the **Schubert cell decomposition** of the
Grassmannian: for a field `F` and `k ≤ n`, every `k`-dimensional subspace `V ≤ F^n` has a
*Schubert symbol*, the increasing sequence `dim (V ∩ span (e 1, …, e i))` for `i = 0, …, n`, and
the subspaces with a given symbol form a single cell isomorphic to an affine space whose
dimension is the size of the symbol, read as a partition inside the `k × (n - k)` box. The
Schubert classes are then the closures of these cells, indexed exactly by those partitions, and
Schubert's intersection numbers are the intersection numbers of this cell decomposition.

`main` states that foundation in the sharpest form that needs no cohomology theory: over a finite
field the decomposition is a genuine partition of the Grassmannian into cells of `q ^ |λ|` points,
so the number of `k`-dimensional subspaces of `F^n` is the sum of `q ^ |λ|` over the partitions
`λ` in the `k × (n - k)` box. This is the classical `q`-binomial identity, the combinatorial
shadow of the Schubert basis; it is the statement that Schubert's indexing set is complete and
that each index contributes exactly the cell it names.

Conventions:
* `F` is a finite field, so that counting makes sense; `Nat.card F = q`.
* A partition in the `k × (n - k)` box is encoded as a weakly decreasing `Fin k → Fin (n - k + 1)`,
  padded with zeros: entry `i` is the length of row `i`, and `Antitone` is the weak decrease.
* `|λ|` is the sum of the entries (`boxPartitionSize`), i.e. the number of boxes of `λ`.
* `planes F n k` is the type of `k`-dimensional subspaces of `F^n`, i.e. the `F`-points of the
  Grassmannian `Gr (k, n)`; `Nat.card` counts them.
-/

namespace OMA.S_wp_hilbert_s_fifteenth_problem

open Module

/-- Partitions inside the `k × m` box: weakly decreasing sequences of `k` rows of length at most
`m`, padded with zeros. These are the Schubert symbols, i.e. the indices of the Schubert cells of
`Gr (k, m + k)`. -/
def boxPartition (k m : ℕ) : Type := {μ : Fin k → Fin (m + 1) // Antitone μ}

noncomputable instance (k m : ℕ) : Fintype (boxPartition k m) :=
  Fintype.ofInjective (fun x : boxPartition k m => x.1) (fun _ _ h => Subtype.ext h)

/-- The `k`-dimensional subspaces of `F^n`: the `F`-points of the Grassmannian `Gr (k, n)`. -/
def planes (F : Type) [Field F] (n k : ℕ) : Type :=
  {V : Submodule F (Fin n → F) // finrank F V = k}

/-- The size `|λ|` of a box partition: the number of boxes, the dimension of the Schubert cell. -/
def boxPartitionSize {k m : ℕ} (μ : boxPartition k m) : ℕ :=
  ∑ i : Fin k, ((μ.1 i : Fin (m + 1)) : ℕ)

/-- Hilbert's fifteenth problem, Schubert cell decomposition form: the `k`-dimensional subspaces of
`F^n` over a finite field `F` split into the Schubert cells indexed by the partitions in the
`k × (n - k)` box, the cell of `λ` having `q ^ |λ|` points. -/
theorem main : ∀ (F : Type) [Field F] [Fintype F] (n k : ℕ), k ≤ n →
    Nat.card (planes F n k) = ∑ μ : boxPartition k (n - k), Nat.card F ^ boxPartitionSize μ := by
  sorry

end OMA.S_wp_hilbert_s_fifteenth_problem
