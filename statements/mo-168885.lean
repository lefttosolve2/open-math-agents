import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Setoid.Partition
import Mathlib.Order.Interval.Finset.Basic

/-!
# Counting d-regular permutations
Source: https://mathoverflow.net/questions/168885
Credit: @siddsg7

For every positive d, count the permutations on n labels such that any
two distinct labels in one cycle differ by at least d. Using labels
0 through n-1 instead of 1 through n preserves distances.

The formula uses only set partitions, factorials and the Möbius function
of the refinement order. For each separated partition p, sum over its
refinements q the product of the factorials of the block sizes of q,
weighted by μ(q,p). Sum these integers over all separated p.
The empty set and singleton blocks are included.
-/

namespace OMA.S_mo_168885
open scoped Classical
open Equiv Finset

noncomputable abbrev parts (n : ℕ) : Fintype (Setoid (Fin n)) := by
  letI : Finite (Setoid (Fin n)) :=
    Finite.of_injective (fun s : Setoid (Fin n) => s.r)
      (fun _ _ h => Setoid.ext fun x y => Iff.of_eq (congrFun (congrFun h x) y))
  exact Fintype.ofFinite _

noncomputable abbrev intervals (n : ℕ) : LocallyFiniteOrder (Setoid (Fin n)) := by
  letI := parts n
  exact LocallyFiniteOrder.ofFiniteIcc fun _ _ => Set.toFinite _

def separated {n : ℕ} (d : ℕ) (p : Setoid (Fin n)) : Prop :=
  ∀ x y : Fin n, x ≠ y → p x y → (d : ℤ) ≤ |(x.val : ℤ) - y.val|

noncomputable def weight {n : ℕ} (q : Setoid (Fin n)) : ℕ :=
  letI := Fintype.ofFinite (Quotient q)
  ∏ b : Quotient q, Nat.factorial (Nat.card {x : Fin n // Quotient.mk q x = b})

noncomputable def answer (n d : ℕ) : ℤ :=
  letI := parts n
  letI := intervals n
  ∑ p : Setoid (Fin n) with separated d p,
    ∑ q ∈ Iic p, IncidenceAlgebra.mu ℤ q p * (weight q : ℤ)

def Claim : Prop :=
  ∀ n d : ℕ, 0 < d →
    (Nat.card {σ : Perm (Fin n) // ∀ x y : Fin n, x ≠ y →
      σ.SameCycle x y → (d : ℤ) ≤ |(x.val : ℤ) - y.val|} : ℤ) = answer n d

theorem main : Claim := by
  sorry

end OMA.S_mo_168885
