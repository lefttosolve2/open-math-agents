import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Fintype.Perm

/-!
# Counting Laplacian mates, with and without labels

Source: https://mathoverflow.net/questions/346489
Credit: @siddsg7. Martin Rubey's comment points to FindStat St001496
and the first graph below. The two graphs have degree lists 122333
and 222224. The proof gives a scaled orthogonal certificate.

The size depends on the input graph. Count equal eigenvalue lists
with multiplicity, i.e. equal characteristic polynomials of the real
symmetric Laplacians. The same polynomials have integer coefficients,
so work over the rationals. For a permutation s enumerate edge sets
constant on its orbits on unordered pairs. Keep each for which n+1
shifted determinants match those of G (all are integers). At identity
this gives the labelled answer. Sum these numbers over permutations
and divide by n! to count isomorphism classes. This avoids testing
isomorphisms between the resulting graphs or computing numerical
eigenvalues. The count includes G. No efficiency claim is intended.
-/

namespace OMA.S_mo_346489
open Equiv SimpleGraph
open scoped Classical
noncomputable section
abbrev Graph (n : ℕ) := SimpleGraph (Fin n)
variable {n : ℕ}

def L (G : Graph n) := G.lapMatrix ℚ
def key (G : Graph n) (i : Fin (n+1)) :=
  (Matrix.scalar (Fin n) (i.val : ℚ) - L G).det
def fixedCount (G : Graph n) (s : Perm (Fin n)) : ℕ :=
  Nat.card {H : Graph n // H.comap s.symm = H ∧ key H = key G}

abbrev Family (G : Graph n) := {H : Graph n // (L H).charpoly = (L G).charpoly}
def same (G : Graph n) : Setoid (Family G) where
  r A B := Nonempty (A.val ≃g B.val)
  iseqv := ⟨fun _ => ⟨Iso.refl⟩, fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

def graph6 (e : List (Fin 6 × Fin 6)) : Graph 6 :=
  SimpleGraph.fromRel fun i j => (i,j) ∈ e
def A := graph6 [(0,5),(1,3),(1,4),(2,3),(2,4),(3,5),(4,5)]
def B := graph6 [(0,1),(0,2),(0,3),(0,4),(1,2),(3,5),(4,5)]

def Claim : Prop :=
  (∀ (n : ℕ) (G : Graph n),
    (∀ H : Graph n, key H = key G ↔ (L H).charpoly = (L G).charpoly) ∧
    Nat.card (Family G) = fixedCount G 1 ∧
    Nat.card (Quotient (same G)) * n.factorial = ∑ s : Perm (Fin n), fixedCount G s) ∧
  (L A).charpoly = (L B).charpoly ∧ ¬ Nonempty (A ≃g B)
end

theorem main : Claim := by
  sorry
end OMA.S_mo_346489
