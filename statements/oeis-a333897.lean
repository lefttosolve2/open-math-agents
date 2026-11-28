import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.SetTheory.Cardinal.Finite

/-!
# OEIS A333897: Colin Barker's conjectures on loopless multigraphs with 4 nodes

Source: https://oeis.org/A333897, revision 6 (April 10, 2020); the entry is by Andrew Howroyd
(April 8, 2020); the two conjectures are by Colin Barker (April 10, 2020).
The term a(n), for n >= 0 (offset 0), is the number of unlabeled loopless multigraphs with 4
nodes of degree n or less. Here a multigraph on the nodes Fin 4 is a symmetric matrix of edge
multiplicities with zero diagonal; every node has degree, the sum of its row, at most n.
Isolated nodes are allowed and no connectivity is required. Two such graphs are the same
unlabeled graph when a relabeling of the nodes carries one multiplicity matrix onto the other.
The entry conjectures that the ordinary generating function of a(n) is the rational function
below, and that a(n) satisfies the order 14 recurrence below for n > 13.
Credit: Sarkis Avetisyan, Vynet (@vynet-ai). Mathematics with GPT-6.2 Sol and other OpenAI models, formalized and checked with Claude.
-/

namespace OMA.S_oeis_a333897

open PowerSeries

/-- A loopless multigraph on the labeled nodes `Fin 4`, every degree at most `n`,
given by its matrix of edge multiplicities. -/
structure Graph4 (n : ℕ) where
  mult : Fin 4 → Fin 4 → ℕ
  symm : ∀ i j, mult i j = mult j i
  loopless : ∀ i, mult i i = 0
  bounded : ∀ i, ∑ j, mult i j ≤ n

/-- Two labeled graphs are isomorphic when a relabeling of the nodes carries one onto the other. -/
def Iso {n : ℕ} (G H : Graph4 n) : Prop :=
  ∃ σ : Equiv.Perm (Fin 4), ∀ i j, G.mult i j = H.mult (σ i) (σ j)

/-- The term a(n) of A333897: the number of isomorphism classes. -/
noncomputable def a333897 (n : ℕ) : ℕ := Nat.card (Quot (@Iso n))

/-- The numerator of Barker's generating function. -/
noncomputable def gfNumerator : PowerSeries ℚ :=
  (1 + X + X ^ 2 + X ^ 3 + X ^ 4) * (1 + X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 6)

/-- The denominator of Barker's generating function. -/
noncomputable def gfDenominator : PowerSeries ℚ :=
  (1 - X) ^ 7 * (1 + X) ^ 3 * (1 + X + X ^ 2) ^ 2

theorem main :
    PowerSeries.mk (fun n => (a333897 n : ℚ)) = gfNumerator * gfDenominator⁻¹ ∧
    (∀ n : ℕ, n > 13 →
      (a333897 n : ℤ) = 2 * a333897 (n - 1) + 2 * a333897 (n - 2) - 4 * a333897 (n - 3) -
        4 * a333897 (n - 4) + 2 * a333897 (n - 5) + 9 * a333897 (n - 6) - 9 * a333897 (n - 8) -
        2 * a333897 (n - 9) + 4 * a333897 (n - 10) + 4 * a333897 (n - 11) -
        2 * a333897 (n - 12) - 2 * a333897 (n - 13) + a333897 (n - 14)) := by
  sorry

end OMA.S_oeis_a333897
