import Mathlib

/-!
# Finding a maximal tableau for a sum of Jucys-Murphy Elements

Source: https://mathoverflow.net/questions/93164
Credit: @bufoproover

Let X in the complex group algebra of S_n be a sum of Jucys–Murphy
elements, each with coefficient zero or one, and let λ index any irreducible
representation of S_n. In the usual basis of standard Young tableaux of shape
λ, each tableau is an eigenvector for X. Given X and λ, is there a simple
combinatorial way to construct a tableau of maximal eigenvalue, preferably by
placing the labels in order from 1 to n or from n down to 1?

The shape is a finite Young diagram with n boxes. Rows increase downward and
columns rightward, both starting at zero. A standard tableau is an
order-preserving bijection from the boxes, ordered coordinatewise, to the
labels 1 through n. An index k in `Fin n` represents the label k + 1.
The set S of selected indices is any subset of 1 through n. The element J_j
is the sum of the transpositions (i, j) for 1 ≤ i < j, so J_1 is zero.
We take the content formula as given: the eigenvalue is the sum, over
j in S, of column minus row for the box labeled j. Any maximizing tableau
counts, including in a tie.

Here a combinatorial construction means a finite recurrence on subdiagrams,
without enumerating tableaux. Start with value zero on the empty diagram.
For each nonempty subdiagram μ, take the maximum over deletions of a single
box that leave a Young diagram, adding the content of the deleted box to the
predecessor value exactly when the size of μ belongs to S. Backtrack from
the full shape along maximizing deletions, labeling the deleted boxes from
n down to 1. No greedy rule or polynomial time bound is required.
-/

namespace OMA.S_mo_93164

abbrev Box (μ : YoungDiagram) := {b : ℕ × ℕ // b ∈ μ}

abbrev StandardTableau (μ : YoungDiagram) :=
  {t : Box μ ≃ Fin μ.card // Monotone (fun b => t b)}

def contribution (S : Finset ℕ) (j : ℕ) (b : ℕ × ℕ) : ℤ :=
  if j ∈ S then Int.ofNat b.2 - Int.ofNat b.1 else 0

def score {μ : YoungDiagram} (S : Finset ℕ) (T : StandardTableau μ) : ℤ :=
  Finset.univ.sum fun k : Fin μ.card =>
    contribution S (k.val + 1) (T.val.symm k).val

def Removes (μ ν : YoungDiagram) (b : ℕ × ℕ) : Prop :=
  b ∈ μ ∧ ν.cells = μ.cells.erase b

theorem main :
    ∀ (shape : YoungDiagram) (S : Finset ℕ), S ⊆ Finset.Icc 1 shape.card →
      ∃ F : YoungDiagram → ℤ,
        F ⊥ = 0 ∧
        (∀ μ : YoungDiagram, μ ≤ shape → μ ≠ ⊥ →
          IsGreatest
            {z : ℤ | ∃ (ν : YoungDiagram) (b : ℕ × ℕ),
              Removes μ ν b ∧ z = F ν + contribution S μ.card b}
            (F μ)) ∧
        ∃ (T : StandardTableau shape) (D : Fin (shape.card + 1) → YoungDiagram),
          D 0 = ⊥ ∧ D (Fin.last shape.card) = shape ∧
          (∀ k : Fin shape.card,
            let b := (T.val.symm k).val
            Removes (D k.succ) (D k.castSucc) b ∧
              F (D k.succ) = F (D k.castSucc) + contribution S (k.val + 1) b) ∧
          ∀ U : StandardTableau shape, score S U ≤ score S T := by
  sorry

end OMA.S_mo_93164
