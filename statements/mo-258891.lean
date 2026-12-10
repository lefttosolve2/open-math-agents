import Mathlib

/-!
# Spectrum of induced subgraphs of the Paley graph

Source: https://mathoverflow.net/questions/258891
Credit: @Rekkonnect

The source fixes a prime power `q ≡ 1 (mod 4)`, forms the Paley graph `G_q` on the finite field
`F_q` (an edge when a difference is a nonzero square), keeps each vertex independently with
probability `p`, and asks whether the second largest eigenvalue of the resulting induced
subgraph is `O(√(p q))` for large `q`.

The file defines every object explicitly:

* `paleyGraph F` is the (symmetric closure of the) Paley relation on a finite field.  For
  `q ≡ 1 (mod 4)`, `-1` is a square, so the symmetric closure is exactly the source's relation
  "`a - b` is a nonzero square".  The theorem below is stated only for `q ≡ 1 (mod 4)`.
* `adjacencyMatrix H` is the `0/1` adjacency matrix over `ℝ`, and `secondEigenvalue` is the
  second largest eigenvalue from Mathlib's Hermitian spectral theorem (`eigenvalues0`, which is
  antitone, so index `1` is the second largest).  For a vertex set of size at most one it is `0`.
* `randomSubsetProb p E` is the Bernoulli vertex-retention probability of the event `E`,
  written as the finite sum over all vertex subsets `S` of
  `p ^ #S * (1 - p) ^ (q - #S)`.

The conjecture is stated as: for every fixed `0 < p < 1` there is `C > 0` such that, for every
`ε > 0`, all finite fields of sufficiently large cardinality `q ≡ 1 (mod 4)` satisfy
`Pr[λ₂(G̃_q) ≤ C √(p q)] ≥ 1 - ε`.  This is the source's `O(√(p q))` scaling in the standard
"with probability tending to one" form.
-/

namespace OMA.S_mo_258891

open Matrix

universe u

/-- The Paley graph on a field: two distinct vertices are adjacent when their difference is a
nonzero square, symmetrically closed.  Under `q ≡ 1 (mod 4)` this agrees with the usual Paley
relation because `-1` is then a square. -/
def paleyGraph (F : Type u) [Field F] : SimpleGraph F where
  Adj a b :=
    a ≠ b ∧
      ((∃ x : F, x ≠ 0 ∧ x ^ 2 = a - b) ∨ ∃ x : F, x ≠ 0 ∧ x ^ 2 = b - a)
  symm := ⟨by
    intro a b h
    exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro a h
    exact h.1 rfl⟩

/-- The `0/1` adjacency matrix of a finite simple graph, over `ℝ`. -/
noncomputable def adjacencyMatrix {V : Type*} (H : SimpleGraph V) : Matrix V V ℝ := by
  classical
  exact fun v w => if H.Adj v w then 1 else 0

/-- The second largest eigenvalue of a Hermitian matrix.  `eigenvalues0` is antitone, so index
`1` is the second largest; for a matrix of size at most one we use `0`. -/
noncomputable def secondEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (hA : A.IsHermitian) : ℝ :=
  if h : 1 < Fintype.card V then Matrix.IsHermitian.eigenvalues₀ hA ⟨1, h⟩ else 0

/-- The second largest eigenvalue of the subgraph of the Paley graph induced by `S`. -/
noncomputable def inducedSecondEigenvalue (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (S : Finset F) : ℝ := by
  classical
  let V := {x : F // x ∈ (S : Set F)}
  let H : SimpleGraph V := (paleyGraph F).induce (S : Set F)
  let A : Matrix V V ℝ := adjacencyMatrix H
  have hA : A.IsHermitian := by
    ext v w
    simp only [A, adjacencyMatrix, Matrix.conjTranspose_apply, star_trivial]
    by_cases h : H.Adj v w
    · have h' : H.Adj w v := H.symm.symm v w h
      simp [h, h']
    · have h' : ¬ H.Adj w v := fun hw => h (H.symm.symm w v hw)
      simp [h, h']
  exact secondEigenvalue A hA

/-- Bernoulli vertex-retention probability of an event `E` on vertex subsets. -/
noncomputable def randomSubsetProb (F : Type u) [Fintype F] [DecidableEq F]
    (p : ℝ) (E : Set (Finset F)) : ℝ := by
  classical
  exact ∑ S : Finset F, if S ∈ E then p ^ S.card * (1 - p) ^ (Fintype.card F - S.card) else 0

/-- The source's `O(√(p q))` claim for the second eigenvalue of the random induced subgraph,
in the standard probability-tending-to-one form. -/
theorem main :
    ∀ p : ℝ, 0 < p → p < 1 →
      ∃ C : ℝ, 0 < C ∧
        ∀ ε : ℝ, 0 < ε →
          ∃ Q : ℕ,
            ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
              Q ≤ Fintype.card F →
                Fintype.card F % 4 = 1 →
                  1 - ε ≤
                    randomSubsetProb F p
                      {S : Finset F |
                        inducedSecondEigenvalue F S ≤
                          C * Real.sqrt (p * (Fintype.card F : ℝ))} := by
  sorry

end OMA.S_mo_258891
