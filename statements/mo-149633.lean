import Mathlib

/-!
https://mathoverflow.net/questions/149633

A labelled irreducible zero-one matrix of known positive size is hidden. Can a
bounded number of exact queries of the topological pressure of locally constant
potentials identify it? A single query suffices. A matrix is encoded by its
finite set of directed edges, and irreducibility by reachability between vertices.
A positive locally constant weight is the exponential of a real locally constant
potential. Pressure is computed by the usual cylinder partition function: for
each word take the supremum of the products of weights along paths with that
prefix, sum over the words, take exponential growth and then take the logarithm.
Empty cylinders have weight zero, so an empty shift has pressure minus infinity.
The question has comments proposing one query but no posted answer on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_149633

open Filter
open scoped NNReal ENNReal

abbrev Graph (n : ℕ) := Finset (Fin n × Fin n)
abbrev Seq (n : ℕ) := ℕ → Fin n

def irreducible {n : ℕ} (A : Graph n) : Prop := ∀ a b : Fin n,
  ∃ (p : ℕ) (x : Seq n), x 0 = a ∧ x p = b ∧ ∀ i < p, (x i,x (i+1)) ∈ A

def admissible {n : ℕ} (A : Graph n) (x : Seq n) : Prop := ∀ i, (x i,x (i+1)) ∈ A

def localWeight {n : ℕ} (w : Seq n → ℝ≥0) : Prop :=
  (∀ x, 0 < w x) ∧ ∃ k : ℕ, ∀ x y, (∀ i < k, x i = y i) → w x = w y

noncomputable def partitionSum {n : ℕ} (A : Graph n) (w : Seq n → ℝ≥0) (m : ℕ) : ℝ≥0∞ :=
  ∑ v : Fin m → Fin n, ⨆ x : Seq n, ⨆ (_ : admissible A x ∧ ∀ i : Fin m, x i.val = v i),
    ∏ j ∈ Finset.range m, (w (fun t => x (j+t)) : ℝ≥0∞)

noncomputable def pressure {n : ℕ} (A : Graph n) (w : Seq n → ℝ≥0) : EReal :=
  ENNReal.log (limsup (fun m : ℕ => (partitionSum A w (m+1)) ^ (((m+1:ℕ):ℝ)⁻¹)) atTop)

theorem main : ∀ n : ℕ, 0 < n → ∃ w : Seq n → ℝ≥0, localWeight w ∧
    ∀ A B : Graph n, irreducible A → irreducible B → pressure A w = pressure B w → A = B := by sorry

end OMA.S_mo_149633
