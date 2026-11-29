import Mathlib

/-!
# Regularity and v-numbers of connected chordal graphs

Source: https://arxiv.org/abs/2603.04876, Conjecture 5.5. For chordal
graphs the regularity of the edge-ideal quotient equals the induced
matching number. The v-number uses the characterization in Definition 2.4.
-/

namespace OMA.S_arxiv_2603_04876

def Chordal {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ vertices : Fin k ↪ Fin n,
    ¬ ∀ i j, G.Adj (vertices i) (vertices j) ↔ finRotate k i = j ∨ finRotate k j = i

def inducedMatchingSizes {n : ℕ} (G : SimpleGraph (Fin n)) : Set ℕ :=
  {k | ∃ vertices : Fin k × Bool ↪ Fin n,
    ∀ i j : Fin k × Bool, G.Adj (vertices i) (vertices j) ↔ i.1 = j.1 ∧ i.2 ≠ j.2}

def MinimalCover {n : ℕ} (G : SimpleGraph (Fin n)) (cover : Set (Fin n)) : Prop :=
  (∀ u v, G.Adj u v → u ∈ cover ∨ v ∈ cover) ∧
    ∀ u ∈ cover, ∃ v, G.Adj u v ∧ v ∉ cover

def vWitnessSizes {n : ℕ} (G : SimpleGraph (Fin n)) : Set ℕ :=
  {k | ∃ A : Finset (Fin n), A.card = k ∧
    (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) ∧
    MinimalCover G {x | ∃ y ∈ A, G.Adj x y}}

theorem main :
    ∀ n r v : ℕ, 3 ≤ n →
      ((∃ G : SimpleGraph (Fin n), G.Connected ∧ Chordal G ∧
          IsGreatest (inducedMatchingSizes G) r ∧ IsLeast (vWitnessSizes G) v) ↔
        1 ≤ r ∧ 2 * r < n ∧ 1 ≤ v ∧
          v + (r + (n - 2 * r) - 1) / (n - 2 * r) ≤ r + 1) := by
  sorry

end OMA.S_arxiv_2603_04876
