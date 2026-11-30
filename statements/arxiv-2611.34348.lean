import Mathlib

/-!
# Extending a request precoloring on a degenerate graph

Source: https://arxiv.org/abs/2611.34348, Lemma 4.
Authors: Rajat Adak, L. Sunil Chandran, Shiwali Gupta, Tomáš Kaiser,
Subrahmanyam Kalyanasundaram, Rogers Mathew, Saraswati Girish Nanoti,
Suraj Kumar Sahoo, Umesh Shankar, and Joel M. Thomas.

Fix a degeneracy order of the vertices and a total order of the palette.
A requested color is good if it comes first in the requester's set of
competing colors. The request precoloring of any independent set of good
vertices extends to a proper coloring from lists of size `d + 2`.
-/

namespace OMA.S_arxiv_2611_34348

def earlierNeighbors {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun u => u < v ∧ G.Adj v u

def IsGood {n : ℕ} {C : Type} [LinearOrder C] (G : SimpleGraph (Fin n))
    (L : Fin n → Finset C) (r : Fin n → C) (v : Fin n) : Prop :=
  ∀ u, u < v → G.Adj v u → r v ∈ L u → ∀ c ∈ L u, r v ≤ c

theorem main :
    ∀ {n : ℕ} {C : Type} [LinearOrder C] (d : ℕ) (G : SimpleGraph (Fin n))
      [DecidableRel G.Adj] (L : Fin n → Finset C) (r : Fin n → C)
      (I : Finset (Fin n)),
    (∀ v, (earlierNeighbors G v).card ≤ d) →
    (∀ v, (L v).card = d + 2) →
    (∀ v ∈ I, r v ∈ L v ∧ IsGood G L r v) →
    (∀ v ∈ I, ∀ w ∈ I, ¬ G.Adj v w) →
    ∃ f : Fin n → C, (∀ v, f v ∈ L v) ∧
      (∀ v w, G.Adj v w → f v ≠ f w) ∧ (∀ v ∈ I, f v = r v) := by
  sorry

end OMA.S_arxiv_2611_34348