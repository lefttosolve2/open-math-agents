import FormalConjectures.ErdosProblems.«64»

/-!
Reduction of the Erdős–Gyárfás problem by girth.  A graph of minimum
degree at least three either contains a triangle, or contains a 4-cycle
(in which case the conclusion is immediate with k = 2), or is triangle-free
and 4-cycle-free (girth at least five).  The two hypotheses below isolate
the triangle case and the girth-at-least-five case; the 4-cycle case is
handled directly in `main`.
-/

namespace OMA.R_Erdos64_erdos_64_R7

open SimpleGraph

/-- The girth-at-least-five case: no triangle and no 4-cycle. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- The triangle case. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem solve_fin (h1 : H1) (h2 : H2) (n : ℕ) :
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      3 ≤ G.minDegree →
      ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  intro G dec minimum
  classical
  by_cases hasTri : ∃ a b c : Fin n, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
  · exact h2 (Fin n) G minimum hasTri
  · by_cases has4 : ∃ (v : Fin n) (c : G.Walk v v), c.IsCycle ∧ c.length = 4
    · rcases has4 with ⟨v, c, hc, hlen⟩
      exact ⟨2, v, c, by norm_num, hc, by simpa using hlen⟩
    · exact h1 (Fin n) G minimum hasTri has4

theorem main : H1 → H2 → type_of% @Erdos64.erdos_64 := by
  intro h1 h2 V G finite dec minimum
  classical
  let e := (Fintype.equivFin V).symm
  let H := G.comap e
  let i : H ≃g G := SimpleGraph.Iso.comap e G
  have minimumH : 3 ≤ H.minDegree := i.minDegree_eq ▸ minimum
  obtain ⟨k, v, c, hk, hc, hl⟩ := solve_fin h1 h2 _ H minimumH
  exact ⟨k, i v, c.map i.toHom, hk, hc.map i.injective, by simpa using hl⟩

end OMA.R_Erdos64_erdos_64_R7
