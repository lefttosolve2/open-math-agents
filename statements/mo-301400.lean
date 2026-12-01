import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Improving the isometric Ramsey bound for the directed four-vertex path

Taras Banakh asks whether the upper bound 30 can be improved. An orientation
chooses exactly one direction of each edge. As in the source, a directed walk
of three edges whose endpoints are at undirected distance three is an isometric
copy of the four-vertex directed path.

Source: https://mathoverflow.net/questions/301400
Credit: @tlliuca, with OpenAI Codex (gpt-6.2-astra).
-/

namespace OMA.S_mo_301400

/-- `D` consists of oriented edges of `G`, with one direction for each edge. -/
def IsOrientation {V : Type*} (G : SimpleGraph V) (D : V → V → Prop) : Prop :=
  (∀ u v, D u v → G.Adj u v) ∧
    ∀ u v, G.Adj u v → (D u v ↔ ¬ D v u)

/-- A graph on fewer than 30 vertices forces an isometric directed path of length three
in every orientation. This is the upper-bound question posed explicitly by Banakh. -/
theorem main : ∃ n : ℕ, n < 30 ∧ ∃ G : SimpleGraph (Fin n),
    ∀ D : Fin n → Fin n → Prop, IsOrientation G D →
      ∃ a b c d : Fin n, D a b ∧ D b c ∧ D c d ∧ G.dist a d = 3 := by
  sorry

end OMA.S_mo_301400
