import Mathlib

/-!
# Successive minimum spanning trees: gamma_k = 2k - 1 + o(1)

Source: https://arxiv.org/abs/1906.01533
-- Credit: @max-otc

In the complete graph `K_n` with i.i.d. `U(0,1)` edge weights, let `T_1` be the MST and let `T_k`
be the MST after deleting the edges of all previous trees `T_i`, `i < k`. The paper shows that
each `w(T_k)` converges in probability (as `n → ∞`) to a constant `γ_k`, and conjectures
that `γ_k = 2k - 1 + o(1)` (as `k → ∞`).

Conventions: edges of `K_n` are the non-diagonal elements of `Sym2 (Fin n)`. A minimum spanning
tree of a remaining graph is a minimum-weight spanning forest (a spanning tree whenever the
remaining graph is connected; the choice among ties is made by `Classical.epsilon`, and ties
have probability zero). `main` says: for any `γ : ℕ → ℝ` such that for every `k ≥ 1`,
`w(T_k)` converges in probability to `γ k` as `n → ∞`, we have `γ k - (2k - 1) → 0`
as `k → ∞`.
-/

namespace OMA.S_arxiv_1906_01533

open Filter Topology MeasureTheory

/-- Edges of the complete graph `K_n`. -/
abbrev Edge (n : ℕ) : Type := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- `S` is a spanning forest of the graph with edge set `R`: a subset of `R`, acyclic,
preserving reachability. -/
def IsSpanningForestOf {n : ℕ} (R S : Set (Edge n)) : Prop :=
  S ⊆ R ∧
  (SimpleGraph.fromEdgeSet (Subtype.val '' S)).IsAcyclic ∧
  ∀ u v : Fin n, (SimpleGraph.fromEdgeSet (Subtype.val '' R)).Reachable u v →
    (SimpleGraph.fromEdgeSet (Subtype.val '' S)).Reachable u v

/-- `S` is a minimum-weight spanning forest (minimum spanning tree if connected) of `R`. -/
def IsMST {n : ℕ} (w : Edge n → ℝ) (R S : Set (Edge n)) : Prop :=
  IsSpanningForestOf R S ∧
  ∀ S' : Set (Edge n), IsSpanningForestOf R S' → ∑ᶠ e ∈ S, w e ≤ ∑ᶠ e ∈ S', w e

/-- The edges remaining after deleting the first `j` successive MSTs. -/
noncomputable def remaining {n : ℕ} (w : Edge n → ℝ) : ℕ → Set (Edge n)
  | 0 => Set.univ
  | j + 1 => remaining w j \ Classical.epsilon (fun S => IsMST w (remaining w j) S)

/-- The `(j+1)`-th successive MST (so `tree w 0 = T_1`). -/
noncomputable def tree {n : ℕ} (w : Edge n → ℝ) (j : ℕ) : Set (Edge n) :=
  Classical.epsilon (fun S => IsMST w (remaining w j) S)

/-- The weight `w(T_k)` of the `k`-th successive MST (`k ≥ 1`). -/
noncomputable def treeWeight {n : ℕ} (w : Edge n → ℝ) (k : ℕ) : ℝ :=
  ∑ᶠ e ∈ tree w (k - 1), w e

/-- The law of i.i.d. `U(0,1)` edge weights on `K_n`. -/
noncomputable def μ (n : ℕ) : Measure (Edge n → ℝ) :=
  Measure.pi (fun _ : Edge n => (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))

theorem main :
    ∀ γ : ℕ → ℝ,
      (∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n : ℕ => μ n {w : Edge n → ℝ | ε ≤ |treeWeight w k - γ k|})
          atTop (𝓝 0)) →
      Tendsto (fun k : ℕ => γ k - (2 * (k : ℝ) - 1)) atTop (𝓝 0) := by
  sorry

end OMA.S_arxiv_1906_01533
