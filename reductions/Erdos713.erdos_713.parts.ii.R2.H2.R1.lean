import OMAReductions.R_Erdos713_erdos_713_parts_ii_R2
import Mathlib

/-!
# Minimum-Order (`4 ≤ r`), Edge-Density (`r ≤ |E|`), & Deletion-Window Reduction (`Erdos713.parts.ii.R2.H2.R1`)

We deepen `OMA.R_Erdos713_erdos_713_parts_ii_R2.H2` (the minimal bipartite minimum-degree-`≥ 2`
core of Erdős Problem 713 Part II on rationality of Turán exponents `α ∈ (1, 2)`) by proving
that any non-trivial minimal bipartite graph `F : SimpleGraph (Fin r)` with `∀ v, 2 ≤ F.degree v`
and `¬ ex(n, F) =o(n^α)` must satisfy `4 ≤ r`, `r ≤ F.edgeFinset.card`, and `4 ≤ F.edgeFinset.card`:

1. **Non-Emptiness, `4 ≤ r`, & Handshaking Edge Lower Bound (`H1`)**:
   - If `r = 0`, every graph contains `F` via the empty embedding, so `extremalNumber n F = 0`,
     which is `=o[atTop] (n ^ α)`, contradicting `¬ ex(n, F) =o(n ^ α)`;
   - With `r ≥ 1`, bipartiteness and `∀ v, 2 ≤ F.degree v` force `4` distinct vertices
     `{v₀, u, w, z}`, giving `4 ≤ r`, and handshaking yields `r ≤ F.edgeFinset.card` and
     `4 ≤ F.edgeFinset.card`.
2. **Restricted `4 ≤ r`, `r ≤ |E(F)|` Rationality Core (`H2`)**: restricts the rationality
   conjecture to bipartite graphs on `Fin r` with `4 ≤ r`, `r ≤ F.edgeFinset.card`, and the
   explicit self-deletion lower bound `2 - (r - 2) / (|E(F)| - 1) < α`.
-/

namespace OMA.R_Erdos713_erdos_713_parts_ii_R2_H2_R1

open Filter Asymptotics SimpleGraph
open scoped Classical

/-- Non-emptiness, `4 ≤ r`, `r ≤ |E(F)|`, and `4 ≤ |E(F)|` for any bipartite `F : SimpleGraph (Fin r)`
with minimum degree `≥ 2` and `¬ ex(n, F) =o(n ^ α)`. -/
def H1 : Prop :=
  ∀ (r : ℕ) (F : SimpleGraph (Fin r)), F.IsBipartite → (∀ v, 2 ≤ F.degree v) →
    ∀ α : ℝ, α ∈ Set.Ioo 1 2 →
      ¬ (fun n : ℕ => (extremalNumber n F : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      4 ≤ r ∧ r ≤ F.edgeFinset.card ∧ 4 ≤ F.edgeFinset.card

/-- Rationality core restricted to `4 ≤ r`, `r ≤ |E(F)|`, equipped with the self-deletion bound
`2 - (r - 2) / (|E(F)| - 1) < α`. -/
def H2 : Prop :=
  ∀ (r : ℕ) (F : SimpleGraph (Fin r)), 4 ≤ r → r ≤ F.edgeFinset.card → 4 ≤ F.edgeFinset.card →
    F.IsBipartite → (∀ v, 2 ≤ F.degree v) →
    ∀ α : ℝ, α ∈ Set.Ioo 1 2 →
      (2 : ℝ) - ((r - 2 : ℕ) : ℝ) / ((F.edgeFinset.card - 1 : ℕ) : ℝ) < α →
      (fun n : ℕ => (extremalNumber n F : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      ¬ (fun n : ℕ => (extremalNumber n F : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α) →
      (∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F →
        s + J.edgeFinset.card < r + F.edgeFinset.card →
        (fun n : ℕ => (extremalNumber n J : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ α)) →
      (∀ (s : ℕ) (J : SimpleGraph (Fin s)), J ⊑ F → 2 ≤ J.edgeFinset.card →
        (2 : ℝ) - ((s - 2 : ℕ) : ℝ) / ((J.edgeFinset.card - 1 : ℕ) : ℝ) < α) →
      α ∈ Set.range ((↑) : ℚ → ℝ)

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_ii_R2.H2 := by
  intro h1 h2 r F hbip hdeg α hα hO hno hmin hdel
  obtain ⟨hr4, hre, he4⟩ := h1 r F hbip hdeg α hα hno
  have hself : (2 : ℝ) - ((r - 2 : ℕ) : ℝ) / ((F.edgeFinset.card - 1 : ℕ) : ℝ) < α :=
    hdel r F ⟨SimpleGraph.Copy.id F⟩ (by omega)
  exact h2 r F hr4 hre he4 hbip hdeg α hα hself hO hno hmin hdel

end OMA.R_Erdos713_erdos_713_parts_ii_R2_H2_R1
