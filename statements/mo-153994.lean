import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-!
# An effective coefficient criterion for reflexive graphs
Source: https://mathoverflow.net/questions/153994

For a finite simple graph, form det((x+2)I-A) and discard zero coefficients.
There is exactly one adjacency eigenvalue above two, counted with multiplicity,
precisely when the coefficient signs change once. All coefficients in this
test are integers since the adjacency matrix has entries zero and one.
-/
namespace OMA.S_mo_153994
open Polynomial

theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    let p := (G.adjMatrix ℝ).charpoly
    p.roots.countP (fun x => 2 < x) = 1 ↔
      (p.comp (X + C 2)).signVariations = 1 := by
  sorry
end OMA.S_mo_153994
