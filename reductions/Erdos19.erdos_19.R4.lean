import FormalConjectures.ErdosProblems.«19»
import Mathlib

/-!
# Shared-vertex core reduction for Erdős Problem 19 (Erdős–Faber–Lovász Conjecture)

Reduces the Erdős–Faber–Lovász conjecture (`∀ (V : Type) n (C : EFLConfig V n), C.graph.chromaticNumber = n`)
to `n`-colorability of the induced subgraph on the shared vertices `C.sharedSet` (for `n ≥ 4`),
together with the quadratic shared-vertex cap `C.sharedSet.card ≤ n.choose 2`:
- `H1`: Shared-vertex core extension and quadratic shared-vertex bound — for every
  `EFLConfig V n`, (i) `C.sharedSet.card ≤ n.choose 2` (since each shared vertex lies
  in some unordered pair of distinct cliques, and distinct cliques share at most one
  vertex), and (ii) any proper `n`-coloring of `C.graph.induce C.sharedSet` extends
  greedily to a proper `n`-coloring of all of `C.graph` by bijectively coloring the
  private vertices of each clique `C.A i` with the unused colors in `Fin n`. (Provable.)
- `H2`: Open shared-vertex core `n`-colorability for `n ≥ 4`.

Inside `main`, degrees `n ≤ 3` are resolved by `Erdos19.erdos_19.variants.le_three`,
and for `n ≥ 4`, `H1` and `H2` give `C.graph.Colorable n`, matching `C.le_chromaticNumber`.
-/

namespace OMA.R_Erdos19_erdos_19_R4

open SimpleGraph Erdos19
open scoped Classical

/-- Shared-vertex quadratic cap `|sharedSet| ≤ n.choose 2` and greedy private-vertex
extension from `C.graph.induce C.sharedSet` to `C.graph` (provable). -/
def H1 : Prop :=
  ∀ (V : Type) (n : ℕ) (C : EFLConfig V n),
    C.sharedSet.card ≤ n.choose 2 ∧
    ((C.graph.induce (C.sharedSet : Set V)).Colorable n → C.graph.Colorable n)

/-- Open shared-vertex core: every `EFLConfig V n` with `4 ≤ n` and `|sharedSet| ≤ n.choose 2`
admits a proper `n`-coloring on `C.sharedSet`. -/
def H2 : Prop :=
  ∀ (V : Type) (n : ℕ) (C : EFLConfig V n), 4 ≤ n →
    C.sharedSet.card ≤ n.choose 2 →
    (C.graph.induce (C.sharedSet : Set V)).Colorable n

theorem main : H1 → H2 → type_of% @Erdos19.erdos_19 := by
  intro h1 h2 V n C
  by_cases hn : n ≤ 3
  · exact Erdos19.erdos_19.variants.le_three C hn
  · have hn4 : 4 ≤ n := by omega
    obtain ⟨hcap, hext⟩ := h1 V n C
    have hcol : C.graph.Colorable n := hext (h2 V n C hn4 hcap)
    exact le_antisymm hcol.chromaticNumber_le C.le_chromaticNumber

end OMA.R_Erdos19_erdos_19_R4
