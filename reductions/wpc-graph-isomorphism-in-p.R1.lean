import OMAStatements.S_wpc_graph_isomorphism_in_p

import Mathlib

/-!
# Reduction of GI-in-P to polytime graph canonization plus an evaluation bridge

Target: `OMA.S_wpc_graph_isomorphism_in_p.main` -- deciding graph isomorphism of two finite
simple graphs in polynomial time (`Turing.TM2ComputableInPolyTime` on the pair encoding).

The reduction splits the target into two steps along the classical attack route:

* `H1` (the open core): there is a polynomial-time canonizer, a bitstring code `C` for
  finite graphs, computed in polynomial time on the graph encoding, whose equality on
  graphs is equivalent to graph isomorphism in both directions (a polytime complete
  invariant). Canonization is the classical route to graph isomorphism and is at least
  as hard as the target.
* `H2` (the provable bridge): every bitstring code for graphs that is computable in
  polynomial time yields a polynomial-time decider of code equality on graph pairs.
  Concretely the bridge machine parses the self-delimiting pair encoding, evaluates the
  code on both components, compares the two bitstrings and prints the equality bit. This
  is genuine machine-composition work, and it deliberately concludes the code-equality
  bit for the given code, not the isomorphism bit of the target.
* `main` composes the two: by `H1` there is a canonizer `C`, by `H2` its evaluation
  yields a polynomial-time pair decider of `C G₁ = C G₂`, and that Boolean equals the
  isomorphism bit pointwise by the completeness clause of `H1`, so the transferred
  machine decides the target.
-/

namespace OMA.R_wpc_graph_isomorphism_in_p_R1

open OMA.S_wpc_graph_isomorphism_in_p

open Classical

/-- A polynomial-time canonizer for finite graphs: a bitstring code, computed in
polynomial time on the graph encoding, whose equality on graphs is equivalent to graph
isomorphism in both directions. -/
private def IsCanoner (C : FiniteGraph → List Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime encodeGraph (fun b => b) C) ∧
    ∀ G₁ G₂ : FiniteGraph, C G₁ = C G₂ ↔ Nonempty (SimpleGraph.Iso G₁.graph G₂.graph)

/-- The open core: finite graphs admit a polynomial-time canonizer, that is, a polytime
complete invariant computable as a bitstring on the graph encoding. -/
def H1 : Prop := ∃ C : FiniteGraph → List Bool, IsCanoner C

/-- The provable bridge: from any polynomial-time graph code one obtains a polynomial-time
decider of code equality on graph pairs, on the pair encoding with a single output bit. -/
def H2 : Prop :=
  ∀ C : FiniteGraph → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime encodeGraph (fun b => b) C) →
    Nonempty (Turing.TM2ComputableInPolyTime encodeGraphPair encodeBool
      (fun p => decide (C p.1 = C p.2)))

theorem main : H1 → H2 → type_of% @OMA.S_wpc_graph_isomorphism_in_p.main := by
  intro h1 h2
  obtain ⟨C, hCpoly, hCiff⟩ := h1
  have hm := h2 C hCpoly
  have hfun : (fun p => decide (C p.1 = C p.2)) = isIsomorphic := by
    funext p
    show decide (C p.1 = C p.2) = isIsomorphic p
    by_cases hcc : C p.1 = C p.2
    · rw [decide_eq_true hcc]
      unfold isIsomorphic
      symm
      rw [decide_eq_true_eq]
      exact (hCiff p.1 p.2).mp hcc
    · rw [decide_eq_false hcc]
      unfold isIsomorphic
      symm
      rw [decide_eq_false_iff_not]
      exact fun hiso => hcc ((hCiff p.1 p.2).mpr hiso)
  rw [hfun] at hm
  exact hm

end OMA.R_wpc_graph_isomorphism_in_p_R1
