import OMAReductions.R_WrittenOnTheWallII_GraphConjecture72_conjecture72_R1
import Mathlib

-- Proof of WrittenOnTheWallII.GraphConjecture72.conjecture72.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `WrittenOnTheWallII.GraphConjecture72.conjecture72.R1.H1`

1. Extracts an edge `{0, v}` from connectivity of `G` on `Fin n` ($n \ge 2$) and proves
   `(G.induce ({0, v} : Set (Fin n))).IsTree`, yielding `2 ≤ largestInducedTreeSize G`.
2. Applies `Int.ceil_le` to eliminate the ceiling against the integer `(largestInducedTreeSize G : ℝ)`.
-/

namespace OMA.P_WrittenOnTheWallII_GraphConjecture72_conjecture72_R1_H1

open SimpleGraph WrittenOnTheWallII.GraphConjecture72

theorem proof : OMA.R_WrittenOnTheWallII_GraphConjecture72_conjecture72_R1.H1 := by
  intro n hn G hconn
  letI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  refine ⟨?_, ?_⟩
  · have hreach : G.Reachable ⟨0, by omega⟩ ⟨1, by omega⟩ := hconn _ _
    obtain ⟨p⟩ := hreach
    cases p with
    | @cons _ v _ hadj _ =>
      have hne : (⟨0, by omega⟩ : Fin n) ≠ v := G.ne_of_adj hadj
      set s : Finset (Fin n) := {⟨0, by omega⟩, v}
      have hcard : s.card = 2 := Finset.card_pair hne
      have htree : (G.induce (s : Set (Fin n))).IsTree := by
        refine ⟨?_, ?_⟩
        · refine SimpleGraph.Connected.mk fun a b => ?_
          have ha : a.1 = ⟨0, by omega⟩ ∨ a.1 = v := by simpa [s] using a.2
          have hb : b.1 = ⟨0, by omega⟩ ∨ b.1 = v := by simpa [s] using b.2
          rcases ha with ha0 | hav <;> rcases hb with hb0 | hbv
          · have : a = b := Subtype.ext (ha0.trans hb0.symm)
            rw [this]
          · exact SimpleGraph.Adj.reachable (show G.Adj a.1 b.1 by rw [ha0, hbv]; exact hadj)
          · exact SimpleGraph.Adj.reachable (show G.Adj a.1 b.1 by rw [hav, hb0]; exact G.adj_symm hadj)
          · have : a = b := Subtype.ext (hav.trans hbv.symm)
            rw [this]
        · intro a c hc
          have hlen := hc.three_le_length
          have hnodup := hc.support_nodup
          have hcard_supp : c.support.tail.length ≤ Fintype.card s := by
            have hsub : c.support.tail.toFinset ⊆ Finset.univ := Finset.subset_univ _
            have h1 := Finset.card_le_card hsub
            rw [List.toFinset_card_of_nodup hnodup, Finset.card_univ] at h1
            exact h1
          have hcard_s : Fintype.card s = 2 := by rw [Fintype.card_coe, hcard]
          have hlen_eq : c.support.tail.length = c.length := by
            rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
          omega
      have hle := card_le_largestInducedTreeSize htree
      omega
  · set x : ℝ := averageEccentricity G +
      (((Finset.univ.image (fun v => indepNeighborsCard G v)).max' (by simp) : ℕ) : ℝ) / 3
    set k : ℕ := largestInducedTreeSize G
    constructor
    · intro h
      have h1 : ⌈x⌉ ≤ (k : ℤ) := by exact_mod_cast h
      have h2 := Int.ceil_le.mp h1
      simpa using h2
    · intro h
      have h1 : ⌈x⌉ ≤ (k : ℤ) := Int.ceil_le.mpr (by simpa using h)
      exact_mod_cast h1

end OMA.P_WrittenOnTheWallII_GraphConjecture72_conjecture72_R1_H1

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture72_conjecture72_R1.H1 :=
  OMA.P_WrittenOnTheWallII_GraphConjecture72_conjecture72_R1_H1.proof
