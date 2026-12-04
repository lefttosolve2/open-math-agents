import OMAStatements.S_mo_472149
import Mathlib

/-! A cycle through v would give v two different neighbours (the second vertex and the next-to-last vertex of the
cycle), but in a perfect matching v has only one; π(M) is isomorphic to M. -/

theorem OMA.solution : type_of% @OMA.S_mo_472149.main := by
  intro n M hM π
  have hacyc : M.IsAcyclic := by
    intro v c hc
    have h1 := c.adj_snd hc.not_nil
    have h2 := (c.adj_penultimate hc.not_nil).symm
    obtain ⟨w, -, hw⟩ := hM v
    exact hc.snd_ne_penultimate ((hw _ h1).trans (hw _ h2).symm)
  exact (SimpleGraph.Iso.map π M).isAcyclic_iff.mp hacyc
