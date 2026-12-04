import OMAStatements.S_mo_181767
import Mathlib

set_option maxRecDepth 100000 in
theorem OMA.aux_adj : ∀ v w : Fin 4 → ZMod 2, OMA.S_mo_181767.cayley.Adj v w →
    (Finset.univ.filter fun u =>
      OMA.S_mo_181767.cayley.Adj v u ∧ OMA.S_mo_181767.cayley.Adj w u).card = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.aux_nadj : ∀ v w : Fin 4 → ZMod 2, v ≠ w → ¬ OMA.S_mo_181767.cayley.Adj v w →
    (Finset.univ.filter fun u =>
      OMA.S_mo_181767.cayley.Adj v u ∧ OMA.S_mo_181767.cayley.Adj w u).card = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.aux_deg : ∀ v : Fin 4 → ZMod 2,
    (Finset.univ.filter fun u => OMA.S_mo_181767.cayley.Adj v u).card = 5 := by
  decide +kernel

theorem OMA.aux_common (v w : Fin 4 → ZMod 2) :
    Fintype.card (OMA.S_mo_181767.cayley.commonNeighbors v w) =
      (Finset.univ.filter fun u =>
        OMA.S_mo_181767.cayley.Adj v u ∧ OMA.S_mo_181767.cayley.Adj w u).card := by
  rw [← Set.toFinset_card]
  congr 1
  ext u
  simp [SimpleGraph.mem_commonNeighbors]

theorem OMA.solution : type_of% @OMA.S_mo_181767.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    exact OMA.aux_deg v
  · intro v w h
    rw [OMA.aux_common]
    exact OMA.aux_adj v w h
  · intro v w hvw h
    rw [OMA.aux_common]
    exact OMA.aux_nadj v w hvw h
