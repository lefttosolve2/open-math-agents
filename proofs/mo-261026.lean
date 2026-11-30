import OMAStatements.S_mo_261026

/-!
The empty graph on `Fin 0` is vacuously cubic, it is not Hamiltonian (there is no vertex to start a
cycle at, and the number of vertices is not `1`), and both colour classes of its only colouring are
empty, so it is not imbalanced.
-/

open OMA.S_mo_261026 in
theorem OMA.solution : type_of% @OMA.S_mo_261026.main := by
  intro h
  have h0 := h 0 ⊥ (fun v => v.elim0) (fun hH => by
    obtain ⟨a, _⟩ := hH (by simp)
    exact a.elim0)
  obtain ⟨c, _, hc⟩ := h0
  exact hc (by simp)
