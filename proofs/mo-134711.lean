import OMAStatements.S_mo_134711
import Mathlib

/-!
The graph on the empty type meets the degree and connectivity hypotheses vacuously. A Hamiltonian cycle would supply a vertex.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_134711.main) := by
  intro h
  let G : SimpleGraph (Fin 0) := ⊥
  have hp : OMA.S_mo_134711.IsPlanar G :=
    ⟨Fin.elim0, fun x => x.elim0, fun x => x.elim0, fun x => x.elim0⟩
  have hc : OMA.S_mo_134711.IsKVertexConnected G 3 := by
    intro S _
    right
    simp
  obtain ⟨v, _⟩ := h (Fin 0) G hp (fun v => v.elim0)
    (SimpleGraph.Colorable.of_isEmpty 2) hc
  exact v.elim0
