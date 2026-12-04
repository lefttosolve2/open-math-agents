import OMAStatements.S_mo_245392
open OMA.S_mo_245392
namespace OMAAux_S_mo_245392

theorem main_aux : ¬ ∃ (G : Type → Type),
    ∀ (X Y : Type), Nonempty ((G X → Y) ≃ (X → Bool × Y))  := by
  rintro ⟨G, h⟩
  obtain ⟨e⟩ := h Unit Unit
  have h1 := e.symm.injective
    (Subsingleton.elim (e.symm (fun _ => (true, ()))) (e.symm (fun _ => (false, ()))))
  have h2 := congrFun h1 ()
  simp at h2
end OMAAux_S_mo_245392

theorem OMA.solution : type_of% @OMA.S_mo_245392.main := by exact @OMAAux_S_mo_245392.main_aux
