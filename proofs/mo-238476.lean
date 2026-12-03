import OMAStatements.S_mo_238476
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_238476.main := by
  refine ⟨?_, ⟨![0, 0, 1], by simp⟩⟩
  have hc : IsClosed {p : OMA.S_mo_238476.V × OMA.S_mo_238476.V × OMA.S_mo_238476.V |
      p.2.2 2 = 0} :=
    isClosed_eq ((continuous_apply 2).comp (continuous_snd.comp continuous_snd))
      continuous_const
  have hsub : OMA.S_mo_238476.incidence ⊆ {p : OMA.S_mo_238476.V × OMA.S_mo_238476.V ×
      OMA.S_mo_238476.V | p.2.2 2 = 0} := by
    rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hz
    simp only at hx hy hab
    show z 2 = 0
    rw [← hab]
    simp [hx, hy]
  intro p hp
  exact (closure_minimal hsub hc) hp
