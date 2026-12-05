import OMAStatements.S_mo_238476
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_238476.main := by
  refine ⟨?_, ⟨fun _ => 1, one_ne_zero⟩⟩
  intro p hp
  have hclosed : IsClosed {p : OMA.S_mo_238476.V × OMA.S_mo_238476.V × OMA.S_mo_238476.V |
      p.2.2 2 = 0} := by
    apply isClosed_eq
    · fun_prop
    · exact continuous_const
  have hsub : OMA.S_mo_238476.incidence ⊆
      {p : OMA.S_mo_238476.V × OMA.S_mo_238476.V × OMA.S_mo_238476.V | p.2.2 2 = 0} := by
    rintro ⟨a, b, c⟩ ⟨ha, hb, hc⟩
    simp only [Set.mem_setOf_eq] at ha hb hc ⊢
    rw [Submodule.mem_span_pair] at hc
    obtain ⟨x, y, rfl⟩ := hc
    simp [ha, hb]
  exact (closure_minimal hsub hclosed) hp
