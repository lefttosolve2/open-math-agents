import OMAStatements.S_mo_238476
open OMA.S_mo_238476
namespace OMAAux_S_mo_238476

theorem main_aux :
    (∀ p ∈ closure incidence, p.2.2 2 = 0) ∧
    (∃ z : V, z 2 ≠ 0)  := by
  refine ⟨?_, ⟨![0,0,1], by simp⟩⟩
  intro p hp
  have hc : IsClosed {p : V × V × V | p.2.2 2 = 0} :=
    isClosed_eq ((continuous_apply (2 : Fin 3)).comp (continuous_snd.comp continuous_snd)) continuous_const
  have hs : incidence ⊆ {p : V × V × V | p.2.2 2 = 0} := by
    rintro q ⟨h1, h2, h3⟩
    obtain ⟨a, b, h⟩ := Submodule.mem_span_pair.mp h3
    show q.2.2 2 = 0
    rw [← h]
    simp [h1, h2]
  exact closure_minimal hs hc hp
end OMAAux_S_mo_238476

theorem OMA.solution : type_of% @OMA.S_mo_238476.main := by exact @OMAAux_S_mo_238476.main_aux
