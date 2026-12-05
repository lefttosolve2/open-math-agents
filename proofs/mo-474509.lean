import OMAStatements.S_mo_474509
open OMA.S_mo_474509
namespace OMAAux_S_mo_474509

theorem main_aux : ∀ (α β : Type) (f : α → β) (g : β → α), Function.Injective f → Function.Injective g →
    ∃ h : α → β, Function.Bijective h  := by
  intro α β f g hf hg
  exact Function.Embedding.schroeder_bernstein hf hg
end OMAAux_S_mo_474509

theorem OMA.solution : type_of% @OMA.S_mo_474509.main := by exact @OMAAux_S_mo_474509.main_aux
