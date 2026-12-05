import OMAStatements.S_mo_397320
open OMA.S_mo_397320
namespace OMAAux_S_mo_397320

theorem main_aux : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet], G.IsTree →
    G.edgeFinset.card + 1 = Fintype.card V  := by
  intro V _ G _ hG
  exact hG.card_edgeFinset
end OMAAux_S_mo_397320

theorem OMA.solution : type_of% @OMA.S_mo_397320.main := by exact @OMAAux_S_mo_397320.main_aux
