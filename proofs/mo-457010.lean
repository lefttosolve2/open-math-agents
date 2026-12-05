import OMAStatements.S_mo_457010
open OMA.S_mo_457010
namespace OMAAux_S_mo_457010

theorem main_aux : ∀ x : ZMod 5,
    (∑ k ∈ Finset.range 5, x^(k^2)) = 1 + 2*x + 2*x^4  := by
  decide
end OMAAux_S_mo_457010

theorem OMA.solution : type_of% @OMA.S_mo_457010.main := by exact @OMAAux_S_mo_457010.main_aux
