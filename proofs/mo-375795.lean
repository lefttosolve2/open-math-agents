import OMAStatements.S_mo_375795
open OMA.S_mo_375795
namespace OMAAux_S_mo_375795

theorem main_aux : ∀ (V : Type) (M W : Set (Triple V)),
  (∃ b : V → Bool, feasible M W b) ↔ ∃ b : V → Bool, cnf M W b  := by
  intro V M W
  refine exists_congr (fun b => ?_)
  unfold feasible cnf blackCount
  refine and_congr (forall₂_congr fun t _ => ?_) (forall₂_congr fun t _ => ?_)
  · cases b t.1 <;> cases b t.2.1 <;> cases b t.2.2 <;> simp
  · cases b t.1 <;> cases b t.2.1 <;> cases b t.2.2 <;> simp
end OMAAux_S_mo_375795

theorem OMA.solution : type_of% @OMA.S_mo_375795.main := by exact @OMAAux_S_mo_375795.main_aux
