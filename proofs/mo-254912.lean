import OMAStatements.S_mo_254912

-- Problem: Number of bipartite graphs with a neighborhood property
-- Upstream: formal-conjectures statements/mo-254912.lean:0 (declaration OMA.S_mo_254912.main)
-- Credit: @bepolabs (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Sol_mo_254912

open OMA.S_mo_254912

lemma val_mul_val (x y : Fin 2) :
    x.val * y.val = if x = 1 ∧ y = 1 then 1 else 0 := by
  fin_cases x <;> fin_cases y <;> rfl

lemma key {n : ℕ} (g : Graph n) :
    sameNeighborhoodCounts g ↔
      adjacency g * (adjacency g).transpose = (adjacency g).transpose * adjacency g := by
  unfold sameNeighborhoodCounts
  rw [← Matrix.ext_iff]
  refine forall_congr' fun p => forall_congr' fun q => ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, adjacency, Matrix.of_apply, val_mul_val,
    Finset.card_filter]

end OMA.Sol_mo_254912

theorem OMA.solution : type_of% @OMA.S_mo_254912.main := by
  intro n
  classical
  rw [Finset.card_filter]
  unfold OMA.S_mo_254912.contribution
  rw [← (OMA.S_mo_254912.pack n).sum_comp]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [Equiv.symm_apply_apply]
  exact if_congr (OMA.Sol_mo_254912.key g) rfl rfl
