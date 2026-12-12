import OMAStatements.S_mo_301102
import Mathlib
namespace OMA.S_mo_301102

theorem minFin_spec : ∀ (n : Nat) (f : Fin (n + 1) → Int),
    (∀ j, minFin n f ≤ f j) ∧ ∃ j, f j = minFin n f
  | 0, f => by
    refine ⟨fun j => ?_, ⟨⟨0, by omega⟩, rfl⟩⟩
    have : j = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst this; exact le_refl _
  | n + 1, f => by
    obtain ⟨h1, j0, hj0⟩ := minFin_spec n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    simp only [minFin]
    refine ⟨fun j => ?_, ?_⟩
    · by_cases hj : j.val < n + 1
      · have := h1 ⟨j.val, hj⟩
        exact le_trans (min_le_left _ _) (by simpa using this)
      · have : j = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ :=
          Fin.ext (by have := j.isLt; show j.val = n + 1; omega)
        subst this; exact min_le_right _ _
    · rcases le_total (minFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
          (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) with h | h
      · exact ⟨_, by rw [min_eq_left h, ← hj0]⟩
      · exact ⟨_, (min_eq_right h).symm⟩

end OMA.S_mo_301102

open OMA.S_mo_301102 in
/-- The minimum over a finite index is a lower bound and attained; the contraction identities are linear integer arithmetic. -/
theorem OMA.solution : type_of% @OMA.S_mo_301102.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m F
    obtain ⟨h1, j0, hj0⟩ := minFin_spec m (fun j =>
      F.spoke ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ +
      F.spoke ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ - F.cycle j)
    refine ⟨fun j => ?_, ⟨j0, ?_⟩⟩
    · have := h1 j
      simp only [fanCostLR, fanLRPathCost, fanMinDelta] at this ⊢
      omega
    · simp only [fanCostLR, fanLRPathCost, fanMinDelta] at hj0 ⊢
      omega
  · intro m F cw
    simp only [contractWeights, contractOffset, fanCostLP, fanCostRP, fanCostLR]
    refine ⟨by omega, by omega, by omega⟩
  · intro m F cw extLP extRP extLR
    simp only [contractWeights, contractOffset, fanCostLP, fanCostRP, fanCostLR]
    omega
  · intro n W
    exact minFin_spec (n + 2) (wheelTourCost W)
  · intro F cw d0 d1 d2
    simp only [contractWeights, contractOffset, fanCostLP, fanCostRP, fanLRPathCost,
      fanMinDelta, fanCycleSum, wheelOpt, wheelTourCost, minFin, sumFin]
    simp
    omega
