import OMAStatements.S_mo_301102
import Mathlib

/-!
The only non-trivial ingredient is that `minFin n f` is a lower bound of `f` that is
attained, proved by induction on `n`.  All remaining claims are linear integer
arithmetic (with `min`) after unfolding the definitions.
-/

open OMA.S_mo_301102 in
theorem OMA.solution : type_of% @OMA.S_mo_301102.main := by
  have hmin : ∀ (n : Nat) (f : Fin (n + 1) → Int),
      (∀ j, minFin n f ≤ f j) ∧ ∃ j, f j = minFin n f := by
    intro n
    induction n with
    | zero =>
      intro f
      refine ⟨fun j => ?_, ⟨⟨0, Nat.zero_lt_succ 0⟩, rfl⟩⟩
      have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ :=
        Fin.ext (show j.val = 0 by have := j.isLt; omega)
      subst hj
      exact le_refl _
    | succ n ih =>
      intro f
      obtain ⟨h1, j0, h2⟩ := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      have hdef : minFin (n + 1) f =
          min (minFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
            (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) := rfl
      rw [hdef]
      constructor
      · intro j
        by_cases hj : j.val < n + 1
        · exact le_trans (min_le_left _ _) (h1 ⟨j.val, hj⟩)
        · have hj' : j = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ :=
            Fin.ext (show j.val = n + 1 by have := j.isLt; omega)
          subst hj'
          exact min_le_right _ _
      · by_cases hle : minFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ≤
            f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
        · refine ⟨⟨j0.val, Nat.lt_succ_of_lt j0.isLt⟩, ?_⟩
          rw [min_eq_left hle]
          exact h2
        · refine ⟨⟨n + 1, Nat.lt_succ_self (n + 1)⟩, ?_⟩
          rw [min_eq_right (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m F
    obtain ⟨h1, j, h2⟩ := hmin m (fun j =>
      F.spoke ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ +
      F.spoke ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ -
      F.cycle j)
    constructor
    · intro j
      have h1' : fanMinDelta F ≤ F.spoke ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ +
          F.spoke ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ - F.cycle j := h1 j
      unfold fanCostLR fanLRPathCost
      omega
    · refine ⟨j, ?_⟩
      have h2' : F.spoke ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ +
          F.spoke ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ - F.cycle j = fanMinDelta F := h2
      unfold fanCostLR fanLRPathCost
      omega
  · intro m F cw
    dsimp only [contractWeights, contractOffset, fanCostLP, fanCostRP, fanCostLR]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · intro m F cw extLP extRP extLR
    dsimp only [contractWeights, contractOffset, fanCostLP, fanCostRP, fanCostLR]
    omega
  · intro n W
    exact hmin (n + 2) (wheelTourCost W)
  · intro F cw d0 d1 d2
    simp [wheelOpt, minFin, wheelTourCost, sumFin, contractWeights, contractOffset, fanCostLP,
      fanCostRP, fanLRPathCost, fanMinDelta, fanCycleSum]
    omega
