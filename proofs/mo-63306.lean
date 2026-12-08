import OMAStatements.S_mo_63306
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_63306.main := by
  intro W Y S R _ _ _ _ _ _ p hp hn k ε y₀ hm hy hc ext strong t
  have key : (∑ s, ∑ y, ∑ w, if t s (ext w s) then p w y else 0) =
      ∑ s, ∑ w, if t s (ext w s) then (∑ y, p w y) else 0 := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
  rw [key]
  exact strong (fun w => ∑ y, p w y) (fun w => Finset.sum_nonneg fun y _ => hp w y) hn hm.1 t
