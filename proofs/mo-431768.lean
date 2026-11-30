import OMAStatements.S_mo_431768
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_431768.main := by
  intro E _ _ m n M hM
  refine ⟨?_, ?_, by simp⟩
  · intro x y hx hy
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have h := real_inner_le_norm (x i) (y j)
    rw [hx i, hy j] at h
    nlinarith [hM i j]
  · intro u hu
    simp [real_inner_self_eq_norm_sq, hu]
