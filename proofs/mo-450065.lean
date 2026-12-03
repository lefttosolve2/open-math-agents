import OMAStatements.S_mo_450065
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_450065.main := by
  intro X
  have h0 : ∀ t ∈ Set.Icc (0:ℝ) 1, max (t-1) 0 = 0 := fun t ht =>
    max_eq_right (by linarith [ht.2])
  refine ⟨by norm_num [X], by norm_num [X], fun t ht => ?_⟩
  rw [h0 t ht]
  refine ⟨by norm_num [X], ?_⟩
  have h : HasDerivAt X (-((9/4:ℝ) * 1)) t :=
    ((hasDerivAt_id t).const_mul (9/4:ℝ)).const_sub (1/2:ℝ)
  convert h using 1
  norm_num [X]
