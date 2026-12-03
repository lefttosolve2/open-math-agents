import OMAStatements.S_mo_439179
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_439179.main := by
  intro X _ _ f hf
  have hb (x : X) : ∃ r : ℝ, 0 < r ∧ Metric.ball x r = {x} := by
    have ho : IsOpen ({x} : Set X) := isOpen_discrete _
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho x (by simp)
    exact ⟨r, hr, le_antisymm hsub (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hr))⟩
  choose r hr using hb
  refine ⟨r, hr, ?_⟩
  apply Finset.sum_eq_zero
  intro x _
  rw [(hr x).2, Metric.diam_singleton, Real.zero_rpow (hf x).ne']
