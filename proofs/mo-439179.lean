import OMAStatements.S_mo_439179
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_439179.main := by
  intro X _ _ f hf
  have key : ∀ x : X, ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε = {x} := by
    intro x
    have hopen : IsOpen ({x} : Set X) := isOpen_discrete _
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hopen x (Set.mem_singleton x)
    exact ⟨ε, hε, Set.Subset.antisymm hsub
      (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hε))⟩
  choose r hr using key
  refine ⟨r, hr, ?_⟩
  apply Finset.sum_eq_zero
  intro x _
  rw [(hr x).2, Metric.diam_singleton]
  exact Real.zero_rpow (ne_of_gt (hf x))
