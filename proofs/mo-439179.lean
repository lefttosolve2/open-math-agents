import OMAStatements.S_mo_439179
import Mathlib

open OMA.S_mo_439179

theorem OMA.solution : type_of% @OMA.S_mo_439179.main := by
  intro X _ _ f hf
  have hopen : ∀ x : X, IsOpen ({x} : Set X) := fun x => isOpen_discrete _
  have hex : ∀ x : X, ∃ r, 0 < r ∧ Metric.ball x r = {x} := by
    intro x
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp (hopen x) x rfl
    exact ⟨ε, hε, Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hε))⟩
  choose r hr using hex
  refine ⟨r, fun x => hr x, ?_⟩
  apply Finset.sum_eq_zero
  intro x _
  rw [(hr x).2, Metric.diam_singleton, Real.zero_rpow (hf x).ne']
