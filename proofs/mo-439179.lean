import OMAStatements.S_mo_439179
import Mathlib

private lemma singleton_ball {X : Type} [Fintype X] [MetricSpace X] (x : X) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball x r = {x} := by
  have h : IsOpen ({x} : Set X) := isOpen_discrete _
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp h x (Set.mem_singleton x)
  exact ⟨r, hr, Set.Subset.antisymm hb (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hr))⟩

theorem OMA.solution : type_of% @OMA.S_mo_439179.main := by
  intro X _ _ f hf
  choose r hr hb using (singleton_ball (X := X))
  refine ⟨r, fun x => ⟨hr x, hb x⟩, Finset.sum_eq_zero fun x _ => ?_⟩
  rw [hb x, Metric.diam_singleton, Real.zero_rpow (ne_of_gt (hf x))]
