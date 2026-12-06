import OMAStatements.S_mo_439179
import Mathlib

/-!
A finite metric space is discrete, so each singleton is open and contains a
ball around its point; that ball is then the singleton itself. Each such ball
has diameter 0, and 0 ^ (f x) = 0 since f x > 0, so the sum vanishes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_439179.main := by
  intro X _ _ f hf
  have h : ∀ x : X, ∃ r : ℝ, 0 < r ∧ Metric.ball x r = {x} := fun x => by
    obtain ⟨ε, hε, hsub⟩ :=
      Metric.isOpen_iff.1 (isOpen_discrete ({x} : Set X)) x (Set.mem_singleton x)
    exact ⟨ε, hε, Set.Subset.antisymm hsub
      (Set.singleton_subset_iff.2 (Metric.mem_ball_self hε))⟩
  choose r hr0 hr using h
  refine ⟨r, fun x => ⟨hr0 x, hr x⟩, ?_⟩
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [hr x, Metric.diam_singleton, Real.zero_rpow (hf x).ne']
