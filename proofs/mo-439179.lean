import OMAStatements.S_mo_439179

/-!
# Proof for MathOverflow 439179

Every finite metric space `X` has the discrete topology, so each singleton `{x}` is open and
contains a positive-radius ball `Metric.ball x (r x) = {x}`. Each singleton ball has diameter
`0`, and since `f x > 0`, `0 ^ (f x) = 0`, making the covering sum vanish.
-/

/-- Proof of `OMA.S_mo_439179.main`: every finite metric space admits singleton open balls
whose `f`-dimensional covering sum is `0`. -/
theorem OMA.solution : type_of% @OMA.S_mo_439179.main := by
  intro X _ _ f hf
  have hball : ∀ x : X, ∃ r : ℝ, 0 < r ∧ Metric.ball x r = {x} := by
    intro x
    have hopen : IsOpen ({x} : Set X) := isOpen_discrete {x}
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen x rfl
    refine ⟨r, hr, le_antisymm hsub ?_⟩
    exact Set.singleton_subset_iff.mpr (Metric.mem_ball_self hr)
  choose r hr_pos hr_ball using hball
  refine ⟨r, fun x => ⟨hr_pos x, hr_ball x⟩, ?_⟩
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [hr_ball x, Metric.diam_singleton, Real.zero_rpow (hf x).ne']
