import OMAStatements.S_mo_357778
import Mathlib

/-!
Without second countability the statement fails: the discrete space `Σ _ : ℝ, Unit` is a
zero-dimensional manifold, the first projection onto `ℝ` is smooth and surjective, and its
differential (from the zero tangent space to `ℝ`) is never surjective, so no value is regular,
while a residual subset of `ℝ` is nonempty.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357778.main) := by
  intro h
  let _ : ChartedSpace (Fin 0 → ℝ) (Σ _ : ℝ, Unit) := ChartedSpace.ofDiscreteTopology
  have _ : IsManifold (modelWithCornersSelf ℝ (Fin 0 → ℝ)) (⊤ : WithTop ℕ∞) (Σ _ : ℝ, Unit) :=
    IsManifold.of_discreteTopology _
  have key := h (Σ _ : ℝ, Unit) (fun p => p.1) contMDiff_of_discreteTopology
  obtain ⟨y, hy⟩ := (dense_of_mem_residual key).nonempty
  obtain ⟨v, hv⟩ := hy ⟨y, ()⟩ rfl (1 : ℝ)
  have hv0 : v = 0 := Subsingleton.elim (α := Fin 0 → ℝ) _ _
  rw [hv0, map_zero] at hv
  exact zero_ne_one (α := ℝ) hv
