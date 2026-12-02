import OMAStatements.S_mo_72250
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_72250.main := by
  intro m n r s v w
  set M : Matrix (Fin m) (Fin n) ℝ := fun i j => (if i = r then v j else 0) +
      (if i = s then w j else 0) with hM
  have hsub : LinearMap.range M.mulVecLin ≤
      Submodule.span ℝ ({Pi.single r 1, Pi.single s 1} : Set (Fin m → ℝ)) := by
    rintro x ⟨y, rfl⟩
    have : M.mulVecLin y = (∑ j, v j * y j) • (Pi.single r 1 : Fin m → ℝ)
        + (∑ j, w j * y j) • (Pi.single s 1 : Fin m → ℝ) := by
      ext i
      rw [Matrix.mulVecLin_apply]
      simp only [Matrix.mulVec, dotProduct, hM, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases h1 : i = r <;> by_cases h2 : i = s <;>
        simp [h1, h2, add_mul, Finset.sum_add_distrib, mul_comm] <;>
        split_ifs <;> simp [mul_add, Finset.sum_add_distrib, mul_comm]
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  unfold Matrix.rank
  calc Module.finrank ℝ (LinearMap.range M.mulVecLin)
      ≤ Module.finrank ℝ (Submodule.span ℝ ({Pi.single r 1, Pi.single s 1} : Set (Fin m → ℝ))) :=
        Submodule.finrank_mono hsub
    _ ≤ 2 := by
        refine (finrank_span_le_card (R := ℝ) ({Pi.single r 1, Pi.single s 1} : Set (Fin m → ℝ))).trans ?_
        rw [Set.toFinset_insert, Set.toFinset_singleton]
        exact Finset.card_insert_le _ _
