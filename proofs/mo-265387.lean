import OMAStatements.S_mo_265387
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_265387.main := by
  intro V _ _ f hb
  ext v
  by_contra hv
  have hfv : f v ≠ 0 := by simpa using hv
  have hsurj : Function.Surjective f := by
    intro y
    refine ⟨(y / f v) • v, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfv]
  have h := hb Set.univ
  rw [Set.image_univ, hsurj.range_eq] at h
  exact (NormedSpace.unbounded_univ ℝ _ : ¬ Bornology.IsBounded (Set.univ : Set ℝ)) h
