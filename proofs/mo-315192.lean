import OMAStatements.S_mo_315192
import Mathlib

open scoped Manifold ContDiff in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315192.main) := by
  intro h
  have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
    (WithLp.equiv 2 (Fin 0 → ℝ)).subsingleton
  have hcomp : CompactSpace (EuclideanSpace ℝ (Fin 0)) := inferInstance
  have key := h 0 (EuclideanSpace ℝ (Fin 0)) {x : ℝ // x = 0 ∨ x = 1}
    (fun _ => ⟨0, Or.inl rfl⟩) isometry_subsingleton
    (fun P hP _ => ⟨ContinuousMap.const _ 0, fun m => Subsingleton.elim _ _⟩)
  obtain ⟨e⟩ := key
  have hc : ContractibleSpace {x : ℝ // x = 0 ∨ x = 1} := e.contractibleSpace
  have hpre : IsPreconnected (Set.range (Subtype.val : {x : ℝ // x = 0 ∨ x = 1} → ℝ)) :=
    isPreconnected_range continuous_subtype_val
  have hmem := hpre.Icc_subset (a := 0) (b := 1) ⟨⟨0, Or.inl rfl⟩, rfl⟩ ⟨⟨1, Or.inr rfl⟩, rfl⟩
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
  obtain ⟨⟨x, hx⟩, hx2⟩ := hmem
  simp only at hx2
  rcases hx with hx | hx <;> rw [hx2] at hx <;> norm_num at hx
