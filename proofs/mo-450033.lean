import OMAStatements.S_mo_450033
import Mathlib

open scoped Manifold ContDiff

theorem OMA.symm_inl_450033 (y : ℝ) :
    ∃ z : ℝ, (extChartAt 𝓘(ℝ, ℝ) (Sum.inl 0 : ℝ ⊕ (ℝ ⊕ ℝ))).symm y = Sum.inl z := by
  refine ⟨(chartAt ℝ (0 : ℝ)).symm y, ?_⟩
  simp [extChartAt, ChartedSpace.sum_chartAt_inl]

theorem OMA.solution : type_of% @OMA.S_mo_450033.main := by
  intro h
  let f : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (ℝ ⊕ (ℝ ⊕ ℝ)) (ℝ ⊕ (ℝ ⊕ ℝ)) ∞ :=
    Diffeomorph.sumCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞) (Diffeomorph.sumComm 𝓘(ℝ, ℝ) ℝ ∞ ℝ)
  have hinl : ∀ z : ℝ, f (Sum.inl z) = Sum.inl z := fun z => rfl
  have hfun : writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Sum.inl 0 : ℝ ⊕ (ℝ ⊕ ℝ)) f
      = writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Sum.inl 0 : ℝ ⊕ (ℝ ⊕ ℝ)) id := by
    funext y
    obtain ⟨z, hz⟩ := OMA.symm_inl_450033 y
    simp only [writtenInExtChartAt, Function.comp_apply, hz, hinl, id]
  have h2 := h ℝ (ℝ ⊕ (ℝ ⊕ ℝ)) (Sum.inl 0) f rfl (fun n => by rw [hfun])
    (Sum.inr (Sum.inl 0))
  have h3 : f (Sum.inr (Sum.inl 0)) = Sum.inr (Sum.inr 0) := rfl
  rw [h3] at h2
  simp at h2
