import OMAStatements.S_mo_337833
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_337833.main := by
  intro K U V W _ _ _ _ _ _ _ Z₁ Z₂ i f g _ hspan _
  have hrange : LinearMap.range (Z₂.mkQ.comp (f.comp i)) = ⊤ := by
    rw [← Submodule.span_eq (LinearMap.range (Z₂.mkQ.comp (f.comp i)))]
    exact hspan
  intro y
  have hy : y ∈ LinearMap.range (Z₂.mkQ.comp (f.comp i)) := hrange.symm ▸ trivial
  rcases hy with ⟨u, hu⟩
  exact ⟨i u, hu⟩
