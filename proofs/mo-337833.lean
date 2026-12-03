import OMAStatements.S_mo_337833
import Mathlib

/-!
The range of the linear map `Z₂.mkQ ∘ f ∘ i` is already a submodule, so the hypothesis that it spans the
quotient says that this composite is surjective. Every class is then `Z₂.mkQ (f (i u))` for some `u`, and
`i u` is a preimage under `Z₂.mkQ ∘ f`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_337833.main := by
  intro K U V W _ _ _ _ _ _ _ Z₁ Z₂ i f g _ hspan _ y
  have h : Submodule.span K
      ((LinearMap.range (Z₂.mkQ.comp (f.comp i)) : Submodule K (W ⧸ Z₂)) : Set (W ⧸ Z₂)) = ⊤ := hspan
  rw [Submodule.span_eq, LinearMap.range_eq_top] at h
  obtain ⟨u, hu⟩ := h y
  exact ⟨i u, hu⟩
