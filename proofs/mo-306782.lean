import OMAStatements.S_mo_306782
import Mathlib

open MeasureTheory Real

namespace OMA.Aux306782

theorem comp_id_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (φ : α → α) (hφ : MeasurePreserving φ μ μ) (hid : φ = id) (g : Lp ℂ 2 μ) :
    Lp.compMeasurePreserving φ hφ g = g := by
  subst hid
  exact Lp.compMeasurePreserving_id_apply g

end OMA.Aux306782

theorem OMA.solution : type_of% @OMA.S_mo_306782.main := by
  intro t h
  have hid : (id : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * π) ⟨by positivity⟩) → _) =
      (OMA.S_mo_306782.shift (-t)) ∘ (OMA.S_mo_306782.shift t) := by
    funext g
    change g = Lp.compMeasurePreserving (fun x => x + -t) (measurePreserving_add_right _ (-t))
      (Lp.compMeasurePreserving (fun x => x + t) (measurePreserving_add_right _ t) g)
    rw [← Lp.compMeasurePreserving_comp_apply]
    refine (OMA.Aux306782.comp_id_eq _ _ ?_ g).symm
    funext x
    simp
  have hc : IsCompactOperator (id : Lp ℂ 2 (@AddCircle.haarAddCircle (2 * π) ⟨by positivity⟩) → _) := by
    rw [hid]
    exact h.continuous_comp (OMA.S_mo_306782.shift (-t)).continuous
  have hfd := FiniteDimensional.of_isCompactOperator_id (𝕜 := ℂ) hc
  have hli := (@orthonormal_fourier (2 * π) ⟨by positivity⟩).linearIndependent
  exact (Module.Finite.not_linearIndependent_of_infinite _) hli
