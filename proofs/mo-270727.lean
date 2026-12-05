import OMAStatements.S_mo_270727
open MeasureTheory
open scoped Pointwise
open OMA.S_mo_270727
namespace OMAAux_S_mo_270727

theorem main_aux : ∀ (d : ℕ) (δ : ℝ), 0 < δ → ∀ (b : Space d) (S Q : Set (Space d)) (f : Space d → ℂ) (t : ℝ),
    let a := fun x : Space d => b + Real.sqrt δ • x
    let J := ENNReal.ofReal ((Real.sqrt δ)^(d+1))
    volume (a '' S) = J * volume S ∧
    volume (a ⁻¹' S) = ENNReal.ofReal (((Real.sqrt δ)^(d+1))⁻¹) * volume S ∧
    volume {y ∈ a '' Q | t < ‖f y‖} = J * volume {x ∈ Q | t < ‖f (a x)‖}  := by
  intro d δ hδ b S Q f t a J
  have r0 : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have dim : Module.finrank ℝ (Space d) = d + 1 := Module.finrank_fin_fun ℝ
  have img : ∀ T : Set (Space d), MeasureTheory.volume (a '' T) = J * MeasureTheory.volume T := by
    intro T
    have e : a '' T = (fun y => -b + y) ⁻¹' (Real.sqrt δ • T) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨x, hx, ?_⟩
        simp [a]
      · rintro ⟨x, hx, h⟩
        refine ⟨x, hx, ?_⟩
        have h' : Real.sqrt δ • x = -b + y := h
        simp only [a, h', add_neg_cancel_left]
    rw [e, MeasureTheory.measure_preimage_add, MeasureTheory.Measure.addHaar_smul, dim,
      abs_of_pos (pow_pos r0 _)]
  refine ⟨img S, ?_, ?_⟩
  · have e : a ⁻¹' S = (fun x => Real.sqrt δ • x) ⁻¹' ((fun y => b + y) ⁻¹' S) := rfl
    rw [e, MeasureTheory.Measure.addHaar_preimage_smul MeasureTheory.volume r0.ne', MeasureTheory.measure_preimage_add,
      dim, abs_of_pos (inv_pos.mpr (pow_pos r0 _))]
  · have e : {y | y ∈ a '' Q ∧ t < ‖f y‖} = a '' {x | x ∈ Q ∧ t < ‖f (a x)‖} := by
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, h⟩
        exact ⟨x, ⟨hx, h⟩, rfl⟩
      · rintro ⟨x, ⟨hx, h⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, h⟩
    show MeasureTheory.volume {y | y ∈ a '' Q ∧ t < ‖f y‖} = J * MeasureTheory.volume {x | x ∈ Q ∧ t < ‖f (a x)‖}
    rw [e, img]
end OMAAux_S_mo_270727

theorem OMA.solution : type_of% @OMA.S_mo_270727.main := by exact @OMAAux_S_mo_270727.main_aux
