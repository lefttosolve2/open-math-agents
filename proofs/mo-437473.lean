import OMAStatements.S_mo_437473
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_437473.main := by
  intro C _ T S φ
  unfold OMA.S_mo_437473.StreetLaws
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨{ app := φ.app, naturality := fun X Y g => φ.naturality g, app_η := h1, app_μ := fun X => by simpa using h2 X }, fun X => rfl, ?_⟩
    intro f hf; ext X; exact hf X
  · rintro ⟨f, hf, -⟩
    refine ⟨fun X => by rw [← hf]; exact f.app_η X, fun X => ?_⟩
    have := f.app_μ X
    simp only [← hf] at *
    simpa using this
