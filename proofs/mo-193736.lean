import OMAStatements.S_mo_193736
import Mathlib

/-!
Both `π` and `τ` are universal among maps coequalising the two maps from `D`, so the comparison
maps `u : Y ⟶ Z` and `v : Z ⟶ Y` with `π ≫ u = τ` and `τ ≫ v = π` are mutually inverse, and `u`
is the only map with `π ≫ u = τ`. Composing with `u` and `v` shows that `x ≫ π = y ≫ π` holds
exactly when `x ≫ τ = y ≫ τ`, which transfers the description of the fibres.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_193736.main := by
  intro C _ D X Y Z geometric pr act π τ hπ hτ hfib
  obtain ⟨hπ1, hπ2⟩ := hπ
  obtain ⟨hτ1, hτ2⟩ := hτ
  obtain ⟨u, hu, huniq⟩ := hπ2 Z τ hτ1
  obtain ⟨v, hv, -⟩ := hτ2 Y π hπ1
  obtain ⟨w, -, hw⟩ := hπ2 Y π hπ1
  obtain ⟨w', -, hw'⟩ := hτ2 Z τ hτ1
  have huv : u ≫ v = 𝟙 Y :=
    (hw (u ≫ v) (by show π ≫ u ≫ v = π; rw [← Category.assoc, hu, hv])).trans (hw (𝟙 Y) (Category.comp_id π)).symm
  have hvu : v ≫ u = 𝟙 Z :=
    (hw' (v ≫ u) (by show τ ≫ v ≫ u = τ; rw [← Category.assoc, hv, hu])).trans (hw' (𝟙 Z) (Category.comp_id τ)).symm
  refine ⟨?_, ⟨⟨u, v, huv, hvu⟩, hu, fun e he => Iso.ext (huniq e.hom he)⟩⟩
  intro T hT x y
  rw [← hfib T hT x y]
  constructor
  · intro h
    calc x ≫ τ = (x ≫ π) ≫ u := by rw [Category.assoc, hu]
      _ = (y ≫ π) ≫ u := by rw [h]
      _ = y ≫ τ := by rw [Category.assoc, hu]
  · intro h
    calc x ≫ π = (x ≫ τ) ≫ v := by rw [Category.assoc, hv]
      _ = (y ≫ τ) ≫ v := by rw [h]
      _ = y ≫ π := by rw [Category.assoc, hv]
