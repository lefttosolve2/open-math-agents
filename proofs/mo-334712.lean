import OMAStatements.S_mo_334712
import Mathlib

/-!
A category with a terminal object and pullbacks has binary products, hence all finite products, and
finite products give a cartesian monoidal structure. A cartesian monoidal category is braided by the
swap of the two factors, and this braiding is symmetric.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_334712.main := by
  intro C _ _ _
  have h1 : HasBinaryProducts C := hasBinaryProducts_of_hasTerminal_and_pullbacks C
  have h2 : HasFiniteProducts C := hasFiniteProducts_of_has_binary_and_terminal
  obtain ⟨m⟩ : Nonempty (CartesianMonoidalCategory C) :=
    ⟨CartesianMonoidalCategory.ofHasFiniteProducts⟩
  obtain ⟨b⟩ : Nonempty (BraidedCategory C) := ⟨BraidedCategory.ofCartesianMonoidalCategory⟩
  exact ⟨m, ⟨CartesianMonoidalCategory.toSymmetricCategory⟩⟩
