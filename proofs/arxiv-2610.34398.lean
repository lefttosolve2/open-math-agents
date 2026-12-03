import OMAStatements.S_arxiv_2610_34398
import Mathlib

/-!
The regular module is projective, so a map from it to a quotient of an object of add T lifts
through the epimorphism; the lift factors through g by the add T approximation property, and
composing with the epimorphism gives the required factorisation. Also T₀ is in Gen T via the
identity.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_34398.main := by
  intro k R _ _ _ _ T T₀ _ g hg
  refine ⟨⟨T₀, hg.1, 𝟙 T₀, inferInstance⟩, ?_⟩
  rintro X ⟨Y, hY, p, hp⟩ h
  have : Module.Projective R (ModuleCat.of R R) := Module.Projective.of_free
  obtain ⟨v, hv⟩ := hg.2 Y hY (Projective.factorThru h p)
  exact ⟨v ≫ p, by rw [← Category.assoc, hv, Projective.factorThru_comp]⟩
