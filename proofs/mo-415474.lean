import OMAStatements.S_mo_415474
import Mathlib

/-!
An injective map gives finrank U ≤ finrank V and a surjective one gives finrank W ≤ finrank U, so with
finrank V = finrank W all three dimensions agree, and a linear map between spaces of equal finite
dimension is injective iff surjective.
-/

theorem OMA.solution : type_of% @OMA.S_mo_415474.main := by
  intro K U V W _ _ _ _ _ _ _ _ _ _ f g hf hg hd
  have h1 := LinearMap.finrank_le_finrank_of_injective hf
  have h2 := LinearMap.finrank_le_finrank_of_surjective hg
  have e1 : Module.finrank K U = Module.finrank K V := by omega
  have e2 : Module.finrank K U = Module.finrank K W := by omega
  exact ⟨⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e1).1 hf⟩,
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank e2).2 hg, hg⟩⟩
