import OMAStatements.S_arxiv_2610_34398
import Mathlib

namespace OMA.S_arxiv_2610_34398

open CategoryTheory

universe u

theorem mainP :
    ∀ (k R : Type u) [Field k] [Ring R] [Algebra k R] [Module.Finite k R]
    (T T₀ : ModuleCat.{u} R)
    (_ : Module.Finite k ((ModuleCat.restrictScalars (algebraMap k R)).obj T))
    (g : ModuleCat.of R R ⟶ T₀) (hg : IsLeftApprox (Add T) g),
    IsLeftApprox (Gen T) g := by
  intro k R _ _ _ _ T T₀ _ g hg
  refine ⟨⟨T₀, hg.1, 𝟙 T₀, inferInstance⟩, ?_⟩
  rintro X ⟨Y, hY, p, hp⟩ h
  have hsurj : Function.Surjective p := (ModuleCat.epi_iff_surjective p).1 hp
  obtain ⟨y, hy⟩ := hsurj (h (1 : R))
  let h' : ModuleCat.of R R ⟶ Y := ModuleCat.ofHom (LinearMap.toSpanSingleton R Y y)
  obtain ⟨v, hv⟩ := hg.2 Y hY h'
  refine ⟨v ≫ p, ?_⟩
  rw [← Category.assoc, hv]
  ext
  simp [h', hy]

end OMA.S_arxiv_2610_34398

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_34398.main :=
  @OMA.S_arxiv_2610_34398.mainP
