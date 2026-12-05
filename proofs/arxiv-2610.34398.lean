import OMAStatements.S_arxiv_2610_34398

namespace OMA.P_arxiv_2610_34398

open OMA.S_arxiv_2610_34398 CategoryTheory

universe u

theorem solution :
    ∀ (k R : Type u) [Field k] [Ring R] [Algebra k R] [Module.Finite k R]
    (T T₀ : ModuleCat.{u} R)
    (_ : Module.Finite k ((ModuleCat.restrictScalars (algebraMap k R)).obj T))
    (g : ModuleCat.of R R ⟶ T₀) (_ : IsLeftApprox (Add T) g),
    IsLeftApprox (Gen T) g := by
  intro k R _ _ _ _ T T₀ _ g hg
  refine ⟨⟨T₀, hg.1, 𝟙 T₀, inferInstance⟩, ?_⟩
  rintro X ⟨Y, hY, p, hp⟩ h
  have hp_surj : Function.Surjective p := (ModuleCat.epi_iff_surjective p).mp hp
  obtain ⟨y, hy⟩ := hp_surj (h (1 : R))
  let h' : ModuleCat.of R R ⟶ Y := ModuleCat.ofHom (LinearMap.toSpanSingleton R Y y)
  have hh' : h' ≫ p = h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    simpa [h'] using hy
  obtain ⟨w, hw⟩ := hg.2 Y hY h'
  refine ⟨w ≫ p, ?_⟩
  rw [← Category.assoc, hw, hh']

end OMA.P_arxiv_2610_34398

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_34398.main := OMA.P_arxiv_2610_34398.solution
