import OMAStatements.S_arxiv_1911_04281
import Mathlib
open CategoryTheory CategoryTheory.Limits in
noncomputable def biEquiv_1911 {C : Type*} [Category C] [Abelian C] [Linear ℂ C] (X A B : C) :
    (X ⟶ A ⊞ B) ≃ₗ[ℂ] (X ⟶ A) × (X ⟶ B) where
  toFun h := (h ≫ biprod.fst, h ≫ biprod.snd)
  invFun p := biprod.lift p.1 p.2
  map_add' a b := by simp
  map_smul' c a := by simp
  left_inv h := by ext <;> simp
  right_inv p := by simp

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_arxiv_1911_04281.main := by
  intro C _ _ _ hfin S hS ⟨e⟩
  have hfin' : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y) := hfin
  haveI := hS.mono_f
  let P := Linear.rightComp ℂ S.X₃ S.g
  let I := Linear.rightComp ℂ S.X₃ S.f
  have hI : Function.Injective I := by
    intro a b hab
    exact (cancel_mono S.f).1 hab
  have hker : LinearMap.ker P = LinearMap.range I := by
    ext h
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hh
      exact ⟨hS.exact.lift h hh, hS.exact.lift_f h hh⟩
    · rintro ⟨a, rfl⟩
      show (a ≫ S.f) ≫ S.g = 0
      simp
  have hdim : Module.finrank ℂ (S.X₃ ⟶ S.X₂) =
      Module.finrank ℂ (S.X₃ ⟶ S.X₁) + Module.finrank ℂ (S.X₃ ⟶ S.X₃) := by
    rw [(Linear.homCongr ℂ (Iso.refl S.X₃) e).finrank_eq, (biEquiv_1911 S.X₃ S.X₁ S.X₃).finrank_eq,
      Module.finrank_prod]
  have hrn := LinearMap.finrank_range_add_finrank_ker P
  rw [hker, LinearMap.finrank_range_of_inj hI, hdim] at hrn
  have htop : LinearMap.range P = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    omega
  have hmem : 𝟙 S.X₃ ∈ LinearMap.range P := by rw [htop]; trivial
  obtain ⟨s, hs⟩ := hmem
  exact ⟨ShortComplex.Splitting.ofExactOfSection S hS.exact s hs hS.mono_f⟩
