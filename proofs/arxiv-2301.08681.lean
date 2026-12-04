import OMAStatements.S_arxiv_2301_08681
import Mathlib

namespace OMA.P_arxiv_2301_08681

open CategoryTheory

universe v u

/-- A nonsplit extension of Hom-orthogonal bricks is a brick, in any abelian category. -/
theorem brick_aux {C : Type u} [Category.{v} C] [Abelian C] (S : ShortComplex C)
    (hS : S.ShortExact)
    (hB1z : ¬ Limits.IsZero S.X₁)
    (hB1 : ∀ f : S.X₁ ⟶ S.X₁, f = 0 ∨ IsIso f)
    (hB3 : ∀ f : S.X₃ ⟶ S.X₃, f = 0 ∨ IsIso f)
    (h13 : ∀ f : S.X₁ ⟶ S.X₃, f = 0)
    (h31 : ∀ f : S.X₃ ⟶ S.X₁, f = 0)
    (hns : ¬ ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃) :
    ¬ Limits.IsZero S.X₂ ∧ ∀ f : S.X₂ ⟶ S.X₂, f = 0 ∨ IsIso f := by
  haveI := hS.mono_f
  haveI := hS.epi_g
  have hE := hS.exact
  refine ⟨?_, ?_⟩
  · intro hz
    apply hB1z
    rw [Limits.IsZero.iff_id_eq_zero, ← cancel_mono S.f]
    exact hz.eq_of_tgt _ _
  · intro φ
    have h1 : (S.f ≫ φ) ≫ S.g = 0 := h13 _
    have h3 : S.f ≫ (φ ≫ S.g) = 0 := h13 _
    have e1 : hE.lift (S.f ≫ φ) h1 ≫ S.f = S.f ≫ φ := hE.lift_f _ _
    have e3 : S.g ≫ hE.desc (φ ≫ S.g) h3 = φ ≫ S.g := hE.g_desc _ _
    rcases hB1 (hE.lift (S.f ≫ φ) h1) with h0 | hiso1
    · left
      have hfφ : S.f ≫ φ = 0 := by rw [← e1, h0, Limits.zero_comp]
      have eψ : S.g ≫ hE.desc φ hfφ = φ := hE.g_desc _ _
      rcases hB3 (hE.desc φ hfφ ≫ S.g) with hz | hi
      · have eχ : hE.lift (hE.desc φ hfφ) hz ≫ S.f = hE.desc φ hfφ := hE.lift_f _ _
        rw [← eψ, ← eχ, h31 (hE.lift (hE.desc φ hfφ) hz), Limits.zero_comp, Limits.comp_zero]
      · exfalso
        apply hns
        haveI := hi
        exact ⟨inv (hE.desc φ hfφ ≫ S.g) ≫ hE.desc φ hfφ, by
          rw [Category.assoc, IsIso.inv_hom_id]⟩
    · rcases hB3 (hE.desc (φ ≫ S.g) h3) with h0 | hiso3
      · exfalso
        have hφg : φ ≫ S.g = 0 := by rw [← e3, h0, Limits.comp_zero]
        have eθ : hE.lift φ hφg ≫ S.f = φ := hE.lift_f _ _
        have hfθ : S.f ≫ hE.lift φ hφg = hE.lift (S.f ≫ φ) h1 := by
          rw [← cancel_mono S.f, Category.assoc, eθ, e1]
        haveI := hiso1
        have hr : S.f ≫ (hE.lift φ hφg ≫ inv (hE.lift (S.f ≫ φ) h1)) = 𝟙 S.X₁ := by
          rw [← Category.assoc, hfθ, IsIso.hom_inv_id]
        have hk : S.f ≫ (𝟙 S.X₂ - (hE.lift φ hφg ≫ inv (hE.lift (S.f ≫ φ) h1)) ≫ S.f) = 0 := by
          rw [Preadditive.comp_sub, ← Category.assoc, hr, Category.comp_id, Category.id_comp,
            sub_self]
        apply hns
        refine ⟨hE.desc _ hk, ?_⟩
        rw [← cancel_epi S.g, ← Category.assoc, hE.g_desc, Preadditive.sub_comp, Category.assoc,
          S.zero, Limits.comp_zero, sub_zero, Category.id_comp, Category.comp_id]
      · right
        let Φ : S ⟶ S :=
          { τ₁ := hE.lift (S.f ≫ φ) h1
            τ₂ := φ
            τ₃ := hE.desc (φ ≫ S.g) h3
            comm₁₂ := e1
            comm₂₃ := e3.symm }
        haveI : IsIso Φ.τ₁ := hiso1
        haveI : IsIso Φ.τ₃ := hiso3
        exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ Φ hS hS

end OMA.P_arxiv_2301_08681

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_08681.main := by
  intro Λ _ S hS hB1 hB3 h13 h31 hns
  obtain ⟨hB1z, hB1e⟩ := hB1
  obtain ⟨_, hB3e⟩ := hB3
  exact OMA.P_arxiv_2301_08681.brick_aux S hS hB1z hB1e hB3e h13 h31 hns
