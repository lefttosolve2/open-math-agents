import OMAStatements.S_mo_413182
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_413182.main := by
  intro C _ _ _ X n
  have h1 : OMA.S_mo_413182.perm X n 1 = 𝟙 _ := by
    apply Pi.hom_ext
    intro i
    simp [OMA.S_mo_413182.perm]
  have h2 : ∀ σ τ : Equiv.Perm (Fin n), OMA.S_mo_413182.perm X n (σ * τ)
      = OMA.S_mo_413182.perm X n σ ≫ OMA.S_mo_413182.perm X n τ := by
    intro σ τ
    apply Pi.hom_ext
    intro i
    simp [OMA.S_mo_413182.perm, Equiv.Perm.mul_apply]
  refine ⟨h1, h2, ?_⟩
  have : HasColimitsOfSize.{0, 0} C := hasSmallestColimitsOfHasColimits C
  have : HasWideCoequalizer (fun σ : Equiv.Perm (Fin n) => OMA.S_mo_413182.perm X n σ) :=
    inferInstance
  have : Nonempty (Equiv.Perm (Fin n)) := ⟨1⟩
  refine ⟨wideCoequalizer (fun σ : Equiv.Perm (Fin n) => OMA.S_mo_413182.perm X n σ),
    wideCoequalizer.π (fun σ : Equiv.Perm (Fin n) => OMA.S_mo_413182.perm X n σ), ?_, ?_⟩
  · intro σ
    have h := wideCoequalizer.condition
      (fun σ : Equiv.Perm (Fin n) => OMA.S_mo_413182.perm X n σ) σ 1
    simp only [h1, Category.id_comp] at h
    exact h
  · intro Y f hf
    refine ⟨wideCoequalizer.desc f (fun j₁ j₂ => by rw [hf j₁, hf j₂]), ?_, ?_⟩
    · exact wideCoequalizer.π_desc _ _
    · intro g hg
      apply wideCoequalizer.hom_ext
      rw [wideCoequalizer.π_desc]
      exact hg
