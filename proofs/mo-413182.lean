import OMAStatements.S_mo_413182
open OMA.S_mo_413182
open CategoryTheory CategoryTheory.Limits
universe u v
namespace OMAAux_S_mo_413182
open CategoryTheory CategoryTheory.Limits
theorem main_aux : ∀ (C : Type u) [Category.{v} C] [HasFiniteProducts C]
    [HasColimits C] (X : C) (n : ℕ),
    perm X n 1 = 𝟙 _ ∧
    (∀ σ τ, perm X n (σ * τ) = perm X n σ ≫ perm X n τ) ∧
    ∃ (Q : C) (q : (∏ᶜ fun _ : Fin n => X) ⟶ Q),
      (∀ σ, perm X n σ ≫ q = q) ∧
      ∀ (Y : C) (f : (∏ᶜ fun _ : Fin n => X) ⟶ Y),
        (∀ σ, perm X n σ ≫ f = f) → ∃! g : Q ⟶ Y, q ≫ g = f  := by
  intro C _ _ _ X n
  refine ⟨?_, ?_, ?_⟩
  · refine Pi.hom_ext _ _ fun i => ?_
    simp [OMA.S_mo_413182.perm]
  · intro σ τ
    refine Pi.hom_ext _ _ fun i => ?_
    simp [OMA.S_mo_413182.perm, Equiv.Perm.mul_apply]
  · let a : (∐ fun _ : Equiv.Perm (Fin n) => ∏ᶜ fun _ : Fin n => X) ⟶ ∏ᶜ fun _ : Fin n => X :=
      Sigma.desc (fun σ => OMA.S_mo_413182.perm X n σ)
    let b : (∐ fun _ : Equiv.Perm (Fin n) => ∏ᶜ fun _ : Fin n => X) ⟶ ∏ᶜ fun _ : Fin n => X :=
      Sigma.desc (fun _ => 𝟙 _)
    refine ⟨coequalizer a b, coequalizer.π a b, fun σ => ?_, fun Y f hf => ?_⟩
    · have h := congrArg (fun t => Sigma.ι (fun _ : Equiv.Perm (Fin n) => ∏ᶜ fun _ : Fin n => X) σ ≫ t)
        (coequalizer.condition a b)
      simpa [a, b] using h
    · have hc : a ≫ f = b ≫ f := by
        refine Sigma.hom_ext _ _ fun σ => ?_
        simp [a, b, hf]
      refine ⟨coequalizer.desc f hc, coequalizer.π_desc f hc, fun g hg => ?_⟩
      refine coequalizer.hom_ext ?_
      rw [hg, coequalizer.π_desc]
end OMAAux_S_mo_413182

theorem OMA.solution : type_of% @OMA.S_mo_413182.main := by exact @OMAAux_S_mo_413182.main_aux
