import OMAStatements.S_mo_413182
import Mathlib
open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_413182
universe u v

theorem OMA.solution : type_of% @OMA.S_mo_413182.main := by
  intro C _ _ _ X n
  constructor
  · apply Pi.hom_ext
    intro i
    simp [perm]
  constructor
  · intro σ τ
    apply Pi.hom_ext
    intro i
    simp [perm, Category.assoc]
  let P := ∏ᶜ fun _ : Fin n => X
  let A := ∐ fun _ : Equiv.Perm (Fin n) => P
  let l : A ⟶ P := Sigma.desc (fun σ => perm X n σ)
  let r : A ⟶ P := Sigma.desc (fun _ => 𝟙 P)
  refine ⟨coequalizer l r, coequalizer.π l r, ?_, ?_⟩
  · intro σ
    have h := congrArg (fun k => Sigma.ι (fun _ : Equiv.Perm (Fin n) => P) σ ≫ k)
      (coequalizer.condition l r)
    simpa [l, r, Category.assoc] using h
  · intro Y f hf
    have h : l ≫ f = r ≫ f := by
      apply Sigma.hom_ext
      intro σ
      simpa [l, r, Category.assoc] using hf σ
    refine ⟨coequalizer.desc f h, ?_, ?_⟩
    · simp
    · intro g hg
      apply coequalizer.hom_ext
      simpa using hg
