import OMAStatements.S_mo_413182
import Mathlib

/-!
The first two claims follow by checking components with `Pi.hom_ext`.
The quotient is the coequalizer of the two maps out of the coproduct indexed by
permutations, one given by all the permutation maps, the other by identities.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_413182.main := by
  intro C _ _ _ X n
  refine ⟨?_, ?_, ?_⟩
  · refine Pi.hom_ext _ _ fun i => ?_
    simp [OMA.S_mo_413182.perm]
  · intro σ τ
    refine Pi.hom_ext _ _ fun i => ?_
    simp [OMA.S_mo_413182.perm, Equiv.Perm.mul_apply]
  · let P : C := ∏ᶜ fun _ : Fin n => X
    let a : (∐ fun _ : Equiv.Perm (Fin n) => P) ⟶ P :=
      Sigma.desc (fun σ => OMA.S_mo_413182.perm X n σ)
    let b : (∐ fun _ : Equiv.Perm (Fin n) => P) ⟶ P := Sigma.desc (fun _ => 𝟙 P)
    refine ⟨coequalizer a b, coequalizer.π a b, ?_, ?_⟩
    · intro σ
      have h := congrArg (fun m => Sigma.ι (fun _ : Equiv.Perm (Fin n) => P) σ ≫ m)
        (coequalizer.condition a b)
      simpa [a, b] using h
    · intro Y f hf
      have hcond : a ≫ f = b ≫ f :=
        Sigma.hom_ext _ _ fun σ => by simp [a, b, hf σ]
      refine ⟨coequalizer.desc f hcond, coequalizer.π_desc f hcond, fun g' hg' => ?_⟩
      apply coequalizer.hom_ext
      rw [hg', coequalizer.π_desc]
