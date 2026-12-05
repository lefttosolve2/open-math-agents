import OMAStatements.S_mo_14435
import Mathlib

open FirstOrder FirstOrder.Language OMA.S_mo_14435

theorem OMA.solution : type_of% @OMA.S_mo_14435.main := by
  constructor
  · intro L T _ _ A B C f g h e
    apply DFunLike.ext
    intro x
    exact f.injective (congrArg (fun p : A ↪ₑ[L] C => p x) e)
  · let L : FirstOrder.Language := ⟨fun _ => Empty, fun _ => Empty⟩
    letI : L.Structure ℕ :=
      { funMap := fun s => nomatch s
        RelMap := fun r => nomatch r }
    let T := L.completeTheory ℕ
    let A : T.ModelType := Theory.ModelType.mk ℕ
    refine ⟨L, T, ?_, ⟨A, inferInstanceAs (Infinite ℕ)⟩, ?_⟩
    · apply completeTheory.isComplete
    · intro H
      let mkHom (k : ℕ → ℕ) : A →[L] A :=
        { toFun := k
          map_fun' := fun s => nomatch s
          map_rel' := fun r => nomatch r }
      have eqn := H A A A (mkHom fun _ => 0) (mkHom fun _ => 0) (mkHom fun _ => 1) (by apply DFunLike.ext; intro x; rfl)
      have bad : (0 : ℕ) = 1 := congrArg (fun p : A →[L] A => p (0 : ℕ)) eqn
      omega
