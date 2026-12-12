import OMAStatements.S_mo_347636

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_347636.main := by
  intro C _ F σ h i
  let t : F ⟶ F ⋙ F := Functor.whiskerLeft F σ
  have : IsIso t := (NatTrans.isIso_iff_isIso_app t).2 i
  have l (X) : σ.app (F.obj X) ≫ (inv t).app X = 𝟙 _ :=
    congrArg (fun f : F ⟶ F => f.app X) (IsIso.hom_inv_id t)
  let M : Monad C :=
    { toFunctor := F
      η := σ
      μ := inv t
      left_unit := l
      right_unit := fun X => by rw [← h]; exact l X
      assoc := fun X => by
        have := i (F.obj X)
        congr 1
        apply (cancel_epi (σ.app (F.obj (F.obj X)))).mp
        rw [l, h (F.obj X), ← F.map_comp, l]
        exact F.map_id _ }
  exact ⟨M, rfl, rfl, inferInstanceAs (IsIso (inv t))⟩
