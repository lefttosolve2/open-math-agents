import OMAReductions.R_mo_303715_R1

namespace OMA.P_mo_303715_R1_H1

open OMA.S_mo_303715 OMA.R_mo_303715_R1

private def toCoarsening (A : PreordObj)
    (m : KleisliMonad downsetMonad A) : CoarseningPreorder A where
  rel := fun x y => (m.endo.toFun y).mem x
  extends_le := fun {x y} hxy => m.unit.down y x hxy
  rel_trans := fun {x y z} hxy hyz =>
    m.mult.down z x ⟨m.endo.toFun y, ⟨y, hyz, fun _ h => h⟩, hxy⟩

private def ofCoarsening (A : PreordObj)
    (R : CoarseningPreorder A) : KleisliMonad downsetMonad A where
  endo :=
    { toFun := fun y =>
        { mem := fun x => R.rel x y
          down_closed := fun hxz hzy => R.rel_trans (R.extends_le hxz) hzy }
      monotone := fun hy₁y₂ _ hxy₁ => R.rel_trans hxy₁ (R.extends_le hy₁y₂) }
  unit := ⟨fun _ _ hxy => R.extends_le hxy⟩
  mult := ⟨fun _ x ⟨_, ⟨_, hyz, hUy⟩, hxU⟩ => R.rel_trans (hUy x hxU) hyz⟩
  unit_left := by apply Subsingleton.elim (α := PLift _)
  unit_right := by apply Subsingleton.elim (α := PLift _)
  assoc := by apply Subsingleton.elim (α := PLift _)

private lemma kleisliMonad_eq {A : PreordObj}
    {m₁ m₂ : KleisliMonad downsetMonad A}
    (h : m₁.endo = m₂.endo) : m₁ = m₂ := by
  cases m₁ with
  | mk endo₁ unit₁ mult₁ ul₁ ur₁ as₁ =>
    cases m₂ with
    | mk endo₂ unit₂ mult₂ ul₂ ur₂ as₂ =>
      dsimp only at h
      subst h
      have hu : unit₁ = unit₂ := Subsingleton.elim (α := PLift _) unit₁ unit₂
      have hm : mult₁ = mult₂ := Subsingleton.elim (α := PLift _) mult₁ mult₂
      subst hu
      subst hm
      rfl

private def kleisliEquivCoarsening (A : PreordObj) :
    KleisliMonad downsetMonad A ≃ CoarseningPreorder A where
  toFun := toCoarsening A
  invFun := ofCoarsening A
  left_inv := fun m => by
    apply kleisliMonad_eq
    cases m with
    | mk endo _ _ _ _ _ =>
      cases endo with
      | mk toFun monotone =>
        change MonotoneMap.mk _ _ = MonotoneMap.mk toFun monotone
        congr 1
  right_inv := fun R => by
    cases R
    rfl

theorem main : H1 := fun A =>
  ⟨kleisliEquivCoarsening A, fun _ _ _ => Iff.rfl⟩

end OMA.P_mo_303715_R1_H1

theorem OMA.solution : OMA.R_mo_303715_R1.H1 := OMA.P_mo_303715_R1_H1.main
