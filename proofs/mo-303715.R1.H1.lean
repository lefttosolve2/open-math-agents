import OMAReductions.R_mo_303715_R1

-- Step mo-303715.R1.H1: hypothesis H1 of reduction mo-303715.R1
-- Credit: @ordinarybob

open OMA.S_mo_303715

namespace OMA.P_mo_303715_R1_H1

private def toCoarsening (A : PreordObj)
    (m : KleisliMonad downsetMonad A) : CoarseningPreorder A where
  rel x y := (m.endo.toFun y).mem x
  extends_le hxy := m.unit.down _ _ hxy
  rel_trans hxy hyz :=
    m.mult.down _ _ ⟨m.endo.toFun _, ⟨_, hyz, fun _ h => h⟩, hxy⟩

private def ofCoarsening (A : PreordObj)
    (P : CoarseningPreorder A) : KleisliMonad downsetMonad A where
  endo :=
    { toFun := fun y =>
        { mem := fun x => P.rel x y
          down_closed := fun hxy hyz => P.rel_trans (P.extends_le hxy) hyz }
      monotone := fun hy _ hx => P.rel_trans hx (P.extends_le hy) }
  unit := ⟨fun _ _ h => P.extends_le h⟩
  mult := ⟨fun _ _ ⟨_, ⟨_, hyz, hUy⟩, hxU⟩ => P.rel_trans (hUy _ hxU) hyz⟩
  unit_left := Subsingleton.elim (α := PLift _) _ _
  unit_right := Subsingleton.elim (α := PLift _) _ _
  assoc := Subsingleton.elim (α := PLift _) _ _

private lemma kleisli_ext {A : PreordObj}
    {m₁ m₂ : KleisliMonad downsetMonad A}
    (h : m₁.endo = m₂.endo) : m₁ = m₂ := by
  cases m₁
  cases m₂
  simp only at h
  subst h
  congr
  · exact Subsingleton.elim (α := PLift _) _ _
  · exact Subsingleton.elim (α := PLift _) _ _

private lemma left_inv (A : PreordObj) (m : KleisliMonad downsetMonad A) :
    ofCoarsening A (toCoarsening A m) = m := by
  apply kleisli_ext
  cases m with
  | mk endo unit mult ul ur assoc =>
    cases endo with
    | mk toFun mono =>
      change MonotoneMap.mk _ _ = MonotoneMap.mk toFun mono
      congr 1

private lemma right_inv (A : PreordObj) (P : CoarseningPreorder A) :
    toCoarsening A (ofCoarsening A P) = P := by
  cases P
  rfl

end OMA.P_mo_303715_R1_H1

theorem OMA.solution : OMA.R_mo_303715_R1.H1 := by
  intro A
  refine ⟨⟨OMA.P_mo_303715_R1_H1.toCoarsening A,
    OMA.P_mo_303715_R1_H1.ofCoarsening A,
    OMA.P_mo_303715_R1_H1.left_inv A,
    OMA.P_mo_303715_R1_H1.right_inv A⟩, ?_⟩
  intro m x y
  rfl
