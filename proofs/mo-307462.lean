import OMAStatements.S_mo_307462

open CategoryTheory CategoryTheory.Limits

private abbrev Family := Discrete Bool ⥤ Type

private def seed (b : Discrete Bool) : Family :=
  Discrete.functor fun c => if c = b.as then Unit else Empty

private def fromSeed (X : Family) (b : Discrete Bool) (x : X.obj b) : seed b ⟶ X :=
  Discrete.natTrans fun c => ↾fun y =>
    if h : c = b then h.symm ▸ x else
      (show Empty from cast (by simp [seed, show c.as ≠ b.as from fun e => h (Discrete.ext e)]) y).elim

private theorem evaluationEnd (b : Discrete Bool) :
    Subsingleton (End ((evaluation (Discrete Bool) (Type)).obj b)) := by
  let E := (evaluation (Discrete Bool) (Type)).obj b
  have key : ∀ η : End E, η = 𝟙 E := by
    intro η
    apply NatTrans.ext
    funext X
    apply ConcreteCategory.hom_ext
    intro x
    let u : (seed b).obj b := cast (by simp [seed]) ()
    have hu : (fromSeed X b x).app b u = x := by
      simp [fromSeed, u]
    have hsub : Subsingleton ((seed b).obj b) := by
      simpa [seed] using (inferInstance : Subsingleton Unit)
    have h := CategoryTheory.congr_fun (η.naturality (fromSeed X b x)) u
    change η.app X ((fromSeed X b x).app b u) =
      (fromSeed X b x).app b (η.app (seed b) u) at h
    have hv : (η.app (seed b) u : (seed b).obj b) = u  := @Subsingleton.elim ((seed b).obj b) hsub _ _
    rw [hv, hu] at h
    exact h
  exact ⟨fun η θ => (key η).trans (key θ).symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_307462.main := by
  let l : Discrete Bool := ⟨false⟩
  let r : Discrete Bool := ⟨true⟩
  let F := (evaluation (Discrete Bool) (Type)).obj l
  let G := (evaluation (Discrete Bool) (Type)).obj r
  refine ⟨Family, inferInstance, F, G, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · have := evaluationEnd l
    have := evaluationEnd r
    exact ⟨
      { toFun := fun _ => 1
        invFun := fun _ => 1
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _
        map_mul' := fun _ _ => Subsingleton.elim _ _ }⟩
  · refine ⟨fun e => ?_⟩
    let X := seed l
    have x : F.obj X := cast (by simp [F, X, seed]) ()
    have y := e.hom.app X x
    exact (show Empty from cast (by simp [G, X, seed, l, r]) y).elim
