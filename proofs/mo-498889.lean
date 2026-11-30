import OMAStatements.S_mo_498889

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits CategoryTheory.Category

theorem OMA.solution : type_of% @OMA.S_mo_498889.main := by
  constructor
  · intro E B _ _ p a b c f g hg
    rw [p.map_comp]
    exact ⟨fun hf => inferInstance, fun h =>
      IsStronglyCartesian.of_comp p (f := p.map f) (g := p.map g) (φ := f) (ψ := g)⟩
  · intro C _ a b f
    have right_eq {x y : Arrow C} {φ : x ⟶ y} {r : x.right ⟶ y.right}
        (hr : Arrow.rightFunc.IsHomLift r φ) : φ.right = r :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ Arrow.rightFunc x y r φ hr).symm
    constructor
    · intro h
      let makeArrow (s : PullbackCone b.hom f.right) : Arrow.mk s.snd ⟶ b :=
        Arrow.homMk s.fst f.right s.condition
      letI (s : PullbackCone b.hom f.right) :
          Arrow.rightFunc.IsHomLift (makeArrow s).right (makeArrow s) :=
        Functor.IsHomLift.map (p := Arrow.rightFunc) (makeArrow s)
      have hbase (s : PullbackCone b.hom f.right) :
          (makeArrow s).right = 𝟙 a.right ≫ f.right := by simp [makeArrow]
      let lift (s : PullbackCone b.hom f.right) : Arrow.mk s.snd ⟶ a :=
        IsStronglyCartesian.map Arrow.rightFunc f.right f (hbase s) (makeArrow s)
      refine IsPullback.of_isLimit (c := PullbackCone.mk f.left a.hom f.w)
        (PullbackCone.IsLimit.mk f.w (fun s => (lift s).left) ?_ ?_ ?_)
      · intro s
        exact congrArg (fun k : Arrow.mk s.snd ⟶ b => k.left)
          (IsStronglyCartesian.fac Arrow.rightFunc f.right f (hbase s) (makeArrow s))
      · intro s
        have hlift : Arrow.rightFunc.IsHomLift (𝟙 a.right) (lift s) := by
          exact IsStronglyCartesian.map_isHomLift Arrow.rightFunc f.right f (hbase s) (makeArrow s)
        have hr := right_eq hlift
        simpa [hr] using (lift s).w
      · intro s l hl hs
        let candidate : Arrow.mk s.snd ⟶ a := Arrow.homMk l (𝟙 _) (by simpa using hs)
        letI : Arrow.rightFunc.IsHomLift (𝟙 a.right) candidate :=
          Functor.IsHomLift.map (p := Arrow.rightFunc) candidate
        have hcomp : candidate ≫ f = makeArrow s := by
          apply Arrow.hom_ext
          · exact hl
          · simp [candidate, makeArrow]
        exact congrArg (fun k : Arrow.mk s.snd ⟶ a => k.left)
          (IsStronglyCartesian.map_uniq Arrow.rightFunc f.right f (hbase s)
            (makeArrow s) candidate hcomp)
    · intro h
      refine { toIsHomLift := Functor.IsHomLift.map f, universal_property' := ?_ }
      intro z g m hm
      have hr : m.right = g ≫ f.right := right_eq hm
      have hw : m.left ≫ b.hom = (z.hom ≫ g) ≫ f.right := by
        calc
          _ = z.hom ≫ m.right := m.w
          _ = z.hom ≫ (g ≫ f.right) := congrArg (z.hom ≫ ·) hr
          _ = _ := (assoc z.hom g f.right).symm
      let lift : z ⟶ a := Arrow.homMk (h.lift m.left (z.hom ≫ g) hw) g (by simp)
      refine ⟨lift, ⟨Functor.IsHomLift.map (p := Arrow.rightFunc) lift, ?_⟩, ?_⟩
      · apply Arrow.hom_ext
        · exact h.lift_fst m.left (z.hom ≫ g) hw
        · exact hr.symm
      · intro j ⟨hj, he⟩
        have hjr : j.right = g := right_eq hj
        apply Arrow.hom_ext
        · apply h.hom_ext
          · change j.left ≫ f.left = h.lift m.left (z.hom ≫ g) hw ≫ f.left
            rw [h.lift_fst]
            exact congrArg (fun k : z ⟶ b => k.left) he
          · change j.left ≫ a.hom = h.lift m.left (z.hom ≫ g) hw ≫ a.hom
            rw [h.lift_snd, ← hjr]
            exact j.w
        · exact hjr
