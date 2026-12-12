import OMAStatements.S_mo_369948

open CategoryTheory Limits Opposite Functor Category ConcreteCategory Quiver.Hom

/- Part 1: if L' is iso to Hom(b,-), the unit of 1_b in the pointwise colimit formula
comes from some a, giving a retraction b -> i a; conversely a retract makes Hom(b,-)
a pointwise left Kan extension of its restriction. Part 2: codensity of i makes Hom(b,-)
a pointwise right Kan extension of its restriction; Kan extensions are unique up to iso. -/
theorem OMA.solution : type_of% @OMA.S_mo_369948.main :=
  ⟨fun i _ _ b L α _ => ⟨fun ⟨φ⟩ =>
    let ⟨j, y, h⟩ := Types.jointly_surjective_of_isColimit
      (isPointwiseLeftKanExtensionOfIsLeftKanExtension L α b) (φ.inv.app b (𝟙 _))
    ⟨j.left, ⟨φ.hom.app _ (α.app _ y), j.hom, by
      simpa using congrArg (φ.hom.app b) (show L.map j.hom (α.app _ y) = _ from h)⟩⟩,
   fun ⟨a, ⟨R⟩⟩ => ⟨@leftKanExtensionUnique _ _ _ _ _ _ L _ _ α _ _ _
    (LeftExtension.IsPointwiseLeftKanExtension.isLeftKanExtension (E := .mk _ (𝟙 _)) fun c =>
      { desc s := ↾fun v => s.ι.app (.mk (R.r ≫ v)) R.i
        fac s j := by
          ext u
          exact (show s.ι.app j (R.i ≫ i.map (i.preimage (R.r ≫ u))) = _ from
            congr_hom (s.w (CostructuredArrow.homMk (f := .mk _) (i.preimage (R.r ≫ u)) (by simp; exact assoc ..))) R.i).symm.trans (by simp)
        uniq s m hm := by
          ext v
          exact (congrArg m (R.retract_assoc v)).symm.trans (congr_hom (hm (.mk (R.r ≫ v))) R.i) })⟩⟩,
  fun i _ _ _ b L α _ => ⟨@rightKanExtensionUnique _ _ _ _ _ _ L _ _ α _ _ _
    (RightExtension.IsPointwiseRightKanExtension.isRightKanExtension (E := .mk _ (𝟙 _)) fun c =>
      let D := i.op.denseAt (op c)
      IsLimit.ofExistsUnique fun s =>
      ⟨↾fun x => (D.desc ⟨op b,
          { app j := (s.π.app (.mk j.hom.unop) x).op
            naturality j j' φ := unop_inj ((congr_hom (s.w (StructuredArrow.homMk (f := .mk _) (f' := .mk _) φ.left.unop
              (congrArg (·.unop) (CostructuredArrow.w φ)))) x).trans (id_comp _).symm) }⟩).unop, fun j => by
          ext x
          exact (congrArg (_ ≫ ·) (comp_id _).symm).trans
            (congrArg unop (D.fac _ (.mk (Y := op j.right) j.hom.op))),
        fun m hm => by
          ext x
          refine op_inj (D.hom_ext fun J => ?_)
          erw [D.fac]
          exact unop_inj ((congrArg (m x ≫ ·) (comp_id _)).trans (congr_hom (hm (.mk J.hom.unop)) x)) ⟩)⟩⟩
