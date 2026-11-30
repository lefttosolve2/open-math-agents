import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H2_R1

/-!
Invariance of the Tate-Shafarevich group (and in particular its 2-torsion subgroup)
under admissible rational Weierstrass variable changes.
-/

open CategoryTheory WeierstrassCurve

section ShaFunctoriality

universe u v

variable {K : Type u} [Field K]

private lemma topRep_hom_eq_of_apply {G : Type u} [Monoid G] {A B : TopRep ℤ G}
    {f g : A ⟶ B} (h : ∀ x, f.hom x = g.hom x) : f = g := by
  apply TopRep.hom_ext
  cases hf : f.hom with
  | mk f' _ =>
    cases hg : g.hom with
    | mk g' _ =>
      congr 1
      cases f' with
      | mk f1 _ =>
        cases g' with
        | mk g1 _ =>
          congr 1
          cases f1 with
          | mk f2 _ =>
            cases g1 with
            | mk g2 _ =>
              congr 1
              cases f2 with
              | mk f3 _ =>
                cases g2 with
                | mk g3 _ =>
                  congr 1
                  funext x
                  have hx := h x
                  rw [hf, hg] at hx
                  exact hx

private noncomputable def cohomIsoOfTopRepIso {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {A B : TopRep ℤ G} (e : A ≅ B) (n : ℕ) :
    continuousCohomology n A ≅ continuousCohomology n B where
  hom := ContinuousCohomology.map (ContinuousMonoidHom.id G) (f := e.hom) n
  inv := ContinuousCohomology.map (ContinuousMonoidHom.id G) (f := e.inv) n
  hom_inv_id := by
    have h := ContinuousCohomology.map_comp
      (ContinuousMonoidHom.id G) (ContinuousMonoidHom.id G) (X := A) (Y := B) (Z := A)
      e.hom e.inv n
    rw [← h]
    convert ContinuousCohomology.map_id A n using 1
    congr 1
    apply topRep_hom_eq_of_apply
    intro x
    exact congrArg (fun k => k.hom x) e.hom_inv_id
  inv_hom_id := by
    have h := ContinuousCohomology.map_comp
      (ContinuousMonoidHom.id G) (ContinuousMonoidHom.id G) (X := B) (Y := A) (Z := B)
      e.inv e.hom n
    rw [← h]
    convert ContinuousCohomology.map_id B n using 1
    congr 1
    apply topRep_hom_eq_of_apply
    intro x
    exact congrArg (fun k => k.hom x) e.inv_hom_id

private lemma map_tateShafarevich_comm {G H : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (φ : H →ₜ* G) {A B : TopRep ℤ G} (e : A ≅ B) (n : ℕ) :
    CategoryStruct.comp
        (ContinuousCohomology.map (ContinuousMonoidHom.id G) (f := e.hom) n)
        (ContinuousCohomology.map φ (𝟙 _) n) =
      CategoryStruct.comp
        (ContinuousCohomology.map φ (𝟙 _) n)
        (ContinuousCohomology.map (ContinuousMonoidHom.id H)
          (f := (TopRep.resFunctor φ.toMonoidHom).map e.hom) n) := by
  have h1 := ContinuousCohomology.map_comp (ContinuousMonoidHom.id G) φ
    (X := A) (Y := B) (Z := TopRep.res φ.toMonoidHom B) e.hom (𝟙 _) n
  have h2 := ContinuousCohomology.map_comp φ (ContinuousMonoidHom.id H)
    (X := A) (Y := TopRep.res φ.toMonoidHom A) (Z := TopRep.res φ.toMonoidHom B)
    (𝟙 _) ((TopRep.resFunctor φ.toMonoidHom).map e.hom) n
  have hmid :
      ContinuousCohomology.map ((ContinuousMonoidHom.id G).comp φ)
          (CategoryStruct.comp ((TopRep.resFunctor φ.toMonoidHom).map e.hom)
            (𝟙 (TopRep.res φ.toMonoidHom B))) n =
        ContinuousCohomology.map (φ.comp (ContinuousMonoidHom.id H))
          (CategoryStruct.comp
            ((TopRep.resFunctor (ContinuousMonoidHom.id H).toMonoidHom).map
              (𝟙 (TopRep.res φ.toMonoidHom A)))
            ((TopRep.resFunctor φ.toMonoidHom).map e.hom)) n := by
    have hφ : (ContinuousMonoidHom.id G).comp φ = φ.comp (ContinuousMonoidHom.id H) := by
      ext x; rfl
    congr 1
  exact h1.symm.trans (hmid.trans h2)

private lemma mem_tateShafarevich_iff_of_iso {V : Type v} (f : V → Type u)
    [∀ v, Field (f v)] [∀ v, Algebra K (f v)]
    {A B : TopRep ℤ (Field.absoluteGaloisGroup K)} (e : A ≅ B) (n : ℕ)
    (x : continuousCohomology n A) :
    (cohomIsoOfTopRepIso e n).hom.hom x ∈ ContinuousCohomology.tateShafarevich f B n ↔
      x ∈ ContinuousCohomology.tateShafarevich f A n := by
  simp only [ContinuousCohomology.mem_tateShafarevich]
  constructor
  · intro h v
    let φ : Field.absoluteGaloisGroup (f v) →ₜ* Field.absoluteGaloisGroup K :=
      Field.absoluteGaloisGroup.map (algebraMap K (f v))
    let eres := (TopRep.resFunctor φ.toMonoidHom).mapIso e
    let isoRes := cohomIsoOfTopRepIso eres n
    have hcomm := map_tateShafarevich_comm φ e n
    have happ : (ContinuousCohomology.map φ (𝟙 _) n).hom
          ((ContinuousCohomology.map (ContinuousMonoidHom.id _) (f := e.hom) n).hom x) =
        isoRes.hom.hom ((ContinuousCohomology.map φ (𝟙 _) n).hom x) :=
      congrArg (fun g => g.hom x) hcomm
    have h0 : isoRes.hom.hom ((ContinuousCohomology.map φ (𝟙 _) n).hom x) = 0 := by
      rw [← happ]
      exact h v
    have hinv := congrArg (fun z => isoRes.inv.hom z) h0
    have hid : isoRes.inv.hom
          (isoRes.hom.hom ((ContinuousCohomology.map φ (𝟙 _) n).hom x)) =
        (ContinuousCohomology.map φ (𝟙 _) n).hom x :=
      congrArg (fun g => g.hom ((ContinuousCohomology.map φ (𝟙 _) n).hom x))
        isoRes.hom_inv_id
    rw [hid, map_zero] at hinv
    exact hinv
  · intro h v
    let φ : Field.absoluteGaloisGroup (f v) →ₜ* Field.absoluteGaloisGroup K :=
      Field.absoluteGaloisGroup.map (algebraMap K (f v))
    let eres := (TopRep.resFunctor φ.toMonoidHom).mapIso e
    let isoRes := cohomIsoOfTopRepIso eres n
    have hcomm := map_tateShafarevich_comm φ e n
    have happ : (ContinuousCohomology.map φ (𝟙 _) n).hom
          ((ContinuousCohomology.map (ContinuousMonoidHom.id _) (f := e.hom) n).hom x) =
        isoRes.hom.hom ((ContinuousCohomology.map φ (𝟙 _) n).hom x) :=
      congrArg (fun g => g.hom x) hcomm
    change (ContinuousCohomology.map φ (𝟙 _) n).hom
        ((ContinuousCohomology.map (ContinuousMonoidHom.id _) (f := e.hom) n).hom x) = 0
    rw [happ, h v]
    exact map_zero _

private noncomputable def tateShafarevichAddEquivOfIso [NumberField K]
    {W₁ W₂ : WeierstrassCurve.Affine K}
    (e : W₁.galoisRepresentation ≅ W₂.galoisRepresentation) :
    W₁.tateShafarevich ≃+ W₂.tateShafarevich := by
  let iso := cohomIsoOfTopRepIso e 1
  let f : continuousCohomology 1 W₁.galoisRepresentation →+
      continuousCohomology 1 W₂.galoisRepresentation :=
    iso.hom.hom.toAddMonoidHom
  let g : continuousCohomology 1 W₂.galoisRepresentation →+
      continuousCohomology 1 W₁.galoisRepresentation :=
    iso.inv.hom.toAddMonoidHom
  have hfg : ∀ x, g (f x) = x := fun x => congrArg (fun h => h.hom x) iso.hom_inv_id
  have hgf : ∀ y, f (g y) = y := fun y => congrArg (fun h => h.hom y) iso.inv_hom_id
  have hmem : ∀ x, f x ∈ W₂.tateShafarevich ↔ x ∈ W₁.tateShafarevich := by
    intro x
    change ((cohomIsoOfTopRepIso e 1).hom.hom x ∈
          ContinuousCohomology.tateShafarevich (fun v : NumberField.InfinitePlace K => v.Completion)
            W₂.galoisRepresentation 1 ∧
        (cohomIsoOfTopRepIso e 1).hom.hom x ∈
          ContinuousCohomology.tateShafarevich
            (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) =>
              v.adicCompletion K) W₂.galoisRepresentation 1) ↔
      (x ∈ ContinuousCohomology.tateShafarevich (fun v : NumberField.InfinitePlace K => v.Completion)
            W₁.galoisRepresentation 1 ∧
        x ∈ ContinuousCohomology.tateShafarevich
            (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) =>
              v.adicCompletion K) W₁.galoisRepresentation 1)
    rw [mem_tateShafarevich_iff_of_iso _ e 1 x, mem_tateShafarevich_iff_of_iso _ e 1 x]
  exact
    { toFun := fun x => ⟨f x.1, (hmem x.1).mpr x.2⟩
      invFun := fun y => ⟨g y.1, (hmem (g y.1)).mp (by rw [hgf]; exact y.2)⟩
      left_inv := fun x => Subtype.ext (hfg x.1)
      right_inv := fun y => Subtype.ext (hgf y.1)
      map_add' := fun x y => Subtype.ext (f.map_add x.1 y.1) }

end ShaFunctoriality

section PointVariableChange

open WeierstrassCurve.Affine

variable {F : Type*} [Field F]

private def vcX (C : VariableChange F) (x : F) : F :=
  (C.u : F) ^ 2 * x + C.r

private def vcY (C : VariableChange F) (x y : F) : F :=
  (C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t

private lemma vcX_inj (C : VariableChange F) {x₁ x₂ : F} (h : vcX C x₁ = vcX C x₂) :
    x₁ = x₂ := by
  have hu : ((C.u : F) ^ 2) ≠ 0 := pow_ne_zero 2 C.u.ne_zero
  simp only [vcX] at h
  exact mul_left_cancel₀ hu (add_right_cancel h)

private lemma vcX_inv (C : VariableChange F) (x : F) :
    vcX C (vcX C⁻¹ x) = x := by
  simp only [vcX, VariableChange.inv_def, Units.val_inv_eq_inv_val]
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  field_simp [hu]
  ring

private lemma vcY_inv (C : VariableChange F) (x y : F) :
    vcY C (vcX C⁻¹ x) (vcY C⁻¹ x y) = y := by
  simp only [vcX, vcY, VariableChange.inv_def, Units.val_inv_eq_inv_val]
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  field_simp [hu]
  ring

private lemma vcX_inv' (C : VariableChange F) (x : F) :
    vcX C⁻¹ (vcX C x) = x := by
  simpa using vcX_inv C⁻¹ x

private lemma vcY_inv' (C : VariableChange F) (x y : F) :
    vcY C⁻¹ (vcX C x) (vcY C x y) = y := by
  simpa using vcY_inv C⁻¹ x y

private lemma equation_vc (W : WeierstrassCurve.Affine F) (C : VariableChange F) (x y : F) :
    (C • W).Equation x y ↔ W.Equation (vcX C x) (vcY C x y) := by
  rw [WeierstrassCurve.Affine.equation_iff', WeierstrassCurve.Affine.equation_iff']
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hu6 : (C.u : F) ^ 6 ≠ 0 := pow_ne_zero 6 hu
  have hmul :
      (C.u : F) ^ 6 *
          (y ^ 2 + (C • W).a₁ * x * y + (C • W).a₃ * y -
            (x ^ 3 + (C • W).a₂ * x ^ 2 + (C • W).a₄ * x + (C • W).a₆)) =
        (vcY C x y) ^ 2 + W.a₁ * (vcX C x) * (vcY C x y) + W.a₃ * (vcY C x y) -
          ((vcX C x) ^ 3 + W.a₂ * (vcX C x) ^ 2 + W.a₄ * (vcX C x) + W.a₆) := by
    simp only [vcX, vcY, WeierstrassCurve.variableChange_def, Units.val_inv_eq_inv_val]
    field_simp [hu]
    ring
  rw [← hmul, mul_eq_zero, or_iff_right_of_imp (fun h => absurd h hu6)]

private lemma isElliptic_vc (W : WeierstrassCurve.Affine F) [hW : W.IsElliptic]
    (C : VariableChange F) : (C • W).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.variableChange_Δ]
  exact (C.u⁻¹ ^ 12).isUnit.mul (W.isElliptic_iff.mp hW)

private lemma nonsingular_vc (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (C : VariableChange F) (x y : F) :
    (C • W).Nonsingular x y ↔ W.Nonsingular (vcX C x) (vcY C x y) := by
  have : (C • W).IsElliptic := isElliptic_vc W C
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular,
      ← WeierstrassCurve.Affine.equation_iff_nonsingular]
  exact equation_vc W C x y

private lemma negY_vc (W : WeierstrassCurve.Affine F) (C : VariableChange F) (x y : F) :
    W.negY (vcX C x) (vcY C x y) = vcY C x ((C • W).negY x y) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [WeierstrassCurve.Affine.negY, vcX, vcY, WeierstrassCurve.variableChange_def,
    Units.val_inv_eq_inv_val]
  field_simp [hu]
  ring

private lemma addX_vc (W : WeierstrassCurve.Affine F) (C : VariableChange F)
    (x₁ x₂ L : F) :
    W.addX (vcX C x₁) (vcX C x₂) ((C.u : F) * L + C.s) =
      vcX C ((C • W).addX x₁ x₂ L) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [WeierstrassCurve.Affine.addX, vcX, WeierstrassCurve.variableChange_def,
    Units.val_inv_eq_inv_val]
  field_simp [hu]
  ring

private lemma addY_vc (W : WeierstrassCurve.Affine F) (C : VariableChange F)
    (x₁ x₂ y₁ L : F) :
    W.addY (vcX C x₁) (vcX C x₂) (vcY C x₁ y₁) ((C.u : F) * L + C.s) =
      vcY C ((C • W).addX x₁ x₂ L) ((C • W).addY x₁ x₂ y₁ L) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, vcX, vcY,
    WeierstrassCurve.variableChange_def, Units.val_inv_eq_inv_val]
  field_simp [hu]
  ring

private lemma eq_of_equation_same_x (W : WeierstrassCurve.Affine F) {x y₁ y₂ : F}
    (h₁ : W.Equation x y₁) (h₂ : W.Equation x y₂) (hne : y₁ ≠ W.negY x y₂) :
    y₁ = y₂ := by
  rw [WeierstrassCurve.Affine.equation_iff'] at h₁ h₂
  have hprod : (y₁ - y₂) * (y₁ - W.negY x y₂) = 0 := by
    simp only [WeierstrassCurve.Affine.negY]
    linear_combination h₁ - h₂
  rcases mul_eq_zero.mp hprod with h | h
  · exact sub_eq_zero.mp h
  · exact absurd (sub_eq_zero.mp h) hne

private lemma evalEval_polynomialY_vc (W : WeierstrassCurve.Affine F) (C : VariableChange F)
    (x y : F) :
    W.polynomialY.evalEval (vcX C x) (vcY C x y) =
      (C.u : F) ^ 3 * (C • W).polynomialY.evalEval x y := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [WeierstrassCurve.Affine.evalEval_polynomialY, vcX, vcY,
    WeierstrassCurve.variableChange_def, Units.val_inv_eq_inv_val]
  field_simp [hu]
  ring

private lemma evalEval_polynomialX_vc (W : WeierstrassCurve.Affine F) (C : VariableChange F)
    (x y : F) :
    -W.polynomialX.evalEval (vcX C x) (vcY C x y) =
      (C.u : F) ^ 4 * (-(C • W).polynomialX.evalEval x y) +
        (C.u : F) ^ 3 * C.s * (C • W).polynomialY.evalEval x y := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [WeierstrassCurve.Affine.evalEval_polynomialX,
    WeierstrassCurve.Affine.evalEval_polynomialY, vcX, vcY,
    WeierstrassCurve.variableChange_def, Units.val_inv_eq_inv_val]
  field_simp [hu]
  ring

private lemma slope_vc [DecidableEq F] (W : WeierstrassCurve.Affine F) (C : VariableChange F)
    {x₁ x₂ y₁ y₂ : F} (h₁ : (C • W).Equation x₁ y₁) (h₂ : (C • W).Equation x₂ y₂)
    (hxy : ¬ (x₁ = x₂ ∧ y₁ = (C • W).negY x₂ y₂)) :
    W.slope (vcX C x₁) (vcX C x₂) (vcY C x₁ y₁) (vcY C x₂ y₂) =
      (C.u : F) * (C • W).slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ (C • W).negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
    have hy12 : y₁ = y₂ := eq_of_equation_same_x (C • W) h₁ h₂ hy
    subst hy12
    have hy' : vcY C x₁ y₁ ≠ W.negY (vcX C x₁) (vcY C x₁ y₁) := by
      intro heq
      rw [negY_vc] at heq
      apply hy
      simp only [vcY] at heq
      have hu3 : (C.u : F) ^ 3 ≠ 0 := pow_ne_zero 3 hu
      exact mul_left_cancel₀ hu3 (add_right_cancel (add_right_cancel heq))
    have hD : (C • W).polynomialY.evalEval x₁ y₁ ≠ 0 := by
      rw [WeierstrassCurve.Affine.evalEval_polynomialY]
      intro hzero
      apply hy
      simp only [WeierstrassCurve.Affine.negY]
      linear_combination hzero
    rw [WeierstrassCurve.Affine.slope_of_Y_ne_eq_evalEval rfl hy',
        WeierstrassCurve.Affine.slope_of_Y_ne_eq_evalEval rfl hy,
        evalEval_polynomialX_vc, evalEval_polynomialY_vc]
    field_simp [hu, hD]
  · have hx' : vcX C x₁ ≠ vcX C x₂ := fun h => hx (vcX_inj C h)
    have hdx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hdx' : vcX C x₁ - vcX C x₂ ≠ 0 := sub_ne_zero.mpr hx'
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx', WeierstrassCurve.Affine.slope_of_X_ne hx]
    simp only [vcX, vcY] at hdx' ⊢
    field_simp [hu, hdx, hdx']
    ring

private noncomputable def pointCast [DecidableEq F] {W₁ W₂ : WeierstrassCurve.Affine F}
    (h : W₁ = W₂) : W₁.Point ≃+ W₂.Point := by
  subst h
  exact AddEquiv.refl _

private lemma pointCast_some [DecidableEq F] {W₁ W₂ : WeierstrassCurve.Affine F}
    (h : W₁ = W₂) (x y : F) (hn : W₁.Nonsingular x y) :
    pointCast h (Point.some x y hn) = Point.some x y (h ▸ hn) := by
  subst h
  rfl

private noncomputable def pointVC [DecidableEq F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (C : VariableChange F) : (C • W).Point →+ W.Point where
  toFun P := match P with
    | 0 => 0
    | Point.some x y h => Point.some (vcX C x) (vcY C x y) ((nonsingular_vc W C x y).mp h)
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).negY x₂ y₂
    · have hxy' : vcX C x₁ = vcX C x₂ ∧ vcY C x₁ y₁ = W.negY (vcX C x₂) (vcY C x₂ y₂) :=
        ⟨congrArg (vcX C) hxy.1, by rw [hxy.1, hxy.2, negY_vc]⟩
      change (match (Point.some _ _ h₁) + (Point.some _ _ h₂) with
        | 0 => 0
        | Point.some x y h => Point.some (vcX C x) (vcY C x y) ((nonsingular_vc W C x y).mp h)) =
        Point.some _ _ _ + Point.some _ _ _
      rw [Point.add_of_Y_eq hxy.1 hxy.2, Point.add_of_Y_eq hxy'.1 hxy'.2]
    · have hxy' : ¬ (vcX C x₁ = vcX C x₂ ∧ vcY C x₁ y₁ = W.negY (vcX C x₂) (vcY C x₂ y₂)) := by
        rintro ⟨hx, hy⟩
        have hx' := vcX_inj C hx
        rw [hx', negY_vc] at hy
        simp only [vcY] at hy
        have hu3 : (C.u : F) ^ 3 ≠ 0 := pow_ne_zero 3 C.u.ne_zero
        exact hxy ⟨hx', mul_left_cancel₀ hu3 (add_right_cancel (add_right_cancel hy))⟩
      change (match (Point.some _ _ h₁) + (Point.some _ _ h₂) with
        | 0 => 0
        | Point.some x y h => Point.some (vcX C x) (vcY C x y) ((nonsingular_vc W C x y).mp h)) =
        Point.some _ _ _ + Point.some _ _ _
      rw [Point.add_some hxy, Point.add_some hxy']
      dsimp only
      simp only [Point.some.injEq]
      exact ⟨by rw [slope_vc W C h₁.1 h₂.1 hxy, addX_vc],
             by rw [slope_vc W C h₁.1 h₂.1 hxy, addY_vc]⟩

private noncomputable def pointVCEquiv [DecidableEq F] (W : WeierstrassCurve.Affine F)
    [W.IsElliptic] (C : VariableChange F) : (C • W).Point ≃+ W.Point := by
  haveI : (C • W).IsElliptic := isElliptic_vc W C
  let f : (C • W).Point →+ W.Point := pointVC W C
  let g : W.Point →+ (C • W).Point :=
    (pointVC (C • W) C⁻¹).comp (pointCast (inv_smul_smul C W).symm).toAddMonoidHom
  exact
    { toFun := f
      invFun := g
      left_inv := by
        rintro (_ | ⟨x, y, h⟩)
        · change g (f 0) = 0
          rw [map_zero, map_zero]
        · change pointVC (C • W) C⁻¹
            (pointCast (inv_smul_smul C W).symm (Point.some (vcX C x) (vcY C x y) _)) = _
          rw [pointCast_some]
          simp only [pointVC, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Point.some.injEq]
          exact ⟨vcX_inv' C x, vcY_inv' C x y⟩
      right_inv := by
        rintro (_ | ⟨x, y, h⟩)
        · change f (g 0) = 0
          rw [map_zero, map_zero]
        · change pointVC W C (pointVC (C • W) C⁻¹
            (pointCast (inv_smul_smul C W).symm (Point.some x y h))) = _
          rw [pointCast_some]
          simp only [pointVC, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Point.some.injEq]
          exact ⟨vcX_inv C x, vcY_inv C x y⟩
      map_add' := f.map_add }

end PointVariableChange

section GaloisRepIso

open WeierstrassCurve.Affine
open scoped Classical

private lemma isElliptic_baseChange (E : WeierstrassCurve.Affine ℚ) [hE : E.IsElliptic] :
    (E⁄(AlgebraicClosure ℚ)).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff] at hE ⊢
  change IsUnit ((E.map (algebraMap ℚ (AlgebraicClosure ℚ))).Δ)
  rw [WeierstrassCurve.map_Δ]
  exact hE.map (algebraMap ℚ (AlgebraicClosure ℚ))

private lemma baseChange_variableChange_affine (E : WeierstrassCurve.Affine ℚ)
    (C : VariableChange ℚ) :
    (C.map (algebraMap ℚ (AlgebraicClosure ℚ))) • (E⁄(AlgebraicClosure ℚ)) =
      (C • E)⁄(AlgebraicClosure ℚ) :=
  congrArg WeierstrassCurve.toAffine
    (WeierstrassCurve.map_variableChange (W := (E : WeierstrassCurve ℚ)) C
      (algebraMap ℚ (AlgebraicClosure ℚ)))

private lemma vcX_map_gal (C : VariableChange ℚ) (σ : Field.absoluteGaloisGroup ℚ)
    (x : AlgebraicClosure ℚ) :
    σ.toAlgHom (vcX (C.map (algebraMap ℚ (AlgebraicClosure ℚ))) x) =
      vcX (C.map (algebraMap ℚ (AlgebraicClosure ℚ))) (σ.toAlgHom x) := by
  have hfix : ∀ q : ℚ,
      σ.toAlgHom (algebraMap ℚ (AlgebraicClosure ℚ) q) = algebraMap ℚ (AlgebraicClosure ℚ) q :=
    fun q => σ.toAlgHom.commutes q
  simp only [vcX, VariableChange.map, Units.coe_map, MonoidHom.coe_coe,
    map_add, map_mul, map_pow, hfix]

private lemma vcY_map_gal (C : VariableChange ℚ) (σ : Field.absoluteGaloisGroup ℚ)
    (x y : AlgebraicClosure ℚ) :
    σ.toAlgHom (vcY (C.map (algebraMap ℚ (AlgebraicClosure ℚ))) x y) =
      vcY (C.map (algebraMap ℚ (AlgebraicClosure ℚ))) (σ.toAlgHom x) (σ.toAlgHom y) := by
  have hfix : ∀ q : ℚ,
      σ.toAlgHom (algebraMap ℚ (AlgebraicClosure ℚ) q) = algebraMap ℚ (AlgebraicClosure ℚ) q :=
    fun q => σ.toAlgHom.commutes q
  simp only [vcY, VariableChange.map, Units.coe_map, MonoidHom.coe_coe,
    map_add, map_mul, map_pow, hfix]

private noncomputable def geomPointVCEquiv (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (C : VariableChange ℚ) :
    ((C • E)⁄(AlgebraicClosure ℚ)).Point ≃+ (E⁄(AlgebraicClosure ℚ)).Point := by
  haveI : (E⁄(AlgebraicClosure ℚ)).IsElliptic := isElliptic_baseChange E
  exact (pointCast (baseChange_variableChange_affine E C).symm).trans
    (pointVCEquiv (E⁄(AlgebraicClosure ℚ)) (C.map (algebraMap ℚ (AlgebraicClosure ℚ))))

private lemma geomPointVCEquiv_comm (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (C : VariableChange ℚ) (σ : Field.absoluteGaloisGroup ℚ)
    (P : ((C • E)⁄(AlgebraicClosure ℚ)).Point) :
    geomPointVCEquiv E C (Point.map (W' := C • E) σ.toAlgHom P) =
      Point.map (W' := E) σ.toAlgHom (geomPointVCEquiv E C P) := by
  let F := AlgebraicClosure ℚ
  have : (E⁄F).IsElliptic := isElliptic_baseChange E
  let Cf : VariableChange F := C.map (algebraMap ℚ F)
  have he_some : ∀ (x y : F) (h : ((C • E)⁄F).Nonsingular x y),
      geomPointVCEquiv E C (Point.some x y h) =
        Point.some (vcX Cf x) (vcY Cf x y)
          ((nonsingular_vc (E⁄F) Cf x y).mp ((baseChange_variableChange_affine E C).symm ▸ h)) := by
    intro x y h
    change pointVC (E⁄F) Cf
      (pointCast (baseChange_variableChange_affine E C).symm (Point.some x y h)) = _
    rw [pointCast_some]
    rfl
  cases P with
  | zero =>
    change geomPointVCEquiv E C 0 = Point.map (W' := E) σ.toAlgHom (geomPointVCEquiv E C 0)
    rw [map_zero]
    rfl
  | some x y h =>
    rw [Point.map_some, he_some, he_some, Point.map_some]
    simp only [Point.some.injEq]
    exact ⟨(vcX_map_gal C σ x).symm, (vcY_map_gal C σ x y).symm⟩

private lemma geomPointVCEquiv_symm_comm (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (C : VariableChange ℚ) (σ : Field.absoluteGaloisGroup ℚ)
    (Q : (E⁄(AlgebraicClosure ℚ)).Point) :
    (geomPointVCEquiv E C).symm (Point.map (W' := E) σ.toAlgHom Q) =
      Point.map (W' := C • E) σ.toAlgHom ((geomPointVCEquiv E C).symm Q) := by
  apply (geomPointVCEquiv E C).injective
  rw [(geomPointVCEquiv E C).apply_symm_apply, geomPointVCEquiv_comm,
      (geomPointVCEquiv E C).apply_symm_apply]

private noncomputable def galoisRepIso (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (C : VariableChange ℚ) :
    (C • E).galoisRepresentation ≅ E.galoisRepresentation := by
  let A := (C • E).galoisRepresentation
  let B := E.galoisRepresentation
  haveI : DiscreteTopology A := ⟨rfl⟩
  haveI : DiscreteTopology B := ⟨rfl⟩
  let fMap : ContIntertwiningMap A.ρ B.ρ :=
    { toLinearMap := (geomPointVCEquiv E C).toAddMonoidHom.toIntLinearMap
      cont := continuous_of_discreteTopology
      isIntertwining' := fun σ => by
        apply ContinuousLinearMap.ext
        intro P
        exact geomPointVCEquiv_comm E C σ P }
  let gMap : ContIntertwiningMap B.ρ A.ρ :=
    { toLinearMap := (geomPointVCEquiv E C).symm.toAddMonoidHom.toIntLinearMap
      cont := continuous_of_discreteTopology
      isIntertwining' := fun σ => by
        apply ContinuousLinearMap.ext
        intro Q
        exact geomPointVCEquiv_symm_comm E C σ Q }
  exact
    { hom := ConcreteCategory.ofHom (C := TopRep ℤ (Field.absoluteGaloisGroup ℚ)) (X := A) (Y := B) fMap
      inv := ConcreteCategory.ofHom (C := TopRep ℤ (Field.absoluteGaloisGroup ℚ)) (X := B) (Y := A) gMap
      hom_inv_id := by
        apply topRep_hom_eq_of_apply
        intro P
        exact (geomPointVCEquiv E C).symm_apply_apply P
      inv_hom_id := by
        apply topRep_hom_eq_of_apply
        intro Q
        exact (geomPointVCEquiv E C).apply_symm_apply Q }

end GaloisRepIso

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H2_R1.H1 := by
  intro E hE C hfin
  let e : (C • E).tateShafarevich ≃+ E.tateShafarevich :=
    tateShafarevichAddEquivOfIso (galoisRepIso E C)
  let e2 : {x : (C • E).tateShafarevich // (2 : ℕ) • x = 0} ≃
      {x : E.tateShafarevich // (2 : ℕ) • x = 0} :=
    { toFun := fun x => ⟨e x.1, by rw [← map_nsmul, x.2, map_zero]⟩
      invFun := fun y => ⟨e.symm y.1, by rw [← map_nsmul, y.2, map_zero]⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
  exact Finite.of_equiv _ e2
