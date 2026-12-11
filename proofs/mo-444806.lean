import OMAStatements.S_mo_444806

-- Crux. For every super chart X, every real algebra A, and every real algebra
-- homomorphism f : X.functions →ₐ[ℝ] A satisfying f ∘ X.parity = f, there
-- exists a unique real algebra homomorphism g : (SmoothFunctions X.dim ⊗[ℝ]
-- X.weil.carrier) →ₐ[ℝ] A such that f = g ∘ (id ⊗ exterior augmentation),
-- where the quotient identifies the tensor factor ℝ with scalars.

open CategoryTheory OMA.S_mo_444806
open scoped TensorProduct

noncomputable section

namespace OMA

private abbrev Base {p : Bool} (X : FormalChart p) :=
  SmoothFunctions X.dim ⊗[ℝ] X.weil.carrier

private abbrev baseIn {p : Bool} (X : FormalChart p) : Base X →ₐ[ℝ] X.functions :=
  Algebra.TensorProduct.includeLeft

private def baseOut {p : Bool} (X : FormalChart p) : X.functions →ₐ[ℝ] Base X :=
  (Algebra.TensorProduct.rid ℝ ℝ (Base X)).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id ℝ (Base X))
      (ExteriorAlgebra.algebraMapInv : Grassmann X.oddDim →ₐ[ℝ] ℝ))

private theorem parity_ι (q : ℕ) (v : Fin q → ℝ) :
    grassmannParity q (ExteriorAlgebra.ι ℝ v) = -ExteriorAlgebra.ι ℝ v := by
  simp [grassmannParity]

private theorem aug_ι (q : ℕ) (v : Fin q → ℝ) :
    (ExteriorAlgebra.algebraMapInv : Grassmann q →ₐ[ℝ] ℝ) (ExteriorAlgebra.ι ℝ v) = 0 := by
  simp [ExteriorAlgebra.algebraMapInv]

private theorem baseOut_in {p : Bool} (X : FormalChart p) (x : Base X) :
    baseOut X (baseIn X x) = x := by
  simp [baseOut, Algebra.TensorProduct.includeLeft_apply]

private theorem baseOut_tmul {p : Bool} (X : FormalChart p) (a : Base X)
    (b : Grassmann X.oddDim) :
    baseOut X (a ⊗ₜ[ℝ] b) = (ExteriorAlgebra.algebraMapInv b : ℝ) • a := by
  simp [baseOut]

private theorem baseOut_parity {p : Bool} (X : FormalChart p) (x : X.functions) :
    baseOut X (X.parity x) = baseOut X x := by
  have h : (ExteriorAlgebra.algebraMapInv : Grassmann X.oddDim →ₐ[ℝ] ℝ).comp
      (grassmannParity X.oddDim) = ExteriorAlgebra.algebraMapInv := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    simp [parity_ι, aug_ι]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    change baseOut X (a ⊗ₜ[ℝ] grassmannParity X.oddDim b) = _
    rw [baseOut_tmul, baseOut_tmul]
    exact congrArg (fun r : ℝ => r • a) (AlgHom.congr_fun h b)

private theorem invariant_factor {p : Bool} (X : FormalChart p)
    {A : Type*} [Ring A] [Algebra ℝ A] (f : X.functions →ₐ[ℝ] A)
    (h : ∀ x, f (X.parity x) = f x) :
    f = (f.comp (baseIn X)).comp (baseOut X) := by
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro x
    change f (baseIn X x) = f (baseIn X (baseOut X (baseIn X x)))
    rw [baseOut_in]
  · apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    let z : X.functions := (1 : Base X) ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ v
    have hz : X.parity z = -z := by
      change (1 : Base X) ⊗ₜ[ℝ] grassmannParity X.oddDim (ExteriorAlgebra.ι ℝ v) = _
      rw [parity_ι, TensorProduct.tmul_neg]
    have hf := h z
    rw [hz] at hf
    have hf' : -f z = f z := (map_neg f z).symm.trans hf
    have hfz : f z = 0 := by
      have ht : (2 : ℝ) • f z = 0 := by
        rw [two_smul]
        exact (congrArg (fun a => a + f z) hf'.symm).trans (neg_add_cancel _)
      exact (smul_eq_zero.mp ht).resolve_left (by norm_num)
    change f z = f (baseIn X (baseOut X z))
    rw [show baseOut X z = 0 by simp [z, baseOut_tmul, aug_ι], map_zero, map_zero, hfz]

private theorem ordinaryParity (X : FormalChart true) :
    X.parity = AlgHom.id ℝ _ := by
  obtain ⟨n, q, W, h⟩ := X
  have hq : q = 0 := h rfl
  subst q
  have hp : grassmannParity 0 = AlgHom.id ℝ _ := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    have hv : v = 0 := Subsingleton.elim _ _
    change grassmannParity 0 (ExteriorAlgebra.ι ℝ v) = ExteriorAlgebra.ι ℝ v
    rw [hv, map_zero, map_zero]
  change Algebra.TensorProduct.map (AlgHom.id ℝ (SmoothFunctions n ⊗[ℝ] W.carrier))
    (grassmannParity 0) = _
  rw [hp, Algebra.TensorProduct.map_id]

private def ordinaryBase (X : FormalChart true) : X.functions ≃ₐ[ℝ] Base X :=
  AlgEquiv.ofAlgHom (baseOut X) (baseIn X) (AlgHom.ext (baseOut_in X))
    (by
      symm
      exact invariant_factor X (A := X.functions) (AlgHom.id ℝ X.functions) (by simp [ordinaryParity]))

private abbrev quotientObj (X : FormalChart false) : FormalChart true :=
  ⟨X.dim, 0, X.weil, fun _ => rfl⟩

private def down (X : FormalChart false) : X.functions →ₐ[ℝ] (quotientObj X).functions :=
  (ordinaryBase (quotientObj X)).symm.toAlgHom.comp (baseOut X)

private def up (X : FormalChart false) : (quotientObj X).functions →ₐ[ℝ] X.functions :=
  (baseIn X).comp (ordinaryBase (quotientObj X)).toAlgHom

private theorem down_up (X : FormalChart false) (x : (quotientObj X).functions) :
    down X (up X x) = x := by
  change (ordinaryBase (quotientObj X)).symm (baseOut X (baseIn X
    ((ordinaryBase (quotientObj X)) x))) = x
  rw [baseOut_in, AlgEquiv.symm_apply_apply]

private theorem down_parity (X : FormalChart false) (x : X.functions) :
    down X (X.parity x) = down X x := by
  change (ordinaryBase (quotientObj X)).symm (baseOut X (X.parity x)) =
    (ordinaryBase (quotientObj X)).symm (baseOut X x)
  rw [baseOut_parity]

private theorem factor_eval (X : FormalChart false) {A : Type*} [Ring A] [Algebra ℝ A]
    (f : X.functions →ₐ[ℝ] A) (hf : ∀ x, f (X.parity x) = f x) (x : X.functions) :
    f (up X (down X x)) = f x := by
  change f (baseIn X ((ordinaryBase (quotientObj X)) ((ordinaryBase
    (quotientObj X)).symm (baseOut X x)))) = f x
  rw [AlgEquiv.apply_symm_apply]
  exact (AlgHom.congr_fun (invariant_factor X f hf) x).symm

private theorem chartHom_compat {p : Bool} {X Y : FormalChart p} (f : X ⟶ Y)
    (y : Y.functions) : X.parity (f.val y) = f.val (Y.parity y) :=
  AlgHom.congr_fun f.property y

private def ordinaryHom {X Y : FormalChart true} (f : Y.functions →ₐ[ℝ] X.functions) :
    X ⟶ Y :=
  ⟨f, by rw [ordinaryParity, ordinaryParity, AlgHom.id_comp, AlgHom.comp_id]⟩

private def quotientMap {X Y : FormalChart false} (f : X ⟶ Y) :
    quotientObj X ⟶ quotientObj Y :=
  ordinaryHom ((down X).comp (f.val.comp (up Y)))

private theorem quotientMap_factor {X Y : FormalChart false} (f : X ⟶ Y) (y : Y.functions) :
    (quotientMap f).val (down Y y) = down X (f.val y) := by
  change ((down X).comp f.val) (up Y (down Y y)) = _
  refine factor_eval Y (A := (quotientObj X).functions) ((down X).comp f.val) ?_ y
  intro z
  change down X (f.val (Y.parity z)) = down X (f.val z)
  rw [← chartHom_compat f, down_parity]

private abbrev quotientChart : FormalChart false ⥤ FormalChart true where
  obj := quotientObj
  map := quotientMap
  map_id X := by
    apply Subtype.ext
    apply AlgHom.ext
    exact down_up X
  map_comp {X Y Z} f g := by
    apply Subtype.ext
    apply AlgHom.ext
    intro z
    change down X (f.val (g.val (up Z z))) = (quotientMap f).val (down Y (g.val (up Z z)))
    rw [quotientMap_factor]

private def quotientHomEquiv (Y : FormalChart true) (X : FormalChart false) :
    (includeOrdinary.obj Y ⟶ X) ≃ (Y ⟶ quotientChart.obj X) where
  toFun g := ordinaryHom (g.val.comp (up X))
  invFun f :=
    ⟨f.val.comp (down X), by
      apply AlgHom.ext
      intro x
      change Y.parity (f.val (down X x)) = f.val (down X (X.parity x))
      rw [down_parity]
      exact AlgHom.congr_fun (ordinaryParity Y) (f.val (down X x))⟩
  left_inv g := by
    apply Subtype.ext
    apply AlgHom.ext
    intro x
    change g.val (up X (down X x)) = g.val x
    refine factor_eval X (A := (includeOrdinary.obj Y).functions) g.val ?_ x
    intro y
    change g.val (X.parity y) = g.val y
    rw [← chartHom_compat g y]
    change Y.parity (g.val y) = g.val y
    exact AlgHom.congr_fun (ordinaryParity Y) (g.val y)
  right_inv f := by
    apply Subtype.ext
    apply AlgHom.ext
    intro x
    change f.val (down X (up X x)) = f.val x
    exact congrArg f.val (down_up X x)

private def quotientAdjunction : includeOrdinary ⊣ quotientChart :=
  Adjunction.mkOfHomEquiv
    { homEquiv := quotientHomEquiv
      homEquiv_naturality_left_symm := fun _ _ => by
        apply Subtype.ext
        rfl
      homEquiv_naturality_right := fun {Y X X'} g f => by
        apply Subtype.ext
        apply AlgHom.ext
        intro x
        change g.val (f.val (up X' x)) = g.val (up X ((quotientMap f).val x))
        change _ = g.val (up X (down X (f.val (up X' x))))
        symm
        refine factor_eval X (A := (includeOrdinary.obj Y).functions) g.val ?_ _
        intro y
        rw [← chartHom_compat g y]
        change Y.parity (g.val y) = g.val y
        exact AlgHom.congr_fun (ordinaryParity Y) (g.val y) }

private abbrev withOdd (Y : FormalChart true) (q : ℕ) : FormalChart false :=
  ⟨Y.dim, q, Y.weil, by intro h; cases h⟩

private def normalizationIso (Y : FormalChart true) (q : ℕ) :
    quotientChart.obj (withOdd Y q) ≅ Y where
  hom := ordinaryHom ((baseIn (quotientObj (withOdd Y q))).comp (baseOut Y))
  inv := ordinaryHom ((baseIn Y).comp (baseOut (quotientObj (withOdd Y q))))
  hom_inv_id := by
    apply Subtype.ext
    apply AlgHom.ext
    intro x
    change baseIn (quotientObj (withOdd Y q)) (baseOut Y (baseIn Y
      (baseOut (quotientObj (withOdd Y q)) x))) = x
    rw [baseOut_in]
    exact (ordinaryBase (quotientObj (withOdd Y q))).symm_apply_apply x
  inv_hom_id := by
    apply Subtype.ext
    apply AlgHom.ext
    intro x
    change baseIn Y (baseOut (quotientObj (withOdd Y q)) (baseIn (quotientObj
      (withOdd Y q)) (baseOut Y x))) = x
    rw [baseOut_in]
    exact (ordinaryBase Y).symm_apply_apply x

private def liftMap {X : FormalChart false} {Y : FormalChart true}
    (f : quotientChart.obj X ⟶ Y) : X ⟶ withOdd Y X.oddDim :=
  ⟨Algebra.TensorProduct.map ((baseOut (quotientObj X)).comp (f.val.comp (baseIn Y)))
    (AlgHom.id ℝ _), by
      simp only [FormalChart.parity, ← Algebra.TensorProduct.map_comp,
        AlgHom.id_comp, AlgHom.comp_id]⟩

private theorem quotientMap_baseOut {X Y : FormalChart false} (f : X ⟶ Y)
    (y : (quotientObj Y).functions) :
    baseOut (quotientObj X) ((quotientMap f).val y) =
      baseOut X (f.val (baseIn Y (baseOut (quotientObj Y) y))) := by
  exact (ordinaryBase (quotientObj X)).apply_symm_apply _

private theorem liftMap_factor {X : FormalChart false} {Y : FormalChart true}
    (f : quotientChart.obj X ⟶ Y) :
    quotientChart.map (liftMap f) ≫ (normalizationIso Y X.oddDim).hom = f := by
  apply Subtype.ext
  apply AlgHom.ext
  intro y
  apply (ordinaryBase (quotientObj X)).injective
  change baseOut (quotientObj X) ((quotientMap (liftMap f)).val
    (baseIn (quotientObj (withOdd Y X.oddDim)) (baseOut Y y))) =
      baseOut (quotientObj X) (f.val y)
  rw [quotientMap_baseOut, baseOut_in]
  change baseOut X (Algebra.TensorProduct.map
    ((baseOut (quotientObj X)).comp (f.val.comp (baseIn Y))) (AlgHom.id ℝ _)
    ((baseOut Y y) ⊗ₜ[ℝ] (1 : Grassmann X.oddDim))) = _
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, baseOut_tmul, map_one, one_smul]
  change baseOut (quotientObj X) (f.val ((ordinaryBase Y).symm
    ((ordinaryBase Y) y))) = _
  rw [AlgEquiv.symm_apply_apply]

private theorem open_base {p : Bool} (X : FormalChart p) (c : OpenChart X.dim)
    (x : Base X) :
    baseOut X ((X.openInclusion c).val (baseIn X x)) =
      Algebra.TensorProduct.map c.pullback (AlgHom.id ℝ _) x := by
  change baseOut X (Algebra.TensorProduct.map
    (Algebra.TensorProduct.map c.pullback (AlgHom.id ℝ _)) (AlgHom.id ℝ _)
    (x ⊗ₜ[ℝ] (1 : Grassmann X.oddDim))) = _
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, baseOut_tmul, map_one, one_smul]

private theorem normalization_open (Y : FormalChart true) (q : ℕ) (c : OpenChart Y.dim) :
    quotientChart.map ((withOdd Y q).openInclusion c) ≫ (normalizationIso Y q).hom =
      (normalizationIso Y q).hom ≫ Y.openInclusion c := by
  let Z := withOdd Y q
  apply Subtype.ext
  apply AlgHom.ext
  intro y
  apply (ordinaryBase (quotientObj Z)).injective
  change baseOut (quotientObj Z) ((quotientMap (Z.openInclusion c)).val
      (baseIn (quotientObj Z) (baseOut Y y))) =
    baseOut (quotientObj Z) (baseIn (quotientObj Z) (baseOut Y ((Y.openInclusion c).val y)))
  rw [quotientMap_baseOut, baseOut_in, baseOut_in, open_base]
  have hy : baseIn Y (baseOut Y y) = y := (ordinaryBase Y).symm_apply_apply y
  rw [← open_base Y c, hy]

private def chartPrecoverage (p : Bool) : Precoverage (FormalChart p) where
  coverings X := {R | ∃ U : Set (OpenChart X.dim), OpenChart.IsGoodCover U ∧
    R = Presieve.ofArrows (fun _ : U => X) (fun c => X.openInclusion c.val)}

private def liftedTopology : GrothendieckTopology (FormalChart true) where
  sieves Y := {S | ∀ (X : FormalChart false) (f : quotientChart.obj X ⟶ Y),
    (S.pullback f).functorPullback quotientChart ∈ chartTopology false X}
  top_mem' Y X f := by
    change ((⊤ : Sieve Y).pullback f).functorPullback quotientChart ∈ chartTopology false X
    convert (chartTopology false).top_mem X using 1
    ext Z g
    rfl
  pullback_stable' {Y Z S} f hS X g := by
    change ((S.pullback f).pullback g).functorPullback quotientChart ∈ chartTopology false X
    rw [← Sieve.pullback_comp]
    exact hS X (g ≫ f)
  transitive' {Y S} hS R hR X f := by
    refine (chartTopology false).transitive (hS X f) _ ?_
    intro Z g hg
    have ht := hR (f := quotientChart.map g ≫ f) hg Z (𝟙 _)
    change ((R.pullback (quotientChart.map g ≫ f)).pullback (𝟙 _)).functorPullback
      quotientChart ∈ chartTopology false Z at ht
    rw [Sieve.pullback_id, Sieve.pullback_comp, Sieve.functorPullback_pullback] at ht
    exact ht

private theorem generator_lifts (Y : FormalChart true) (S : Presieve Y)
    (hS : S ∈ chartPrecoverage true Y) : Sieve.generate S ∈ liftedTopology Y := by
  obtain ⟨U, hU, rfl⟩ := hS
  intro X f
  let Z := withOdd Y X.oddDim
  let e := normalizationIso Y X.oddDim
  let S := Sieve.ofArrows (fun _ : U => Y) (fun c => Y.openInclusion c.val)
  have hZ : (S.pullback e.hom).functorPullback quotientChart ∈ chartTopology false Z := by
    apply (chartTopology false).superset_covering ?_
      (Precoverage.generate_mem_toGrothendieck (J := chartPrecoverage false)
        (R := Presieve.ofArrows (fun _ : U => Z) (fun c => Z.openInclusion c.val))
        ⟨U, hU, rfl⟩)
    rw [Sieve.generate_le_iff]
    intro V g hg
    cases hg with
    | mk c =>
      change S (quotientChart.map (Z.openInclusion c.val) ≫ e.hom)
      rw [normalization_open Y X.oddDim c.val]
      exact S.downward_closed (Sieve.ofArrows_mk _ _ c) _
  have hX := (chartTopology false).pullback_stable (liftMap f) hZ
  convert hX using 1
  ext V g
  change S (quotientChart.map g ≫ f) ↔
    S (quotientChart.map (g ≫ liftMap f) ≫ e.hom)
  rw [quotientChart.map_comp, Category.assoc, liftMap_factor]

private instance quotientCocontinuous :
    quotientChart.IsCocontinuous (chartTopology false) (chartTopology true) where
  cover_lift {X S} hS := by
    have hle : chartTopology true ≤ liftedTopology :=
      (Precoverage.toGrothendieck_le_iff_le_toPrecoverage
        (K := chartPrecoverage true) (J := liftedTopology)).2
          (fun Y S hS => generator_lifts Y S hS)
    have h := hle _ hS X (𝟙 _)
    simpa only [Sieve.pullback_id] using h

private def discAdjunction :
    disc ⊣ quotientChart.sheafPushforwardCocontinuous (Type 1)
      (chartTopology false) (chartTopology true) := by
  let A := Type 1
  let J := chartTopology true
  let K := chartTopology false
  let precomp := (Functor.whiskeringLeft _ _ A).obj quotientChart.op
  let L := sheafToPresheaf J A ⋙ precomp ⋙ presheafToSheaf K A
  let R := quotientChart.sheafPushforwardCocontinuous A K J
  have adj : L ⊣ R :=
    ((quotientChart.op.ranAdjunction A).comp (sheafificationAdjunction K A)).restrictFullyFaithful
      (fullyFaithfulSheafToPresheaf J A) (Functor.FullyFaithful.id _)
      (Functor.rightUnitor L).symm
      ((Functor.leftUnitor _).trans
        (quotientChart.sheafPushforwardCocontinuousCompSheafToPresheafIso A K J).symm)
  let e : includeOrdinary.op.ran ≅ precomp :=
    (includeOrdinary.op.ranAdjunction A).rightAdjointUniq (quotientAdjunction.op.whiskerLeft A)
  have iso : disc ≅ L :=
    Functor.isoWhiskerLeft (sheafToPresheaf J A)
      (Functor.isoWhiskerRight e (presheafToSheaf K A))
  exact adj.ofNatIsoLeft iso.symm

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_444806.main := by
  exact ⟨_, ⟨OMA.discAdjunction⟩⟩
