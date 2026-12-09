import OMAStatements.S_mo_261579

/-!
# Disproof of MathOverflow 261579

For every universe `u`, we consider the small cospan category `CospanObj.{u}`
(`left ⟶ mid ⟵ right`) and `cospanDiag : CospanObj.{u} ⥤ Bisimp.{u}` sending `left` and `right`
to the terminal
bisimplicial set `ptBisimp` and `mid` to the bisimplicial set `codiscBisimp` given at `([p], [q])`
by `Fin (p + 1) → ULift.{u} Bool` (constant in the second simplicial index `q`, so that each slice
`codiscBisimp_p` is discrete and hence a Kan complex), with the two legs picking the constant
`false` and constant `true` tuples.

1. The cosimplicial bisimplex `stdBisimplex` admits an explicit natural transformation into
   `cosimpReplLim cospanDiag` sending each composable chain `i_0 → ⋯ → i_n` ending at `mid` to the
   indicator tuple `r ↦ isRight i_r`. By covariant functoriality of `cosimpReplLim` and
   `totalization`, for EVERY diagram morphism `η : cospanDiag ⟶ Y`, the `(0, 0)`-set of
   `bisimpHolim Y` (and hence the `0`-th homotopy set of `|(bisimpSlice ⦋0⦌).obj (bisimpHolim Y)|`)
   is nonempty.
2. On the other hand, at horizontal index `k = ⦋0⦌`, `cospanDiag ⋙ bisimpSlice ⦋0⦌` is the discrete
   cospan `* —false→ const(Bool) ←true— *`. For every pointwise weak equivalence
   `η : cospanDiag ⟶ Y`,
   any `0`-simplex of `ssetHolim (Y ⋙ bisimpSlice ⦋0⦌)` yields a natural transformation
   `SSet.stdSimplex ⟶ cosimpReplLim (Y ⋙ bisimpSlice ⦋0⦌)`, giving `1`-simplices in `Y(mid)_0` that
   connect `|η_mid,0(false)|` and `|η_mid,0(true)|` in `|Y(mid)_0|`. Injectivity of `η_mid,0` on
   `π₀` then forces the images of `false` and `true` in `|const(Bool)|` to lie in the same path
   component, contradicting the continuous projection `|const(Bool)| → Bool` onto discrete `Bool`.
   Hence `ssetHolim (Y ⋙ bisimpSlice ⦋0⦌)` has empty geometric realization and empty `π₀`, so no
   zig-zag of simplicial weak equivalences connects it to `(bisimpSlice ⦋0⦌).obj (bisimpHolim Y)`.
-/

namespace MO261579

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open OMA.S_mo_261579

universe u

/-! ### Section 1: Universal property of `totalization` on monoidal-unit points -/

lemma hom_tot_of_natTrans {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
    [MonoidalClosed C] [HasLimitsOfSize.{u, u} C] {D Z : CosimplicialObject C} (α : D ⟶ Z) :
    Nonempty (𝟙_ C ⟶ totalization D Z) := by
  let pt : 𝟙_ C ⟶ ∏ᶜ fun n : ULift.{u} SimplexCategory =>
      (ihom (D.obj n.down)).obj (Z.obj n.down) :=
    Pi.lift fun n => MonoidalClosed.curry ((ρ_ (D.obj n.down)).hom ≫ α.app n.down)
  have hcond : pt ≫ totCovMap D Z = pt ≫ totContraMap D Z := by
    refine limit.hom_ext fun ⟨a⟩ => ?_
    rcases a with ⟨⟨n, m, φ⟩⟩
    simp only [totCovMap, totContraMap, Category.assoc, Pi.lift_π]
    rw [← Category.assoc pt, ← Category.assoc pt]
    simp only [pt, Pi.lift_π]
    refine (MonoidalClosed.curry_natural_right _ (Z.map φ)).symm.trans
      (Eq.trans ?_ (MonoidalClosed.curry_pre_app (D.map φ) ((ρ_ (D.obj m)).hom ≫ α.app m)).symm)
    congr 1
    exact (Category.assoc _ _ _).trans
      ((congrArg ((ρ_ (D.obj n)).hom ≫ ·) (α.naturality φ).symm).trans
        (((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ α.app m) (rightUnitor_naturality (D.map φ)).symm)).trans
          (Category.assoc _ _ _)))
  exact ⟨equalizer.lift pt hcond⟩

noncomputable def natTransOfHomTot {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
    [MonoidalClosed C] [HasLimitsOfSize.{u, u} C] {D Z : CosimplicialObject C}
    (t : 𝟙_ C ⟶ totalization D Z) : D ⟶ Z where
  app n :=
    (ρ_ (D.obj n)).inv ≫
      MonoidalClosed.uncurry
        (t ≫ equalizer.ι (totCovMap D Z) (totContraMap D Z) ≫
          Pi.π (fun r : ULift.{u} SimplexCategory => (ihom (D.obj r.down)).obj (Z.obj r.down)) ⟨n⟩)
  naturality {n m} φ := by
    let p := t ≫ equalizer.ι (totCovMap D Z) (totContraMap D Z)
    have heq : p ≫ totCovMap D Z = p ≫ totContraMap D Z :=
      (Category.assoc t _ _).trans
        ((congrArg (t ≫ ·) (equalizer.condition (totCovMap D Z) (totContraMap D Z))).trans
          (Category.assoc t _ _).symm)
    have ha := congrArg
      (· ≫ Pi.π (fun a : CosimpArrow.{u} => (ihom (D.obj a.down.1)).obj (Z.obj a.down.2.1))
        ⟨⟨n, m, φ⟩⟩)
      heq
    simp only [totCovMap, totContraMap, Category.assoc, Pi.lift_π] at ha
    let qn := p ≫
      Pi.π (fun r : ULift.{u} SimplexCategory => (ihom (D.obj r.down)).obj (Z.obj r.down)) ⟨n⟩
    let qm := p ≫
      Pi.π (fun r : ULift.{u} SimplexCategory => (ihom (D.obj r.down)).obj (Z.obj r.down)) ⟨m⟩
    have ha' : qn ≫ (ihom (D.obj n)).map (Z.map φ) =
        qm ≫ (MonoidalClosed.pre (D.map φ)).app (Z.obj m) := by
      simpa only [qn, qm, Category.assoc] using ha
    have hu : MonoidalClosed.uncurry qn ≫ Z.map φ =
        (D.map φ ▷ 𝟙_ C) ≫ MonoidalClosed.uncurry qm := by
      have h1 : MonoidalClosed.curry (MonoidalClosed.uncurry qn ≫ Z.map φ) =
          qn ≫ (ihom (D.obj n)).map (Z.map φ) :=
        (MonoidalClosed.curry_natural_right (MonoidalClosed.uncurry qn) (Z.map φ)).trans
          (congrArg (· ≫ (ihom (D.obj n)).map (Z.map φ)) (MonoidalClosed.curry_uncurry qn))
      have h2 : MonoidalClosed.curry ((D.map φ ▷ 𝟙_ C) ≫ MonoidalClosed.uncurry qm) =
          qm ≫ (MonoidalClosed.pre (D.map φ)).app (Z.obj m) :=
        (MonoidalClosed.curry_pre_app (D.map φ) (MonoidalClosed.uncurry qm)).symm.trans
          (congrArg (· ≫ (MonoidalClosed.pre (D.map φ)).app (Z.obj m))
            (MonoidalClosed.curry_uncurry qm))
      have h3 := h1.trans (ha'.trans h2.symm)
      have h4 := congrArg MonoidalClosed.uncurry h3
      exact (MonoidalClosed.uncurry_curry _).symm.trans (h4.trans (MonoidalClosed.uncurry_curry _))
    have h1 : (ρ_ (D.obj n)).inv ≫ (MonoidalClosed.uncurry qn ≫ Z.map φ) =
        (ρ_ (D.obj n)).inv ≫ ((D.map φ ▷ 𝟙_ C) ≫ MonoidalClosed.uncurry qm) :=
      congrArg ((ρ_ (D.obj n)).inv ≫ ·) hu
    have hr : D.map φ ≫ (ρ_ (D.obj m)).inv = (ρ_ (D.obj n)).inv ≫ (D.map φ ▷ 𝟙_ C) :=
      (Category.id_comp _).symm.trans
        ((congrArg (· ≫ (D.map φ ≫ (ρ_ (D.obj m)).inv)) (ρ_ (D.obj n)).inv_hom_id.symm).trans
          ((Category.assoc _ _ _).trans
            (congrArg ((ρ_ (D.obj n)).inv ≫ ·)
              (((Category.assoc _ _ _).symm.trans
                (congrArg (· ≫ (ρ_ (D.obj m)).inv) (rightUnitor_naturality (D.map φ)).symm)).trans
                ((Category.assoc _ _ _).trans
                  ((congrArg ((D.map φ ▷ 𝟙_ C) ≫ ·) (ρ_ (D.obj m)).hom_inv_id).trans
                    (Category.comp_id _)))))))
    have hqn : t ≫ equalizer.ι (totCovMap D Z) (totContraMap D Z) ≫
        Pi.π (fun r : ULift.{u} SimplexCategory => (ihom (D.obj r.down)).obj (Z.obj r.down)) ⟨n⟩ =
        qn := (Category.assoc t _ _).symm
    have hqm : t ≫ equalizer.ι (totCovMap D Z) (totContraMap D Z) ≫
        Pi.π (fun r : ULift.{u} SimplexCategory => (ihom (D.obj r.down)).obj (Z.obj r.down)) ⟨m⟩ =
        qm := (Category.assoc t _ _).symm
    rw [hqn, hqm]
    exact ((Category.assoc (D.map φ) (ρ_ (D.obj m)).inv _).symm.trans
      ((congrArg (· ≫ MonoidalClosed.uncurry qm) hr).trans
        (Category.assoc (ρ_ (D.obj n)).inv _ _))).trans
      (h1.symm.trans (Category.assoc (ρ_ (D.obj n)).inv _ (Z.map φ)).symm)

noncomputable def cosimpReplNat {I : Type u} [SmallCategory I] {C : Type (u + 1)}
    [Category.{u} C] [HasLimitsOfSize.{u, u} C] {X Y : I ⥤ C} (η : X ⟶ Y) (k : SimplexCategory) :
    cosimpReplObj X k ⟶ cosimpReplObj Y k where
  app j := Pi.lift fun c : NerveChain I j k =>
    Pi.π (fun e : NerveChain I j k => X.obj (e.chain.obj (Fin.last k.len))) c ≫
      η.app (c.chain.obj (Fin.last k.len))
  naturality {j₁ _} h := Pi.hom_ext _ _ fun c =>
    let liftJ₁ : cosimpReplPt X k j₁ ⟶ cosimpReplPt Y k j₁ :=
      Pi.lift fun e : NerveChain I j₁ k =>
        Pi.π (fun d : NerveChain I j₁ k => X.obj (d.chain.obj (Fin.last k.len))) e ≫
          η.app (e.chain.obj (Fin.last k.len))
    ((Category.assoc _ _ _).trans ((congrArg ((cosimpReplObj X k).map h ≫ ·)
      (Pi.lift_π _ c)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ η.app (c.chain.obj (Fin.last k.len))) (Pi.lift_π _ c))))).trans
      ((Category.assoc liftJ₁ (cosimpReplHom Y k h) _).trans
        ((congrArg (liftJ₁ ≫ ·) (Pi.lift_π _ c)).trans
          (Pi.lift_π _ (c.precomp h)))).symm

noncomputable def cosimpReplLimFunctorial {I : Type u} [SmallCategory I] {C : Type (u + 1)}
    [Category.{u} C] [HasLimitsOfSize.{u, u} C] {X Y : I ⥤ C} (η : X ⟶ Y) :
    cosimpReplLim X ⟶ cosimpReplLim Y where
  app n := limMap (cosimpReplNat η n)
  naturality {n m} φ := limit.hom_ext fun j =>
    let ηApp (k : SimplexCategory) : cosimpReplObj X k ⟶ cosimpReplObj Y k := cosimpReplNat η k
    have hL : (limMap (ηApp n) ≫ limMap (cosimpReplMap Y φ)) ≫ limit.π (cosimpReplObj Y m) j =
        limit.π (cosimpReplObj X n) j ≫ (ηApp n).app j ≫ cosimpReplApp Y φ j :=
      (Category.assoc _ _ _).trans ((congrArg (limMap (ηApp n) ≫ ·) (limMap_π _ j)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ cosimpReplApp Y φ j) (limMap_π (ηApp n) j)).trans
            (Category.assoc _ _ _))))
    have hR : (limMap (cosimpReplMap X φ) ≫ limMap (ηApp m)) ≫ limit.π (cosimpReplObj Y m) j =
        limit.π (cosimpReplObj X n) j ≫ cosimpReplApp X φ j ≫ (ηApp m).app j :=
      (Category.assoc _ _ _).trans ((congrArg (limMap (cosimpReplMap X φ) ≫ ·)
        (limMap_π (ηApp m) j)).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (ηApp m).app j) (limMap_π _ j)).trans (Category.assoc _ _ _))))
    have hM : (ηApp n).app j ≫ cosimpReplApp Y φ j = cosimpReplApp X φ j ≫ (ηApp m).app j :=
      Pi.hom_ext _ _ fun c =>
        ((Category.assoc _ _ _).trans ((congrArg ((ηApp n).app j ≫ ·) (Pi.lift_π _ c)).trans
          (((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ Y.map (c.tailHom φ)) (Pi.lift_π _ (c.pull φ)))).trans
            ((Category.assoc _ _ _).trans (congrArg _ (η.naturality (c.tailHom φ)).symm))))).trans
          ((Category.assoc (cosimpReplApp X φ j) ((ηApp m).app j) _).trans
            ((congrArg (cosimpReplApp X φ j ≫ ·) (Pi.lift_π _ c)).trans
              ((Category.assoc (cosimpReplApp X φ j) _ _).symm.trans
                ((congrArg (· ≫ η.app (c.chain.obj (Fin.last m.len))) (Pi.lift_π _ c)).trans
                  (Category.assoc _ _ _))))).symm
    (hL.trans ((congrArg (limit.π (cosimpReplObj X n) j ≫ ·) hM).trans hR.symm)).symm

/-! ### Section 2: Geometric realization, `π₀`, and zig-zag invariance -/

lemma zigzag_nonempty_pi0 {K L : SSet.{u}} (h : SSetWeakEquivZigZag K L) :
    Nonempty (ZerothHomotopy (SSet.toTop.obj K)) ↔
      Nonempty (ZerothHomotopy (SSet.toTop.obj L)) := by
  induction h with
  | rel _ _ hrel =>
    rcases hrel with ⟨f, hbij, _⟩
    exact (Equiv.ofBijective _ hbij).nonempty_congr
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

lemma yonedaEquiv_map_comp {K : SSet.{u}} {n m : SimplexCategory} (φ : n ⟶ m)
    (g : SSet.stdSimplex.{u}.obj m ⟶ K) :
    SSet.yonedaEquiv (SSet.stdSimplex.{u}.map φ ≫ g) = K.map φ.op (SSet.yonedaEquiv g) := by
  have h1 := congrArg (fun f => f (SSet.stdSimplex.objEquiv.symm (𝟙 m))) (g.naturality φ.op)
  change g.app (op n)
      ((SSet.stdSimplex.{u}.obj m).map φ.op (SSet.stdSimplex.objEquiv.symm (𝟙 m))) =
    K.map φ.op (SSet.yonedaEquiv g) at h1
  have hmap : (SSet.stdSimplex.{u}.obj m).map φ.op (SSet.stdSimplex.objEquiv.symm (𝟙 m)) =
      (SSet.stdSimplex.{u}.map φ).app (op n) (SSet.stdSimplex.objEquiv.symm (𝟙 n)) :=
    SSet.stdSimplex.objEquiv.injective ((Category.comp_id φ).trans (Category.id_comp φ).symm)
  rw [hmap] at h1
  exact h1

noncomputable def pt0Simplex : SSet.toTop.obj (SSet.stdSimplex.{u}.obj (SimplexCategory.mk 0)) :=
  (SSet.toTopSimplex.{u}.inv.app (SimplexCategory.mk 0)).hom
    ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩

noncomputable def realizeVertex (K : SSet.{u}) (v : K.obj (op (SimplexCategory.mk 0))) :
    SSet.toTop.obj K :=
  (SSet.toTop.map (SSet.yonedaEquiv.symm v)).hom pt0Simplex.{u}

lemma realizeVertex_map {K L : SSet.{u}} (f : K ⟶ L) (v : K.obj (op (SimplexCategory.mk 0))) :
    (SSet.toTop.map f).hom (realizeVertex K v) =
      realizeVertex L (f.app (op (SimplexCategory.mk 0)) v) := by
  have hcomp : SSet.yonedaEquiv.symm v ≫ f =
      SSet.yonedaEquiv.symm (f.app (op (SimplexCategory.mk 0)) v) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  unfold realizeVertex
  rw [← hcomp, SSet.toTop.map_comp]
  rfl

lemma joined_of_edge (K : SSet.{u}) (e : K.obj (op (SimplexCategory.mk 1))) :
    Joined (realizeVertex K (K.map (SimplexCategory.δ (1 : Fin 2)).op e))
      (realizeVertex K (K.map (SimplexCategory.δ (0 : Fin 2)).op e)) := by
  have : PathConnectedSpace (SSet.toTop.obj (SSet.stdSimplex.{u}.obj (SimplexCategory.mk 1))) :=
    let e := (TopCat.homeoOfIso (SSet.toTopSimplex.{u}.app (SimplexCategory.mk 1))).symm
    e.surjective.pathConnectedSpace
      (TopCat.homeoOfIso (SSet.toTopSimplex.{u}.app (SimplexCategory.mk 1))).symm.continuous
  let g := SSet.yonedaEquiv.symm e
  let a1 := (SSet.toTop.map (SSet.stdSimplex.{u}.map (SimplexCategory.δ (1 : Fin 2)))).hom
    pt0Simplex.{u}
  let a0 := (SSet.toTop.map (SSet.stdSimplex.{u}.map (SimplexCategory.δ (0 : Fin 2)))).hom
    pt0Simplex.{u}
  have hj : Joined a1 a0 := PathConnectedSpace.joined a1 a0
  have hmap := hj.map (SSet.toTop.map g).hom.continuous
  have heq : ∀ i : Fin 2,
      (SSet.toTop.map g).hom
        ((SSet.toTop.map (SSet.stdSimplex.{u}.map (SimplexCategory.δ i))).hom pt0Simplex.{u}) =
      realizeVertex K (K.map (SimplexCategory.δ i).op e) := fun i => by
    have hc : SSet.stdSimplex.{u}.map (SimplexCategory.δ i) ≫ g =
        SSet.yonedaEquiv.symm (K.map (SimplexCategory.δ i).op e) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, yonedaEquiv_map_comp, Equiv.apply_symm_apply]
    unfold realizeVertex
    rw [← hc, SSet.toTop.map_comp]
    rfl
  rwa [heq 1, heq 0] at hmap

lemma isEmpty_toTop_of_isEmpty_zero (K : SSet.{u})
    (h0 : IsEmpty (K.obj (op (SimplexCategory.mk 0)))) :
    IsEmpty (SSet.toTop.obj K) := by
  let empTop : TopCat.{u} := TopCat.of PEmpty.{u + 1}
  have hall : ∀ m : SimplexCategoryᵒᵖ, IsEmpty (K.obj m) := fun m =>
    ⟨fun x => h0.false (K.map (SimplexCategory.const (SimplexCategory.mk 0) m.unop 0).op x)⟩
  let toSing : K ⟶ TopCat.toSSet.obj empTop :=
    { app := fun m => TypeCat.ofHom fun x => (hall m).elim x
      naturality := fun m _ _ => (by ext x; exact (hall m).elim x) }
  let r : SSet.toTop.obj K ⟶ empTop := (sSetTopAdj.{u}.homEquiv K empTop).symm toSing
  exact ⟨fun x => PEmpty.elim (r.hom x)⟩

def constSSet (A : Type u) : SSet.{u} where
  obj _ := A
  map _ := 𝟙 A
  map_id _ := rfl
  map_comp _ _ := (Category.id_comp (𝟙 A)).symm

lemma not_joined_constBool :
    ¬ Joined (realizeVertex (constSSet (ULift.{u} Bool)) ⟨false⟩)
      (realizeVertex (constSSet (ULift.{u} Bool)) ⟨true⟩) := by
  let bTop : TopCat.{u} := TopCat.of (Bool × PUnit.{u + 1})
  let cHom (b : ULift.{u} Bool) :
      SSet.stdSimplex.{u}.obj (SimplexCategory.mk 0) ⟶ TopCat.toSSet.obj bTop :=
    sSetTopAdj.{u}.homEquiv _ bTop (TopCat.ofHom (ContinuousMap.const _ (b.down, PUnit.unit)))
  let mkConst (m : SimplexCategoryᵒᵖ) (b : ULift.{u} Bool) : (TopCat.toSSet.obj bTop).obj m :=
    (cHom b).app m (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m.unop _ 0))
  let toSing : constSSet (ULift.{u} Bool) ⟶ TopCat.toSSet.obj bTop :=
    { app := fun m => TypeCat.ofHom fun b => mkConst m b
      naturality := fun m₁ m₂ α => by
        ext b
        have hnat := congrArg (fun f => f
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m₁.unop _ 0)))
          ((cHom b).naturality α)
        have harg : (SSet.stdSimplex.{u}.obj (SimplexCategory.mk 0)).map α
            (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m₁.unop _ 0)) =
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m₂.unop _ 0) :=
          SSet.stdSimplex.objEquiv.injective
            (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl)))
        change mkConst m₂ b = (TopCat.toSSet.obj bTop).map α (mkConst m₁ b)
        exact (congrArg ((cHom b).app m₂) harg.symm).trans hnat }
  let proj : SSet.toTop.obj (constSSet (ULift.{u} Bool)) ⟶ bTop :=
    (sSetTopAdj.{u}.homEquiv (constSSet (ULift.{u} Bool)) bTop).symm toSing
  have hval : ∀ b : ULift.{u} Bool,
      proj.hom (realizeVertex (constSSet (ULift.{u} Bool)) b) = (b.down, PUnit.unit) := fun b => by
    let vb : SSet.stdSimplex.{u}.obj (SimplexCategory.mk 0) ⟶ constSSet (ULift.{u} Bool) :=
      SSet.yonedaEquiv.symm b
    change (SSet.toTop.map vb ≫ proj).hom pt0Simplex.{u} = (b.down, PUnit.unit)
    have hadj : SSet.toTop.map vb ≫ proj =
        (sSetTopAdj.{u}.homEquiv _ bTop).symm (vb ≫ toSing) :=
      (Adjunction.homEquiv_naturality_left_symm sSetTopAdj.{u} vb toSing).symm
    rw [hadj]
    have hconst : vb ≫ toSing = cHom b := NatTrans.ext (funext fun m => by
      ext α
      have hvb : vb.app m α = b := by
        have h1 : vb.app (op (SimplexCategory.mk 0))
            (SSet.stdSimplex.objEquiv.symm (𝟙 (SimplexCategory.mk 0))) = b :=
          Equiv.apply_symm_apply (SSet.yonedaEquiv.{u} (X := constSSet (ULift.{u} Bool))
            (n := SimplexCategory.mk 0)) b
        have h2 := ConcreteCategory.congr_hom (vb.naturality (SSet.stdSimplex.objEquiv α).op)
          (SSet.stdSimplex.objEquiv.symm (𝟙 (SimplexCategory.mk 0)))
        have h3 : (SSet.stdSimplex.{u}.obj (SimplexCategory.mk 0)).map
            (SSet.stdSimplex.objEquiv α).op
            (SSet.stdSimplex.objEquiv.symm (𝟙 (SimplexCategory.mk 0))) = α :=
          SSet.stdSimplex.objEquiv.injective (Category.comp_id (SSet.stdSimplex.objEquiv α))
        dsimp only [types_comp_apply] at h2
        rw [h3] at h2
        exact h2.symm.trans h1
      have hα : SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m.unop _ 0) = α :=
        SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun x => @Subsingleton.elim (Fin 1) inferInstance 0
            ((SSet.stdSimplex.objEquiv α).toOrderHom x))))
      change mkConst m (vb.app m α) = (cHom b).app m α
      rw [hvb]; exact congrArg ((cHom b).app m) hα)
    rw [hconst, Equiv.symm_apply_apply]
    rfl
  intro hj
  have hjB : Joined (false : Bool) true := by
    have hm := (hj.map proj.hom.continuous).map continuous_fst
    rwa [hval ⟨false⟩, hval ⟨true⟩] at hm
  rcases hjB with ⟨γ⟩
  have hconst : γ 0 = γ 1 :=
    IsPreconnected.constant isPreconnected_univ γ.continuous.continuousOn trivial trivial
  rw [γ.source, γ.target] at hconst
  exact Bool.false_ne_true hconst

/-! ### Section 3: Explicit small cospan counterexample in `Bisimp.{u}` -/

inductive CospanObj : Type u
  | left : CospanObj
  | mid : CospanObj
  | right : CospanObj

def CospanHom : CospanObj.{u} → CospanObj.{u} → Type u
  | .left, .left => PUnit.{u + 1}
  | .left, .mid => PUnit.{u + 1}
  | .mid, .mid => PUnit.{u + 1}
  | .right, .right => PUnit.{u + 1}
  | .right, .mid => PUnit.{u + 1}
  | _, _ => PEmpty.{u + 1}

def cospanComp : ∀ {a b c : CospanObj.{u}}, CospanHom a b → CospanHom b c → CospanHom a c
  | .left, .left, .left, _, _ => PUnit.unit
  | .left, .left, .mid, _, _ => PUnit.unit
  | .left, .mid, .mid, _, _ => PUnit.unit
  | .mid, .mid, .mid, _, _ => PUnit.unit
  | .right, .right, .right, _, _ => PUnit.unit
  | .right, .right, .mid, _, _ => PUnit.unit
  | .right, .mid, .mid, _, _ => PUnit.unit
  | .left, .left, .right, _, g => PEmpty.elim g
  | .left, .mid, .left, _, g => PEmpty.elim g
  | .left, .mid, .right, _, g => PEmpty.elim g
  | .left, .right, _, f, _ => PEmpty.elim f
  | .mid, .left, _, f, _ => PEmpty.elim f
  | .mid, .right, _, f, _ => PEmpty.elim f
  | .mid, .mid, .left, _, g => PEmpty.elim g
  | .mid, .mid, .right, _, g => PEmpty.elim g
  | .right, .left, _, f, _ => PEmpty.elim f
  | .right, .right, .left, _, g => PEmpty.elim g
  | .right, .mid, .left, _, g => PEmpty.elim g
  | .right, .mid, .right, _, g => PEmpty.elim g

lemma cospanHom_subsingleton (a b : CospanObj.{u}) : Subsingleton (CospanHom a b) := by
  cases a <;> cases b <;> exact ⟨fun x y => by cases x <;> cases y <;> rfl⟩

local instance instCatCospan : SmallCategory CospanObj.{u} where
  Hom := CospanHom
  id a := by cases a <;> exact PUnit.unit
  comp f g := cospanComp f g
  id_comp {_ _} _ := @Subsingleton.elim _ (cospanHom_subsingleton _ _) _ _
  comp_id {_ _} _ := @Subsingleton.elim _ (cospanHom_subsingleton _ _) _ _
  assoc {_ _ _ _} _ _ _ := @Subsingleton.elim _ (cospanHom_subsingleton _ _) _ _

def isRight : CospanObj.{u} → Bool
  | .right => true
  | _ => false

def ptBisimp : Bisimp.{u} where
  obj _ := PUnit.{u + 1}
  map _ := TypeCat.ofHom fun _ => PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

def codiscBisimp : Bisimp.{u} where
  obj pq := Fin ((unop pq).1.len + 1) → ULift.{u} Bool
  map α := TypeCat.ofHom fun t r => t (α.unop.1.toOrderHom r)
  map_id _ := rfl
  map_comp _ _ := rfl

def constLeg (b : Bool) : ptBisimp.{u} ⟶ codiscBisimp.{u} where
  app _ := TypeCat.ofHom fun _ _ => ⟨b⟩
  naturality _ _ _ := rfl

def cospanDiag : CospanObj.{u} ⥤ Bisimp.{u} where
  obj
    | .left => ptBisimp.{u}
    | .mid => codiscBisimp.{u}
    | .right => ptBisimp.{u}
  map {a b} f :=
    match a, b, f with
    | .left, .left, _ => 𝟙 ptBisimp.{u}
    | .left, .mid, _ => constLeg false
    | .mid, .mid, _ => 𝟙 codiscBisimp.{u}
    | .right, .right, _ => 𝟙 ptBisimp.{u}
    | .right, .mid, _ => constLeg true
    | .left, .right, f => PEmpty.elim f
    | .mid, .left, f => PEmpty.elim f
    | .mid, .right, f => PEmpty.elim f
    | .right, .left, f => PEmpty.elim f
  map_id a := by cases a <;> rfl
  map_comp {a b c} f g := by
    cases a <;> cases b <;> cases c <;>
      first | exact PEmpty.elim f | exact PEmpty.elim g | rfl

def chainMap (n : SimplexCategory) {j : CospanObj.{u}} (c : NerveChain CospanObj.{u} j n) :
    stdBisimplex.{u}.obj n ⟶ cospanDiag.{u}.obj (c.chain.obj (Fin.last n.len)) :=
  match c.chain.obj (Fin.last n.len) with
  | .left =>
    { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit
      naturality := fun _ _ _ => rfl }
  | .right =>
    { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit
      naturality := fun _ _ _ => rfl }
  | .mid =>
    { app := fun _ => TypeCat.ofHom fun α r =>
        ⟨isRight (c.chain.obj (α.down.1.toOrderHom r))⟩
      naturality := fun _ _ _ => rfl }

lemma chainMap_eq_of_chain_eq {n : SimplexCategory} {j₁ j₂ : CospanObj.{u}}
    {c₁ : NerveChain CospanObj.{u} j₁ n} {c₂ : NerveChain CospanObj.{u} j₂ n}
    (hc : c₁.chain = c₂.chain) :
    chainMap n c₁ =
      chainMap n c₂ ≫ eqToHom (by rw [hc]) := by
  cases c₁ with | mk ch1 hd1 =>
    cases c₂ with | mk ch2 hd2 =>
      dsimp only at hc
      subst hc
      exact (Category.comp_id _).symm

noncomputable def witnessCone (n : SimplexCategory) : Cone (cosimpReplObj cospanDiag.{u} n) where
  pt := stdBisimplex.{u}.obj n
  π :=
    { app := fun j => Pi.lift fun c : NerveChain CospanObj.{u} j n => chainMap n c
      naturality := fun j₁ _ h => by
        dsimp only [Functor.const_obj_obj, Functor.const_obj_map, cosimpReplObj]
        rw [Category.id_comp]
        refine Pi.hom_ext _ _ fun c => ?_
        let g : stdBisimplex.{u}.obj n ⟶
            cosimpReplPt cospanDiag.{u} n j₁ := Pi.lift fun e => chainMap n e
        exact (Pi.lift_π (fun e => chainMap n e) c).trans
          ((Category.assoc g (cosimpReplHom cospanDiag.{u} n h) _).trans
            ((congrArg (g ≫ ·) (Pi.lift_π _ c)).trans
              (Pi.lift_π (fun e => chainMap n e) (c.precomp h)))).symm }

noncomputable def witnessTrans : stdBisimplex.{u} ⟶ cosimpReplLim cospanDiag.{u} where
  app n := limit.lift (cosimpReplObj cospanDiag.{u} n) (witnessCone n)
  naturality {n m} φ := by
    refine limit.hom_ext fun j => Pi.hom_ext _ _ fun c => ?_
    have hL : (stdBisimplex.{u}.map φ ≫
          limit.lift (cosimpReplObj cospanDiag.{u} m) (witnessCone m)) ≫
          limit.π (cosimpReplObj cospanDiag.{u} m) j ≫
          Pi.π (fun e : NerveChain CospanObj.{u} j m =>
            cospanDiag.{u}.obj (e.chain.obj (Fin.last m.len))) c =
        stdBisimplex.{u}.map φ ≫ chainMap m c :=
      (Category.assoc _ _ _).trans (congrArg (stdBisimplex.{u}.map φ ≫ ·)
        (((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (limit.lift_π (witnessCone m) j))).trans
          (Pi.lift_π (fun e => chainMap m e) c)))
    have hR : (limit.lift (cosimpReplObj cospanDiag.{u} n) (witnessCone n) ≫
          (cosimpReplLim cospanDiag.{u}).map φ) ≫
          limit.π (cosimpReplObj cospanDiag.{u} m) j ≫
          Pi.π (fun e : NerveChain CospanObj.{u} j m =>
            cospanDiag.{u}.obj (e.chain.obj (Fin.last m.len))) c =
        chainMap n (c.pull φ) ≫ cospanDiag.{u}.map (c.tailHom φ) :=
      (Category.assoc _ _ _).trans
        (((congrArg (_ ≫ ·) (((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (limMap_π (cosimpReplMap cospanDiag.{u} φ) j))).trans
          ((Category.assoc _ _ _).trans
            (congrArg (limit.π (cosimpReplObj cospanDiag.{u} n) j ≫ ·)
              (Pi.lift_π _ c))))).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ _) (limit.lift_π (witnessCone n) j)))).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ cospanDiag.{u}.map (c.tailHom φ))
              (Pi.lift_π (fun e => chainMap n e) (c.pull φ)))))
    refine (Category.assoc _ _ _).trans (hL.trans (Eq.trans ?_
      ((Category.assoc _ _ _).trans hR).symm))
    suffices hcm : ∀ (a b : CospanObj.{u})
        (ha : (c.pull φ).chain.obj (Fin.last n.len) = a)
        (hb : c.chain.obj (Fin.last m.len) = b) (th : a ⟶ b),
        stdBisimplex.{u}.map φ ≫ chainMap m c ≫ eqToHom (congrArg cospanDiag.{u}.obj hb) =
          chainMap n (c.pull φ) ≫ eqToHom (congrArg cospanDiag.{u}.obj ha) ≫
            cospanDiag.{u}.map th by
      exact ((congrArg (stdBisimplex.{u}.map φ ≫ ·) (Category.comp_id _).symm).trans
        (hcm _ _ rfl rfl (c.tailHom φ))).trans
        (congrArg (chainMap n (c.pull φ) ≫ ·) (Category.id_comp _))
    clear hL hR
    intro a b ha hb th
    cases b with
    | left =>
      exact NatTrans.ext (funext fun _ =>
        ConcreteCategory.hom_ext _ _ (fun _ => rfl))
    | right =>
      exact NatTrans.ext (funext fun _ =>
        ConcreteCategory.hom_ext _ _ (fun _ => rfl))
    | mid =>
      have h2 : ∀ pq (α : (stdBisimplex.{u}.obj n).obj pq) r,
          (stdBisimplex.{u}.map φ ≫ chainMap m c ≫
            eqToHom (congrArg cospanDiag.{u}.obj hb)).app pq α r =
            ⟨isRight (c.chain.obj (φ.toOrderHom (α.down.1.toOrderHom r)))⟩ := fun pq α r => by
        revert hb; unfold chainMap
        generalize c.chain.obj (Fin.last m.len) = x
        rintro rfl; rfl
      cases a with
      | left =>
        have hall : ∀ r : Fin (n.len + 1), c.chain.obj (φ.toOrderHom r) = .left := fun r => by
          have f : c.chain.obj (φ.toOrderHom r) ⟶ .left :=
            ha ▸ (c.pull φ).chain.map (homOfLE (Fin.le_last r))
          cases hcr : c.chain.obj (φ.toOrderHom r)
          · rfl
          · rw [hcr] at f; exact PEmpty.elim f
          · rw [hcr] at f; exact PEmpty.elim f
        have h1 : ∀ pq (α : (stdBisimplex.{u}.obj n).obj pq) r,
            (chainMap n (c.pull φ) ≫ eqToHom (congrArg cospanDiag.{u}.obj ha) ≫
              cospanDiag.{u}.map th).app pq α r = ⟨false⟩ := fun pq α r => by
          revert ha; unfold chainMap
          generalize (c.pull φ).chain.obj (Fin.last n.len) = x
          rintro rfl; rfl
        exact NatTrans.ext (funext fun pq =>
          ConcreteCategory.hom_ext _ _ (fun α => funext fun r =>
          (h2 pq α r).trans ((congrArg (fun x => (⟨isRight x⟩ : ULift.{u} Bool))
            (hall (α.down.1.toOrderHom r))).trans (h1 pq α r).symm)))
      | right =>
        have hall : ∀ r : Fin (n.len + 1), c.chain.obj (φ.toOrderHom r) = .right := fun r => by
          have f : c.chain.obj (φ.toOrderHom r) ⟶ .right :=
            ha ▸ (c.pull φ).chain.map (homOfLE (Fin.le_last r))
          cases hcr : c.chain.obj (φ.toOrderHom r)
          · rw [hcr] at f; exact PEmpty.elim f
          · rw [hcr] at f; exact PEmpty.elim f
          · rfl
        have h1 : ∀ pq (α : (stdBisimplex.{u}.obj n).obj pq) r,
            (chainMap n (c.pull φ) ≫ eqToHom (congrArg cospanDiag.{u}.obj ha) ≫
              cospanDiag.{u}.map th).app pq α r = ⟨true⟩ := fun pq α r => by
          revert ha; unfold chainMap
          generalize (c.pull φ).chain.obj (Fin.last n.len) = x
          rintro rfl; rfl
        exact NatTrans.ext (funext fun pq =>
          ConcreteCategory.hom_ext _ _ (fun α => funext fun r =>
          (h2 pq α r).trans ((congrArg (fun x => (⟨isRight x⟩ : ULift.{u} Bool))
            (hall (α.down.1.toOrderHom r))).trans (h1 pq α r).symm)))
      | mid =>
        have h1 : ∀ pq (α : (stdBisimplex.{u}.obj n).obj pq) r,
            (chainMap n (c.pull φ) ≫ eqToHom (congrArg cospanDiag.{u}.obj ha) ≫
              cospanDiag.{u}.map th).app pq α r =
              ⟨isRight (c.chain.obj (φ.toOrderHom (α.down.1.toOrderHom r)))⟩ := fun pq α r => by
          revert ha; unfold chainMap
          generalize (c.pull φ).chain.obj (Fin.last n.len) = x
          rintro rfl; rfl
        exact NatTrans.ext (funext fun pq =>
          ConcreteCategory.hom_ext _ _ (fun α => funext fun r =>
          (h2 pq α r).trans (h1 pq α r).symm))

lemma nonempty_bisimpHolim {Y : CospanObj.{u} ⥤ Bisimp.{u}} (η : cospanDiag.{u} ⟶ Y) :
    Nonempty
      (ZerothHomotopy
        (SSet.toTop.obj ((bisimpSlice (SimplexCategory.mk 0)).obj (bisimpHolim Y)))) := by
  obtain ⟨t⟩ := hom_tot_of_natTrans (witnessTrans.{u} ≫ cosimpReplLimFunctorial η)
  let pq0 : (SimplexCategory × SimplexCategory)ᵒᵖ :=
    op (SimplexCategory.mk 0, SimplexCategory.mk 0)
  have hunit : Nonempty ((𝟙_ Bisimp.{u}).obj pq0) := ⟨PUnit.unit⟩
  obtain ⟨u0⟩ := hunit
  let v0 : (((bisimpSlice (SimplexCategory.mk 0)).obj (bisimpHolim Y)).obj
      (op (SimplexCategory.mk 0))) := t.app pq0 u0
  exact ⟨Quotient.mk _ (realizeVertex _ v0)⟩

/-! ### Section 4: Emptiness of `ssetHolim (Y ⋙ bisimpSlice ⦋0⦌)` for every replacement `η` -/

def constChain0 (i : CospanObj.{u}) : NerveChain CospanObj.{u} i (SimplexCategory.mk 0) where
  chain := (Functor.const (Fin 1)).obj i
  head := 𝟙 i

def arrowChain1 (i : CospanObj.{u}) (f : i ⟶ CospanObj.mid) :
    NerveChain CospanObj.{u} i (SimplexCategory.mk 1) where
  chain :=
    { obj := fun r => if r.1 = 0 then i else CospanObj.mid
      map := fun {r₁ r₂} h => by
        have hle : r₁.1 ≤ r₂.1 := leOfHom h
        by_cases h1 : r₁.1 = 0 <;> by_cases h2 : r₂.1 = 0
        · simp only [h1, h2, ↓reduceIte]; exact 𝟙 i
        · simp only [h1, h2, ↓reduceIte]; exact f
        · omega
        · simp only [h1, h2, ↓reduceIte]; exact 𝟙 CospanObj.mid
      map_id := fun _ => @Subsingleton.elim _ (cospanHom_subsingleton _ _) _ _
      map_comp := fun _ _ => @Subsingleton.elim _ (cospanHom_subsingleton _ _) _ _ }
  head := 𝟙 i

lemma isEmpty_ssetHolim_zero {Y : CospanObj.{u} ⥤ Bisimp.{u}} (η : cospanDiag.{u} ⟶ Y)
    (hweq : ∀ i : CospanObj.{u}, BisimpWeakEquiv (η.app i)) :
    IsEmpty
      ((ssetHolim (Y ⋙ bisimpSlice (SimplexCategory.mk 0))).obj (op (SimplexCategory.mk 0))) := by
  let Y0 : CospanObj.{u} ⥤ SSet.{u} := Y ⋙ bisimpSlice (SimplexCategory.mk 0)
  let mk0 := SimplexCategory.mk 0
  let mk1 := SimplexCategory.mk 1
  refine ⟨fun w => ?_⟩
  let unitToTot : 𝟙_ SSet.{u} ⟶ ssetHolim Y0 :=
    { app := fun m => TypeCat.ofHom fun _ =>
        (ssetHolim Y0).map (SimplexCategory.const m.unop mk0 0).op w
      naturality := fun m₁ m₂ β => (by ext _; refine (by
        change (ssetHolim Y0).map _ w =
          (ssetHolim Y0).map β ((ssetHolim Y0).map _ w)
        rw [← Functor.map_comp_apply]
        have hhom0 : SimplexCategory.const m₂.unop mk0 0 =
            β.unop ≫ SimplexCategory.const m₁.unop mk0 0 :=
          SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))
        have hhom : (SimplexCategory.const m₂.unop mk0 0).op =
            (SimplexCategory.const m₁.unop mk0 0).op ≫ β :=
          Quiver.Hom.unop_inj hhom0
        exact congrArg (fun g => (ssetHolim Y0).map g w) hhom)) }
  let α : SSet.stdSimplex.{u} ⟶ cosimpReplLim Y0 := natTransOfHomTot unitToTot
  let vOf (i : CospanObj.{u}) : (Y0.obj i).obj (op mk0) :=
    SSet.yonedaEquiv
      (α.app mk0 ≫ limit.π (cosimpReplObj Y0 mk0) i ≫
        Pi.π (fun c : NerveChain CospanObj.{u} i mk0 => Y0.obj (c.chain.obj (Fin.last 0)))
          (constChain0 i))
  have hedge : ∀ (i : CospanObj.{u}) (f : i ⟶ CospanObj.mid),
      Joined (realizeVertex (Y0.obj CospanObj.mid) ((Y0.map f).app (op mk0) (vOf i)))
        (realizeVertex (Y0.obj CospanObj.mid) (vOf CospanObj.mid)) := fun i f => by
    let c1 := arrowChain1 i f
    let eMap : SSet.stdSimplex.{u}.obj mk1 ⟶ Y0.obj CospanObj.mid :=
      α.app mk1 ≫ limit.π (cosimpReplObj Y0 mk1) i ≫
        Pi.π (fun c : NerveChain CospanObj.{u} i mk1 => Y0.obj (c.chain.obj (Fin.last 1))) c1
    let e : (Y0.obj CospanObj.mid).obj (op mk1) := SSet.yonedaEquiv eMap
    have hd1 : (Y0.obj CospanObj.mid).map (SimplexCategory.δ (1 : Fin 2)).op e =
        (Y0.map f).app (op mk0) (vOf i) := by
      rw [← yonedaEquiv_map_comp]
      have hnat := congrArg
        (· ≫ limit.π (cosimpReplObj Y0 mk1) i ≫
          Pi.π (fun c : NerveChain CospanObj.{u} i mk1 => Y0.obj (c.chain.obj (Fin.last 1))) c1)
        (α.naturality (SimplexCategory.δ (1 : Fin 2)))
      have heq : SSet.stdSimplex.{u}.map (SimplexCategory.δ (1 : Fin 2)) ≫ eMap =
          (α.app mk0 ≫ (cosimpReplLim Y0).map (SimplexCategory.δ (1 : Fin 2))) ≫
            limit.π (cosimpReplObj Y0 mk1) i ≫
            Pi.π (fun c : NerveChain CospanObj.{u} i mk1 =>
              Y0.obj (c.chain.obj (Fin.last 1))) c1 :=
        (Category.assoc _ _ _).symm.trans hnat
      rw [heq]
      have hred : (α.app mk0 ≫ (cosimpReplLim Y0).map (SimplexCategory.δ (1 : Fin 2))) ≫
            limit.π (cosimpReplObj Y0 mk1) i ≫
            Pi.π (fun c : NerveChain CospanObj.{u} i mk1 =>
              Y0.obj (c.chain.obj (Fin.last 1))) c1 =
          α.app mk0 ≫ limit.π (cosimpReplObj Y0 mk0) i ≫
            Pi.π (fun c : NerveChain CospanObj.{u} i mk0 => Y0.obj (c.chain.obj (Fin.last 0)))
              (c1.pull (SimplexCategory.δ (1 : Fin 2))) ≫
              Y0.map (c1.tailHom (SimplexCategory.δ (1 : Fin 2))) :=
        (Category.assoc _ _ _).trans (congrArg (α.app mk0 ≫ ·)
          (((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ _)
              (limMap_π (cosimpReplMap Y0 (SimplexCategory.δ (1 : Fin 2))) i))).trans
            ((Category.assoc _ _ _).trans (congrArg (limit.π (cosimpReplObj Y0 mk0) i ≫ ·)
              (Pi.lift_π _ c1)))))
      have hpull : c1.pull (SimplexCategory.δ (1 : Fin 2)) = constChain0 i := by
        have hch : (c1.pull (SimplexCategory.δ (1 : Fin 2))).chain = (constChain0 i).chain :=
          CategoryTheory.Functor.ext (fun r => by
            have hr : r = 0 := @Subsingleton.elim (Fin 1) inferInstance r 0
            subst hr; rfl)
            (fun _ _ _ => @Subsingleton.elim _ (cospanHom_subsingleton _ _) _ _)
        cases c1p : c1.pull (SimplexCategory.δ (1 : Fin 2)) with | mk ch hd =>
          rw [c1p] at hch; dsimp only at hch; subst hch
          exact congrArg (NerveChain.mk _) (@Subsingleton.elim _ (cospanHom_subsingleton _ _) _ _)
      have hstep : ∀ (d : NerveChain CospanObj.{u} i mk0), d = constChain0 i →
          ∀ (g : d.chain.obj (Fin.last 0) ⟶ CospanObj.mid),
          Pi.π (fun c : NerveChain CospanObj.{u} i mk0 => Y0.obj (c.chain.obj (Fin.last 0))) d ≫
            Y0.map g =
          Pi.π (fun c : NerveChain CospanObj.{u} i mk0 => Y0.obj (c.chain.obj (Fin.last 0)))
            (constChain0 i) ≫ Y0.map f := by
        rintro _ rfl g
        exact congrArg (_ ≫ Y0.map ·) (@Subsingleton.elim _ (cospanHom_subsingleton _ _) g f)
      have hcomp : α.app mk0 ≫ limit.π (cosimpReplObj Y0 mk0) i ≫
          Pi.π (fun c : NerveChain CospanObj.{u} i mk0 => Y0.obj (c.chain.obj (Fin.last 0)))
            (c1.pull (SimplexCategory.δ (1 : Fin 2))) ≫
            Y0.map (c1.tailHom (SimplexCategory.δ (1 : Fin 2))) =
          (α.app mk0 ≫ limit.π (cosimpReplObj Y0 mk0) i ≫
            Pi.π (fun c : NerveChain CospanObj.{u} i mk0 => Y0.obj (c.chain.obj (Fin.last 0)))
              (constChain0 i)) ≫ Y0.map f :=
        (congrArg (α.app mk0 ≫ limit.π (cosimpReplObj Y0 mk0) i ≫ ·)
          (hstep _ hpull (c1.tailHom (SimplexCategory.δ (1 : Fin 2))))).trans
          ((congrArg (α.app mk0 ≫ ·) (Category.assoc _ _ _).symm).trans
            (Category.assoc _ _ _).symm)
      exact (congrArg SSet.yonedaEquiv (hred.trans hcomp)).trans (SSet.yonedaEquiv_comp _ _)
    have hd0 : (Y0.obj CospanObj.mid).map (SimplexCategory.δ (0 : Fin 2)).op e =
        vOf CospanObj.mid := by
      rw [← yonedaEquiv_map_comp]
      have hnat := congrArg
        (· ≫ limit.π (cosimpReplObj Y0 mk1) i ≫
          Pi.π (fun c : NerveChain CospanObj.{u} i mk1 => Y0.obj (c.chain.obj (Fin.last 1))) c1)
        (α.naturality (SimplexCategory.δ (0 : Fin 2)))
      have heq : SSet.stdSimplex.{u}.map (SimplexCategory.δ (0 : Fin 2)) ≫ eMap =
          (α.app mk0 ≫ (cosimpReplLim Y0).map (SimplexCategory.δ (0 : Fin 2))) ≫
            limit.π (cosimpReplObj Y0 mk1) i ≫
            Pi.π (fun c : NerveChain CospanObj.{u} i mk1 =>
              Y0.obj (c.chain.obj (Fin.last 1))) c1 :=
        (Category.assoc _ _ _).symm.trans hnat
      rw [heq]
      have hred : (α.app mk0 ≫ (cosimpReplLim Y0).map (SimplexCategory.δ (0 : Fin 2))) ≫
            limit.π (cosimpReplObj Y0 mk1) i ≫
            Pi.π (fun c : NerveChain CospanObj.{u} i mk1 =>
              Y0.obj (c.chain.obj (Fin.last 1))) c1 =
          α.app mk0 ≫ limit.π (cosimpReplObj Y0 mk0) i ≫
            Pi.π (fun c : NerveChain CospanObj.{u} i mk0 => Y0.obj (c.chain.obj (Fin.last 0)))
              (c1.pull (SimplexCategory.δ (0 : Fin 2))) ≫
              Y0.map (c1.tailHom (SimplexCategory.δ (0 : Fin 2))) :=
        (Category.assoc _ _ _).trans (congrArg (α.app mk0 ≫ ·)
          (((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ _)
              (limMap_π (cosimpReplMap Y0 (SimplexCategory.δ (0 : Fin 2))) i))).trans
            ((Category.assoc _ _ _).trans (congrArg (limit.π (cosimpReplObj Y0 mk0) i ≫ ·)
              (Pi.lift_π _ c1)))))
      have hpi : limit.π (cosimpReplObj Y0 mk0) i ≫
            Pi.π (fun c : NerveChain CospanObj.{u} i mk0 => Y0.obj (c.chain.obj (Fin.last 0)))
              ((constChain0 CospanObj.mid).precomp f) =
          limit.π (cosimpReplObj Y0 mk0) CospanObj.mid ≫
            Pi.π (fun c : NerveChain CospanObj.{u} CospanObj.mid mk0 =>
              Y0.obj (c.chain.obj (Fin.last 0))) (constChain0 CospanObj.mid) :=
        ((congrArg (limit.π (cosimpReplObj Y0 mk0) i ≫ ·)
          (Pi.lift_π _ (constChain0 CospanObj.mid)).symm).trans
          (Category.assoc _ _ _).symm).trans
          (congrArg (· ≫ _) (limit.w (cosimpReplObj Y0 mk0) f))
      have hpull : c1.pull (SimplexCategory.δ (0 : Fin 2)) =
          (constChain0 CospanObj.mid).precomp f := by
        have hch : (c1.pull (SimplexCategory.δ (0 : Fin 2))).chain =
            ((constChain0 CospanObj.mid).precomp f).chain :=
          CategoryTheory.Functor.ext (fun r => by
            have hr : r = 0 := @Subsingleton.elim (Fin 1) inferInstance r 0
            subst hr; rfl)
            (fun _ _ _ => @Subsingleton.elim _ (cospanHom_subsingleton _ _) _ _)
        cases c1p : c1.pull (SimplexCategory.δ (0 : Fin 2)) with | mk ch hd =>
          rw [c1p] at hch; dsimp only at hch; subst hch
          exact congrArg (NerveChain.mk _) (@Subsingleton.elim _ (cospanHom_subsingleton _ _) _ _)
      have hstep : ∀ (d : NerveChain CospanObj.{u} i mk0),
          d = (constChain0 CospanObj.mid).precomp f →
          ∀ (g : d.chain.obj (Fin.last 0) ⟶ CospanObj.mid),
          Pi.π (fun c : NerveChain CospanObj.{u} i mk0 => Y0.obj (c.chain.obj (Fin.last 0))) d ≫
            Y0.map g =
          Pi.π (fun c : NerveChain CospanObj.{u} i mk0 => Y0.obj (c.chain.obj (Fin.last 0)))
            ((constChain0 CospanObj.mid).precomp f) := by
        rintro _ rfl g
        have hg : g = 𝟙 CospanObj.mid := @Subsingleton.elim _ (cospanHom_subsingleton _ _) _ _
        exact (congrArg (_ ≫ Y0.map ·) hg).trans
          ((congrArg (_ ≫ ·) (Y0.map_id CospanObj.mid)).trans (Category.comp_id _))
      exact congrArg SSet.yonedaEquiv (hred.trans
        ((congrArg (α.app mk0 ≫ limit.π (cosimpReplObj Y0 mk0) i ≫ ·)
          (hstep _ hpull (c1.tailHom (SimplexCategory.δ (0 : Fin 2))))).trans
          (congrArg (α.app mk0 ≫ ·) hpi)))
    have hj := joined_of_edge (Y0.obj CospanObj.mid) e
    rwa [hd1, hd0] at hj
  have hpt_conn : ∀ (i : CospanObj.{u})
      (u0 : ((bisimpSlice mk0).obj (cospanDiag.{u}.obj i)).obj (op mk0))
      (hsub : ∀ a b : ((bisimpSlice mk0).obj (cospanDiag.{u}.obj i)).obj (op mk0), a = b)
      (hiso : (bisimpSlice mk0).obj (cospanDiag.{u}.obj i) ≅ SSet.stdSimplex.{u}.obj mk0),
      Joined (realizeVertex (Y0.obj i) (((bisimpSlice mk0).map (η.app i)).app (op mk0) u0))
        (realizeVertex (Y0.obj i) (vOf i)) := fun i u0 _ hiso => by
    let ηi := (bisimpSlice mk0).map (η.app i)
    have hsurj := ((hweq i mk0).1).2 (Quotient.mk _ (realizeVertex (Y0.obj i) (vOf i)))
    rcases hsurj with ⟨q, hq⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    have hpc : PathConnectedSpace
        (SSet.toTop.obj ((bisimpSlice mk0).obj (cospanDiag.{u}.obj i))) := by
      have : PathConnectedSpace (SSet.toTop.obj (SSet.stdSimplex.{u}.obj mk0)) :=
        (TopCat.homeoOfIso (SSet.toTopSimplex.{u}.app mk0)).symm.surjective.pathConnectedSpace
          (TopCat.homeoOfIso (SSet.toTopSimplex.{u}.app mk0)).symm.continuous
      exact (TopCat.homeoOfIso (SSet.toTop.mapIso hiso)).symm.surjective.pathConnectedSpace
        (TopCat.homeoOfIso (SSet.toTop.mapIso hiso)).symm.continuous
    have hjx : Joined (realizeVertex _ u0) x := @PathConnectedSpace.joined _ _ hpc _ _
    have hj1 : Joined ((SSet.toTop.map ηi).hom (realizeVertex _ u0))
        ((SSet.toTop.map ηi).hom x) := hjx.map (SSet.toTop.map ηi).hom.continuous
    rw [realizeVertex_map] at hj1
    have hj2 : Joined ((SSet.toTop.map ηi).hom x) (realizeVertex (Y0.obj i) (vOf i)) :=
      Quotient.exact hq
    exact hj1.trans hj2
  have hmk0Sub : ∀ (m : SimplexCategoryᵒᵖ) (a b : (SSet.stdSimplex.{u}.obj mk0).obj m), a = b :=
    fun _ a b => SSet.stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x =>
        @Subsingleton.elim (Fin 1) inferInstance
          ((SSet.stdSimplex.objEquiv a).toOrderHom x)
          ((SSet.stdSimplex.objEquiv b).toOrderHom x))))
  have ptIso : (bisimpSlice mk0).obj ptBisimp.{u} ≅ SSet.stdSimplex.{u}.obj mk0 :=
    NatIso.ofComponents
      (fun m => Equiv.toIso
        { toFun := fun _ => SSet.stdSimplex.objEquiv.symm (SimplexCategory.const m.unop mk0 0)
          invFun := fun _ => PUnit.unit
          left_inv := fun _ => rfl
          right_inv := fun a => hmk0Sub m _ a })
      (fun _ => by ext _; exact hmk0Sub _ _ _)
  let fL : CospanObj.left.{u} ⟶ CospanObj.mid := PUnit.unit
  let fR : CospanObj.right.{u} ⟶ CospanObj.mid := PUnit.unit
  have hjL := (hpt_conn .left PUnit.unit (fun _ _ => rfl) ptIso).map
    (SSet.toTop.map (Y0.map fL)).hom.continuous
  have hjR := (hpt_conn .right PUnit.unit (fun _ _ => rfl) ptIso).map
    (SSet.toTop.map (Y0.map fR)).hom.continuous
  rw [realizeVertex_map, realizeVertex_map] at hjL hjR
  let ηM := (bisimpSlice mk0).map (η.app CospanObj.mid)
  let vFalse : ((bisimpSlice mk0).obj (cospanDiag.obj CospanObj.mid)).obj (op mk0) :=
    fun _ => ⟨false⟩
  let vTrue : ((bisimpSlice mk0).obj (cospanDiag.obj CospanObj.mid)).obj (op mk0) :=
    fun _ => ⟨true⟩
  have hnatL : (Y0.map fL).app (op mk0)
      (((bisimpSlice mk0).map (η.app CospanObj.left)).app (op mk0) PUnit.unit) =
      ηM.app (op mk0) vFalse :=
    (congrArg (fun h : cospanDiag.obj .left ⟶ Y.obj .mid =>
      ((bisimpSlice mk0).map h).app (op mk0) PUnit.unit) (η.naturality fL)).symm
  have hnatR : (Y0.map fR).app (op mk0)
      (((bisimpSlice mk0).map (η.app CospanObj.right)).app (op mk0) PUnit.unit) =
      ηM.app (op mk0) vTrue :=
    (congrArg (fun h : cospanDiag.obj .right ⟶ Y.obj .mid =>
      ((bisimpSlice mk0).map h).app (op mk0) PUnit.unit) (η.naturality fR)).symm
  rw [hnatL] at hjL
  rw [hnatR] at hjR
  have hjMid : Joined
      (realizeVertex ((bisimpSlice mk0).obj (Y.obj CospanObj.mid)) (ηM.app (op mk0) vFalse))
      (realizeVertex ((bisimpSlice mk0).obj (Y.obj CospanObj.mid)) (ηM.app (op mk0) vTrue)) :=
    (hjL.trans (hedge .left fL)).trans ((hedge .right fR).symm.trans hjR.symm)
  rw [← realizeVertex_map ηM vFalse, ← realizeVertex_map ηM vTrue] at hjMid
  have hqeq : piZeroMap (SSet.toTop.map ηM).hom
        (Quotient.mk _ (realizeVertex _ (fun _ => ⟨false⟩))) =
      piZeroMap (SSet.toTop.map ηM).hom
        (Quotient.mk _ (realizeVertex _ (fun _ => ⟨true⟩))) :=
    Quotient.sound hjMid
  have hj0 : Joined (realizeVertex ((bisimpSlice mk0).obj codiscBisimp.{u}) (fun _ => ⟨false⟩))
      (realizeVertex ((bisimpSlice mk0).obj codiscBisimp.{u}) (fun _ => ⟨true⟩)) :=
    Quotient.exact (((hweq CospanObj.mid mk0).1).1 hqeq)
  let toBool : (bisimpSlice mk0).obj codiscBisimp.{u} ⟶ constSSet (ULift.{u} Bool) :=
    { app := fun _ => TypeCat.ofHom fun t => t 0
      naturality := fun _ _ _ => rfl }
  have hjB := hj0.map (SSet.toTop.map toBool).hom.continuous
  rw [realizeVertex_map toBool vFalse, realizeVertex_map toBool vTrue] at hjB
  exact not_joined_constBool hjB

theorem main_false :
    ¬ (∀ (I : Type u) [SmallCategory I] (X : I ⥤ Bisimp.{u}),
        ∃ (Y : I ⥤ Bisimp.{u}) (η : X ⟶ Y),
          (∀ i : I, IsPointwiseFibrant (Y.obj i)) ∧
          (∀ i : I, BisimpWeakEquiv (η.app i)) ∧
          ∀ k : SimplexCategory,
            SSetWeakEquivZigZag
              ((bisimpSlice k).obj (bisimpHolim Y))
              (ssetHolim (Y ⋙ bisimpSlice k))) := by
  intro hmain
  obtain ⟨Y, η, _, hweq, hzz⟩ := hmain CospanObj.{u} cospanDiag.{u}
  have hne := nonempty_bisimpHolim η
  have hemp : IsEmpty
      (ZerothHomotopy
        (SSet.toTop.obj (ssetHolim (Y ⋙ bisimpSlice (SimplexCategory.mk 0))))) := by
    have := isEmpty_toTop_of_isEmpty_zero _ (isEmpty_ssetHolim_zero η hweq)
    exact ⟨fun q => by obtain ⟨x, _⟩ := Quotient.exists_rep q; exact IsEmpty.false x⟩
  obtain ⟨q⟩ := (zigzag_nonempty_pi0 (hzz (SimplexCategory.mk 0))).mp hne
  exact hemp.false q

end MO261579

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261579.main) :=
  MO261579.main_false
