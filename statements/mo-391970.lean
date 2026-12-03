import Mathlib

namespace OMA.S_mo_391970

open CategoryTheory AlgebraicTopology

/-- Restricted-scalar module wrapper to transport `B'`-modules along `(φA, φB)`. -/
structure RestrictedMod {A B A' B' : Type} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    (φA : A →+* A') (φB : B →+* B') (M : Type) : Type where
  val : M

noncomputable instance {A B A' B' M : Type} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    (φA : A →+* A') (φB : B →+* B') [AddCommGroup M] :
    AddCommGroup (RestrictedMod φA φB M) :=
  (Equiv.mk RestrictedMod.val RestrictedMod.mk (fun _ => Eq.refl _) (fun _ => Eq.refl _)).addCommGroup

noncomputable instance {A B A' B' M : Type} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    (φA : A →+* A') (φB : B →+* B') [AddCommGroup M] [Module B' M] :
    Module B (RestrictedMod φA φB M) where
  smul b m := ⟨φB b • m.val⟩
  one_smul m := congrArg RestrictedMod.mk (by simp only [map_one, one_smul])
  mul_smul b₁ b₂ m := congrArg RestrictedMod.mk (by
    change φB (b₁ * b₂) • m.val = φB b₁ • (φB b₂ • m.val)
    rw [map_mul, mul_smul])
  smul_zero b := congrArg RestrictedMod.mk (smul_zero _)
  smul_add b m₁ m₂ := congrArg RestrictedMod.mk (smul_add _ _ _)
  add_smul b₁ b₂ m := congrArg RestrictedMod.mk (by
    change φB (b₁ + b₂) • m.val = φB b₁ • m.val + φB b₂ • m.val
    rw [map_add, add_smul])
  zero_smul m := congrArg RestrictedMod.mk (by simp only [map_zero, zero_smul])

noncomputable instance {A B A' B' M : Type} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    (φA : A →+* A') (φB : B →+* B') [Algebra A B] [Algebra A' B']
    [AddCommGroup M] [Module A' M] [Module B' M] [IsScalarTower A' B' M] :
    Module A (RestrictedMod φA φB M) where
  smul a m := ⟨φB (algebraMap A B a) • m.val⟩
  one_smul m := congrArg RestrictedMod.mk (by simp only [map_one, one_smul])
  mul_smul a₁ a₂ m := congrArg RestrictedMod.mk (by
    change φB (algebraMap A B (a₁ * a₂)) • m.val =
      φB (algebraMap A B a₁) • (φB (algebraMap A B a₂) • m.val)
    rw [map_mul, map_mul, mul_smul])
  smul_zero a := congrArg RestrictedMod.mk (smul_zero _)
  smul_add a m₁ m₂ := congrArg RestrictedMod.mk (smul_add _ _ _)
  add_smul a₁ a₂ m := congrArg RestrictedMod.mk (by
    change φB (algebraMap A B (a₁ + a₂)) • m.val =
      φB (algebraMap A B a₁) • m.val + φB (algebraMap A B a₂) • m.val
    rw [map_add, map_add, add_smul])
  zero_smul m := congrArg RestrictedMod.mk (by simp only [map_zero, zero_smul])

noncomputable instance {A B A' B' M : Type} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    (φA : A →+* A') (φB : B →+* B') [Algebra A B] [Algebra A' B']
    [AddCommGroup M] [Module A' M] [Module B' M] [IsScalarTower A' B' M] :
    IsScalarTower A B (RestrictedMod φA φB M) where
  smul_assoc a b m := congrArg RestrictedMod.mk (by
    change φB (a • b) • m.val = φB (algebraMap A B a) • (φB b • m.val)
    rw [Algebra.smul_def, map_mul, mul_smul])

/-- Universal derivation from `B` into `Ω[B' / A']` viewed over `(A, B)`. -/
noncomputable def kaehlerPullDeriv {A B A' B' : Type} [CommRing A] [CommRing B]
    [CommRing A'] [CommRing B'] [Algebra A B] [Algebra A' B']
    (φA : A →+* A') (φB : B →+* B')
    (hcomm : φB.comp (algebraMap A B) = (algebraMap A' B').comp φA) :
    Derivation A B (RestrictedMod φA φB (KaehlerDifferential A' B')) where
  toFun b := ⟨KaehlerDifferential.D A' B' (φB b)⟩
  map_add' x y := congrArg RestrictedMod.mk (by rw [map_add, Derivation.map_add])
  map_smul' r x := congrArg RestrictedMod.mk (by
    change KaehlerDifferential.D A' B' (φB (r • x)) =
      φB (algebraMap A B r) • KaehlerDifferential.D A' B' (φB x)
    have hr : φB (algebraMap A B r) = algebraMap A' B' (φA r) := RingHom.congr_fun hcomm r
    rw [Algebra.smul_def, map_mul, hr, ← Algebra.smul_def, Derivation.map_smul, algebraMap_smul])
  map_one_eq_zero' := congrArg RestrictedMod.mk (by rw [map_one, Derivation.map_one_eq_zero])
  leibniz' x y := congrArg RestrictedMod.mk (by
    change KaehlerDifferential.D A' B' (φB (x * y)) =
      φB x • KaehlerDifferential.D A' B' (φB y) + φB y • KaehlerDifferential.D A' B' (φB x)
    rw [map_mul, Derivation.leibniz])

/-- Pushforward on Kahler differentials `Ω[B / A] →+ Ω[B' / A']`. -/
noncomputable def kaehlerPullMap {A B A' B' : Type} [CommRing A] [CommRing B]
    [CommRing A'] [CommRing B'] [Algebra A B] [Algebra A' B']
    (φA : A →+* A') (φB : B →+* B')
    (hcomm : φB.comp (algebraMap A B) = (algebraMap A' B').comp φA) :
    KaehlerDifferential A B →+ KaehlerDifferential A' B' where
  toFun w := (Derivation.liftKaehlerDifferential (kaehlerPullDeriv φA φB hcomm) w).val
  map_zero' := congrArg RestrictedMod.val (map_zero _)
  map_add' x y := congrArg RestrictedMod.val (map_add _ x y)

/-- Degreewise Kahler differentials `Ω^1_{B_n / A_n}` assembled as a simplicial abelian group. -/
noncomputable def kaehlerSimplicial {A B : SimplicialObject CommRingCat.{0}} (f : A ⟶ B) :
    SimplicialObject AddCommGrpCat.{0} where
  obj Δ :=
    letI : Algebra (A.obj Δ) (B.obj Δ) := (f.app Δ).hom.toAlgebra
    AddCommGrpCat.of (KaehlerDifferential (A.obj Δ) (B.obj Δ))
  map {Δ Δ'} α :=
    letI : Algebra (A.obj Δ) (B.obj Δ) := (f.app Δ).hom.toAlgebra
    letI : Algebra (A.obj Δ') (B.obj Δ') := (f.app Δ').hom.toAlgebra
    AddCommGrpCat.ofHom (kaehlerPullMap (A.map α).hom (B.map α).hom
      (congrArg CommRingCat.Hom.hom (f.naturality α).symm))
  map_id Δ := by
    let _ : Algebra (A.obj Δ) (B.obj Δ) := (f.app Δ).hom.toAlgebra
    ext w
    have hw : w ∈ Submodule.span (B.obj Δ)
        (Set.range (KaehlerDifferential.D (A.obj Δ) (B.obj Δ))) := by
      rw [KaehlerDifferential.span_range_derivation]; exact Submodule.mem_top
    refine Submodule.span_induction (p := fun w _ =>
        kaehlerPullMap (A.map (𝟙 Δ)).hom (B.map (𝟙 Δ)).hom
          (congrArg CommRingCat.Hom.hom (f.naturality (𝟙 Δ)).symm) w = w) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨b, rfl⟩
      dsimp [kaehlerPullMap]
      rw [Derivation.liftKaehlerDifferential_comp_D]
      change KaehlerDifferential.D (A.obj Δ) (B.obj Δ) ((B.map (𝟙 Δ)).hom b) = _
      have hb : (B.map (𝟙 Δ)).hom b = b := congrArg (fun g : B.obj Δ ⟶ B.obj Δ => g.hom b) (B.map_id Δ)
      rw [hb]
    · exact map_zero _
    · intro x y _ _ hx hy; rw [map_add, hx, hy]
    · intro b x _ hx
      change (Derivation.liftKaehlerDifferential (kaehlerPullDeriv _ _ _) (b • x)).val = b • x
      rw [map_smul]
      change (B.map (𝟙 Δ)).hom b • kaehlerPullMap _ _ _ x = b • x
      have hb : (B.map (𝟙 Δ)).hom b = b := congrArg (fun g : B.obj Δ ⟶ B.obj Δ => g.hom b) (B.map_id Δ)
      rw [hb, hx]
  map_comp {Δ₁ Δ₂ Δ₃} α β := by
    let _ : Algebra (A.obj Δ₁) (B.obj Δ₁) := (f.app Δ₁).hom.toAlgebra
    let _ : Algebra (A.obj Δ₂) (B.obj Δ₂) := (f.app Δ₂).hom.toAlgebra
    let _ : Algebra (A.obj Δ₃) (B.obj Δ₃) := (f.app Δ₃).hom.toAlgebra
    ext w
    have hw : w ∈ Submodule.span (B.obj Δ₁)
        (Set.range (KaehlerDifferential.D (A.obj Δ₁) (B.obj Δ₁))) := by
      rw [KaehlerDifferential.span_range_derivation]; exact Submodule.mem_top
    refine Submodule.span_induction (p := fun w _ =>
        kaehlerPullMap (A.map (α ≫ β)).hom (B.map (α ≫ β)).hom
          (congrArg CommRingCat.Hom.hom (f.naturality (α ≫ β)).symm) w =
        kaehlerPullMap (A.map β).hom (B.map β).hom
          (congrArg CommRingCat.Hom.hom (f.naturality β).symm)
          (kaehlerPullMap (A.map α).hom (B.map α).hom
            (congrArg CommRingCat.Hom.hom (f.naturality α).symm) w)) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨b, rfl⟩
      dsimp [kaehlerPullMap]
      rw [Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D]
      change KaehlerDifferential.D (A.obj Δ₃) (B.obj Δ₃) ((B.map (α ≫ β)).hom b) =
        (Derivation.liftKaehlerDifferential (kaehlerPullDeriv _ _ _)
          (KaehlerDifferential.D (A.obj Δ₂) (B.obj Δ₂) ((B.map α).hom b))).val
      rw [Derivation.liftKaehlerDifferential_comp_D]
      change KaehlerDifferential.D _ _ ((B.map (α ≫ β)).hom b) =
        KaehlerDifferential.D _ _ ((B.map β).hom ((B.map α).hom b))
      have hb : (B.map (α ≫ β)).hom b = (B.map β).hom ((B.map α).hom b) :=
        congrArg (fun g : B.obj Δ₁ ⟶ B.obj Δ₃ => g.hom b) (B.map_comp α β)
      rw [hb]
    · simp only [map_zero]
    · intro x y _ _ hx hy; simp only [map_add, hx, hy]
    · intro b x _ hx
      dsimp [kaehlerPullMap]
      rw [map_smul, map_smul]
      change (B.map (α ≫ β)).hom b • kaehlerPullMap _ _ _ x =
        (Derivation.liftKaehlerDifferential (kaehlerPullDeriv _ _ _) ((B.map α).hom b • _)).val
      rw [map_smul]
      change (B.map (α ≫ β)).hom b • kaehlerPullMap _ _ _ x =
        (B.map β).hom ((B.map α).hom b) • kaehlerPullMap _ _ _ (kaehlerPullMap _ _ _ x)
      have hb : (B.map (α ≫ β)).hom b = (B.map β).hom ((B.map α).hom b) :=
        congrArg (fun g : B.obj Δ₁ ⟶ B.obj Δ₃ => g.hom b) (B.map_comp α β)
      rw [hb, hx]

/-- Forgetful functor from commutative rings to additive commutative groups. -/
def commRingToAddCommGrp : CommRingCat.{0} ⥤ AddCommGrpCat.{0} where
  obj R := AddCommGrpCat.of R
  map f := AddCommGrpCat.ofHom f.hom.toAddMonoidHom

/-- A morphism of simplicial commutative rings is a quasi-isomorphism if it induces
isomorphisms on the homology of the associated alternating face map complexes. -/
def IsQuasiIso {A B : SimplicialObject CommRingCat.{0}} (f : A ⟶ B) : Prop :=
  ∀ n : ℕ, CategoryTheory.IsIso (HomologicalComplex.homologyMap
    ((alternatingFaceMapComplex AddCommGrpCat.{0}).map
      (Functor.whiskerRight f commRingToAddCommGrp)) n)

/-- A simplicial abelian group is acyclic if all homology groups of its alternating
face map complex are trivial. -/
def IsAcyclic (X : SimplicialObject AddCommGrpCat.{0}) : Prop :=
  ∀ n : ℕ, Subsingleton (((alternatingFaceMapComplex AddCommGrpCat.{0}).obj X).homology n)

/-- If `A_• → B_•` is a quasi-isomorphism of simplicial commutative rings, then the
simplicial module of Kahler differentials `Ω^1_{B_• / A_•}` is acyclic. -/
theorem main :
    ∀ {A B : SimplicialObject CommRingCat.{0}} (f : A ⟶ B),
      IsQuasiIso f → IsAcyclic (kaehlerSimplicial f) := by
  sorry

end OMA.S_mo_391970
