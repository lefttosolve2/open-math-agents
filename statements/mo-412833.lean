import Mathlib

namespace OMA.S_mo_412833

open CategoryTheory

universe v u

/-- A Quillen closed model category structure on a category `C`, specified by its classes
of weak equivalences `W`, cofibrations `Cof`, and fibrations `Fib`. -/
structure IsModelStructure {C : Type u} [Category.{v} C]
    (W Cof Fib : MorphismProperty C) : Prop where
  hasLimits : Limits.HasLimitsOfSize.{v, v} C
  hasColimits : Limits.HasColimitsOfSize.{v, v} C
  twoOfThree : W.HasTwoOutOfThreeProperty
  weakEquiv_retract : W.IsStableUnderRetracts
  cof_retract : Cof.IsStableUnderRetracts
  fib_retract : Fib.IsStableUnderRetracts
  lift_cof_trivialFib : ∀ ⦃A B X Y : C⦄ (i : A ⟶ B) (q : X ⟶ Y),
    Cof i → Fib q → W q → HasLiftingProperty i q
  lift_trivialCof_fib : ∀ ⦃A B X Y : C⦄ (i : A ⟶ B) (q : X ⟶ Y),
    Cof i → W i → Fib q → HasLiftingProperty i q
  factor_cof_trivialFib : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
    ∃ (Z : C) (i : X ⟶ Z) (q : Z ⟶ Y), f = i ≫ q ∧ Cof i ∧ Fib q ∧ W q
  factor_trivialCof_fib : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
    ∃ (Z : C) (i : X ⟶ Z) (q : Z ⟶ Y), f = i ≫ q ∧ Cof i ∧ W i ∧ Fib q

/-- Weak equivalences of the left-transferred model structure along a left adjoint `L`. -/
def LeftTransferredWeakEquiv {D : Type u} [Category.{v} D] {M : Type u} [Category.{v} M]
    (W : MorphismProperty M) (L : D ⥤ M) : MorphismProperty D :=
  W.inverseImage L

/-- Cofibrations of the left-transferred model structure along a left adjoint `L`. -/
def LeftTransferredCofibration {D : Type u} [Category.{v} D] {M : Type u} [Category.{v} M]
    (Cof : MorphismProperty M) (L : D ⥤ M) : MorphismProperty D :=
  Cof.inverseImage L

/-- Fibrations of the left-transferred model structure along a left adjoint `L`: morphisms
with the right lifting property against all morphisms mapped by `L` to acyclic cofibrations. -/
def LeftTransferredFibration {D : Type u} [Category.{v} D] {M : Type u} [Category.{v} M]
    (W Cof : MorphismProperty M) (L : D ⥤ M) : MorphismProperty D :=
  fun _ _ q => ∀ ⦃A B : D⦄ (i : A ⟶ B), Cof (L.map i) → W (L.map i) → HasLiftingProperty i q

/-- Transport a homogeneous element of a graded family along an equality of degrees. -/
def degCast {E : ℕ → Type} {m n : ℕ} (h : m = n) (x : E m) : E n :=
  Eq.rec (motive := fun k _ => E k) x h

/-- A non-negatively graded unital commutative differential graded algebra over `ℚ`, with
cohomological differential of degree `+1`. -/
structure RatCDGA where
  deg : ℕ → Type
  instAddCommGroup : ∀ n : ℕ, AddCommGroup (deg n)
  instModule : ∀ n : ℕ, Module ℚ (deg n)
  one : deg 0
  mul : ∀ {m n : ℕ}, deg m → deg n → deg (m + n)
  diff : ∀ n : ℕ, @LinearMap ℚ ℚ _ _ (RingHom.id ℚ) (deg n) (deg (n + 1))
    (@AddCommGroup.toAddCommMonoid _ (instAddCommGroup n))
    (@AddCommGroup.toAddCommMonoid _ (instAddCommGroup (n + 1)))
    (instModule n) (instModule (n + 1))
  mul_add : ∀ {m n : ℕ} (x : deg m) (y z : deg n),
    letI := instAddCommGroup n
    letI := instAddCommGroup (m + n)
    mul x (y + z) = mul x y + mul x z
  add_mul : ∀ {m n : ℕ} (x y : deg m) (z : deg n),
    letI := instAddCommGroup m
    letI := instAddCommGroup (m + n)
    mul (x + y) z = mul x z + mul y z
  mul_smul : ∀ {m n : ℕ} (q : ℚ) (x : deg m) (y : deg n),
    letI := instAddCommGroup n
    letI := instModule n
    letI := instAddCommGroup (m + n)
    letI := instModule (m + n)
    mul x (q • y) = q • mul x y
  smul_mul : ∀ {m n : ℕ} (q : ℚ) (x : deg m) (y : deg n),
    letI := instAddCommGroup m
    letI := instModule m
    letI := instAddCommGroup (m + n)
    letI := instModule (m + n)
    mul (q • x) y = q • mul x y
  one_mul : ∀ {n : ℕ} (x : deg n), degCast (Nat.zero_add n) (mul one x) = x
  mul_one : ∀ {n : ℕ} (x : deg n), degCast (Nat.add_zero n) (mul x one) = x
  mul_assoc : ∀ {k m n : ℕ} (x : deg k) (y : deg m) (z : deg n),
    degCast (Nat.add_assoc k m n) (mul (mul x y) z) = mul x (mul y z)
  mul_comm_graded : ∀ {m n : ℕ} (x : deg m) (y : deg n),
    letI := instAddCommGroup (m + n)
    letI := instModule (m + n)
    mul x y = ((-1 : ℚ) ^ (m * n)) • degCast (Nat.add_comm n m) (mul y x)
  diff_sq : ∀ {n : ℕ} (x : deg n),
    letI := instAddCommGroup (n + 2)
    diff (n + 1) (diff n x) = 0
  leibniz : ∀ {m n : ℕ} (x : deg m) (y : deg n),
    letI := instAddCommGroup (m + n + 1)
    letI := instModule (m + n + 1)
    diff (m + n) (mul x y) =
      degCast (Nat.succ_add m n) (mul (diff m x) y) +
        ((-1 : ℚ) ^ m) • mul x (diff n y)

instance instRatCDGAAddCommGroup (A : RatCDGA) (n : ℕ) : AddCommGroup (A.deg n) :=
  A.instAddCommGroup n

instance instRatCDGAModule (A : RatCDGA) (n : ℕ) : Module ℚ (A.deg n) :=
  A.instModule n

/-- A morphism of non-negatively graded rational commutative differential graded algebras. -/
structure RatCDGAHom (A B : RatCDGA) where
  toFun : ∀ n : ℕ, A.deg n →ₗ[ℚ] B.deg n
  map_one : toFun 0 A.one = B.one
  map_mul : ∀ {m n : ℕ} (x : A.deg m) (y : A.deg n),
    toFun (m + n) (A.mul x y) = B.mul (toFun m x) (toFun n y)
  map_diff : ∀ {n : ℕ} (x : A.deg n),
    toFun (n + 1) (A.diff n x) = B.diff n (toFun n x)

instance instCategoryRatCDGA : LargeCategory RatCDGA where
  Hom := RatCDGAHom
  id _ :=
    { toFun := fun _ => LinearMap.id
      map_one := rfl
      map_mul := fun _ _ => rfl
      map_diff := fun _ => rfl }
  comp f g :=
    { toFun := fun n => (g.toFun n).comp (f.toFun n)
      map_one := (congrArg (g.toFun 0) f.map_one).trans g.map_one
      map_mul := fun x y => (congrArg (g.toFun _) (f.map_mul x y)).trans (g.map_mul _ _)
      map_diff := fun x => (congrArg (g.toFun _) (f.map_diff x)).trans (g.map_diff _) }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Degree-`n` cocycles `ker(d^n)` of a connective rational CDGA. -/
def cocycles (A : RatCDGA) (n : ℕ) : Submodule ℚ (A.deg n) :=
  LinearMap.ker (A.diff n)

/-- Degree-`n` coboundaries of a connective rational CDGA (`0` in degree `0`, `im(d^{n-1})`
in positive degree). -/
def coboundaries (A : RatCDGA) : (n : ℕ) → Submodule ℚ (A.deg n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (A.diff n)

/-- Coboundaries regarded as a submodule of cocycles. -/
def coboundariesInCocycles (A : RatCDGA) (n : ℕ) : Submodule ℚ (cocycles A n) :=
  (coboundaries A n).comap (cocycles A n).subtype

/-- The `n`-th cohomology vector space `H^n(A)` of a connective rational CDGA. -/
abbrev Cohomology (A : RatCDGA) (n : ℕ) : Type :=
  (cocycles A n) ⧸ (coboundariesInCocycles A n)

/-- The linear map on degree-`n` cocycles induced by a CDGA morphism. -/
def cocycleMap {A B : RatCDGA} (f : A ⟶ B) (n : ℕ) : cocycles A n →ₗ[ℚ] cocycles B n :=
  LinearMap.codRestrict (cocycles B n) ((f.toFun n).comp (cocycles A n).subtype)
    (fun z => (f.map_diff z.1).symm.trans
      ((congrArg (f.toFun (n + 1)) z.2).trans (f.toFun (n + 1)).map_zero))

/-- The induced linear map `H^n(f) : H^n(A) → H^n(B)` on degree-`n` cohomology. -/
def cohomologyMap {A B : RatCDGA} (f : A ⟶ B) (n : ℕ) :
    Cohomology A n →ₗ[ℚ] Cohomology B n :=
  Submodule.mapQ (coboundariesInCocycles A n) (coboundariesInCocycles B n) (cocycleMap f n)
    (match n with
      | 0 => fun _ hz =>
        Submodule.mem_bot (R := ℚ) |>.mpr
          ((congrArg (f.toFun 0) (Submodule.mem_bot (R := ℚ) |>.mp hz)).trans
            (f.toFun 0).map_zero)
      | m + 1 => fun _ hz =>
        Exists.elim hz (fun x hx => ⟨f.toFun m x, (f.map_diff x).symm.trans (congrArg _ hx)⟩))

/-- The orbit category `G Orbt` of a group `G`, whose objects are canonical orbits `G ⧸ H`
indexed by subgroups `H ≤ G` and whose morphisms are `G`-equivariant maps `(G ⧸ H) →[G] (G ⧸ K)`. -/
structure OrbitCategory (G : Type) [Group G] where
  subgroup : Subgroup G

instance instSmallCategoryOrbitCategory (G : Type) [Group G] :
    SmallCategory (OrbitCategory G) where
  Hom H K := (G ⧸ H.subgroup) →[G] (G ⧸ K.subgroup)
  id _ := MulActionHom.id G
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Scull's diagram category of connective rational CDGAs over the `G`-orbit category. -/
abbrev OrbitCDGA (G : Type) [Group G] : Type 1 :=
  OrbitCategory G ⥤ RatCDGA

/-- The degree-`n` kernel diagram in `OrbitCategory G ⥤ ModuleCat ℚ` of a morphism in
`OrbitCDGA G`. -/
def kernelDiagram {G : Type} [Group G] {A B : OrbitCDGA G} (f : A ⟶ B) (n : ℕ) :
    OrbitCategory G ⥤ ModuleCat ℚ where
  obj H := ModuleCat.of ℚ (LinearMap.ker ((f.app H).toFun n))
  map {H K} φ := ModuleCat.ofHom
    (LinearMap.codRestrict (LinearMap.ker ((f.app K).toFun n))
      (((A.map φ).toFun n).comp (LinearMap.ker ((f.app H).toFun n)).subtype)
      (fun x =>
        (congrArg (fun h : A.obj H ⟶ B.obj K => h.toFun n x.1) (f.naturality φ)).trans
          ((congrArg ((B.map φ).toFun n) x.2).trans ((B.map φ).toFun n).map_zero)))
  map_id H := ModuleCat.hom_ext (LinearMap.ext (fun x => Subtype.ext
    (congrArg (fun h : A.obj H ⟶ A.obj H => h.toFun n x.1) (A.map_id H))))
  map_comp {H _ L} φ ψ := ModuleCat.hom_ext (LinearMap.ext (fun x => Subtype.ext
    (congrArg (fun h : A.obj H ⟶ A.obj L => h.toFun n x.1) (A.map_comp φ ψ))))

/-- Weak equivalences in Scull's model structure on `OrbitCDGA G`: morphisms inducing
cohomology isomorphisms in every degree at every orbit `G ⧸ H`. -/
def ScullWeakEquiv (G : Type) [Group G] : MorphismProperty (OrbitCDGA G) :=
  fun _ _ f => ∀ (H : OrbitCategory G) (n : ℕ), Function.Bijective (cohomologyMap (f.app H) n)

/-- Fibrations in Scull's model structure on `OrbitCDGA G`: morphisms that are degreewise
surjective at every orbit and whose degreewise kernel diagrams are injective objects of
`OrbitCategory G ⥤ ModuleCat ℚ`. -/
def ScullFibration (G : Type) [Group G] : MorphismProperty (OrbitCDGA G) :=
  fun _ _ f =>
    (∀ (H : OrbitCategory G) (n : ℕ), Function.Surjective ((f.app H).toFun n)) ∧
    (∀ n : ℕ, Injective (kernelDiagram f n))

/-- Cofibrations in Scull's model structure on `OrbitCDGA G`: morphisms with the left lifting
property against all acyclic fibrations. -/
def ScullCofibration (G : Type) [Group G] : MorphismProperty (OrbitCDGA G) :=
  fun _ _ i => ∀ ⦃X Y : OrbitCDGA G⦄ (q : X ⟶ Y),
    ScullFibration G q → ScullWeakEquiv G q → HasLiftingProperty i q

/-- The fixed-point subspace `X^H` of a `G`-space `X` for a subgroup `H ≤ G`. -/
def FixedSubspace (G : Type) [Group G] (X : Type) [MulAction G X] (H : Subgroup G) : Type :=
  { x : X // ∀ h : H, (h : G) • x = x }

instance instTopFixedSubspace (G : Type) [Group G] (X : Type) [TopologicalSpace X]
    [MulAction G X] (H : Subgroup G) : TopologicalSpace (FixedSubspace G X H) :=
  instTopologicalSpaceSubtype

/-- The `G`-equivariant evaluation of an `H`-fixed point `x ∈ X^H` at a coset in `G ⧸ H`. -/
def evalFixedAtCoset {G : Type} [Group G] {X : Type} [MulAction G X] {H : Subgroup G}
    (x : FixedSubspace G X H) (c : G ⧸ H) : X :=
  Quotient.liftOn' c (fun g => g • x.1) (fun g₁ g₂ hrel =>
    (congrArg (g₁ • ·) (x.2 ⟨g₁⁻¹ * g₂, QuotientGroup.leftRel_apply.mp hrel⟩)).symm.trans
      ((smul_smul g₁ (g₁⁻¹ * g₂) x.1).trans (congrArg (· • x.1) (mul_inv_cancel_left g₁ g₂))))

/-- The continuous map `φ^* : X^H → X^K` induced by a morphism `φ : (G ⧸ K) →[G] (G ⧸ H)`
in `OrbitCategory G` via the identification `X^H ≃ (G ⧸ H →[G] X)`. -/
def orbitFixedMap {G : Type} [Group G] {X : Type} [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {K H : OrbitCategory G} (φ : K ⟶ H) :
    C(FixedSubspace G X H.subgroup, FixedSubspace G X K.subgroup) where
  toFun x :=
    ⟨evalFixedAtCoset x (φ.toFun (QuotientGroup.mk 1)), fun k =>
      (@Quotient.inductionOn' _ _
        (fun c : G ⧸ H.subgroup =>
          (k : G) • evalFixedAtCoset x c = evalFixedAtCoset x ((k : G) • c))
        (φ.toFun (QuotientGroup.mk 1)) (fun g' => (mul_smul (k : G) g' x.1).symm)).trans
        ((congrArg (evalFixedAtCoset x) (φ.map_smul' (k : G) (QuotientGroup.mk 1)).symm).trans
          (congrArg (fun c : G ⧸ K.subgroup => evalFixedAtCoset x (φ.toFun c))
            (Quotient.sound' (QuotientGroup.leftRel_apply.mpr
              (Eq.rec (motive := fun g _ => g ∈ K.subgroup) (K.subgroup.inv_mem k.2)
                ((mul_one (k : G)⁻¹).symm.trans
                  (congrArg (fun a : G => a⁻¹ * 1) (mul_one (k : G)).symm)))))))⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (@Quotient.inductionOn' _ _
        (fun c => Continuous (fun x : FixedSubspace G X H.subgroup => evalFixedAtCoset x c))
        (φ.toFun (QuotientGroup.mk 1))
        (fun g => (continuous_const_smul g).comp continuous_subtype_val))
      _

/-- The fixed-point diagram functor `(OrbitCategory G)ᵒᵖ ⥤ TopCat`, sending `G ⧸ H` to `X^H`. -/
def fixedPointFunctor (G : Type) [Group G]
    (X : Type) [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] :
    (OrbitCategory G)ᵒᵖ ⥤ TopCat where
  obj H := TopCat.of (FixedSubspace G X H.unop.subgroup)
  map φ := TopCat.ofHom (orbitFixedMap φ.unop)
  map_id _ := TopCat.ext (fun x => Subtype.ext (one_smul G x.1))
  map_comp {H _ _} φ ψ := TopCat.ext (fun x => Subtype.ext
    (@Quotient.inductionOn' _ _
      (fun c =>
        evalFixedAtCoset x (φ.unop.toFun c) = evalFixedAtCoset (orbitFixedMap φ.unop x) c)
      (ψ.unop.toFun (QuotientGroup.mk 1))
      (fun g =>
        (congrArg (fun a : G => evalFixedAtCoset x (φ.unop.toFun (QuotientGroup.mk a)))
          (mul_one g).symm).trans
          ((congrArg (evalFixedAtCoset x) (φ.unop.map_smul' g (QuotientGroup.mk 1))).trans
            (@Quotient.inductionOn' _ _
              (fun c : G ⧸ H.unop.subgroup => evalFixedAtCoset x (g • c) = g • evalFixedAtCoset x c)
              (φ.unop.toFun (QuotientGroup.mk 1)) (fun g' => (mul_smul g g' x.1)))))))

/-- tom Dieck's fundamental category `Π_G(X)` of a `G`-space `X`, realized as the
Grothendieck construction of the functor `(OrbitCategory G)ᵒᵖ ⥤ Cat` sending `G ⧸ H` to the
fundamental groupoid of the fixed-point subspace `X^H`. -/
abbrev FundamentalCategory (G : Type) [Group G]
    (X : Type) [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] : Type :=
  Grothendieck
    (fixedPointFunctor G X ⋙ FundamentalGroupoid.fundamentalGroupoidFunctor ⋙ Grpd.forgetToCat)

/-- The canonical projection functor `p : Π_G(X) ⥤ (G Orbt)ᵒᵖ`. -/
noncomputable def fundamentalProj (G : Type) [Group G]
    (X : Type) [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] :
    FundamentalCategory G X ⥤ (OrbitCategory G)ᵒᵖ :=
  Grothendieck.forget
    (fixedPointFunctor G X ⋙ FundamentalGroupoid.fundamentalGroupoidFunctor ⋙ Grpd.forgetToCat)

/-- Restriction `p^*` of rational CDGA diagrams along `p : Π_G(X) ⥤ (G Orbt)ᵒᵖ`, from
`OrbitCDGA G` to `(FundamentalCategory G X)ᵒᵖ ⥤ RatCDGA`. -/
noncomputable def pullbackAlongFundamental (G : Type) [Group G]
    (X : Type) [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] :
    OrbitCDGA G ⥤ ((FundamentalCategory G X)ᵒᵖ ⥤ RatCDGA) :=
  (Functor.whiskeringLeft ((FundamentalCategory G X)ᵒᵖ) (OrbitCategory G) RatCDGA).obj
    (fundamentalProj G X).leftOp

/-- Scull's model structure on `OrbitCDGA G` left-transfers along the left adjoint `p_!`
of `p^* : OrbitCDGA G ⥤ ((FundamentalCategory G X)ᵒᵖ ⥤ RatCDGA)`. -/
def HasLeftTransferredScullModelStructure
    (G : Type) [Group G] [Fintype G]
    (X : Type) [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] : Prop :=
  ∃ (pShriek : ((FundamentalCategory G X)ᵒᵖ ⥤ RatCDGA) ⥤ OrbitCDGA G)
    (_ : pShriek ⊣ pullbackAlongFundamental G X),
    IsModelStructure
      (LeftTransferredWeakEquiv (ScullWeakEquiv G) pShriek)
      (LeftTransferredCofibration (ScullCofibration G) pShriek)
      (LeftTransferredFibration (ScullWeakEquiv G) (ScullCofibration G) pShriek)

/-- Does Scull's model structure on diagrams of connective rational commutative differential
graded algebras over the `G`-orbit category left-transfer along `p_!` to diagrams over
tom Dieck's equivariant fundamental category `Π_G(X)` for every finite group `G` and
topological `G`-space `X`? -/
theorem main :
    ∀ (G : Type) [Group G] [Fintype G]
      (X : Type) [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X],
      HasLeftTransferredScullModelStructure G X := by
  sorry

end OMA.S_mo_412833
