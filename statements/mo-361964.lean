import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Cones
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Colimits in the category of formal schemes

MathOverflow question 361964 (Aoi Koshigaya):
https://mathoverflow.net/questions/361964

Let `A` be an admissible topological ring (in the sense of EGA I, 0.7.1.2) such that
`A = lim A_i` is the projective limit of a cofiltered system of discrete commutative
rings `A_i`. Is it true that `Spf(A) = colim Spec(A_i)` in the category of formal
schemes (in the sense of EGA I, 10.1-10.4 and Stacks Project Tag 0AHY)?
-/

namespace OMA.S_mo_361964

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

/-- An ideal `I` of a topological commutative ring `A` is an ideal of definition
(EGA I, 0.7.1.2) if `I` is open and every neighborhood of `0` contains `I ^ n` for
some positive integer `n`. -/
def IsIdealOfDefinition {A : Type u} [CommRing A] [TopologicalSpace A]
    (I : Ideal A) : Prop :=
  IsOpen (I : Set A) ∧
    ∀ U ∈ nhds (0 : A), ∃ n : ℕ, 0 < n ∧ ((I ^ n : Ideal A) : Set A) ⊆ U

/-- A linearly topologized commutative ring `A` is complete (EGA I, 0.7.1; Bourbaki
TG III.3) if every coherent family of residues modulo open ideals comes from an
element of `A`. -/
def IsLinearlyComplete (A : Type u) [CommRing A] [TopologicalSpace A] : Prop :=
  ∀ s : (J : {J : Ideal A // IsOpen (J : Set A)}) → A ⧸ J.1,
    (∀ ⦃J₁ J₂ : {J : Ideal A // IsOpen (J : Set A)}⦄ (h : J₁.1 ≤ J₂.1),
      Ideal.Quotient.factor h (s J₁) = s J₂) →
    ∃ a : A, ∀ J : {J : Ideal A // IsOpen (J : Set A)}, Ideal.Quotient.mk J.1 a = s J

/-- A topological commutative ring `A` is admissible (EGA I, 0.7.1.2; Stacks Project
Tag 07E8) if it is a Hausdorff, complete, linearly topologized commutative ring
admitting an ideal of definition. -/
def IsAdmissibleRing (A : Type u) [CommRing A] [TopologicalSpace A] : Prop :=
  IsTopologicalRing A ∧
    (∀ U ∈ nhds (0 : A), ∃ J : Ideal A, IsOpen (J : Set A) ∧ (J : Set A) ⊆ U) ∧
    (∃ I : Ideal A, IsIdealOfDefinition I) ∧
    T2Space A ∧
    IsLinearlyComplete A

/-- Bundled topological commutative rings. -/
structure TopCommRing : Type (u + 1) where
  carrier : Type u
  [commRing : CommRing carrier]
  [topSpace : TopologicalSpace carrier]
  [isTopRing : IsTopologicalRing carrier]

instance (R : TopCommRing.{u}) : CommRing R.carrier := R.commRing
instance (R : TopCommRing.{u}) : TopologicalSpace R.carrier := R.topSpace
instance (R : TopCommRing.{u}) : IsTopologicalRing R.carrier := R.isTopRing

/-- Continuous ring homomorphisms between bundled topological commutative rings. -/
structure TopCommRingHom (R S : TopCommRing.{u}) : Type u where
  hom : R.carrier →+* S.carrier
  continuous_hom : Continuous hom

instance : Category TopCommRing.{u} where
  Hom := TopCommRingHom
  id R := ⟨RingHom.id R.carrier, continuous_id⟩
  comp f g := ⟨g.hom.comp f.hom, g.continuous_hom.comp f.continuous_hom⟩

/-- Forgetful functor from topological commutative rings to commutative rings. -/
def forgetTop : TopCommRing.{u} ⥤ CommRingCat.{u} where
  obj R := CommRingCat.of R.carrier
  map f := CommRingCat.ofHom f.hom

/-- Equip a commutative ring `S` with the topology induced by a family of ring
homomorphisms into discrete commutative rings `T i`. -/
def inducedTopCommRing (S : Type u) [CommRing S] {ι : Type u}
    (T : ι → Type u) [∀ i, CommRing (T i)] (φ : (i : ι) → S →+* T i) :
    TopCommRing.{u} :=
  let t : TopologicalSpace S := ⨅ i : ι, TopologicalSpace.induced (φ i) ⊥
  let _ : TopologicalSpace S := t
  have hφ : ∀ i : ι, @Continuous S (T i) t ⊥ (φ i) := fun i =>
    let _ : TopologicalSpace (T i) := ⊥
    continuous_iInf_dom (@continuous_induced_dom S (T i) (φ i) ⊥)
  { carrier := S
    topSpace := t
    isTopRing :=
      { continuous_add :=
          continuous_iInf_rng.mpr fun i =>
            continuous_induced_rng.mpr
              (let _ : TopologicalSpace (T i) := ⊥
              have _ : DiscreteTopology (T i) := ⟨rfl⟩
              have h1 : Continuous (fun p : S × S => φ i p.1 + φ i p.2) :=
                ((hφ i).comp continuous_fst).add ((hφ i).comp continuous_snd)
              h1.congr fun p => (map_add (φ i) p.1 p.2).symm)
        continuous_mul :=
          continuous_iInf_rng.mpr fun i =>
            continuous_induced_rng.mpr
              (let _ : TopologicalSpace (T i) := ⊥
              have _ : DiscreteTopology (T i) := ⟨rfl⟩
              have h1 : Continuous (fun p : S × S => φ i p.1 * φ i p.2) :=
                ((hφ i).comp continuous_fst).mul ((hφ i).comp continuous_snd)
              h1.congr fun p => (map_mul (φ i) p.1 p.2).symm)
        continuous_neg :=
          continuous_iInf_rng.mpr fun i =>
            continuous_induced_rng.mpr
              (let _ : TopologicalSpace (T i) := ⊥
              have _ : DiscreteTopology (T i) := ⟨rfl⟩
              have h1 : Continuous (fun x : S => -φ i x) := (hφ i).neg
              h1.congr fun x => (map_neg (φ i) x).symm) } }

/-- Functor equipping a commutative ring with the discrete topology. -/
def discreteTopCommRing : CommRingCat.{u} ⥤ TopCommRing.{u} where
  obj R :=
    let _ : TopologicalSpace R := ⊥
    have _ : DiscreteTopology R := ⟨rfl⟩
    { carrier := R
      topSpace := ⊥
      isTopRing :=
        { continuous_add := continuous_of_discreteTopology
          continuous_mul := continuous_of_discreteTopology
          continuous_neg := continuous_of_discreteTopology } }
  map {R S} f :=
    let _ : TopologicalSpace R := ⊥
    let _ : TopologicalSpace S := ⊥
    { hom := f.hom
      continuous_hom := continuous_bot }

/-- Full subcategory of admissible topological commutative rings (EGA I, 0.7.1.2). -/
abbrev AdmissibleRing : Type (u + 1) :=
  ObjectProperty.FullSubcategory (fun R : TopCommRing.{u} => IsAdmissibleRing R.carrier)

/-- Every discrete commutative ring is admissible, with ideal of definition `⊥`. -/
def discreteAdmissible : CommRingCat.{u} ⥤ AdmissibleRing.{u} where
  obj R :=
    let D : TopCommRing.{u} := discreteTopCommRing.obj R
    have _ : DiscreteTopology D.carrier := ⟨rfl⟩
    ⟨D,
      ⟨D.isTopRing,
        fun _ hU => ⟨⊥, isOpen_discrete _,
          Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)⟩,
        ⟨⊥, isOpen_discrete _, fun _ hU => ⟨1, Nat.one_pos, fun x hx =>
          have hx0 : x = 0 := Ideal.mem_bot.mp ((pow_one (⊥ : Ideal D.carrier)) ▸ hx)
          hx0.symm ▸ mem_of_mem_nhds hU⟩⟩,
        inferInstance,
        fun s hs =>
          let J₀ : {J : Ideal D.carrier // IsOpen (J : Set D.carrier)} :=
            ⟨⊥, isOpen_discrete _⟩
          Exists.elim (Ideal.Quotient.mk_surjective (s J₀)) fun a ha =>
            ⟨a, fun J =>
              have hle : J₀.1 ≤ J.1 := bot_le
              have h1 : Ideal.Quotient.mk J.1 a =
                  Ideal.Quotient.factor hle (Ideal.Quotient.mk J₀.1 a) := rfl
              h1.trans ((congrArg (Ideal.Quotient.factor hle) ha).trans (hs hle))⟩⟩⟩
  map f := ObjectProperty.homMk (discreteTopCommRing.map f)

/-- Topologically locally ringed spaces (EGA I, 10.1.1, 10.4.1; Stacks Project
Tag 0AHY): a topological space equipped with a sheaf of topological commutative rings
whose underlying sheaf of commutative rings makes it a locally ringed space. -/
structure TopLocallyRingedSpace : Type (u + 1) where
  carrier : TopCat.{u}
  presheaf : (Opens carrier)ᵒᵖ ⥤ TopCommRing.{u}
  isTopSheaf : TopCat.Presheaf.IsSheaf presheaf
  isRingSheaf : TopCat.Presheaf.IsSheaf (presheaf ⋙ forgetTop)
  isLocal : ∀ x : carrier,
    IsLocalRing (TopCat.Presheaf.stalk (C := CommRingCat.{u}) (presheaf ⋙ forgetTop) x)

/-- Underlying locally ringed space of a topologically locally ringed space. -/
def TopLocallyRingedSpace.toLRS (X : TopLocallyRingedSpace.{u}) :
    LocallyRingedSpace.{u} where
  carrier := X.carrier
  presheaf := X.presheaf ⋙ forgetTop
  IsSheaf := X.isRingSheaf
  isLocalRing := X.isLocal

/-- Morphisms of topologically locally ringed spaces (EGA I, 10.2.1, 10.4.2; Stacks
Project Tag 0AHY): morphisms of the underlying locally ringed spaces whose structure
sheaf maps are continuous on every open set. -/
structure TopLocallyRingedSpaceHom (X Y : TopLocallyRingedSpace.{u}) : Type u where
  toLRSHom : X.toLRS ⟶ Y.toLRS
  continuous_app : ∀ U : Opens Y.carrier,
    @Continuous (Y.presheaf.obj (op U)).carrier
      (X.presheaf.obj (op ((Opens.map toLRSHom.base).obj U))).carrier
      (Y.presheaf.obj (op U)).topSpace
      (X.presheaf.obj (op ((Opens.map toLRSHom.base).obj U))).topSpace
      (toLRSHom.c.app (op U)).hom

instance : Category TopLocallyRingedSpace.{u} where
  Hom := TopLocallyRingedSpaceHom
  id X :=
    { toLRSHom := 𝟙 X.toLRS
      continuous_app := fun _ => continuous_id }
  comp f g :=
    { toLRSHom := f.toLRSHom ≫ g.toLRSHom
      continuous_app := fun U =>
        (f.continuous_app ((Opens.map g.toLRSHom.base).obj U)).comp (g.continuous_app U) }
  id_comp f :=
    TopLocallyRingedSpaceHom.casesOn f fun h hc =>
      Eq.rec (motive := fun h' _ => ∀ hc',
        TopLocallyRingedSpaceHom.mk h' hc' = TopLocallyRingedSpaceHom.mk h hc)
        (fun _ => rfl) (Category.id_comp h).symm _
  comp_id f :=
    TopLocallyRingedSpaceHom.casesOn f fun h hc =>
      Eq.rec (motive := fun h' _ => ∀ hc',
        TopLocallyRingedSpaceHom.mk h' hc' = TopLocallyRingedSpaceHom.mk h hc)
        (fun _ => rfl) (Category.comp_id h).symm _
  assoc f g k :=
    Eq.rec (motive := fun h' _ => ∀ hc₁ hc₂,
      TopLocallyRingedSpaceHom.mk h' hc₁ =
        TopLocallyRingedSpaceHom.mk (f.toLRSHom ≫ g.toLRSHom ≫ k.toLRSHom) hc₂)
      (fun _ _ => rfl) (Category.assoc f.toLRSHom g.toLRSHom k.toLRSHom).symm _ _

/-- Continuous ring homomorphism on sections over `U` induced by a morphism of
topologically locally ringed spaces. -/
def TopLocallyRingedSpaceHom.appTop {X Y : TopLocallyRingedSpace.{u}}
    (f : X ⟶ Y) (U : Opens Y.carrier) :
    Y.presheaf.obj (op U) ⟶
      X.presheaf.obj (op ((Opens.map f.toLRSHom.base).obj U)) where
  hom := (f.toLRSHom.c.app (op U)).hom
  continuous_hom := f.continuous_app U

/-- A morphism `j : W ⟶ X` of topologically locally ringed spaces is an open immersion
if `j.toLRSHom.base` is an open embedding and `j` induces isomorphisms of topological
commutative rings on all open subsets of `W`. -/
def TopLocallyRingedSpace.IsOpenImmersion
    {W X : TopLocallyRingedSpace.{u}} (j : W ⟶ X) : Prop :=
  ∃ hj : Topology.IsOpenEmbedding j.toLRSHom.base,
    ∀ V : Opens W.carrier,
      IsIso (j.appTop ⟨j.toLRSHom.base '' (V : Set W.carrier), hj.isOpenMap _ V.isOpen⟩ ≫
        W.presheaf.map (homOfLE (Set.subset_preimage_image j.toLRSHom.base _)).op)

/-- Underlying topological space of `Spf(A)` (EGA I, 10.1.2): the subspace of
`PrimeSpectrum A` consisting of open prime ideals of `A`. -/
def spfCarrier (A : AdmissibleRing.{u}) : TopCat.{u} :=
  TopCat.of {p : PrimeSpectrum A.obj.carrier // IsOpen (p.asIdeal : Set A.obj.carrier)}

/-- Ideals of definition of an admissible ring `A`. -/
abbrev DefIdeal (A : AdmissibleRing.{u}) : Type u :=
  {I : Ideal A.obj.carrier // IsIdealOfDefinition I}

/-- Canonical continuous embedding `Spec(A ⧸ I) → Spf(A)` for an ideal of definition `I`. -/
noncomputable def quotToSpf {A : AdmissibleRing.{u}} (I : DefIdeal A) :
    (Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).carrier ⟶ spfCarrier A :=
  TopCat.ofHom
    { toFun := fun q =>
        ⟨PrimeSpectrum.comap (Ideal.Quotient.mk I.1) q,
          isOpen_iff_mem_nhds.mpr fun x hx =>
            mem_nhds_iff.mpr
              ⟨(· + x) '' (I.1 : Set A.obj.carrier),
                fun _ ⟨_, hy, h⟩ => h ▸
                  (PrimeSpectrum.comap (Ideal.Quotient.mk I.1) q).asIdeal.add_mem
                    (Ideal.mem_comap.mpr
                      ((Ideal.Quotient.eq_zero_iff_mem.mpr hy).symm ▸ q.asIdeal.zero_mem))
                    hx,
                (Homeomorph.addRight x).isOpenMap _ I.2.1,
                ⟨0, I.1.zero_mem, zero_add x⟩⟩⟩
      continuous_toFun :=
        (PrimeSpectrum.continuous_comap (Ideal.Quotient.mk I.1)).subtype_mk _ }

/-- Open subset of `Spec(A ⧸ I)` corresponding to `U ⊆ Spf(A)`. -/
noncomputable def spfQuotOpen {A : AdmissibleRing.{u}} (I : DefIdeal A)
    (U : Opens (spfCarrier A)) :
    Opens (Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).carrier :=
  (Opens.map (quotToSpf I)).obj U

/-- Transition ring map `𝒪_{Spec(A ⧸ I)}(U) →+* 𝒪_{Spec(A ⧸ J)}(U)` for `I ≤ J`. -/
noncomputable def spfQuotTrans {A : AdmissibleRing.{u}} (U : Opens (spfCarrier A))
    {I J : DefIdeal A} (h : I.1 ≤ J.1) :
    ((Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf.obj
      (op (spfQuotOpen I U))).carrier →+*
    ((Spec (CommRingCat.of (A.obj.carrier ⧸ J.1))).presheaf.obj
      (op (spfQuotOpen J U))).carrier :=
  ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor h))).app (spfQuotOpen I U) ≫
    (Spec (CommRingCat.of (A.obj.carrier ⧸ J.1))).presheaf.map
      (homOfLE (spfQuotSub U h)).op).hom
  where
    spfQuotSub {A : AdmissibleRing.{u}} (U : Opens (spfCarrier A))
        {I J : DefIdeal A} (h : I.1 ≤ J.1) :
        spfQuotOpen J U ≤
          (Opens.map (Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor h))).base).obj
            (spfQuotOpen I U) :=
      fun q hq =>
        have hpt : quotToSpf I
            ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor h))).base q) =
            quotToSpf J q :=
          Subtype.ext (PrimeSpectrum.ext (Ideal.ext fun _ => Iff.rfl))
        show quotToSpf I
            ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor h))).base q) ∈ U from
          hpt.symm ▸ hq

/-- Ring of sections of `𝒪_{Spf(A)}` over `U`: the projective limit
`lim_I 𝒪_{Spec(A ⧸ I)}(U)` over all ideals of definition `I` of `A` (EGA I, 10.1.3;
Stacks Project Tag 0AHY). -/
noncomputable def spfSectionSubring (A : AdmissibleRing.{u}) (U : Opens (spfCarrier A)) :
    Subring ((I : DefIdeal A) →
      (Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf.obj
        (op (spfQuotOpen I U))) where
  carrier := {s | ∀ ⦃I J : DefIdeal A⦄ (h : I.1 ≤ J.1), spfQuotTrans U h (s I) = s J}
  mul_mem' ha hb _ _ h :=
    (map_mul (spfQuotTrans U h) _ _).trans (congrArg₂ (· * ·) (ha h) (hb h))
  one_mem' _ _ h := map_one (spfQuotTrans U h)
  add_mem' ha hb _ _ h :=
    (map_add (spfQuotTrans U h) _ _).trans (congrArg₂ (· + ·) (ha h) (hb h))
  zero_mem' _ _ h := map_zero (spfQuotTrans U h)
  neg_mem' ha _ _ h := (map_neg (spfQuotTrans U h) _).trans (congrArg Neg.neg (ha h))

/-- Index type of pairs `(I, V)` of an ideal of definition `I` of `A` and a
quasi-compact open `V ⊆ U` of `Spec(A ⧸ I)`. -/
noncomputable def SpfBasisIdx (A : AdmissibleRing.{u}) (U : Opens (spfCarrier A)) :
    Type u :=
  Σ (I : DefIdeal A),
    {V : Opens (Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).carrier //
      IsCompact (V : Set (Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).carrier) ∧
        V ≤ spfQuotOpen I U}

/-- Restriction homomorphism from `spfSectionSubring A U` to the discrete ring
`𝒪_{Spec(A ⧸ I)}(V)` at `(I, V) : SpfBasisIdx A U`. -/
noncomputable def spfProjRes {A : AdmissibleRing.{u}} {U : Opens (spfCarrier A)}
    (p : SpfBasisIdx A U) :
    spfSectionSubring A U →+*
      ((Spec (CommRingCat.of (A.obj.carrier ⧸ p.1.1))).presheaf.obj (op p.2.1)).carrier :=
  ((Spec (CommRingCat.of (A.obj.carrier ⧸ p.1.1))).presheaf.map
    (homOfLE p.2.2.2).op).hom.comp
    ((Pi.evalRingHom _ p.1).comp (spfSectionSubring A U).subtype)

/-- Bundled topological commutative ring of sections `𝒪_{Spf(A)}(U)` with the
projective-limit topology (EGA I, 10.1.3; Stacks Project Tag 0AHY): on each
quasi-compact basic open `D(f)` this is `lim_I (A ⧸ I)_f`, and for discrete `A` it is
the pseudo-discrete topology on `𝒪_{Spec(A)}`. -/
noncomputable def spfSectionTopRing (A : AdmissibleRing.{u}) (U : Opens (spfCarrier A)) :
    TopCommRing.{u} :=
  inducedTopCommRing (spfSectionSubring A U)
    (fun p : SpfBasisIdx A U =>
      ((Spec (CommRingCat.of (A.obj.carrier ⧸ p.1.1))).presheaf.obj (op p.2.1)).carrier)
    spfProjRes

/-- Restriction ring homomorphism `𝒪_{Spf(A)}(U₁) →+* 𝒪_{Spf(A)}(U₂)` for `U₂ ≤ U₁`. -/
noncomputable def spfResRingHom (A : AdmissibleRing.{u})
    {U₁ U₂ : Opens (spfCarrier A)} (hle : U₂ ≤ U₁) :
    (spfSectionTopRing A U₁).carrier →+* (spfSectionTopRing A U₂).carrier where
  toFun s :=
    ⟨fun I =>
      (Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf.map
        (homOfLE (fun _ hq => hle hq)).op (s.1 I),
      fun I J h =>
        let φ := Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor h))
        let XJ := Spec (CommRingCat.of (A.obj.carrier ⧸ J.1))
        have hI : spfQuotOpen I U₂ ≤ spfQuotOpen I U₁ := fun _ hq => hle hq
        have hJ : spfQuotOpen J U₂ ≤ spfQuotOpen J U₁ := fun _ hq => hle hq
        have hnat := ConcreteCategory.congr_hom (φ.c.naturality (homOfLE hI).op) (s.1 I)
        have hc1 := ConcreteCategory.congr_hom
          (XJ.presheaf.map_comp
            (homOfLE (fun _ hq => hI hq :
              (Opens.map φ.base).obj (spfQuotOpen I U₂) ≤
                (Opens.map φ.base).obj (spfQuotOpen I U₁))).op
            (homOfLE (spfQuotTrans.spfQuotSub U₂ h)).op)
          (φ.app (spfQuotOpen I U₁) (s.1 I))
        have hc2 := ConcreteCategory.congr_hom
          (XJ.presheaf.map_comp (homOfLE (spfQuotTrans.spfQuotSub U₁ h)).op (homOfLE hJ).op)
          (φ.app (spfQuotOpen I U₁) (s.1 I))
        (congrArg (XJ.presheaf.map (homOfLE (spfQuotTrans.spfQuotSub U₂ h)).op) hnat.symm).trans
          (hc1.symm.trans (hc2.trans (congrArg (XJ.presheaf.map (homOfLE hJ).op) (s.2 h))))⟩
  map_one' := Subtype.ext (funext fun I =>
    map_one ((Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf.map _).hom)
  map_mul' _ _ := Subtype.ext (funext fun I =>
    map_mul ((Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf.map _).hom _ _)
  map_zero' := Subtype.ext (funext fun I =>
    map_zero ((Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf.map _).hom)
  map_add' _ _ := Subtype.ext (funext fun I =>
    map_add ((Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf.map _).hom _ _)

/-- Structure presheaf `𝒪_{Spf(A)}` of topological commutative rings on `Spf(A)`. -/
noncomputable def spfPresheaf (A : AdmissibleRing.{u}) :
    (Opens (spfCarrier A))ᵒᵖ ⥤ TopCommRing.{u} where
  obj U := spfSectionTopRing A U.unop
  map {U₁ _} f :=
    { hom := spfResRingHom A (leOfHom f.unop)
      continuous_hom :=
        continuous_iInf_rng.mpr fun p =>
          continuous_induced_rng.mpr
            (let p' : SpfBasisIdx A U₁.unop :=
              ⟨p.1, ⟨p.2.1, p.2.2.1, p.2.2.2.trans (fun _ hq => leOfHom f.unop hq)⟩⟩
            let T := ((Spec (CommRingCat.of (A.obj.carrier ⧸ p.1.1))).presheaf.obj
              (op p.2.1)).carrier
            let _ : TopologicalSpace T := ⊥
            let _ : TopologicalSpace (spfSectionSubring A U₁.unop) :=
              (spfSectionTopRing A U₁.unop).topSpace
            have hp' : Continuous (spfProjRes p') :=
              continuous_iInf_dom (@continuous_induced_dom _ T (spfProjRes p') ⊥)
            hp'.congr fun s =>
              ConcreteCategory.congr_hom
                ((Spec (CommRingCat.of (A.obj.carrier ⧸ p.1.1))).presheaf.map_comp
                  (homOfLE (fun _ hq => leOfHom f.unop hq)).op (homOfLE p.2.2.2).op)
                (s.1 p.1)) }
  map_id U :=
    let heq : spfResRingHom A (le_refl U.unop) = RingHom.id _ :=
      RingHom.ext fun s => Subtype.ext (funext fun I : DefIdeal A =>
        ConcreteCategory.congr_hom
          ((Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf.map_id
            (op (spfQuotOpen I U.unop))) (s.1 I))
    Eq.rec (motive := fun h _ => ∀ hc,
      TopCommRingHom.mk h hc = 𝟙 (spfSectionTopRing A U.unop))
      (fun _ => rfl) heq.symm _
  map_comp {U₁ U₂ U₃} f g :=
    let heq : spfResRingHom A (leOfHom (f ≫ g).unop) =
        (spfResRingHom A (leOfHom g.unop)).comp (spfResRingHom A (leOfHom f.unop)) :=
      RingHom.ext fun s => Subtype.ext (funext fun I : DefIdeal A =>
        ConcreteCategory.congr_hom
          ((Spec (CommRingCat.of (A.obj.carrier ⧸ I.1))).presheaf.map_comp
            (homOfLE (fun _ hq => leOfHom f.unop hq :
              spfQuotOpen I U₂.unop ≤ spfQuotOpen I U₁.unop)).op
            (homOfLE (fun _ hq => leOfHom g.unop hq :
              spfQuotOpen I U₃.unop ≤ spfQuotOpen I U₂.unop)).op)
          (s.1 I))
    Eq.rec (motive := fun h _ => ∀ hc₁ hc₂,
      TopCommRingHom.mk h hc₁ = TopCommRingHom.mk _ hc₂)
      (fun _ _ => rfl) heq.symm _ _

/-- A topologically locally ringed space is a formal scheme (EGA I, 10.4.2; Stacks
Project Tag 0AHY) if every point has an open neighborhood isomorphic to `Spf(B)` for
some admissible ring `B`. -/
def IsFormalScheme (X : TopLocallyRingedSpace.{u}) : Prop :=
  ∀ x : X.carrier,
    ∃ (B : AdmissibleRing.{u})
      (hTS : TopCat.Presheaf.IsSheaf (spfPresheaf B))
      (hRS : TopCat.Presheaf.IsSheaf (spfPresheaf B ⋙ forgetTop))
      (hL : ∀ y : spfCarrier B,
        IsLocalRing (TopCat.Presheaf.stalk (C := CommRingCat.{u})
          (spfPresheaf B ⋙ forgetTop) y))
      (j : TopLocallyRingedSpace.mk (spfCarrier B) (spfPresheaf B) hTS hRS hL ⟶ X),
      TopLocallyRingedSpace.IsOpenImmersion j ∧ x ∈ Set.range j.toLRSHom.base

/-- The category of formal schemes, as a full subcategory of topologically locally
ringed spaces (EGA I, 10.4.2; Stacks Project Tag 0AHY). -/
abbrev FormalScheme : Type (u + 1) :=
  ObjectProperty.FullSubcategory IsFormalScheme.{u}

/-- Right-adjoint universal property characterizing the formal spectrum functor
`Spf : AdmissibleRingᵒᵖ ⥤ FormalScheme` (EGA I, 10.2.2, 10.4.6; Stacks Project
Tag 0AHY): `Hom(X, Spf(A)) ≃ Hom(A, Γ(X, 𝒪_X))` naturally in `X` and `A`. -/
structure SpfAdjunction (Spf : AdmissibleRing.{u}ᵒᵖ ⥤ FormalScheme.{u}) :
    Type (u + 1) where
  homEquiv : (X : FormalScheme.{u}) → (A : AdmissibleRing.{u}) →
    (X ⟶ Spf.obj (op A)) ≃ (A.obj ⟶ X.obj.presheaf.obj (op ⊤))
  natural_left : ∀ {X Y : FormalScheme.{u}} (f : X ⟶ Y) (A : AdmissibleRing.{u})
    (g : Y ⟶ Spf.obj (op A)),
    homEquiv X A (f ≫ g) = homEquiv Y A g ≫ f.hom.appTop ⊤
  natural_right : ∀ (X : FormalScheme.{u}) {A B : AdmissibleRing.{u}} (φ : A ⟶ B)
    (g : X ⟶ Spf.obj (op B)),
    homEquiv X A (g ≫ Spf.map φ.op) = φ.hom ≫ homEquiv X B g

/-- Affine schemes viewed as formal schemes via `R ↦ Spf(R_disc)` (EGA I, 10.4.2;
Stacks Project Tag 0AHY). -/
def specFormal (Spf : AdmissibleRing.{u}ᵒᵖ ⥤ FormalScheme.{u}) :
    CommRingCat.{u}ᵒᵖ ⥤ FormalScheme.{u} :=
  discreteAdmissible.{u}.op ⋙ Spf

/-- Canonical cocone with apex `Spf(A)` over `i ↦ Spec(A_i)` in `FormalScheme`
induced by a limit cone `c` exhibiting an admissible ring `A` as `lim A_i` of discrete
commutative rings `A_i`. -/
def spfCocone (Spf : AdmissibleRing.{u}ᵒᵖ ⥤ FormalScheme.{u})
    {J : Type u} [SmallCategory J] (F : J ⥤ CommRingCat.{u})
    (A : AdmissibleRing.{u}) (c : Cone (F ⋙ discreteTopCommRing.{u}))
    (hpt : c.pt = A.obj) :
    Cocone (F.op ⋙ specFormal Spf) where
  pt := Spf.obj (op A)
  ι :=
    { app := fun j =>
        let πj : A.obj ⟶ discreteTopCommRing.obj (F.obj j.unop) :=
          eqToHom hpt.symm ≫ c.π.app j.unop
        Spf.map (ObjectProperty.homMk πj :
          A ⟶ discreteAdmissible.obj (F.obj j.unop)).op
      naturality := fun {j₁ j₂} f =>
        let h₁ : (eqToHom hpt.symm ≫ c.π.app j₂.unop) ≫
            discreteTopCommRing.map (F.map f.unop) =
            eqToHom hpt.symm ≫ c.π.app j₁.unop :=
          (Category.assoc _ _ _).trans
            (congrArg (eqToHom hpt.symm ≫ ·) (c.w f.unop))
        let h₂ : (ObjectProperty.homMk (eqToHom hpt.symm ≫ c.π.app j₂.unop) :
              A ⟶ discreteAdmissible.obj (F.obj j₂.unop)) ≫
            discreteAdmissible.map (F.map f.unop) =
            (ObjectProperty.homMk (eqToHom hpt.symm ≫ c.π.app j₁.unop) :
              A ⟶ discreteAdmissible.obj (F.obj j₁.unop)) :=
          ObjectProperty.hom_ext _ h₁
        ((Spf.map_comp _ _).symm.trans
          (congrArg (fun k => Spf.map k.op) h₂)).trans
          (Category.comp_id _).symm }

theorem main :
    ∀ (Spf : AdmissibleRing.{u}ᵒᵖ ⥤ FormalScheme.{u}),
      Nonempty (SpfAdjunction Spf) →
      ∀ (J : Type u) [SmallCategory J] [IsCofiltered J]
        (F : J ⥤ CommRingCat.{u})
        (A : AdmissibleRing.{u})
        (c : Cone (F ⋙ discreteTopCommRing.{u}))
        (hpt : c.pt = A.obj),
        Nonempty (IsLimit c) →
        Nonempty (IsColimit (spfCocone Spf F A c hpt)) := by
  sorry

end OMA.S_mo_361964
