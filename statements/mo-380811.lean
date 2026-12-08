import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Maps
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Functorial lift of certain vector bundles to the ambient projective space

Source: https://mathoverflow.net/questions/380811

Let `X` be a projective variety embedded into projective space `ℙ^N` via a very ample line
bundle `L = 𝒪_X(1)`, and let `Z ⊆ X` be a hyperplane section with formal completion `X_Z`
(the formal neighborhood system `{Z_m}_{m ≥ 0}` defined by the powers `ℐ_Z^{m+1}` of the
ideal sheaf of `Z` in `X`). For a polarized scheme `Y`, let `𝒞_Y` denote the full
subcategory of vector bundles of the form `⨁_{k < r} 𝒪_Y(d_k)` with `d_k ≥ 0` (finite
direct sums of nonnegative Serre twists), with morphisms the arbitrary morphisms of
`𝒪_Y`-modules (as clarified in the comments on the post), and let `𝒞_{X_Z}` denote the
corresponding category on the formal completion `X_Z`, whose morphisms are compatible
systems of `𝒪_{Z_m}`-module morphisms across all infinitesimal thickenings `Z_m`, together
with the restriction functor `res : 𝒞_{X_Z} ⥤ 𝒞_Z`.

We formalize the main yes/no question for smooth complex projective varieties `X ⊆ ℙ^N_ℂ`
and smooth complex projective hyperplane sections `Z = X ∩ V_+(h)`: does there always exist
a functor `i : 𝒞_Z ⥤ 𝒞_{X_Z}` such that `res ∘ i` is naturally isomorphic to `id_{𝒞_Z}`?
(Using natural isomorphism `i ⋙ res ≅ 𝟭 𝒞_Z` gives an equivalence-invariant statement that
subsumes strict equality `i ⋙ res = 𝟭 𝒞_Z` via `eqToIso`.)
-/

namespace OMA.S_mo_380811

open AlgebraicGeometry CategoryTheory DirectSum Opposite TopologicalSpace

/-- The homogeneous polynomial ring `ℂ[x_0, ..., x_N]`. -/
abbrev PolyRing (N : ℕ) : Type := MvPolynomial (Fin (N + 1)) ℂ

/-- The standard total-degree `ℕ`-grading on `ℂ[x_0, ..., x_N]`. -/
noncomputable abbrev polyGrading (N : ℕ) : ℕ → Submodule ℂ (PolyRing N) :=
  MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ

noncomputable instance polyGradedAlgebra (N : ℕ) : GradedAlgebra (polyGrading N) :=
  MvPolynomial.gradedAlgebra

/-- The quotient `ℂ`-linear projection `A →ₗ[ℂ] A ⧸ J` for the `Algebra ℂ` module structure. -/
def quotMkLinear {A : Type} [CommRing A] [Algebra ℂ A] (J : Ideal A) :
    A →ₗ[ℂ] (A ⧸ J) :=
  @AlgHom.toLinearMap ℂ A (A ⧸ J) _ _ _ _ _ (Ideal.Quotient.mkₐ ℂ J)

/-- The degree-`i` homogeneous component of the quotient `A ⧸ J` by a homogeneous ideal `J`. -/
def quotGrading {A : Type} [CommRing A] [Algebra ℂ A]
    {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜]
    (J : HomogeneousIdeal 𝒜) (i : ℕ) :
    @Submodule ℂ (A ⧸ J.toIdeal) _ _ Algebra.toModule :=
  (𝒜 i).map (quotMkLinear J.toIdeal)

/-- Graded projection from `⨁ i, 𝒜 i` to `⨁ i, quotGrading J i`. -/
def quotMapDirectSum {A : Type} [CommRing A] [Algebra ℂ A]
    {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜]
    (J : HomogeneousIdeal 𝒜) : (⨁ i : ℕ, 𝒜 i) →+ ⨁ i : ℕ, quotGrading J i :=
  DFinsupp.mapRange.addMonoidHom fun _ =>
    { toFun := fun x => ⟨Ideal.Quotient.mk J.toIdeal x.1, Submodule.mem_map_of_mem x.2⟩
      map_zero' := Subtype.ext (map_zero (Ideal.Quotient.mk J.toIdeal))
      map_add' := fun x y => Subtype.ext (map_add (Ideal.Quotient.mk J.toIdeal) x.1 y.1) }

/-- Direct-sum decomposition map on `A ⧸ J` induced by a homogeneous ideal `J`. -/
noncomputable def quotDecomposeFun {A : Type} [CommRing A] [Algebra ℂ A]
    {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜]
    (J : HomogeneousIdeal 𝒜) : (A ⧸ J.toIdeal) →+ ⨁ i : ℕ, quotGrading J i :=
  QuotientAddGroup.lift J.toIdeal.toAddSubgroup
    ((quotMapDirectSum J).comp (decomposeAddEquiv 𝒜).toAddMonoidHom)
    (fun _ ha => DFinsupp.ext fun i => Subtype.ext
      (Ideal.Quotient.eq_zero_iff_mem.mpr (J.isHomogeneous i ha)))

/-- Canonical `GradedAlgebra` structure on `A ⧸ J` for a homogeneous ideal `J`. -/
noncomputable instance quotGradedAlgebra {A : Type} [CommRing A] [Algebra ℂ A]
    {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜]
    (J : HomogeneousIdeal 𝒜) : GradedAlgebra (quotGrading J) where
  one_mem := Submodule.mem_map.mpr
    ⟨1, SetLike.GradedOne.one_mem, map_one (Ideal.Quotient.mk J.toIdeal)⟩
  mul_mem _ _ _ _ hx hy :=
    Exists.elim (Submodule.mem_map.mp hx) fun a ha =>
    Exists.elim (Submodule.mem_map.mp hy) fun b hb =>
      Submodule.mem_map.mpr ⟨a * b, SetLike.GradedMul.mul_mem ha.1 hb.1,
        (map_mul (Ideal.Quotient.mk J.toIdeal) a b).trans (congrArg₂ (· * ·) ha.2 hb.2)⟩
  decompose' := quotDecomposeFun J
  left_inv q := Quotient.inductionOn' q fun a =>
    let mk := Ideal.Quotient.mk J.toIdeal
    let lhs := (DirectSum.coeAddMonoidHom (quotGrading J)).comp (quotMapDirectSum J)
    let rhs := mk.toAddMonoidHom.comp (DirectSum.coeAddMonoidHom 𝒜)
    have hmap : ∀ d : ⨁ j, 𝒜 j, lhs d = rhs d := fun d =>
      DirectSum.induction_on d
        ((map_zero lhs).trans (map_zero rhs).symm)
        (fun i x =>
          let y : quotGrading J i := ⟨mk x.1, Submodule.mem_map_of_mem x.2⟩
          (congrArg (DirectSum.coeAddMonoidHom (quotGrading J))
            (DFinsupp.mapRange_single (hf := fun _ => Subtype.ext (map_zero mk)))).trans
            ((DirectSum.coeAddMonoidHom_of (quotGrading J) i y).trans
              (congrArg mk (DirectSum.coeAddMonoidHom_of 𝒜 i x)).symm))
        (fun d₁ d₂ h₁ h₂ =>
          (map_add lhs d₁ d₂).trans
            ((congrArg₂ (· + ·) h₁ h₂).trans (map_add rhs d₁ d₂).symm))
    (hmap (decompose 𝒜 a)).trans
      (congrArg mk (DirectSum.Decomposition.left_inv (ℳ := 𝒜) a))
  right_inv :=
    let lhs := (quotDecomposeFun J).comp (DirectSum.coeAddMonoidHom (quotGrading J))
    fun d => DirectSum.induction_on d (map_zero lhs)
      (fun i y =>
        Exists.elim (Submodule.mem_map.mp y.2) fun a ha =>
          have hcoe : DirectSum.coeAddMonoidHom (quotGrading J)
              (DirectSum.of (fun j => ↥(quotGrading J j)) i y) =
              Ideal.Quotient.mk J.toIdeal a :=
            (DirectSum.coeAddMonoidHom_of (quotGrading J) i y).trans ha.2.symm
          have hdec : decompose 𝒜 a = DirectSum.of (fun j => ↥(𝒜 j)) i ⟨a, ha.1⟩ :=
            DirectSum.decompose_of_mem 𝒜 ha.1
          have hsing : quotMapDirectSum J (DirectSum.of (fun j => ↥(𝒜 j)) i ⟨a, ha.1⟩) =
              DirectSum.of (fun j => ↥(quotGrading J j)) i y :=
            (DFinsupp.mapRange_single
              (hf := fun _ => Subtype.ext (map_zero (Ideal.Quotient.mk J.toIdeal)))).trans
              (congrArg (DirectSum.of (fun j => ↥(quotGrading J j)) i) (Subtype.ext ha.2))
          (congrArg (quotDecomposeFun J) hcoe).trans
            ((congrArg (quotMapDirectSum J) hdec).trans hsing))
      (fun d₁ d₂ h₁ h₂ => (map_add lhs d₁ d₂).trans (congrArg₂ (· + ·) h₁ h₂))

/-- Canonical surjective graded ring homomorphism `A ⧸ J₁ →+*ᵍ A ⧸ J₂` when `J₁ ≤ J₂`. -/
def quotFactorGradedHom {A : Type} [CommRing A] [Algebra ℂ A]
    {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜]
    {J₁ J₂ : HomogeneousIdeal 𝒜} (hJ : J₁ ≤ J₂) :
    quotGrading J₁ →+*ᵍ quotGrading J₂ where
  toRingHom := Ideal.Quotient.factor hJ
  map_mem hx :=
    Exists.elim (Submodule.mem_map.mp hx) fun a ha =>
      Submodule.mem_map.mpr ⟨a, ha.1,
        ((congrArg (Ideal.Quotient.factor hJ) ha.2.symm).trans
          (Ideal.Quotient.factor_mk hJ a)).symm⟩

/-- Prime-complement submonoid `A \ 𝔭` at a homogeneous prime `x ∈ Proj 𝒜`. -/
abbrev primeComplOf {A : Type} [CommRing A] [Algebra ℂ A]
    {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜] (x : ProjectiveSpectrum 𝒜) :
    Submonoid A :=
  @Ideal.primeCompl A _ x.asHomogeneousIdeal.toIdeal x.isPrime

/-- Stalk localization at a homogeneous prime `x ∈ Proj 𝒜`. -/
abbrev StalkLoc {A : Type} [CommRing A] [Algebra ℂ A]
    {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜] (x : ProjectiveSpectrum 𝒜) : Type :=
  Localization (primeComplOf x)

/-- Local twisted-fraction predicate defining sections of the Serre twisting sheaf `𝒪(n)` on
`Proj 𝒜`: locally on `U`, `f` is represented as `r / s` with `r ∈ 𝒜 (d + n)` and `s ∈ 𝒜 d`
outside the homogeneous prime ideals. -/
def IsLocallyTwistedFraction {A : Type} [CommRing A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedAlgebra 𝒜] (n : ℕ)
    (U : Opens (ProjectiveSpectrum.top 𝒜))
    (f : ∀ x : U, StalkLoc x.1) : Prop :=
  ∀ x : U, ∃ (V : Opens (ProjectiveSpectrum.top 𝒜)) (_ : x.1 ∈ V) (hVU : V ≤ U)
    (d : ℕ) (r : 𝒜 (d + n)) (s : 𝒜 d)
    (hs : ∀ y : V, s.1 ∈ primeComplOf y.1),
    ∀ y : V, f ⟨y.1, hVU y.2⟩ = Localization.mk r.1 ⟨s.1, hs y⟩

/-- The additive group of sections of `𝒪_{Proj 𝒜}(n)` over `U`. -/
def twistAddSubgroup {A : Type} [CommRing A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedAlgebra 𝒜] (n : ℕ)
    (U : Opens (ProjectiveSpectrum.top 𝒜)) :
    AddSubgroup (∀ x : U, StalkLoc x.1) where
  carrier := {f | IsLocallyTwistedFraction 𝒜 n U f}
  zero_mem' x := ⟨U, x.2, le_rfl, 0, ⟨0, Submodule.zero_mem _⟩,
    ⟨1, SetLike.GradedOne.one_mem⟩,
    fun y => (primeComplOf y.1).one_mem,
    fun _ => (Localization.mk_zero _).symm⟩
  add_mem' hf hg x :=
    Exists.elim (hf x) fun Vf h1 => Exists.elim h1 fun hxVf h2 =>
    Exists.elim h2 fun hVfU h3 => Exists.elim h3 fun df h4 =>
    Exists.elim h4 fun rf h5 => Exists.elim h5 fun sf h6 =>
    Exists.elim h6 fun hsf hfeq =>
    Exists.elim (hg x) fun Vg g1 => Exists.elim g1 fun hxVg g2 =>
    Exists.elim g2 fun _ g3 => Exists.elim g3 fun dg g4 =>
    Exists.elim g4 fun rg g5 => Exists.elim g5 fun sg g6 =>
    Exists.elim g6 fun hsg hgeq =>
      have hnum : sf.1 * rg.1 + sg.1 * rf.1 ∈ 𝒜 (df + dg + n) :=
        Submodule.add_mem _
          (add_assoc df dg n ▸ SetLike.GradedMul.mul_mem sf.2 rg.2)
          (((add_assoc dg df n).symm.trans (congrArg (· + n) (add_comm dg df))) ▸
            SetLike.GradedMul.mul_mem sg.2 rf.2)
      ⟨Vf ⊓ Vg, ⟨hxVf, hxVg⟩, inf_le_of_left_le hVfU, df + dg,
        ⟨sf.1 * rg.1 + sg.1 * rf.1, hnum⟩,
        ⟨sf.1 * sg.1, SetLike.GradedMul.mul_mem sf.2 sg.2⟩,
        fun y => (primeComplOf y.1).mul_mem (hsf ⟨y.1, y.2.1⟩) (hsg ⟨y.1, y.2.2⟩),
        fun y =>
          (congrArg₂ (· + ·) (hfeq ⟨y.1, y.2.1⟩) (hgeq ⟨y.1, y.2.2⟩)).trans
            (Localization.add_mk rf.1 ⟨sf.1, hsf ⟨y.1, y.2.1⟩⟩
              rg.1 ⟨sg.1, hsg ⟨y.1, y.2.2⟩⟩)⟩
  neg_mem' hf x :=
    Exists.elim (hf x) fun V h1 => Exists.elim h1 fun hxV h2 =>
    Exists.elim h2 fun hVU h3 => Exists.elim h3 fun d h4 =>
    Exists.elim h4 fun r h5 => Exists.elim h5 fun s h6 =>
    Exists.elim h6 fun hs hfeq =>
      ⟨V, hxV, hVU, d, ⟨-r.1, Submodule.neg_mem _ r.2⟩, s, hs,
        fun y => (congrArg Neg.neg (hfeq y)).trans (Localization.neg_mk r.1 ⟨s.1, hs y⟩)⟩

/-- `𝒪_{Proj 𝒜}(U)`-module structure on sections of `𝒪_{Proj 𝒜}(n)` over `U`. -/
noncomputable instance twistSectionModuleInst {A : Type} [CommRing A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedAlgebra 𝒜] (n : ℕ)
    (U : (Opens (Proj 𝒜))ᵒᵖ) :
    Module ((Proj 𝒜).ringCatSheaf.obj.obj U) (twistAddSubgroup 𝒜 n U.unop) where
  smul c f :=
    ⟨fun x => (c.1 x).val * f.1 x, fun x =>
      Exists.elim (c.2 x) fun Vc c1 => Exists.elim c1 fun hxVc c2 =>
      Exists.elim c2 fun _ c3 => Exists.elim c3 fun dc c4 =>
      Exists.elim c4 fun rc c5 => Exists.elim c5 fun sc c6 =>
      Exists.elim c6 fun hsc hceq =>
      Exists.elim (f.2 x) fun Vf h1 => Exists.elim h1 fun hxVf h2 =>
      Exists.elim h2 fun hVfU h3 => Exists.elim h3 fun df h4 =>
      Exists.elim h4 fun rf h5 => Exists.elim h5 fun sf h6 =>
      Exists.elim h6 fun hsf hfeq =>
        ⟨Vc ⊓ Vf, ⟨hxVc, hxVf⟩, inf_le_of_right_le hVfU, dc + df,
          ⟨rc.1 * rf.1, add_assoc dc df n ▸ SetLike.GradedMul.mul_mem rc.2 rf.2⟩,
          ⟨sc.1 * sf.1, SetLike.GradedMul.mul_mem sc.2 sf.2⟩,
          fun y => (primeComplOf y.1).mul_mem (hsc ⟨y.1, y.2.1⟩) (hsf ⟨y.1, y.2.2⟩),
          fun y =>
            have hcval : (c.1 ⟨y.1, hVfU y.2.2⟩).val =
                Localization.mk rc.1 ⟨sc.1, hsc ⟨y.1, y.2.1⟩⟩ :=
              (congrArg HomogeneousLocalization.val (hceq ⟨y.1, y.2.1⟩)).trans
                (HomogeneousLocalization.val_mk _)
            (congrArg₂ (· * ·) hcval (hfeq ⟨y.1, y.2.2⟩)).trans
              (Localization.mk_mul rc.1 rf.1
                ⟨sc.1, hsc ⟨y.1, y.2.1⟩⟩ ⟨sf.1, hsf ⟨y.1, y.2.2⟩⟩)⟩⟩
  one_smul f := Subtype.ext (funext fun x =>
    (congrArg (· * f.1 x) HomogeneousLocalization.val_one).trans (one_mul (f.1 x)))
  mul_smul _ _ f := Subtype.ext (funext fun x =>
    (congrArg (· * f.1 x) (HomogeneousLocalization.val_mul _ _)).trans (mul_assoc _ _ _))
  smul_zero c := Subtype.ext (funext fun x => mul_zero ((c.1 x).val))
  smul_add c f g := Subtype.ext (funext fun x => mul_add ((c.1 x).val) (f.1 x) (g.1 x))
  add_smul _ _ f := Subtype.ext (funext fun x =>
    (congrArg (· * f.1 x) (HomogeneousLocalization.val_add _ _)).trans (add_mul _ _ _))
  zero_smul f := Subtype.ext (funext fun x =>
    (congrArg (· * f.1 x) HomogeneousLocalization.val_zero).trans (zero_mul (f.1 x)))

/-- Restriction of a section of `𝒪_{Proj 𝒜}(n)` from `U` to an open subset `V ≤ U`. -/
def restrictTwistSection {A : Type} [CommRing A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedAlgebra 𝒜] (n : ℕ)
    {U V : Opens (ProjectiveSpectrum.top 𝒜)} (hVU : V ≤ U)
    (f : twistAddSubgroup 𝒜 n U) : twistAddSubgroup 𝒜 n V :=
  ⟨fun x => f.1 ⟨x.1, hVU x.2⟩, fun x =>
    Exists.elim (f.2 ⟨x.1, hVU x.2⟩) fun W h1 => Exists.elim h1 fun hxW h2 =>
    Exists.elim h2 fun _ h3 => Exists.elim h3 fun d h4 =>
    Exists.elim h4 fun r h5 => Exists.elim h5 fun s h6 =>
    Exists.elim h6 fun hs hfeq =>
      ⟨W ⊓ V, ⟨hxW, x.2⟩, inf_le_right, d, r, s,
        fun y => hs ⟨y.1, y.2.1⟩, fun y => hfeq ⟨y.1, y.2.1⟩⟩⟩

/-- Direct sum `⨁_{k < r} 𝒪_{Proj 𝒜}(d_k)` as a presheaf of `𝒪_{Proj 𝒜}`-modules. -/
noncomputable def twistSumPresheaf {A : Type} [CommRing A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedAlgebra 𝒜] (r : ℕ) (d : Fin r → ℕ) :
    PresheafOfModules (Proj 𝒜).ringCatSheaf.obj where
  obj U := ModuleCat.of ((Proj 𝒜).ringCatSheaf.obj.obj U)
    (∀ k : Fin r, twistAddSubgroup 𝒜 (d k) U.unop)
  map {U V} i :=
    letI : Module ((Proj 𝒜).ringCatSheaf.obj.obj U)
        (∀ k : Fin r, twistAddSubgroup 𝒜 (d k) V.unop) :=
      Module.compHom (∀ k : Fin r, twistAddSubgroup 𝒜 (d k) V.unop)
        ((Proj 𝒜).ringCatSheaf.obj.map i).hom
    ModuleCat.ofHom
      (R := (Proj 𝒜).ringCatSheaf.obj.obj U)
      (X := ∀ k : Fin r, twistAddSubgroup 𝒜 (d k) U.unop)
      (Y := ∀ k : Fin r, twistAddSubgroup 𝒜 (d k) V.unop)
      { toFun := fun f k => restrictTwistSection 𝒜 (d k) i.unop.le (f k)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Local predicate witnessing the sheaf property of `twistSumPresheaf`. -/
def twistSumLocalPred {A : Type} [CommRing A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedAlgebra 𝒜] (r : ℕ) (d : Fin r → ℕ) :
    TopCat.LocalPredicate (fun x : ProjectiveSpectrum.top 𝒜 => Fin r → StalkLoc x) where
  pred {U} g := ∀ k : Fin r, IsLocallyTwistedFraction 𝒜 (d k) U (fun x => g x k)
  res {_ _} i g hg k := (restrictTwistSection 𝒜 (d k) i.le ⟨fun x => g x k, hg k⟩).2
  locality {_} _ hloc k x :=
    Exists.elim (hloc x) fun _ h1 => Exists.elim h1 fun hxW h2 =>
    Exists.elim h2 fun iW hW =>
    Exists.elim (hW k ⟨x.1, hxW⟩) fun V v1 => Exists.elim v1 fun hxV v2 =>
    Exists.elim v2 fun hVW v3 => Exists.elim v3 fun deg v4 =>
    Exists.elim v4 fun num v5 => Exists.elim v5 fun den v6 =>
    Exists.elim v6 fun hden heq =>
      ⟨V, hxV, le_trans hVW iW.le, deg, num, den, hden, heq⟩

/-- The finite direct sum `⨁_{k < r} 𝒪_{Proj 𝒜}(d_k)` as a sheaf of `𝒪_{Proj 𝒜}`-modules. -/
noncomputable def twistSum {A : Type} [CommRing A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedAlgebra 𝒜] (r : ℕ) (d : Fin r → ℕ) :
    (Proj 𝒜).Modules where
  val := twistSumPresheaf 𝒜 r d
  isSheaf :=
    let P := twistSumLocalPred 𝒜 r d
    let iso : (twistSumPresheaf 𝒜 r d).presheaf ⋙ forget AddCommGrpCat ≅
        (TopCat.subsheafToTypes P).obj :=
      NatIso.ofComponents
        (fun U => Equiv.toIso
          { toFun := fun (f : ∀ k : Fin r, twistAddSubgroup 𝒜 (d k) U.unop) =>
              (⟨fun x k => (f k).1 x, fun k => (f k).2⟩ : {g // P.pred (U := U.unop) g})
            invFun := fun (g : {g // P.pred (U := U.unop) g}) =>
              (fun k => ⟨fun x => g.1 x k, g.2 k⟩ :
                ∀ k : Fin r, twistAddSubgroup 𝒜 (d k) U.unop)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl })
        (fun _ => rfl)
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat)
      (twistSumPresheaf 𝒜 r d).presheaf).mpr
      (TopCat.Presheaf.isSheaf_of_iso iso.symm (TopCat.subsheafToTypes P).property)

/-- Pullback continuous map `Proj 𝒜₁ ⟶ Proj 𝒜₂` induced by `π : 𝒜₂ →+*ᵍ 𝒜₁`. -/
def projComapHom
    {A₁ A₂ : Type} [CommRing A₁] [Algebra ℂ A₁] [CommRing A₂] [Algebra ℂ A₂]
    {𝒜₁ : ℕ → Submodule ℂ A₁} [GradedAlgebra 𝒜₁]
    {𝒜₂ : ℕ → Submodule ℂ A₂} [GradedAlgebra 𝒜₂]
    (π : 𝒜₂ →+*ᵍ 𝒜₁)
    (hπ : HomogeneousIdeal.irrelevant 𝒜₁ ≤
      (HomogeneousIdeal.irrelevant 𝒜₂).map π) :
    ProjectiveSpectrum.top 𝒜₁ ⟶ ProjectiveSpectrum.top 𝒜₂ :=
  TopCat.ofHom (ProjectiveSpectrum.comap π hπ)

/-- Stalk-localization pullback along a graded ring homomorphism `π : 𝒜₂ →+*ᵍ 𝒜₁`. -/
noncomputable def stalkPullback
    {A₁ A₂ : Type} [CommRing A₁] [Algebra ℂ A₁] [CommRing A₂] [Algebra ℂ A₂]
    {𝒜₁ : ℕ → Submodule ℂ A₁} [GradedAlgebra 𝒜₁]
    {𝒜₂ : ℕ → Submodule ℂ A₂} [GradedAlgebra 𝒜₂]
    (π : 𝒜₂ →+*ᵍ 𝒜₁)
    (hπ : HomogeneousIdeal.irrelevant 𝒜₁ ≤
      (HomogeneousIdeal.irrelevant 𝒜₂).map π)
    (x : ProjectiveSpectrum 𝒜₁) :
    StalkLoc (ProjectiveSpectrum.comap π hπ x) →+* StalkLoc x :=
  IsLocalization.map (M := primeComplOf (ProjectiveSpectrum.comap π hπ x))
    (T := primeComplOf x) (StalkLoc x) π.toRingHom (fun _ hs => hs)

/-- Restriction of a section of `⨁_{k < r} 𝒪_{Proj 𝒜₂}(d_k)` along `Proj 𝒜₁ ⟶ Proj 𝒜₂`. -/
noncomputable def restrictTwistSumSection
    {A₁ A₂ : Type} [CommRing A₁] [Algebra ℂ A₁] [CommRing A₂] [Algebra ℂ A₂]
    {𝒜₁ : ℕ → Submodule ℂ A₁} [GradedAlgebra 𝒜₁]
    {𝒜₂ : ℕ → Submodule ℂ A₂} [GradedAlgebra 𝒜₂]
    (π : 𝒜₂ →+*ᵍ 𝒜₁)
    (hπ : HomogeneousIdeal.irrelevant 𝒜₁ ≤
      (HomogeneousIdeal.irrelevant 𝒜₂).map π)
    (r : ℕ) (d : Fin r → ℕ) (U : Opens (ProjectiveSpectrum.top 𝒜₂))
    (f : ∀ k : Fin r, twistAddSubgroup 𝒜₂ (d k) U) :
    ∀ k : Fin r, twistAddSubgroup 𝒜₁ (d k) ((Opens.map (projComapHom π hπ)).obj U) :=
  fun k =>
    ⟨fun x => stalkPullback π hπ x.1 ((f k).1 ⟨ProjectiveSpectrum.comap π hπ x.1, x.2⟩),
      fun x =>
        Exists.elim ((f k).2 ⟨ProjectiveSpectrum.comap π hπ x.1, x.2⟩) fun V h1 =>
        Exists.elim h1 fun hxV h2 => Exists.elim h2 fun hVU h3 =>
        Exists.elim h3 fun deg h4 => Exists.elim h4 fun num h5 =>
        Exists.elim h5 fun den h6 => Exists.elim h6 fun hs heq =>
          ⟨(Opens.map (projComapHom π hπ)).obj V, hxV,
            fun _ hz => hVU hz, deg, ⟨π num.1, π.map_mem num.2⟩, ⟨π den.1, π.map_mem den.2⟩,
            fun y => hs ⟨ProjectiveSpectrum.comap π hπ y.1, y.2⟩,
            fun y =>
              let s₂ : primeComplOf (ProjectiveSpectrum.comap π hπ y.1) :=
                ⟨den.1, hs ⟨ProjectiveSpectrum.comap π hπ y.1, y.2⟩⟩
              let s₁ : primeComplOf y.1 :=
                ⟨π den.1, hs ⟨ProjectiveSpectrum.comap π hπ y.1, y.2⟩⟩
              (congrArg (stalkPullback π hπ y.1)
                (heq ⟨ProjectiveSpectrum.comap π hπ y.1, y.2⟩)).trans
                ((congrArg (stalkPullback π hπ y.1)
                  (Localization.mk_eq_mk'_apply num.1 s₂)).trans
                  ((IsLocalization.map_mk'
                    (M := primeComplOf (ProjectiveSpectrum.comap π hπ y.1))
                    (T := primeComplOf y.1) (fun _ hz => hz) num.1 s₂).trans
                    (Localization.mk_eq_mk'_apply (π num.1) s₁).symm))⟩⟩

/-- Objects of `𝒞_Y`: finite direct sums `⨁_{k < r} 𝒪(d_k)` with `d_k ≥ 0`. -/
abbrev TwistBundleSpec : Type := Σ r : ℕ, Fin r → ℕ

/-- The category `𝒞_Y` of finite direct sums `⨁_{k < r} 𝒪_Y(d_k)` (`d_k ≥ 0`) on
`Y = Proj 𝒜`, as the full subcategory of `Y.Modules` on these bundles. -/
structure TwistCat {A : Type} [CommRing A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedAlgebra 𝒜] where
  spec : TwistBundleSpec

noncomputable instance twistCatCategory {A : Type} [CommRing A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedAlgebra 𝒜] : Category (TwistCat 𝒜) where
  Hom E F := twistSum 𝒜 E.spec.1 E.spec.2 ⟶ twistSum 𝒜 F.spec.1 F.spec.2
  id E := 𝟙 (twistSum 𝒜 E.spec.1 E.spec.2)
  comp φ ψ := φ ≫ ψ

/-- The homogeneous ideal `I + (h^{m+1})` cutting out the `(m + 1)`-st infinitesimal
neighborhood `Z_m` of the hyperplane section `Z = X ∩ V_+(h)` inside `X = V_+(I)`. -/
noncomputable def thickeningIdeal {N : ℕ}
    (I : HomogeneousIdeal (polyGrading N))
    (h : PolyRing N) (hh : h.IsHomogeneous 1) (m : ℕ) :
    HomogeneousIdeal (polyGrading N) :=
  I ⊔ ⟨Ideal.span {h ^ (m + 1)},
    Ideal.homogeneous_span (polyGrading N) {h ^ (m + 1)} fun _ hx =>
      (Set.mem_singleton_iff.mp hx).symm ▸ ⟨1 * (m + 1), hh.pow (m + 1)⟩⟩

/-- Pullback continuous map `Z_{m₁} ⟶ Z_{m₂}` and graded quotient map for `m₁ ≤ m₂`. -/
noncomputable def thickeningTransition {N : ℕ}
    (I : HomogeneousIdeal (polyGrading N))
    (h : PolyRing N) (hh : h.IsHomogeneous 1) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    Σ π : quotGrading (thickeningIdeal I h hh m₂) →+*ᵍ
        quotGrading (thickeningIdeal I h hh m₁),
      PLift (HomogeneousIdeal.irrelevant (quotGrading (thickeningIdeal I h hh m₁)) ≤
        (HomogeneousIdeal.irrelevant (quotGrading (thickeningIdeal I h hh m₂))).map π) :=
  let hJ : thickeningIdeal I h hh m₂ ≤ thickeningIdeal I h hh m₁ :=
    sup_le le_sup_left (le_trans
      (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow h (Nat.succ_le_succ hm)))
      le_sup_right)
  let J₁ := thickeningIdeal I h hh m₂
  let J₂ := thickeningIdeal I h hh m₁
  let 𝒜 := polyGrading N
  let π := quotFactorGradedHom hJ
  ⟨π, PLift.up fun q hq => Quotient.inductionOn' q
    (fun a (ha : Ideal.Quotient.mk J₂.toIdeal a ∈
        HomogeneousIdeal.irrelevant (quotGrading J₂)) =>
      let aPos : PolyRing N := a - (decompose 𝒜 a 0 : PolyRing N)
      let q₁ : PolyRing N ⧸ J₁.toIdeal := Ideal.Quotient.mk J₁.toIdeal aPos
      have h0_mem : (decompose 𝒜 a 0 : PolyRing N) ∈ J₂.toIdeal :=
        Ideal.Quotient.eq_zero_iff_mem.mp
          ((HomogeneousIdeal.mem_irrelevant_iff (quotGrading J₂)
            (Ideal.Quotient.mk J₂.toIdeal a)).mp ha)
      have haPos0 : (decompose 𝒜 aPos 0 : PolyRing N) = 0 :=
        have hsub : decompose 𝒜 aPos =
            decompose 𝒜 a - DirectSum.of (fun i => ↥(𝒜 i)) 0 (decompose 𝒜 a 0) :=
          (map_sub (decomposeAddEquiv 𝒜) a (decompose 𝒜 a 0 : PolyRing N)).trans
            (congrArg (decompose 𝒜 a - ·)
              (DirectSum.decompose_of_mem 𝒜 (decompose 𝒜 a 0).2))
        (congrArg (fun d : ⨁ i, 𝒜 i => (d 0 : PolyRing N)) hsub).trans
          (sub_eq_zero.mpr (congrArg Subtype.val
            (DirectSum.of_eq_same (β := fun i => ↥(𝒜 i)) 0 (decompose 𝒜 a 0))).symm)
      have hq₁_irr : q₁ ∈ (HomogeneousIdeal.irrelevant (quotGrading J₁)).toIdeal :=
        (HomogeneousIdeal.mem_irrelevant_iff (quotGrading J₁) q₁).mpr
          (show Ideal.Quotient.mk J₁.toIdeal (decompose 𝒜 aPos 0 : PolyRing N) = 0 from
            (congrArg (Ideal.Quotient.mk J₁.toIdeal) haPos0).trans
              (map_zero (Ideal.Quotient.mk J₁.toIdeal)))
      have hmap : π.toRingHom q₁ = Ideal.Quotient.mk J₂.toIdeal a :=
        (Ideal.Quotient.factor_mk hJ aPos).trans
          ((map_sub (Ideal.Quotient.mk J₂.toIdeal) a (decompose 𝒜 a 0 : PolyRing N)).trans
            ((congrArg (Ideal.Quotient.mk J₂.toIdeal a - ·)
              (Ideal.Quotient.eq_zero_iff_mem.mpr h0_mem)).trans (sub_zero _)))
      show Ideal.Quotient.mk J₂.toIdeal a ∈ _ from
        hmap ▸ Ideal.mem_map_of_mem π.toRingHom hq₁_irr) hq⟩

/-- Action of a morphism `twistSum 𝒜 E.1 E.2 ⟶ twistSum 𝒜 F.1 F.2` on sections over `U`. -/
noncomputable def twistHomApply {A : Type} [CommRing A] [Algebra ℂ A]
    {𝒜 : ℕ → Submodule ℂ A} [GradedAlgebra 𝒜] {E F : TwistBundleSpec}
    (φ : twistSum 𝒜 E.1 E.2 ⟶ twistSum 𝒜 F.1 F.2)
    (U : Opens (ProjectiveSpectrum.top 𝒜))
    (s : ∀ k : Fin E.1, twistAddSubgroup 𝒜 (E.2 k) U) :
    ∀ l : Fin F.1, twistAddSubgroup 𝒜 (F.2 l) U :=
  (φ.val.app (op U)).hom s

/-- Compatibility predicate for a family of `𝒪_{Z_m}`-module morphisms across all
infinitesimal neighborhoods `Z_m` of `Z = X ∩ V_+(h)`. -/
def IsCompatibleTwistFamily {N : ℕ}
    (I : HomogeneousIdeal (polyGrading N))
    (h : PolyRing N) (hh : h.IsHomogeneous 1)
    (E F : TwistBundleSpec)
    (level : ∀ m : ℕ,
      twistSum (quotGrading (thickeningIdeal I h hh m)) E.1 E.2 ⟶
        twistSum (quotGrading (thickeningIdeal I h hh m)) F.1 F.2) : Prop :=
  ∀ {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (U : Opens (ProjectiveSpectrum.top (quotGrading (thickeningIdeal I h hh m₂))))
    (s : ∀ k : Fin E.1,
      twistAddSubgroup (quotGrading (thickeningIdeal I h hh m₂)) (E.2 k) U),
    let tr := thickeningTransition I h hh hm
    twistHomApply (level m₁) ((Opens.map (projComapHom tr.1 tr.2.down)).obj U)
      (restrictTwistSumSection tr.1 tr.2.down E.1 E.2 U s) =
    restrictTwistSumSection tr.1 tr.2.down F.1 F.2 U (twistHomApply (level m₂) U s)

/-- Morphisms in `𝒞_{X_Z}` on the formal completion `X_Z = colim_m Z_m`: compatible systems
of `𝒪_{Z_m}`-module morphisms across all infinitesimal neighborhoods `Z_m`. -/
def FormalTwistHom {N : ℕ}
    (I : HomogeneousIdeal (polyGrading N))
    (h : PolyRing N) (hh : h.IsHomogeneous 1)
    (E F : TwistBundleSpec) : Type :=
  { level : ∀ m : ℕ,
      twistSum (quotGrading (thickeningIdeal I h hh m)) E.1 E.2 ⟶
        twistSum (quotGrading (thickeningIdeal I h hh m)) F.1 F.2 //
    IsCompatibleTwistFamily I h hh E F level }

/-- The category `𝒞_{X_Z}` of finite direct sums `⨁_{k < r} 𝒪_{X_Z}(d_k)` (`d_k ≥ 0`)
on the formal completion `X_Z` of `X` along its hyperplane section `Z = Z_0`. -/
structure FormalTwistCat {N : ℕ}
    (I : HomogeneousIdeal (polyGrading N))
    (h : PolyRing N) (hh : h.IsHomogeneous 1) where
  spec : TwistBundleSpec

noncomputable instance formalTwistCatCategory {N : ℕ}
    (I : HomogeneousIdeal (polyGrading N))
    (h : PolyRing N) (hh : h.IsHomogeneous 1) :
    Category (FormalTwistCat I h hh) where
  Hom E F := FormalTwistHom I h hh E.spec F.spec
  id E :=
    ⟨fun m => 𝟙 (twistSum (quotGrading (thickeningIdeal I h hh m)) E.spec.1 E.spec.2),
      fun _ _ _ => rfl⟩
  comp φ ψ :=
    ⟨fun m => φ.1 m ≫ ψ.1 m,
      fun hm U s =>
        (congrArg (twistHomApply (ψ.1 _) _) (φ.2 hm U s)).trans
          (ψ.2 hm U (twistHomApply (φ.1 _) U s))⟩
  id_comp _ := Subtype.ext (funext fun _ => Category.id_comp _)
  comp_id _ := Subtype.ext (funext fun _ => Category.comp_id _)
  assoc _ _ _ := Subtype.ext (funext fun _ => Category.assoc _ _ _)

/-- The restriction functor `res : 𝒞_{X_Z} ⥤ 𝒞_Z` sending a bundle and compatible morphism
on the formal completion `X_Z` to its restriction to `Z = Z_0`. -/
noncomputable def resFunctor {N : ℕ}
    (I : HomogeneousIdeal (polyGrading N))
    (h : PolyRing N) (hh : h.IsHomogeneous 1) :
    FormalTwistCat I h hh ⥤ TwistCat (quotGrading (thickeningIdeal I h hh 0)) where
  obj E := ⟨E.spec⟩
  map φ := φ.1 0

/-- Does every smooth complex projective variety `X = V_+(I) ⊆ ℙ^N_ℂ` and smooth complex
projective hyperplane section `Z = X ∩ V_+(h)` admit a functor `i : 𝒞_Z ⥤ 𝒞_{X_Z}` such
that `res ∘ i` is naturally isomorphic to `id_{𝒞_Z}`? -/
theorem main :
    ∀ (N : ℕ) (I : HomogeneousIdeal (polyGrading N)),
      I.toIdeal.IsPrime →
      Nonempty (Proj (quotGrading I)) →
      IsIntegral (Proj (quotGrading I)) →
      Smooth (Proj.toSpecZero (quotGrading I)) →
      ∀ (h : PolyRing N) (hh : h.IsHomogeneous 1),
        h ∉ I.toIdeal →
        Nonempty (Proj (quotGrading (thickeningIdeal I h hh 0))) →
        IsIntegral (Proj (quotGrading (thickeningIdeal I h hh 0))) →
        Smooth (Proj.toSpecZero (quotGrading (thickeningIdeal I h hh 0))) →
        ∃ i : TwistCat (quotGrading (thickeningIdeal I h hh 0)) ⥤ FormalTwistCat I h hh,
          Nonempty
            (i ⋙ resFunctor I h hh ≅
              𝟭 (TwistCat (quotGrading (thickeningIdeal I h hh 0)))) := by
  sorry

end OMA.S_mo_380811
