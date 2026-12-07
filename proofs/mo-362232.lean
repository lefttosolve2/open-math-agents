import OMAStatements.S_mo_362232
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Limits.Cones
import Mathlib.CategoryTheory.Sites.Canonical
import Mathlib.Data.Rat.Init
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Disproof of MathOverflow 362232: Small sheaves on big sites

We construct a sheaf of sets `F` on `Scheme.fppfTopology.{u}` sending each scheme `X` to the
(`u`-small) set of locally constant `Cardinal.{u}`-valued functions `s` on `X` satisfying
`s x ≤ max ℵ₀ #(X.residueField x)` for all `x : X`. Because morphisms in an fppf covering are
jointly surjective, open (flat and locally of finite presentation), and do not increase
`max ℵ₀ #(κ(x))` (locally of finite type), `F` satisfies the fppf sheaf condition.

For any `Type u`-small diagram `D` of representable sheaves with a cocone to `F`, the Yoneda
sections on the representing schemes are bounded by a single cardinal `μ : Cardinal.{u}`, so the
cocone factors through the `μ`-truncated subsheaf `F_{≤ μ} ↪ F`. Evaluating at `Spec K` for a
purely transcendental field `K = Frac(ℚ(X_i : i ∈ (succ μ).out))` of cardinality at least
`succ μ` shows `F_{≤ μ} ↪ F` admits no retraction, so `F` is not a small colimit of
representables.
-/

namespace MO362232

open AlgebraicGeometry CategoryTheory Opposite

universe u

/-- Upper bound `max ℵ₀ #(κ(x))` on the residue field cardinality at `x : X`. -/
private noncomputable def resBound (X : Scheme.{u}) (x : X) : Cardinal.{u} :=
  max Cardinal.aleph0 (Cardinal.mk (X.residueField x))

/-- Morphisms of schemes are nondecreasing on `resBound` along fibers. -/
private lemma resBound_le_map {Y X : Scheme.{u}} (f : Y ⟶ X) (y : Y) :
    resBound X (f y) ≤ resBound Y y :=
  max_le_max_left _ (Cardinal.mk_le_of_injective (f.residueFieldMap y).hom.injective)

/-- Restriction commutes with `Scheme.evaluation`. -/
private lemma map_comp_evaluation (U : Scheme.{u}) {V₁ V₂ : U.Opens} (h : V₁ ≤ V₂)
    (u₀ : U) (hu₁ : u₀ ∈ V₁) :
    U.presheaf.map (homOfLE h).op ≫ U.evaluation V₁ u₀ hu₁ =
      U.evaluation V₂ u₀ (h hu₁) := by
  simp [Scheme.evaluation]

/-- Every element of `U.residueField u₀` is a ratio of evaluations of sections on any affine open
neighborhood `W` of `u₀`. -/
private lemma exists_eval_mul_inv {U : Scheme.{u}} {W : U.Opens} (hW : IsAffineOpen W)
    {u₀ : U} (hu : u₀ ∈ W) (z : U.residueField u₀) :
    ∃ a b : Γ(U, W), z = (U.evaluation W u₀ hu).hom a * ((U.evaluation W u₀ hu).hom b)⁻¹ := by
  obtain ⟨g, rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨W₀, hu₀, s₀, rfl⟩ := U.presheaf.exists_germ_eq g
  obtain ⟨t, hle, hut⟩ := hW.exists_basicOpen_le (⟨u₀, hu₀⟩ : W₀) hu
  have hleW : U.basicOpen t ≤ W := U.basicOpen_le t
  let _ : Algebra Γ(U, W) Γ(U, U.basicOpen t) := (U.presheaf.map (homOfLE hleW).op).hom.toAlgebra
  have : IsLocalization.Away t Γ(U, U.basicOpen t) := hW.isLocalization_basicOpen t
  let s₁ : Γ(U, U.basicOpen t) := U.presheaf.map (homOfLE hle).op s₀
  obtain ⟨n, r, hrn⟩ := IsLocalization.Away.surj t s₁
  refine ⟨r, t ^ n, ?_⟩
  let evW := (U.evaluation W u₀ hu).hom
  let evB := (U.evaluation (U.basicOpen t) u₀ hut).hom
  have hcomp : ∀ c : Γ(U, W), evB (algebraMap Γ(U, W) Γ(U, U.basicOpen t) c) = evW c := fun c =>
    congrArg (fun φ => φ c) (map_comp_evaluation U hleW u₀ hut)
  have hs₁ : evB s₁ = IsLocalRing.residue (U.presheaf.stalk u₀) (U.presheaf.germ W₀ u₀ hu₀ s₀) :=
    congrArg (fun φ => φ s₀) (map_comp_evaluation U hle u₀ hut)
  have heq : evB s₁ * evW (t ^ n) = evW r := by
    calc evB s₁ * evW (t ^ n)
        = evB s₁ * evB (algebraMap Γ(U, W) Γ(U, U.basicOpen t) (t ^ n)) := by rw [hcomp]
      _ = evB (s₁ * algebraMap Γ(U, W) Γ(U, U.basicOpen t) (t ^ n)) := (evB.map_mul _ _).symm
      _ = evB (s₁ * algebraMap Γ(U, W) Γ(U, U.basicOpen t) t ^ n) := by rw [map_pow]
      _ = evB (algebraMap Γ(U, W) Γ(U, U.basicOpen t) r) := by rw [hrn]
      _ = evW r := hcomp r
  have ht_unit : IsUnit (algebraMap Γ(U, W) Γ(U, U.basicOpen t) t) :=
    IsLocalization.Away.algebraMap_isUnit t
  have htn_ne : evW (t ^ n) ≠ 0 := by
    rw [map_pow]
    refine pow_ne_zero n ?_
    rw [← hcomp t]
    exact (ht_unit.map evB).ne_zero
  rw [← hs₁, ← heq, mul_assoc, mul_inv_cancel₀ htn_ne, mul_one]

/-- Pure ring-theoretic bound: if `φ : R →+* S` is of finite type, `evS ∘ φ = ι ∘ evR` into a
field extension `ι : k →+* L`, and every element of `L` is a ratio `evS a * (evS b)⁻¹`, then
`#L ≤ max ℵ₀ #k`. -/
private lemma card_field_le_of_finiteType {R S k L : Type u} [CommRing R] [CommRing S]
    [Field k] [Field L] (φ : R →+* S) (hφ : φ.FiniteType) (ι : k →+* L) (evR : R →+* k)
    (evS : S →+* L) (hnat : ∀ r : R, evS (φ r) = ι (evR r))
    (hratio : ∀ z : L, ∃ a b : S, z = evS a * (evS b)⁻¹) :
    Cardinal.mk L ≤ max Cardinal.aleph0 (Cardinal.mk k) := by
  let _ : Algebra R S := φ.toAlgebra
  have : Algebra.FiniteType R S := hφ
  obtain ⟨F, hF⟩ := Algebra.FiniteType.out (R := R) (A := S)
  let _ : Algebra k L := ι.toAlgebra
  classical
  let T : Finset L := F.image evS
  let A : Subalgebra k L := Algebra.adjoin k (T : Set L)
  have hev_mem : ∀ b : S, evS b ∈ A := fun b => by
    have hb : b ∈ Algebra.adjoin R (F : Set S) := by rw [hF]; trivial
    refine Algebra.adjoin_induction (fun x hx => ?_) (fun r => ?_)
      (fun _ _ _ _ h₁ h₂ => by rw [map_add]; exact A.add_mem h₁ h₂)
      (fun _ _ _ _ h₁ h₂ => by rw [map_mul]; exact A.mul_mem h₁ h₂) hb
    · exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem evS hx))
    · change evS (φ r) ∈ A
      rw [hnat r]
      exact A.algebraMap_mem (evR r)
  have hsurj_ratio : Function.Surjective (fun p : A × A => (p.1 : L) * (p.2 : L)⁻¹) := fun z => by
    obtain ⟨a, b, rfl⟩ := hratio z
    exact ⟨(⟨evS a, hev_mem a⟩, ⟨evS b, hev_mem b⟩), rfl⟩
  let aev : MvPolynomial (T : Set L) k →ₐ[k] L := MvPolynomial.aeval (fun x : (T : Set L) => x.1)
  have hmem_poly : ∀ p : MvPolynomial (T : Set L) k, aev p ∈ A := fun p =>
    MvPolynomial.induction_on (motive := fun q => aev q ∈ A) p
      (fun c => by
        rw [show aev (MvPolynomial.C c) = algebraMap k L c from MvPolynomial.aeval_C _ c]
        exact A.algebraMap_mem c)
      (fun p q hp hq => by rw [map_add]; exact A.add_mem hp hq)
      (fun p x hp => by
        rw [map_mul, MvPolynomial.aeval_X]
        exact A.mul_mem hp (Algebra.subset_adjoin x.2))
  have hsurj_poly : Function.Surjective (fun p : MvPolynomial (T : Set L) k =>
      (⟨aev p, hmem_poly p⟩ : A)) := by
    rintro ⟨y, hy⟩
    have hex : ∃ p : MvPolynomial (T : Set L) k, aev p = y :=
      Algebra.adjoin_induction (fun x hx => ⟨MvPolynomial.X ⟨x, hx⟩, MvPolynomial.aeval_X _ _⟩)
        (fun c => ⟨MvPolynomial.C c, MvPolynomial.aeval_C _ c⟩)
        (fun _ _ _ _ ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p + q, by rw [map_add, hp, hq]⟩)
        (fun _ _ _ _ ⟨p, hp⟩ ⟨q, hq⟩ => ⟨p * q, by rw [map_mul, hp, hq]⟩) hy
    obtain ⟨p, rfl⟩ := hex
    exact ⟨p, rfl⟩
  have hT_le : Cardinal.mk (T : Set L) ≤ Cardinal.aleph0 :=
    le_of_lt (Cardinal.lt_aleph0_of_finite (T : Set L))
  have hA_le : Cardinal.mk A ≤ max Cardinal.aleph0 (Cardinal.mk k) := by
    refine le_trans (Cardinal.mk_le_of_surjective hsurj_poly)
      (le_trans MvPolynomial.cardinalMk_le_max ?_)
    exact max_le (max_le (le_max_right _ _) (le_trans hT_le (le_max_left _ _))) (le_max_left _ _)
  have hinf : Cardinal.aleph0 ≤ max Cardinal.aleph0 (Cardinal.mk k) := le_max_left _ _
  refine le_trans (Cardinal.mk_le_of_surjective hsurj_ratio) ?_
  rw [Cardinal.mk_prod, Cardinal.lift_id]
  exact le_trans (mul_le_mul' hA_le hA_le) (le_of_eq (Cardinal.mul_eq_self hinf))

/-- Morphisms locally of finite type are nonincreasing on `resBound = max ℵ₀ #(κ(x))`. -/
private lemma resBound_le_of_locallyOfFiniteType {U X : Scheme.{u}} (f : U ⟶ X)
    [LocallyOfFiniteType f] (u₀ : U) :
    resBound U u₀ ≤ resBound X (f u₀) := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hfu, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f u₀)) isOpen_univ
  obtain ⟨_, ⟨W, hW, rfl⟩, hu, hWV⟩ :=
    U.isBasis_affineOpens.exists_subset_of_mem_open (show u₀ ∈ (f ⁻¹ᵁ V : Set U) from hfu)
      (f ⁻¹ᵁ V).isOpen
  have hWV' : W ≤ f ⁻¹ᵁ V := hWV
  have hft : RingHom.FiniteType (f.appLE V W hWV').hom :=
    HasRingHomProperty.appLE @LocallyOfFiniteType f inferInstance ⟨V, hV⟩ ⟨W, hW⟩ hWV'
  have hnat : ∀ r : Γ(X, V), (U.evaluation W u₀ hu).hom ((f.appLE V W hWV').hom r) =
      (f.residueFieldMap u₀).hom ((X.evaluation V (f u₀) hfu).hom r) := fun r => by
    change (f.appLE V W hWV' ≫ U.evaluation W u₀ hu) r =
      (X.evaluation V (f u₀) hfu ≫ f.residueFieldMap u₀) r
    rw [Scheme.evaluation_naturality, Scheme.Hom.appLE, Category.assoc,
      map_comp_evaluation U hWV' u₀ hu]
  exact max_le (le_max_left _ _) (card_field_le_of_finiteType (f.appLE V W hWV').hom hft
    (f.residueFieldMap u₀).hom (X.evaluation V (f u₀) hfu).hom (U.evaluation W u₀ hu).hom hnat
    (exists_eval_mul_inv hW hu))

/-- Locally constant `Cardinal.{u}`-valued functions on `X` bounded pointwise by `resBound X x`
and optionally by a fixed cardinal `μ`. -/
private def RawSec (bound : Option Cardinal.{u}) (X : Scheme.{u}) : Type (u + 1) :=
  { s : X → Cardinal.{u} //
    (∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, s y = s x) ∧
    (∀ x : X, s x ≤ resBound X x) ∧
    (∀ μ : Cardinal.{u}, bound = some μ → ∀ x : X, s x ≤ μ) }

private lemma rawSec_ext {bound : Option Cardinal.{u}} {X : Scheme.{u}}
    {a b : RawSec bound X} (h : ∀ x : X, a.1 x = b.1 x) : a = b :=
  Subtype.ext (funext h)

private instance rawSec_small (bound : Option Cardinal.{u}) (X : Scheme.{u}) :
    Small.{u} (RawSec bound X) := by
  let M : Cardinal.{u} := ⨆ x : X, resBound X x
  have hbdd : BddAbove (Set.range (resBound X)) := Cardinal.bddAbove_of_small
  have hle : ∀ (s : RawSec bound X) (x : X), s.1 x ≤ M := fun s x =>
    le_trans (s.2.2.1 x) (le_ciSup hbdd x)
  have : Small.{u} (Set.Iic M) := Cardinal.small_Iic M
  refine small_of_injective (β := X → Set.Iic M) (f := fun s x => ⟨s.1 x, hle s x⟩) fun a b hab =>
    rawSec_ext fun x => congrArg Subtype.val (congrFun hab x)

private def rawPull {bound : Option Cardinal.{u}} {Y X : Scheme.{u}} (f : Y ⟶ X)
    (s : RawSec bound X) : RawSec bound Y :=
  ⟨fun y => s.1 (f y),
    fun y => by
      obtain ⟨U, hU, hfy, hconst⟩ := s.2.1 (f y)
      exact ⟨f ⁻¹' U, hU.preimage f.continuous, hfy, fun y' hy' => hconst (f y') hy'⟩,
    fun y => le_trans (s.2.2.1 (f y)) (resBound_le_map f y),
    fun μ hμ y => s.2.2.2 μ hμ (f y)⟩

/-- Presheaf sending `X` to the `u`-shrunk set `RawSec bound X`. -/
private noncomputable def resCardPresheaf (bound : Option Cardinal.{u}) :
    Scheme.{u}ᵒᵖ ⥤ Type u where
  obj X := Shrink.{u} (RawSec bound X.unop)
  map f := TypeCat.ofHom fun x =>
    equivShrink (RawSec bound _) (rawPull f.unop ((equivShrink (RawSec bound _)).symm x))
  map_id _ := by
    ext x
    exact (Equiv.symm_apply_apply _ _).trans (rawSec_ext fun _ => rfl)
  map_comp _ _ := by
    refine ConcreteCategory.hom_ext _ _ fun x => congrArg (equivShrink _) ?_
    change rawPull _ _ = rawPull _ ((equivShrink _).symm ((equivShrink _) _))
    rw [Equiv.symm_apply_apply]
    exact rawSec_ext fun _ => rfl

private noncomputable def unshrinkSec {bound : Option Cardinal.{u}} {X : Scheme.{u}}
    (s : Shrink.{u} (RawSec bound X)) : RawSec bound X :=
  (equivShrink (RawSec bound X)).symm s

private noncomputable def shrinkSec {bound : Option Cardinal.{u}} {X : Scheme.{u}}
    (r : RawSec bound X) : Shrink.{u} (RawSec bound X) :=
  equivShrink (RawSec bound X) r

private lemma unshrink_shrink {bound : Option Cardinal.{u}} {X : Scheme.{u}}
    (r : RawSec bound X) : unshrinkSec (shrinkSec r) = r :=
  (equivShrink (RawSec bound X)).symm_apply_apply r

private lemma shrink_unshrink {bound : Option Cardinal.{u}} {X : Scheme.{u}}
    (s : Shrink.{u} (RawSec bound X)) : shrinkSec (unshrinkSec s) = s :=
  (equivShrink (RawSec bound X)).apply_symm_apply s

private lemma unshrink_map {bound : Option Cardinal.{u}} {Y X : Scheme.{u}} (f : Y ⟶ X)
    (s : Shrink.{u} (RawSec bound X)) :
    unshrinkSec ((resCardPresheaf bound).map f.op s) = rawPull f (unshrinkSec s) :=
  unshrink_shrink _

/-- `resCardPresheaf bound` is a sheaf for `Scheme.fppfTopology.{u}`. -/
private lemma resCardPresheaf_isSheaf (bound : Option Cardinal.{u}) :
    Presheaf.IsSheaf Scheme.fppfTopology.{u} (resCardPresheaf bound) := by
  rw [isSheaf_iff_isSheaf_of_type]
  change Presieve.IsSheaf Scheme.fppfPrecoverage.toGrothendieck (resCardPresheaf bound)
  rw [Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange]
  intro X R hR
  rcases hR with ⟨hsurj, hprop⟩
  rw [Precoverage.mem_comap_iff, Types.mem_jointlySurjectivePrecoverage_iff] at hsurj
  have hsurj' : ∀ x : X, ∃ (Y : Scheme.{u}) (f : Y ⟶ X) (_ : R f) (y : Y), f y = x := by
    intro x
    obtain ⟨_, _, hmap, y, hy⟩ := hsurj x
    cases hmap with
    | of hf => exact ⟨_, _, hf, y, hy⟩
  intro fam hcompat
  have hagrees : ∀ {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ X} {f₂ : Y₂ ⟶ X}
      (hf₁ : R f₁) (hf₂ : R f₂) (y₁ : Y₁) (y₂ : Y₂), f₁ y₁ = f₂ y₂ →
      (unshrinkSec (fam f₁ hf₁)).1 y₁ = (unshrinkSec (fam f₂ hf₂)).1 y₂ := by
    intro Y₁ Y₂ f₁ f₂ hf₁ hf₂ y₁ y₂ heq
    obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback y₁ y₂ heq
    have hc := congrArg (fun s => (unshrinkSec s).1 z)
      (hcompat (Limits.pullback.fst f₁ f₂) (Limits.pullback.snd f₁ f₂) hf₁ hf₂
        Limits.pullback.condition)
    have h₁ : (unshrinkSec ((resCardPresheaf bound).map (Limits.pullback.fst f₁ f₂).op
        (fam f₁ hf₁))).1 z = (unshrinkSec (fam f₁ hf₁)).1 y₁ :=
      (congrArg (fun r => r.1 z) (unshrink_map (Limits.pullback.fst f₁ f₂) (fam f₁ hf₁))).trans
        (congrArg (unshrinkSec (fam f₁ hf₁)).1 hz₁)
    have h₂ : (unshrinkSec ((resCardPresheaf bound).map (Limits.pullback.snd f₁ f₂).op
        (fam f₂ hf₂))).1 z = (unshrinkSec (fam f₂ hf₂)).1 y₂ :=
      (congrArg (fun r => r.1 z) (unshrink_map (Limits.pullback.snd f₁ f₂) (fam f₂ hf₂))).trans
        (congrArg (unshrinkSec (fam f₂ hf₂)).1 hz₂)
    exact h₁.symm.trans (hc.trans h₂)
  let val : X → Cardinal.{u} := fun x =>
    let h := hsurj' x
    (unshrinkSec (fam h.choose_spec.choose h.choose_spec.choose_spec.choose)).1
      h.choose_spec.choose_spec.choose_spec.choose
  have hval_eq : ∀ {Y : Scheme.{u}} {f : Y ⟶ X} (hf : R f) (y : Y),
      val (f y) = (unshrinkSec (fam f hf)).1 y := by
    intro Y f hf y
    let h := hsurj' (f y)
    exact hagrees h.choose_spec.choose_spec.choose hf
      h.choose_spec.choose_spec.choose_spec.choose y
      h.choose_spec.choose_spec.choose_spec.choose_spec
  have hloc : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ x' ∈ U, val x' = val x := fun x => by
    obtain ⟨Y, f, hf, y, rfl⟩ := hsurj' x
    have ⟨_, _⟩ : Flat f ∧ LocallyOfFinitePresentation f := hprop hf
    obtain ⟨W, hW, hy, hWconst⟩ := (unshrinkSec (fam f hf)).2.1 y
    refine ⟨f '' W, f.isOpenMap W hW, ⟨y, hy, rfl⟩, ?_⟩
    rintro _ ⟨y', hy', rfl⟩
    rw [hval_eq hf y', hval_eq hf y, hWconst y' hy']
  have hres : ∀ x : X, val x ≤ resBound X x := fun x => by
    obtain ⟨Y, f, hf, y, rfl⟩ := hsurj' x
    have ⟨_, _⟩ : Flat f ∧ LocallyOfFinitePresentation f := hprop hf
    rw [hval_eq hf y]
    exact le_trans ((unshrinkSec (fam f hf)).2.2.1 y) (resBound_le_of_locallyOfFiniteType f y)
  have hbnd : ∀ μ : Cardinal.{u}, bound = some μ → ∀ x : X, val x ≤ μ := fun μ hμ x => by
    obtain ⟨Y, f, hf, y, rfl⟩ := hsurj' x
    rw [hval_eq hf y]
    exact (unshrinkSec (fam f hf)).2.2.2 μ hμ y
  let glRaw : RawSec bound X := ⟨val, hloc, hres, hbnd⟩
  refine ⟨shrinkSec glRaw, ?_, ?_⟩
  · intro Y f hf
    refine (congrArg shrinkSec (rawSec_ext fun y => ?_)).trans (shrink_unshrink (fam f hf))
    exact (congrArg (fun r => r.1 (f y)) (unshrink_shrink glRaw)).trans (hval_eq hf y)
  · intro gl' hgl'
    rw [← shrink_unshrink gl']
    refine congrArg shrinkSec (rawSec_ext fun x => ?_)
    obtain ⟨Y, f, hf, y, rfl⟩ := hsurj' x
    have h := congrArg (fun s => (unshrinkSec s).1 y) (hgl' f hf)
    have hm := congrArg (fun r => r.1 y) (unshrink_map f gl')
    exact hm.symm.trans (h.trans (hval_eq hf y).symm)

private noncomputable def resCardSheaf (bound : Option Cardinal.{u}) :
    Sheaf Scheme.fppfTopology.{u} (Type u) :=
  ⟨resCardPresheaf bound, resCardPresheaf_isSheaf bound⟩

/-- Inclusion of the `μ`-truncated subsheaf into the untruncated sheaf. -/
private noncomputable def inclSheaf (μ : Cardinal.{u}) :
    resCardSheaf (some μ) ⟶ resCardSheaf none where
  hom :=
    { app := fun X => TypeCat.ofHom fun x =>
        let r : RawSec (some μ) X.unop := unshrinkSec x
        shrinkSec (bound := none) ⟨r.1, r.2.1, r.2.2.1, fun _ h => by cases h⟩
      naturality := fun _ _ g => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        refine congrArg shrinkSec (rawSec_ext fun y => ?_)
        have h₁ := congrArg (fun r => r.1 y) (unshrink_map g.unop x)
        let r₀ : RawSec none _ :=
          ⟨(unshrinkSec x).1, (unshrinkSec x).2.1, (unshrinkSec x).2.2.1, fun _ h => by cases h⟩
        have h₂ : (unshrinkSec (shrinkSec r₀)).1 (g.unop y) = (unshrinkSec x).1 (g.unop y) :=
          congrArg (fun r : RawSec none _ => r.1 (g.unop y)) (unshrink_shrink r₀)
        exact h₁.trans h₂.symm }

private lemma unshrink_inclSheaf (μ : Cardinal.{u}) {X : Scheme.{u}}
    (s : Shrink.{u} (RawSec (some μ) X)) (x : X) :
    (unshrinkSec ((inclSheaf μ).hom.app (op X) s)).1 x = (unshrinkSec s).1 x :=
  congrArg (fun r : RawSec none X => r.1 x) (unshrink_shrink _)

private lemma inclSheaf_injective (μ : Cardinal.{u}) (X : Scheme.{u}) :
    Function.Injective ((inclSheaf μ).hom.app (op X)) := by
  intro a b hab
  rw [← shrink_unshrink a, ← shrink_unshrink b]
  refine congrArg shrinkSec (rawSec_ext fun x => ?_)
  rw [← unshrink_inclSheaf μ a x, ← unshrink_inclSheaf μ b x, hab]

/-- For every `κ : Cardinal.{u}`, there exists a nonempty scheme `T : Scheme.{u}` whose residue
fields have cardinality at least `κ`. -/
private lemma exists_scheme_with_large_residueField (κ : Cardinal.{u}) :
    ∃ (T : Scheme.{u}) (_ : T), ∀ t : T, κ ≤ resBound T t := by
  let F₀ : Type u := ULift.{u} ℚ
  let P : Type u := MvPolynomial κ.out F₀
  let K : Type u := FractionRing P
  have hinjP : Function.Injective (fun i : κ.out => (MvPolynomial.X i : P)) :=
    MvPolynomial.X_injective
  have hinjK : Function.Injective (algebraMap P K) := IsFractionRing.injective P K
  have hcardK : κ ≤ Cardinal.mk K := by
    calc κ = Cardinal.mk κ.out := (Cardinal.mk_out κ).symm
      _ ≤ Cardinal.mk K := Cardinal.mk_le_of_injective (hinjK.comp hinjP)
  let T : Scheme.{u} := Spec (CommRingCat.of K)
  have hne : Nonempty T := PrimeSpectrum.instNonemptyOfNontrivial
  refine ⟨T, Classical.choice hne, fun t => ?_⟩
  let ψ : K →+* T.residueField t :=
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ T.evaluation ⊤ t trivial).hom
  exact le_trans hcardK (le_trans (Cardinal.mk_le_of_injective ψ.injective) (le_max_right _ _))

/-- `resCardSheaf none` is not a small sheaf on `Scheme.fppfTopology.{u}`. -/
theorem not_isSmallSheaf_resCardSheaf :
    ¬ OMA.S_mo_362232.IsSmallSheaf Scheme.fppfTopology.{u} (resCardSheaf none) := by
  rintro ⟨J, hJ, D, hrep, c, ⟨hc⟩, ⟨hiso⟩⟩
  let _ : SmallCategory J := hJ
  choose X hX using hrep
  let e : ∀ j : J, Scheme.fppfTopology.{u}.yoneda.obj (X j) ≅ D.obj j :=
    fun j => (Classical.choice (hX j)).symm
  let leg : ∀ j : J, D.obj j ⟶ resCardSheaf none := fun j => c.ι.app j ≫ hiso.hom
  let sec : ∀ j : J, RawSec none (X j) := fun j =>
    unshrinkSec (((e j).hom ≫ leg j).hom.app (op (X j)) (𝟙 (X j)))
  have hbdd_j : ∀ j : J, BddAbove (Set.range (sec j).1) := fun _ => Cardinal.bddAbove_of_small
  let μj : J → Cardinal.{u} := fun j => ⨆ x : X j, (sec j).1 x
  have hbdd : BddAbove (Set.range μj) := Cardinal.bddAbove_of_small
  let μ : Cardinal.{u} := ⨆ j : J, μj j
  have hsec_le : ∀ (j : J) (x : X j), (sec j).1 x ≤ μ := fun j x =>
    le_trans (le_ciSup (hbdd_j j) x) (le_ciSup hbdd j)
  have hleg_le : ∀ (j : J) (Y : Scheme.{u}) (d : (D.obj j).obj.obj (op Y)) (y : Y),
      (unshrinkSec ((leg j).hom.app (op Y) d)).1 y ≤ μ := by
    intro j Y d y
    let g : Y ⟶ X j := (e j).inv.hom.app (op Y) d
    have hg : (e j).hom.hom.app (op Y) g = d :=
      congrArg (fun η => η.hom.app (op Y) d) (e j).inv_hom_id
    have hnat := ConcreteCategory.congr_hom (((e j).hom ≫ leg j).hom.naturality g.op) (𝟙 (X j))
    have hgid : (Scheme.fppfTopology.{u}.yoneda.obj (X j)).obj.map g.op (𝟙 (X j)) = g :=
      Category.comp_id g
    have heq1 : (leg j).hom.app (op Y) d = ((e j).hom ≫ leg j).hom.app (op Y) g := by
      rw [← hg]; rfl
    have heq2 : ((e j).hom ≫ leg j).hom.app (op Y) g = (resCardPresheaf none).map g.op
        (((e j).hom ≫ leg j).hom.app (op (X j)) (𝟙 (X j))) := by
      rw [← hgid]; exact hnat
    have heq : (leg j).hom.app (op Y) d = (resCardPresheaf none).map g.op
        (((e j).hom ≫ leg j).hom.app (op (X j)) (𝟙 (X j))) := heq1.trans heq2
    have hv : (unshrinkSec ((leg j).hom.app (op Y) d)).1 y = (sec j).1 (g y) :=
      (congrArg (fun s => (unshrinkSec s).1 y) heq).trans
        (congrArg (fun r : RawSec none Y => r.1 y) (unshrink_map g _))
    exact hv.symm ▸ hsec_le j (g y)
  let liftLeg : ∀ j : J, D.obj j ⟶ resCardSheaf (some μ) := fun j =>
    { hom :=
        { app := fun Y => TypeCat.ofHom fun d =>
            let r : RawSec none Y.unop := unshrinkSec ((leg j).hom.app Y d)
            shrinkSec (bound := some μ) ⟨r.1, r.2.1, r.2.2.1, fun μ' hμ' y => by
              cases Option.some.inj hμ'
              exact hleg_le j Y.unop d y⟩
          naturality := fun Y₁ Y₂ f => by
            have hcomp : ∀ (Z : Scheme.{u}) (z : (D.obj j).obj.obj (op Z)),
                (inclSheaf μ).hom.app (op Z)
                  (shrinkSec (bound := some μ) ⟨(unshrinkSec ((leg j).hom.app (op Z) z)).1,
                    (unshrinkSec ((leg j).hom.app (op Z) z)).2.1,
                    (unshrinkSec ((leg j).hom.app (op Z) z)).2.2.1,
                    fun μ' hμ' y => by cases Option.some.inj hμ'; exact hleg_le j Z z y⟩) =
                  (leg j).hom.app (op Z) z := fun Z z => by
              refine (congrArg shrinkSec (rawSec_ext fun y => ?_)).trans
                (shrink_unshrink ((leg j).hom.app (op Z) z))
              exact congrArg (fun r : RawSec (some μ) Z => r.1 y) (unshrink_shrink _)
            ext d
            apply inclSheaf_injective μ Y₂.unop
            have hnat := ConcreteCategory.congr_hom ((inclSheaf μ).hom.naturality f)
              (shrinkSec (bound := some μ) ⟨(unshrinkSec ((leg j).hom.app Y₁ d)).1,
                (unshrinkSec ((leg j).hom.app Y₁ d)).2.1,
                (unshrinkSec ((leg j).hom.app Y₁ d)).2.2.1,
                fun μ' hμ' y => by cases Option.some.inj hμ'; exact hleg_le j Y₁.unop d y⟩)
            have hl := ConcreteCategory.congr_hom ((leg j).hom.naturality f) d
            exact (hcomp Y₂.unop ((D.obj j).obj.map f d)).trans
              (hl.trans ((congrArg ((resCardPresheaf none).map f) (hcomp Y₁.unop d)).symm.trans
                hnat.symm)) } }
  have hlift_comp : ∀ j : J, liftLeg j ≫ inclSheaf μ = leg j := fun j => by
    refine Sheaf.hom_ext (NatTrans.ext (funext fun Y =>
      ConcreteCategory.hom_ext _ _ fun d => ?_))
    change shrinkSec _ = (leg j).hom.app Y d
    refine (congrArg shrinkSec (rawSec_ext fun y => ?_)).trans (shrink_unshrink _)
    exact congrArg (fun r : RawSec (some μ) Y.unop => r.1 y) (unshrink_shrink _)
  let c' : Limits.Cocone D :=
    { pt := resCardSheaf (some μ)
      ι :=
        { app := liftLeg
          naturality := fun j₁ j₂ α => by
            ext Y d
            apply inclSheaf_injective μ Y.unop
            change ((D.map α ≫ liftLeg j₂ ≫ inclSheaf μ).hom.app Y) d =
              ((liftLeg j₁ ≫ inclSheaf μ).hom.app Y) d
            rw [hlift_comp j₂, hlift_comp j₁]
            exact congrArg (fun η => (η ≫ hiso.hom).hom.app Y d) (c.w α) } }
  let desc : resCardSheaf none ⟶ resCardSheaf (some μ) := hiso.inv ≫ hc.desc c'
  have hretr : desc ≫ inclSheaf μ = 𝟙 (resCardSheaf none) := by
    rw [← cancel_epi hiso.hom]
    refine hc.hom_ext fun j => ?_
    calc c.ι.app j ≫ hiso.hom ≫ desc ≫ inclSheaf μ
        = c.ι.app j ≫ hc.desc c' ≫ inclSheaf μ := by
            simp only [desc, Category.assoc, Iso.hom_inv_id_assoc]
      _ = liftLeg j ≫ inclSheaf μ := hc.fac_assoc c' j (inclSheaf μ)
      _ = leg j := hlift_comp j
      _ = c.ι.app j ≫ hiso.hom ≫ 𝟙 (resCardSheaf none) := by simp [leg]
  let κ : Cardinal.{u} := Order.succ μ
  obtain ⟨T, t₀, ht⟩ := exists_scheme_with_large_residueField κ
  let bad : (resCardPresheaf none).obj (op T) := shrinkSec
    ⟨fun _ => κ, fun _ => ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ _ => rfl⟩,
      ht, fun _ h => by cases h⟩
  let pre : (resCardPresheaf (some μ)).obj (op T) := desc.hom.app (op T) bad
  have hpre : (inclSheaf μ).hom.app (op T) pre = bad :=
    congrArg (fun η => η.hom.app (op T) bad) hretr
  have hval : (unshrinkSec pre).1 t₀ = κ := by
    have h := congrArg (fun s => (unshrinkSec s).1 t₀) hpre
    have hi : (unshrinkSec ((inclSheaf μ).hom.app (op T) pre)).1 t₀ = (unshrinkSec pre).1 t₀ :=
      unshrink_inclSheaf μ pre t₀
    have hbad : (unshrinkSec bad).1 t₀ = κ :=
      congrArg (fun r : RawSec none T => r.1 t₀) (unshrink_shrink _)
    exact hi.symm.trans (h.trans hbad)
  have hle : (unshrinkSec pre).1 t₀ ≤ μ := (unshrinkSec pre).2.2.2 μ rfl t₀
  rw [hval] at hle
  exact not_lt_of_ge hle (Order.lt_succ μ)

end MO362232

/-- Not all fppf sheaves of sets on the big fppf site of schemes are small colimits of
representable sheaves. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362232.main) := fun h =>
  MO362232.not_isSmallSheaf_resCardSheaf (h _)
