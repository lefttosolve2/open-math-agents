import OMAStatements.S_mo_206609

/-!
# Disproof of MO 206609

We construct a globally free (hence locally free of constant finite rank `2`)
sheaf of commutative associative unital `𝒪_X`-algebras `𝒜 = 𝒪_X[x] / (x^2 - t)`
on the affine line `X = 𝔸¹_ℂ = Spec ℂ[t]`. Any Zariski open neighborhood `U` of
the origin `t = 0` contains a nonzero square `t = c^2` (`c ≠ 0`). If `𝒜(U)` were
`Γ(X, U)`-algebra isomorphic to `Γ(X, U) ⊗_ℂ F` for some `ℂ`-algebra `F`, base
change along evaluation at `t = 0` and `t = c^2` would yield ring isomorphisms
`ℂ[x] / (x^2) ≃+* F ≃+* ℂ[x] / (x^2 - c^2)`, contradicting that `ℂ[x] / (x^2)`
has a nonzero square-zero element whereas `ℂ[x] / (x^2 - c^2)` is reduced.
-/

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

namespace OMA.P_mo_206609

open OMA.S_mo_206609

/-- The quadratic extension algebra `S[x] / (x^2 - c)` represented as pairs `S × S`. -/
structure QuadAlg (S : Type) (c : S) where
  fst : S
  snd : S

namespace QuadAlg

theorem ext_iff {S : Type} {c : S} {x y : QuadAlg S c} :
    x = y ↔ x.fst = y.fst ∧ x.snd = y.snd := by
  cases x; cases y; simp

theorem mk_eq {S : Type} {c : S} {x y : QuadAlg S c}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  ext_iff.mpr ⟨h1, h2⟩

variable {S : Type} [CommRing S] {c : S}

instance instZero : Zero (QuadAlg S c) := ⟨⟨0, 0⟩⟩
instance instOne : One (QuadAlg S c) := ⟨⟨1, 0⟩⟩
instance instAdd : Add (QuadAlg S c) := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance instNeg : Neg (QuadAlg S c) := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
instance instSub : Sub (QuadAlg S c) := ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance instMul : Mul (QuadAlg S c) :=
  ⟨fun x y => ⟨x.fst * y.fst + c * x.snd * y.snd, x.fst * y.snd + x.snd * y.fst⟩⟩

@[simp] lemma zero_fst : (0 : QuadAlg S c).fst = 0 := rfl
@[simp] lemma zero_snd : (0 : QuadAlg S c).snd = 0 := rfl
@[simp] lemma one_fst : (1 : QuadAlg S c).fst = 1 := rfl
@[simp] lemma one_snd : (1 : QuadAlg S c).snd = 0 := rfl
@[simp] lemma add_fst (x y : QuadAlg S c) : (x + y).fst = x.fst + y.fst := rfl
@[simp] lemma add_snd (x y : QuadAlg S c) : (x + y).snd = x.snd + y.snd := rfl
@[simp] lemma neg_fst (x : QuadAlg S c) : (-x).fst = -x.fst := rfl
@[simp] lemma neg_snd (x : QuadAlg S c) : (-x).snd = -x.snd := rfl
@[simp] lemma sub_fst (x y : QuadAlg S c) : (x - y).fst = x.fst - y.fst := rfl
@[simp] lemma sub_snd (x y : QuadAlg S c) : (x - y).snd = x.snd - y.snd := rfl
@[simp] lemma mul_fst (x y : QuadAlg S c) :
    (x * y).fst = x.fst * y.fst + c * x.snd * y.snd := rfl
@[simp] lemma mul_snd (x y : QuadAlg S c) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst := rfl

instance instRing : Ring (QuadAlg S c) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := mk_eq (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := mk_eq (zero_add _) (zero_add _)
  add_zero x := mk_eq (add_zero _) (add_zero _)
  add_comm x y := mk_eq (add_comm _ _) (add_comm _ _)
  neg_add_cancel x := mk_eq (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg x y := mk_eq (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  mul_assoc x y z := mk_eq (by simp; ring) (by simp; ring)
  one_mul x := mk_eq (by simp) (by simp)
  mul_one x := mk_eq (by simp) (by simp)
  left_distrib x y z := mk_eq (by simp; ring) (by simp; ring)
  right_distrib x y z := mk_eq (by simp; ring) (by simp; ring)
  zero_mul x := mk_eq (by simp) (by simp)
  mul_zero x := mk_eq (by simp) (by simp)

/-- The canonical ring homomorphism `S →+* QuadAlg S c`. -/
def ofBase (S : Type) [CommRing S] (c : S) : S →+* QuadAlg S c where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' r s := mk_eq (by dsimp; ring) (by dsimp; ring)
  map_zero' := rfl
  map_add' r s := mk_eq rfl (by dsimp; ring)

lemma ofBase_comm (r : S) (a : QuadAlg S c) :
    ofBase S c r * a = a * ofBase S c r :=
  mk_eq (by dsimp [ofBase]; ring) (by dsimp [ofBase]; ring)

/-- Functoriality of `QuadAlg` along ring homomorphisms. -/
def map {T : Type} [CommRing T] {d : T} (f : S →+* T) (hf : f c = d) :
    QuadAlg S c →+* QuadAlg T d where
  toFun x := ⟨f x.fst, f x.snd⟩
  map_one' := mk_eq f.map_one f.map_zero
  map_mul' x y := mk_eq
    (by dsimp; rw [f.map_add, f.map_mul, f.map_mul, f.map_mul, hf])
    (by dsimp; rw [f.map_add, f.map_mul, f.map_mul])
  map_zero' := mk_eq f.map_zero f.map_zero
  map_add' x y := mk_eq (f.map_add _ _) (f.map_add _ _)

end QuadAlg

/-- Affine line `𝔸¹_ℂ = Spec ℂ[X]`. -/
noncomputable abbrev R : CommRingCat.{0} := CommRingCat.of (Polynomial ℂ)

noncomputable abbrev X : Scheme.{0} := Spec R

/-- Structure homomorphism `ℂ →+* Γ(𝔸¹_ℂ, ⊤)`. -/
noncomputable def strC : ℂ →+* Γ(X, ⊤) :=
  (Scheme.ΓSpecIso R).inv.hom.comp Polynomial.C

/-- Global coordinate `t ∈ Γ(𝔸¹_ℂ, ⊤)`. -/
noncomputable def tGlobal : Γ(X, ⊤) :=
  (Scheme.ΓSpecIso R).inv.hom Polynomial.X

/-- Restriction of the coordinate `t` to an open set `U`. -/
noncomputable def tSec (U : X.Opens) : Γ(X, U) :=
  (X.presheaf.map U.leTop.op).hom tGlobal

lemma tSec_map {U V : X.Opens} (i : V ⟶ U) :
    (X.presheaf.map i.op).hom (tSec U) = tSec V := by
  dsimp [tSec]
  change (X.presheaf.map U.leTop.op ≫ X.presheaf.map i.op).hom tGlobal = _
  rw [← X.presheaf.map_comp]
  rfl

/-- The presheaf of rings `U ↦ Γ(X, U)[x] / (x^2 - t_U)`. -/
noncomputable def quadPresheaf : TopCat.Presheaf RingCat.{0} X where
  obj U := RingCat.of (QuadAlg Γ(X, U.unop) (tSec U.unop))
  map i := RingCat.ofHom (QuadAlg.map (X.presheaf.map i).hom (tSec_map i.unop))
  map_id U := by
    ext x
    apply QuadAlg.mk_eq
    · change (X.presheaf.map (𝟙 U)).hom x.fst = x.fst
      rw [X.presheaf.map_id]; rfl
    · change (X.presheaf.map (𝟙 U)).hom x.snd = x.snd
      rw [X.presheaf.map_id]; rfl
  map_comp f g := by
    ext x
    apply QuadAlg.mk_eq
    · change (X.presheaf.map (f ≫ g)).hom x.fst =
        (X.presheaf.map g).hom ((X.presheaf.map f).hom x.fst)
      rw [X.presheaf.map_comp]; rfl
    · change (X.presheaf.map (f ≫ g)).hom x.snd =
        (X.presheaf.map g).hom ((X.presheaf.map f).hom x.snd)
      rw [X.presheaf.map_comp]; rfl

lemma quadPresheaf_isSheaf : quadPresheaf.IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget RingCat)]
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  have hX : TopCat.Presheaf.IsSheafUniqueGluing (X.presheaf ⋙ forget CommRingCat) :=
    (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mp
      ((TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget CommRingCat) _).mp X.sheaf.property)
  intro ι U sf hsf
  have hfst : TopCat.Presheaf.IsCompatible (X.presheaf ⋙ forget CommRingCat) U
      (fun i => (sf i).fst) := fun i j => congrArg QuadAlg.fst (hsf i j)
  have hsnd : TopCat.Presheaf.IsCompatible (X.presheaf ⋙ forget CommRingCat) U
      (fun i => (sf i).snd) := fun i j => congrArg QuadAlg.snd (hsf i j)
  obtain ⟨g1, hg1, hu1⟩ := hX U (fun i => (sf i).fst) hfst
  obtain ⟨g2, hg2, hu2⟩ := hX U (fun i => (sf i).snd) hsnd
  refine ⟨⟨g1, g2⟩, fun i => QuadAlg.mk_eq (hg1 i) (hg2 i), fun y hy => ?_⟩
  exact QuadAlg.mk_eq
    (hu1 y.fst (fun i => congrArg QuadAlg.fst (hy i)))
    (hu2 y.snd (fun i => congrArg QuadAlg.snd (hy i)))

/-- The sheaf of `𝒪_X`-algebras `𝒜 = 𝒪_X[x] / (x^2 - t)` on `𝔸¹_ℂ`. -/
noncomputable def quadSheaf : SheafOfAlgebras X where
  ringSheaf := ⟨quadPresheaf, quadPresheaf_isSheaf⟩
  algebraMap :=
    { hom :=
        { app := fun U => RingCat.ofHom (QuadAlg.ofBase Γ(X, U.unop) (tSec U.unop))
          naturality := fun U V f => by
            ext r
            apply QuadAlg.mk_eq
            · rfl
            · exact ((X.presheaf.map f).hom.map_zero).symm } }
  commutes := fun U r a => QuadAlg.ofBase_comm r a

/-- `quadSheaf` is globally (hence locally) free of constant finite rank `2`. -/
lemma quadSheaf_locallyFree : IsLocallyFreeOfRank quadSheaf 2 := by
  refine ⟨PUnit, fun _ => ⊤, fun _ => ⟨PUnit.unit, trivial⟩, fun _ => ?_⟩
  let φ : ∀ (V : X.Opens), V ≤ ⊤ →
      @LinearEquiv Γ(X, V) Γ(X, V) _ _ (RingHom.id _) (RingHom.id _) _ _
        (quadSheaf.sections V) (Fin 2 → Γ(X, V)) _ _
        (@Algebra.toModule _ _ _ _ (quadSheaf.sectionsAlgebra V)) _ :=
    fun V _ =>
      letI : Algebra Γ(X, V) (quadSheaf.sections V) := quadSheaf.sectionsAlgebra V
      { toFun := fun a => ![a.fst, a.snd]
        invFun := fun f => ⟨f 0, f 1⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun f => by ext j; fin_cases j <;> rfl
        map_add' := fun a b => by ext j; fin_cases j <;> rfl
        map_smul' := fun r a => by
          ext j
          fin_cases j
          · change r * a.fst + tSec V * 0 * a.snd = r * a.fst; ring
          · change r * a.snd + 0 * a.fst = r * a.snd; ring }
  refine ⟨φ, fun V W hVW hW a j => ?_⟩
  fin_cases j <;> rfl

/-- The `ℂ`-point `Spec ℂ ⟶ 𝔸¹_ℂ` corresponding to `a : ℂ`. -/
noncomputable def ptC (a : ℂ) : Spec (CommRingCat.of ℂ) ⟶ X :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))

/-- Evaluation `Γ(X, U) →+* ℂ` at a `ℂ`-point `a` lying in `U`. -/
noncomputable def evAt (U : X.Opens) (a : ℂ) (hp : (ptC a).base default ∈ U) :
    Γ(X, U) →+* ℂ :=
  have htop : ptC a ⁻¹ᵁ U = ⊤ :=
    eq_top_iff.mpr fun x _ => by rwa [Subsingleton.elim x default]
  ((ptC a).app U ≫ (Spec (CommRingCat.of ℂ)).presheaf.map (eqToHom htop.symm).op ≫
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom

lemma evAt_of_poly (U : X.Opens) (a : ℂ) (hp : (ptC a).base default ∈ U)
    (g : Polynomial ℂ) :
    evAt U a hp ((X.presheaf.map U.leTop.op).hom ((Scheme.ΓSpecIso R).inv.hom g)) =
      g.eval a := by
  have htop : ptC a ⁻¹ᵁ U = ⊤ :=
    eq_top_iff.mpr fun x _ => by rwa [Subsingleton.elim x default]
  have hcomp : (Scheme.ΓSpecIso R).inv ≫ X.presheaf.map U.leTop.op ≫
      (ptC a).app U ≫ (Spec (CommRingCat.of ℂ)).presheaf.map (eqToHom htop.symm).op ≫
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom =
      CommRingCat.ofHom (Polynomial.evalRingHom a) := by
    calc (Scheme.ΓSpecIso R).inv ≫ X.presheaf.map U.leTop.op ≫
          (ptC a).app U ≫ (Spec (CommRingCat.of ℂ)).presheaf.map (eqToHom htop.symm).op ≫
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        = (Scheme.ΓSpecIso R).inv ≫
          ((X.presheaf.map U.leTop.op ≫ (ptC a).app U) ≫
            (Spec (CommRingCat.of ℂ)).presheaf.map (eqToHom htop.symm).op) ≫
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom := by
            simp only [Category.assoc]
      _ = (Scheme.ΓSpecIso R).inv ≫ (ptC a).appTop ≫
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom := by
            rw [(ptC a).naturality U.leTop.op, Category.assoc ((ptC a).app ⊤),
              ← Functor.map_comp]
            congr 1
      _ = CommRingCat.ofHom (Polynomial.evalRingHom a) := by
            dsimp [ptC]
            rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc,
              Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun f : R ⟶ CommRingCat.of ℂ => f.hom g) hcomp

lemma evAt_tSec (U : X.Opens) (a : ℂ) (hp : (ptC a).base default ∈ U) :
    evAt U a hp (tSec U) = a := by
  simpa [tSec, tGlobal] using evAt_of_poly U a hp Polynomial.X

lemma evAt_str (U : X.Opens) (a : ℂ) (hp : (ptC a).base default ∈ U) (z : ℂ) :
    evAt U a hp (@algebraMap ℂ Γ(X, U) _ _ (openKAlgebra strC U) z) = z := by
  change evAt U a hp ((X.presheaf.map U.leTop.op).hom
    ((Scheme.ΓSpecIso R).inv.hom (Polynomial.C z))) = z
  rw [evAt_of_poly, Polynomial.eval_C]

/-- Base change of an isomorphism `QuadAlg S t ≃ₐ[S] S ⊗[ℂ] F` along a `ℂ`-algebra
homomorphism `ev : S →+* ℂ` sending `t ↦ a` yields `F ≃+* QuadAlg ℂ a`. -/
noncomputable def fiberRingEquiv {S F : Type} [CommRing S] [Algebra ℂ S]
    [Ring F] [Algebra ℂ F] {t : S} {a : ℂ}
    (ev : S →+* ℂ) (hevC : ∀ z : ℂ, ev (algebraMap ℂ S z) = z) (hevt : ev t = a)
    (Φ : @AlgEquiv S (QuadAlg S t) (TensorProduct ℂ S F) _ _ _
      ((QuadAlg.ofBase S t).toAlgebra' QuadAlg.ofBase_comm) _) :
    F ≃+* QuadAlg ℂ a := by
  letI : Algebra S (QuadAlg S t) := (QuadAlg.ofBase S t).toAlgebra' QuadAlg.ofBase_comm
  let evAlg : S →ₐ[ℂ] ℂ :=
    { toRingHom := ev
      commutes' := hevC }
  let ε : TensorProduct ℂ S F →ₐ[ℂ] F :=
    Algebra.TensorProduct.lift ((Algebra.ofId ℂ F).comp evAlg) (AlgHom.id ℂ F)
      (fun _ _ => Algebra.commutes _ _)
  have hε_tmul : ∀ (s : S) (y : F), ε (s ⊗ₜ[ℂ] y) = algebraMap ℂ F (ev s) * y := by
    intro s y
    exact Algebra.TensorProduct.lift_tmul _ _ _ s y
  have hε_alg : ∀ s : S, ε (algebraMap S (TensorProduct ℂ S F) s) = algebraMap ℂ F (ev s) := by
    intro s
    change ε (s ⊗ₜ[ℂ] (1 : F)) = _
    rw [hε_tmul, mul_one]
  let q : QuadAlg S t →+* QuadAlg ℂ a := QuadAlg.map ev hevt
  let α : F →+* QuadAlg ℂ a :=
    q.comp (Φ.symm.toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := ℂ) (A := S) (B := F)).toRingHom)
  let w : F := ε (Φ ⟨0, 1⟩)
  have hw2 : w * w = algebraMap ℂ F a := by
    have h01 : (⟨0, 1⟩ : QuadAlg S t) * ⟨0, 1⟩ = algebraMap S (QuadAlg S t) t := by
      apply QuadAlg.mk_eq
      · change 0 * 0 + t * 1 * 1 = t; ring
      · change 0 * 1 + 1 * 0 = 0; ring
    calc w * w = ε (Φ (⟨0, 1⟩ * ⟨0, 1⟩)) := by rw [map_mul, map_mul]
      _ = ε (Φ (algebraMap S (QuadAlg S t) t)) := by rw [h01]
      _ = ε (algebraMap S (TensorProduct ℂ S F) t) := by rw [Φ.commutes]
      _ = algebraMap ℂ F (ev t) := hε_alg t
      _ = algebraMap ℂ F a := by rw [hevt]
  let β : QuadAlg ℂ a →+* F :=
    { toFun := fun x => algebraMap ℂ F x.fst + algebraMap ℂ F x.snd * w
      map_one' := by simp
      map_zero' := by simp
      map_add' := fun x y => by
        dsimp
        rw [map_add, map_add, add_mul]
        abel
      map_mul' := fun x y => by
        dsimp
        have hcomm : ∀ z : ℂ, w * algebraMap ℂ F z = algebraMap ℂ F z * w :=
          fun z => (Algebra.commutes z w).symm
        have hmid : algebraMap ℂ F x.snd * w * (algebraMap ℂ F y.snd * w) =
            algebraMap ℂ F x.snd * algebraMap ℂ F y.snd * algebraMap ℂ F a := by
          calc algebraMap ℂ F x.snd * w * (algebraMap ℂ F y.snd * w)
              = algebraMap ℂ F x.snd * (w * algebraMap ℂ F y.snd) * w := by
                  simp only [mul_assoc]
            _ = algebraMap ℂ F x.snd * (algebraMap ℂ F y.snd * w) * w := by
                  rw [hcomm]
            _ = algebraMap ℂ F x.snd * algebraMap ℂ F y.snd * (w * w) := by
                  simp only [mul_assoc]
            _ = algebraMap ℂ F x.snd * algebraMap ℂ F y.snd * algebraMap ℂ F a := by
                  rw [hw2]
        have h1 : algebraMap ℂ F a * algebraMap ℂ F x.snd * algebraMap ℂ F y.snd =
            algebraMap ℂ F x.snd * algebraMap ℂ F y.snd * algebraMap ℂ F a := by
          rw [mul_assoc, ← Algebra.commutes a, ← mul_assoc]
        calc algebraMap ℂ F (x.fst * y.fst + a * x.snd * y.snd) +
              algebraMap ℂ F (x.fst * y.snd + x.snd * y.fst) * w
            = algebraMap ℂ F x.fst * algebraMap ℂ F y.fst +
              algebraMap ℂ F x.snd * algebraMap ℂ F y.snd * algebraMap ℂ F a +
              (algebraMap ℂ F x.fst * algebraMap ℂ F y.snd * w +
              algebraMap ℂ F x.snd * algebraMap ℂ F y.fst * w) := by
                simp only [map_add, map_mul, add_mul]
                rw [h1]
          _ = algebraMap ℂ F x.fst * algebraMap ℂ F y.fst +
              algebraMap ℂ F x.fst * (algebraMap ℂ F y.snd * w) +
              (algebraMap ℂ F x.snd * w * algebraMap ℂ F y.fst +
              algebraMap ℂ F x.snd * w * (algebraMap ℂ F y.snd * w)) := by
                rw [hmid, mul_assoc (algebraMap ℂ F x.snd) w (algebraMap ℂ F y.fst),
                  hcomm y.fst, ← mul_assoc (algebraMap ℂ F x.snd),
                  mul_assoc (algebraMap ℂ F x.fst)]
                abel
          _ = (algebraMap ℂ F x.fst + algebraMap ℂ F x.snd * w) *
              (algebraMap ℂ F y.fst + algebraMap ℂ F y.snd * w) := by
                simp only [mul_add, add_mul]; abel }
  have hαC : ∀ z : ℂ, α (algebraMap ℂ F z) = ⟨z, 0⟩ := by
    intro z
    have hinc : (1 : S) ⊗ₜ[ℂ] algebraMap ℂ F z =
        algebraMap S (TensorProduct ℂ S F) (algebraMap ℂ S z) := by
      change (1 : S) ⊗ₜ[ℂ] algebraMap ℂ F z = algebraMap ℂ S z ⊗ₜ[ℂ] (1 : F)
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
    change q (Φ.symm ((1 : S) ⊗ₜ[ℂ] algebraMap ℂ F z)) = ⟨z, 0⟩
    rw [hinc, Φ.symm.commutes]
    exact QuadAlg.mk_eq (hevC z) ev.map_zero
  have hq_eps : ∀ z : TensorProduct ℂ S F, q (Φ.symm z) = α (ε z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul s y =>
      have hsmul : s ⊗ₜ[ℂ] y = algebraMap S (TensorProduct ℂ S F) s * (1 ⊗ₜ[ℂ] y) := by
        change s ⊗ₜ[ℂ] y = (s ⊗ₜ[ℂ] (1 : F)) * (1 ⊗ₜ[ℂ] y)
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [hsmul, map_mul, Φ.symm.commutes, map_mul, map_mul, map_mul, hε_alg, hαC]
      have h1 : q (algebraMap S (QuadAlg S t) s) = ⟨ev s, 0⟩ :=
        QuadAlg.mk_eq rfl ev.map_zero
      have h2 : ε (1 ⊗ₜ[ℂ] y) = y := by
        rw [hε_tmul, map_one, map_one, one_mul]
      rw [h1, h2]
      rfl
    | add z1 z2 ih1 ih2 => simp [ih1, ih2]
  have hαw : α w = ⟨0, 1⟩ := by
    calc α w = α (ε (Φ ⟨0, 1⟩)) := rfl
      _ = q (Φ.symm (Φ ⟨0, 1⟩)) := (hq_eps _).symm
      _ = q ⟨0, 1⟩ := by rw [Φ.symm_apply_apply]
      _ = ⟨0, 1⟩ := QuadAlg.mk_eq ev.map_zero ev.map_one
  refine
    { toFun := α
      invFun := β
      map_mul' := α.map_mul
      map_add' := α.map_add
      left_inv := fun y => by
        dsimp [β]
        set u := Φ.symm (1 ⊗ₜ[ℂ] y)
        have hdecomp : u = algebraMap S (QuadAlg S t) u.fst +
            algebraMap S (QuadAlg S t) u.snd * ⟨0, 1⟩ := by
          apply QuadAlg.mk_eq
          · change u.fst = u.fst + (u.snd * 0 + t * 0 * 1); ring
          · change u.snd = 0 + (u.snd * 1 + 0 * 0); ring
        have hΦu : Φ u = 1 ⊗ₜ[ℂ] y := Φ.apply_symm_apply _
        have hε : ε (1 ⊗ₜ[ℂ] y) = y := by rw [hε_tmul, map_one, map_one, one_mul]
        calc algebraMap ℂ F (α y).fst + algebraMap ℂ F (α y).snd * w
            = algebraMap ℂ F (ev u.fst) + algebraMap ℂ F (ev u.snd) * ε (Φ ⟨0, 1⟩) := rfl
          _ = ε (algebraMap S (TensorProduct ℂ S F) u.fst) +
              ε (algebraMap S (TensorProduct ℂ S F) u.snd) * ε (Φ ⟨0, 1⟩) := by
                rw [hε_alg, hε_alg]
          _ = ε (Φ (algebraMap S (QuadAlg S t) u.fst +
                algebraMap S (QuadAlg S t) u.snd * ⟨0, 1⟩)) := by
                rw [map_add, map_mul, Φ.commutes, Φ.commutes, map_add, map_mul]
          _ = ε (Φ u) := by rw [← hdecomp]
          _ = y := by rw [hΦu, hε]
      right_inv := fun x => by
        apply QuadAlg.mk_eq
        · dsimp [β]
          rw [map_add, map_mul, hαC, hαC, hαw]
          change x.fst + (x.snd * 0 + a * 0 * 1) = x.fst
          ring
        · dsimp [β]
          rw [map_add, map_mul, hαC, hαC, hαw]
          change 0 + (x.snd * 1 + 0 * 0) = x.snd
          ring }

/-- `QuadAlg ℂ 0` (dual numbers) is not ring-isomorphic to `QuadAlg ℂ (c^2)` for `c ≠ 0`. -/
lemma not_ringEquiv_quadAlg_zero_sq {c : ℂ} (hc : c ≠ 0) :
    IsEmpty (QuadAlg ℂ 0 ≃+* QuadAlg ℂ (c ^ 2)) := by
  refine ⟨fun e => ?_⟩
  let x := e ⟨0, 1⟩
  have hx0 : x ≠ 0 := by
    intro h
    have h1 : (⟨0, 1⟩ : QuadAlg ℂ 0) = 0 := e.injective (h.trans e.map_zero.symm)
    have h2 : (1 : ℂ) = 0 := congrArg QuadAlg.snd h1
    exact one_ne_zero h2
  have hx2 : x * x = 0 := by
    have h0 : (⟨0, 1⟩ : QuadAlg ℂ 0) * ⟨0, 1⟩ = 0 :=
      QuadAlg.mk_eq (by dsimp; ring) (by dsimp; ring)
    calc x * x = e (⟨0, 1⟩ * ⟨0, 1⟩) := (e.map_mul _ _).symm
      _ = e 0 := by rw [h0]
      _ = 0 := e.map_zero
  have hf1 : x.fst * x.fst + c ^ 2 * x.snd * x.snd = 0 := congrArg QuadAlg.fst hx2
  have hf2 : x.fst * x.snd + x.snd * x.fst = 0 := congrArg QuadAlg.snd hx2
  have h2uv : (2 : ℂ) * (x.fst * x.snd) = 0 := by linear_combination hf2
  have huv : x.fst * x.snd = 0 := (mul_eq_zero.mp h2uv).resolve_left (by norm_num)
  rcases mul_eq_zero.mp huv with h1 | h2
  · rw [h1] at hf1
    have hsq : c ^ 2 * (x.snd * x.snd) = 0 := by linear_combination hf1
    have hs2 : x.snd * x.snd = 0 := (mul_eq_zero.mp hsq).resolve_left (pow_ne_zero 2 hc)
    have hs : x.snd = 0 := mul_self_eq_zero.mp hs2
    exact hx0 (QuadAlg.mk_eq h1 hs)
  · rw [h2] at hf1
    have hf : x.fst * x.fst = 0 := by linear_combination hf1
    exact hx0 (QuadAlg.mk_eq (mul_self_eq_zero.mp hf) h2)

/-- Any open neighborhood of `0` in `𝔸¹_ℂ` contains a point `c^2` with `c ≠ 0`. -/
lemma exists_nonzero_sq_mem {U : X.Opens} (h0 : (ptC 0).base default ∈ U) :
    ∃ c : ℂ, c ≠ 0 ∧ (ptC (c ^ 2)).base default ∈ U := by
  obtain ⟨W, ⟨_, ⟨f, rfl⟩, rfl⟩, h0f, hfU⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open h0 U.isOpen
  have hmem_basic : ∀ (a : ℂ) (p : Polynomial ℂ),
      (ptC a).base default ∈ PrimeSpectrum.basicOpen p ↔ p.eval a ≠ 0 := by
    intro a p
    change p ∉ Ideal.comap (Polynomial.evalRingHom a)
      (default : Spec (CommRingCat.of ℂ)).asIdeal ↔ _
    rw [Scheme.default_asIdeal]
    simp [Ideal.mem_comap]
  have hf0 : f.eval 0 ≠ 0 := (hmem_basic 0 f).mp h0f
  have hfne : f ≠ 0 := by
    intro h
    rw [h, Polynomial.eval_zero] at hf0
    exact hf0 rfl
  let g : ℕ → ℂ := fun n => ((n + 1 : ℕ) : ℂ) ^ 2
  have hg_inj : Function.Injective g := by
    intro m n hmn
    have hmn' : (((m + 1) ^ 2 : ℕ) : ℂ) = (((n + 1) ^ 2 : ℕ) : ℂ) := by
      simpa [g] using hmn
    have hnat : (m + 1) ^ 2 = (n + 1) ^ 2 := Nat.cast_injective hmn'
    nlinarith
  have hfin : (Set.range g ∩ {z : ℂ | f.eval z = 0}).Finite :=
    (f.roots.toFinset.finite_toSet).subset (fun z hz => by
      simp [Polynomial.mem_roots hfne, Polynomial.IsRoot.def]
      exact hz.2)
  have hinf : (Set.range g).Infinite := Set.infinite_range_of_injective hg_inj
  obtain ⟨z, ⟨n, rfl⟩, hz⟩ := (hinf.sdiff hfin).nonempty
  have hfn : f.eval (((n + 1 : ℕ) : ℂ) ^ 2) ≠ 0 := by
    intro hev
    exact hz ⟨⟨n, rfl⟩, hev⟩
  refine ⟨((n + 1 : ℕ) : ℂ), Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n), hfU ?_⟩
  exact (hmem_basic (((n + 1 : ℕ) : ℂ) ^ 2) f).mpr hfn

/-- Main disproof of MO 206609. -/
theorem disproof_aux :
    ¬ (∀ (k : Type) [Field k] (X : Scheme.{0}) (str : k →+* Γ(X, ⊤))
        (𝒜 : SheafOfAlgebras X) (n : ℕ),
        IsLocallyFreeOfRank 𝒜 n →
        IsLocallyTrivialAlgebraBundle str 𝒜) := by
  intro H
  obtain ⟨ι, U, hcov, htriv⟩ := H ℂ X strC quadSheaf 2 quadSheaf_locallyFree
  obtain ⟨i, h0⟩ := hcov ((ptC 0).base default)
  obtain ⟨c, hc, hcU⟩ := exists_nonzero_sq_mem h0
  obtain ⟨F, _, _, ⟨Φ⟩⟩ := htriv i
  let _ : Algebra ℂ Γ(X, U i) := openKAlgebra strC (U i)
  have e0 : F ≃+* QuadAlg ℂ 0 :=
    fiberRingEquiv (evAt (U i) 0 h0) (evAt_str (U i) 0 h0) (evAt_tSec (U i) 0 h0) Φ
  have e1 : F ≃+* QuadAlg ℂ (c ^ 2) :=
    fiberRingEquiv (evAt (U i) (c ^ 2) hcU) (evAt_str (U i) (c ^ 2) hcU)
      (evAt_tSec (U i) (c ^ 2) hcU) Φ
  exact (not_ringEquiv_quadAlg_zero_sq hc).false (e0.symm.trans e1)

end OMA.P_mo_206609

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_206609.main) :=
  OMA.P_mo_206609.disproof_aux
