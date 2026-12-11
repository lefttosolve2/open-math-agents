import Mathlib

/-!
# Endomorphism sheaves of vector bundles

Source: https://mathoverflow.net/questions/299682
-/

open Polynomial LaurentPolynomial

namespace OMA.S_mo_299682

/-- Inclusion `ℂ[X] →+* ℂ[T; T⁻¹]` sending `X ↦ T` (chart `U₀ → U_{0∞}` of `ℙ¹`). -/
noncomputable def toLaurentHom : Polynomial ℂ →+* LaurentPolynomial ℂ :=
  Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T 1)

/-- Inclusion `ℂ[S] →+* ℂ[T; T⁻¹]` sending `S ↦ T⁻¹` (chart `U_∞ → U_{0∞}` of `ℙ¹`). -/
noncomputable def invLaurentHom : Polynomial ℂ →+* LaurentPolynomial ℂ :=
  Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-1))

/-- Lift a ring homomorphism `i : R →+* S` and element `x : S` with `x ^ 2 = i p`
to `AdjoinRoot (X ^ 2 - C p) →+* S`. -/
noncomputable def quadLift {R S : Type*} [CommRing R] [CommRing S] {p : R}
    (i : R →+* S) (x : S) (hx : x ^ 2 = i p) :
    AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C p) →+* S :=
  AdjoinRoot.lift i x
    ((Polynomial.eval₂_sub i).trans
      ((congrArg₂ (· - ·) ((Polynomial.eval₂_X_pow i x).trans hx) (Polynomial.eval₂_C i x)).trans
        (sub_self (i p))))

/-- The canonical quadratic involution on `R[y] / (y² - p)` sending `y ↦ -y`. -/
noncomputable def quadInvolution {R : Type*} [CommRing R] (p : R) :
    AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C p) →+*
      AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C p) :=
  quadLift (AdjoinRoot.of _) (-AdjoinRoot.root _)
    ((neg_sq _).trans
      (sub_eq_zero.mp
        ((congrArg₂ (· - ·)
          (Polynomial.eval₂_X_pow (AdjoinRoot.of _) (AdjoinRoot.root _)).symm
          (Polynomial.eval₂_C (AdjoinRoot.of _) (AdjoinRoot.root _)).symm).trans
          ((Polynomial.eval₂_sub (AdjoinRoot.of _)).symm.trans
            (AdjoinRoot.eval₂_root _)))))

/-- A smooth projective hyperelliptic curve `X` of genus `g ≥ 2` over `ℂ`, presented via its
standard two-chart affine cover `U₀ = Spec ℂ[x, y]/(y² - P(x))` and
`U_∞ = Spec ℂ[s, v]/(v² - Q(s))` over `ℙ¹ = Spec ℂ[x] ∪ Spec ℂ[s]`, glued along
`U_{0∞} = Spec ℂ[x, x⁻¹, y]/(y² - P(x))` via `s = x⁻¹` and `v = x^{-(g+1)} y`, where `P` is monic
squarefree of degree `2g + 2` with `P(0) ≠ 0` so all `2g + 2` Weierstrass points lie in
`U₀ ∩ U_∞`. -/
structure HyperellipticCurve where
  genus : ℕ
  genus_ge_two : 2 ≤ genus
  poly : Polynomial ℂ
  poly_monic : poly.Monic
  poly_natDegree : poly.natDegree = 2 * genus + 2
  poly_squarefree : Squarefree poly
  poly_eval_zero_ne : poly.eval 0 ≠ 0
  polyInf : Polynomial ℂ
  polyInf_glue :
    invLaurentHom polyInf =
      LaurentPolynomial.T (-(genus + 1 : ℤ)) *
        LaurentPolynomial.T (-(genus + 1 : ℤ)) *
        toLaurentHom poly
  polyInf_eval_inv : ∀ w : ℂ, poly.eval w = 0 → polyInf.eval w⁻¹ = 0

namespace HyperellipticCurve

/-- Coordinate ring of the affine chart `U₀ = π⁻¹(Spec ℂ[x])`. -/
abbrev A0 (C : HyperellipticCurve) : Type :=
  AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C C.poly)

/-- Coordinate ring of the affine chart `U_∞ = π⁻¹(Spec ℂ[s])`. -/
abbrev AInf (C : HyperellipticCurve) : Type :=
  AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C C.polyInf)

/-- Coordinate ring of the overlap `U_{0∞} = U₀ ∩ U_∞ = π⁻¹(Spec ℂ[T; T⁻¹])`. -/
abbrev A0Inf (C : HyperellipticCurve) : Type :=
  AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (toLaurentHom C.poly))

/-- Restriction ring homomorphism `A₀ →+* A_{0∞}`. -/
noncomputable def iota0 (C : HyperellipticCurve) : C.A0 →+* C.A0Inf :=
  quadLift ((AdjoinRoot.of _).comp toLaurentHom) (AdjoinRoot.root _)
    (sub_eq_zero.mp
      ((congrArg₂ (· - ·)
        (Polynomial.eval₂_X_pow (AdjoinRoot.of _) (AdjoinRoot.root _)).symm
        (Polynomial.eval₂_C (AdjoinRoot.of _) (AdjoinRoot.root _)).symm).trans
        ((Polynomial.eval₂_sub (AdjoinRoot.of _)).symm.trans
          (AdjoinRoot.eval₂_root _))))

/-- Restriction ring homomorphism `A_∞ →+* A_{0∞}` sending `s ↦ T⁻¹` and `v ↦ T^{-(g+1)} y`. -/
noncomputable def iotaInf (C : HyperellipticCurve) : C.AInf →+* C.A0Inf :=
  quadLift ((AdjoinRoot.of _).comp invLaurentHom)
    (AdjoinRoot.of _ (LaurentPolynomial.T (-(C.genus + 1 : ℤ))) * AdjoinRoot.root _)
    ((mul_pow _ _ 2).trans
      ((congrArg₂ (· * ·) (sq _)
        (sub_eq_zero.mp
          ((congrArg₂ (· - ·)
            (Polynomial.eval₂_X_pow (AdjoinRoot.of _) (AdjoinRoot.root _)).symm
            (Polynomial.eval₂_C (AdjoinRoot.of _) (AdjoinRoot.root _)).symm).trans
            ((Polynomial.eval₂_sub (AdjoinRoot.of _)).symm.trans
              (AdjoinRoot.eval₂_root _))))).trans
        ((congrArg (· * AdjoinRoot.of _ (toLaurentHom C.poly))
          (map_mul (AdjoinRoot.of _) _ _).symm).trans
          ((map_mul (AdjoinRoot.of _) _ _).symm.trans
            (congrArg (AdjoinRoot.of _) C.polyInf_glue.symm)))))

/-- Hyperelliptic involution on `A₀`. -/
noncomputable def sigma0 (C : HyperellipticCurve) : C.A0 →+* C.A0 :=
  quadInvolution C.poly

/-- Hyperelliptic involution on `A_∞`. -/
noncomputable def sigmaInf (C : HyperellipticCurve) : C.AInf →+* C.AInf :=
  quadInvolution C.polyInf

/-- Hyperelliptic involution on `A_{0∞}`. -/
noncomputable def sigma0Inf (C : HyperellipticCurve) : C.A0Inf →+* C.A0Inf :=
  quadInvolution (toLaurentHom C.poly)

/-- The set `W` of Weierstrass points of `C` (roots of `P` in `ℂ`). -/
def WeierstrassPoints (C : HyperellipticCurve) : Set ℂ :=
  Set.ofPred fun w : ℂ => C.poly.eval w = 0

/-- Evaluation homomorphism `A₀ →+* ℂ` at the Weierstrass point `(x = w, y = 0)`. -/
noncomputable def ev0 (C : HyperellipticCurve) (w : ℂ) (hw : w ∈ C.WeierstrassPoints) :
    C.A0 →+* ℂ :=
  quadLift (Polynomial.evalRingHom w) 0
    ((zero_pow (Nat.succ_ne_zero 1)).trans hw.symm)

/-- Evaluation homomorphism `A_∞ →+* ℂ` at the Weierstrass point `(s = w⁻¹, v = 0)`. -/
noncomputable def evInf (C : HyperellipticCurve) (w : ℂ) (hw : w ∈ C.WeierstrassPoints) :
    C.AInf →+* ℂ :=
  quadLift (Polynomial.evalRingHom w⁻¹) 0
    ((zero_pow (Nat.succ_ne_zero 1)).trans (C.polyInf_eval_inv w hw).symm)

end HyperellipticCurve

/-- Universal property of base change `R' ⊗_R M ≃ N` along a ring homomorphism `i : R →+* R'`. -/
def IsBaseChange {R R' : Type} [CommRing R] [CommRing R'] (i : R →+* R')
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R' N]
    (loc : M →ₛₗ[i] N) : Prop :=
  ∀ (P : Type) [AddCommGroup P] [Module R' P] (g : M →ₛₗ[i] P),
    ∃! (g' : N →ₗ[R'] P), ∀ m : M, g' (loc m) = g m

/-- A glued quasi-coherent sheaf on a two-chart affine cover `(R₀, R_∞, R_{0∞})`. -/
structure GluedQcoh {R0 RInf R0Inf : Type} [CommRing R0] [CommRing RInf] [CommRing R0Inf]
    (i0 : R0 →+* R0Inf) (iInf : RInf →+* R0Inf) where
  M0 : Type
  MInf : Type
  M0Inf : Type
  [add0 : AddCommGroup M0]
  [addInf : AddCommGroup MInf]
  [add0Inf : AddCommGroup M0Inf]
  [mod0 : Module R0 M0]
  [modInf : Module RInf MInf]
  [mod0Inf : Module R0Inf M0Inf]
  loc0 : M0 →ₛₗ[i0] M0Inf
  locInf : MInf →ₛₗ[iInf] M0Inf
  base0 : IsBaseChange i0 loc0
  baseInf : IsBaseChange iInf locInf

instance {R0 RInf R0Inf : Type} [CommRing R0] [CommRing RInf] [CommRing R0Inf]
    {i0 : R0 →+* R0Inf} {iInf : RInf →+* R0Inf} (M : GluedQcoh i0 iInf) :
    AddCommGroup M.M0 := M.add0

instance {R0 RInf R0Inf : Type} [CommRing R0] [CommRing RInf] [CommRing R0Inf]
    {i0 : R0 →+* R0Inf} {iInf : RInf →+* R0Inf} (M : GluedQcoh i0 iInf) :
    AddCommGroup M.MInf := M.addInf

instance {R0 RInf R0Inf : Type} [CommRing R0] [CommRing RInf] [CommRing R0Inf]
    {i0 : R0 →+* R0Inf} {iInf : RInf →+* R0Inf} (M : GluedQcoh i0 iInf) :
    AddCommGroup M.M0Inf := M.add0Inf

instance {R0 RInf R0Inf : Type} [CommRing R0] [CommRing RInf] [CommRing R0Inf]
    {i0 : R0 →+* R0Inf} {iInf : RInf →+* R0Inf} (M : GluedQcoh i0 iInf) :
    Module R0 M.M0 := M.mod0

instance {R0 RInf R0Inf : Type} [CommRing R0] [CommRing RInf] [CommRing R0Inf]
    {i0 : R0 →+* R0Inf} {iInf : RInf →+* R0Inf} (M : GluedQcoh i0 iInf) :
    Module RInf M.MInf := M.modInf

instance {R0 RInf R0Inf : Type} [CommRing R0] [CommRing RInf] [CommRing R0Inf]
    {i0 : R0 →+* R0Inf} {iInf : RInf →+* R0Inf} (M : GluedQcoh i0 iInf) :
    Module R0Inf M.M0Inf := M.mod0Inf

/-- A vector bundle (locally free sheaf of finite rank) on a two-chart affine cover:
a glued quasi-coherent sheaf whose chart modules are finitely generated projective. -/
structure VectorBundle {R0 RInf R0Inf : Type} [CommRing R0] [CommRing RInf] [CommRing R0Inf]
    (i0 : R0 →+* R0Inf) (iInf : RInf →+* R0Inf) extends GluedQcoh i0 iInf where
  [fin0 : Module.Finite R0 M0]
  [proj0 : Module.Projective R0 M0]
  [finInf : Module.Finite RInf MInf]
  [projInf : Module.Projective RInf MInf]
  [fin0Inf : Module.Finite R0Inf M0Inf]
  [proj0Inf : Module.Projective R0Inf M0Inf]

instance {R0 RInf R0Inf : Type} [CommRing R0] [CommRing RInf] [CommRing R0Inf]
    {i0 : R0 →+* R0Inf} {iInf : RInf →+* R0Inf} (M : VectorBundle i0 iInf) :
    Module.Finite R0 M.M0 := M.fin0

instance {R0 RInf R0Inf : Type} [CommRing R0] [CommRing RInf] [CommRing R0Inf]
    {i0 : R0 →+* R0Inf} {iInf : RInf →+* R0Inf} (M : VectorBundle i0 iInf) :
    Module.Projective R0 M.M0 := M.proj0

instance {R0 RInf R0Inf : Type} [CommRing R0] [CommRing RInf] [CommRing R0Inf]
    {i0 : R0 →+* R0Inf} {iInf : RInf →+* R0Inf} (M : VectorBundle i0 iInf) :
    Module.Finite RInf M.MInf := M.finInf

instance {R0 RInf R0Inf : Type} [CommRing R0] [CommRing RInf] [CommRing R0Inf]
    {i0 : R0 →+* R0Inf} {iInf : RInf →+* R0Inf} (M : VectorBundle i0 iInf) :
    Module.Projective RInf M.MInf := M.projInf

instance {R0 RInf R0Inf : Type} [CommRing R0] [CommRing RInf] [CommRing R0Inf]
    {i0 : R0 →+* R0Inf} {iInf : RInf →+* R0Inf} (M : VectorBundle i0 iInf) :
    Module.Finite R0Inf M.M0Inf := M.fin0Inf

instance {R0 RInf R0Inf : Type} [CommRing R0] [CommRing RInf] [CommRing R0Inf]
    {i0 : R0 →+* R0Inf} {iInf : RInf →+* R0Inf} (M : VectorBundle i0 iInf) :
    Module.Projective R0Inf M.M0Inf := M.proj0Inf

/-- A morphism of glued quasi-coherent sheaves on `(R₀, R_∞, R_{0∞})`. -/
structure GluedHom {R0 RInf R0Inf : Type} [CommRing R0] [CommRing RInf] [CommRing R0Inf]
    {i0 : R0 →+* R0Inf} {iInf : RInf →+* R0Inf}
    (M N : GluedQcoh i0 iInf) where
  f0 : M.M0 →ₗ[R0] N.M0
  fInf : M.MInf →ₗ[RInf] N.MInf
  f0Inf : M.M0Inf →ₗ[R0Inf] N.M0Inf
  comm0 : ∀ m : M.M0, f0Inf (M.loc0 m) = N.loc0 (f0 m)
  commInf : ∀ m : M.MInf, f0Inf (M.locInf m) = N.locInf (fInf m)

/-- A hyperelliptic-involution-invariant (`σ`-equivariant) vector bundle on `C`. -/
structure InvolutionBundle (C : HyperellipticCurve) where
  bundle : VectorBundle C.iota0 C.iotaInf
  tau0 : bundle.M0 →ₛₗ[C.sigma0] bundle.M0
  tauInf : bundle.MInf →ₛₗ[C.sigmaInf] bundle.MInf
  tau0Inf : bundle.M0Inf →ₛₗ[C.sigma0Inf] bundle.M0Inf
  tau0_sq : ∀ m : bundle.M0, tau0 (tau0 m) = m
  tauInf_sq : ∀ m : bundle.MInf, tauInf (tauInf m) = m
  tau0Inf_sq : ∀ m : bundle.M0Inf, tau0Inf (tau0Inf m) = m
  tau_loc0 : ∀ m : bundle.M0, tau0Inf (bundle.loc0 m) = bundle.loc0 (tau0 m)
  tau_locInf : ∀ m : bundle.MInf, tau0Inf (bundle.locInf m) = bundle.locInf (tauInf m)

/-- A parabolic vector bundle on `ℙ¹` with parabolic structure at the branch locus `π(W)`
(weights in `{0, 1/2}`), specified by its underlying vector bundle on `ℙ¹` together with, for each
branch point `w ∈ W`, the preimage submodules `parFil0 w ≤ E₀`, `parFilInf w ≤ E_∞`,
`parFil0Inf w ≤ E_{0∞}` of the parabolic subspace `V_w ⊆ E_w = E₀ / (X - w) E₀`. -/
structure ParabolicBundle (C : HyperellipticCurve) where
  bundle : VectorBundle toLaurentHom invLaurentHom
  parFil0 : ∀ w : ℂ, w ∈ C.WeierstrassPoints → Submodule (Polynomial ℂ) bundle.M0
  parFilInf : ∀ w : ℂ, w ∈ C.WeierstrassPoints → Submodule (Polynomial ℂ) bundle.MInf
  parFil0Inf : ∀ w : ℂ, w ∈ C.WeierstrassPoints → Submodule (LaurentPolynomial ℂ) bundle.M0Inf
  parFil0_ge : ∀ (w : ℂ) (hw : w ∈ C.WeierstrassPoints),
    Ideal.span {Polynomial.X - Polynomial.C w} • (⊤ : Submodule (Polynomial ℂ) bundle.M0) ≤
      parFil0 w hw
  parFilInf_ge : ∀ (w : ℂ) (hw : w ∈ C.WeierstrassPoints),
    Ideal.span {Polynomial.X - Polynomial.C w⁻¹} • (⊤ : Submodule (Polynomial ℂ) bundle.MInf) ≤
      parFilInf w hw
  parFil0Inf_ge : ∀ (w : ℂ) (hw : w ∈ C.WeierstrassPoints),
    Ideal.span {LaurentPolynomial.T 1 - LaurentPolynomial.C w} •
      (⊤ : Submodule (LaurentPolynomial ℂ) bundle.M0Inf) ≤ parFil0Inf w hw
  parFil_loc0 : ∀ (w : ℂ) (hw : w ∈ C.WeierstrassPoints) (m : bundle.M0),
    m ∈ parFil0 w hw ↔ bundle.loc0 m ∈ parFil0Inf w hw
  parFil_locInf : ∀ (w : ℂ) (hw : w ∈ C.WeierstrassPoints) (m : bundle.MInf),
    m ∈ parFilInf w hw ↔ bundle.locInf m ∈ parFil0Inf w hw

/-- Witness that an involution-invariant bundle `F` on `C` and a parabolic bundle `E` on `ℙ¹`
fit into the short exact sequence
`0 → π^* E → F → ⨁_{w ∈ W} F_w⁻ ⊗ 𝒪_w → 0`
on both affine charts `U₀`, `U_∞` and their overlap `U_{0∞}`, with `E`'s parabolic filtration
at each `w ∈ W` given by the kernel of `E_w → F_w⁺` (equivalently `α(π^* e) ∈ m_w F`). -/
def FitsInExactSeq (C : HyperellipticCurve) (E : ParabolicBundle C)
    (F : InvolutionBundle C) : Prop :=
  ∃ (piStarE : VectorBundle C.iota0 C.iotaInf)
    (pb0 : E.bundle.M0 →ₛₗ[AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C.poly)] piStarE.M0)
    (pbInf : E.bundle.MInf →ₛₗ[AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C.polyInf)]
      piStarE.MInf)
    (pb0Inf :
      E.bundle.M0Inf →ₛₗ[AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C (toLaurentHom C.poly))]
        piStarE.M0Inf)
    (α : GluedHom piStarE.toGluedQcoh F.bundle.toGluedQcoh)
    (V : C.WeierstrassPoints → Type)
    (_ : ∀ w, AddCommGroup (V w))
    (_ : ∀ w, Module ℂ (V w))
    (β0 : ∀ w : C.WeierstrassPoints, F.bundle.M0 →ₛₗ[C.ev0 w.1 w.2] V w)
    (βInf : ∀ w : C.WeierstrassPoints, F.bundle.MInf →ₛₗ[C.evInf w.1 w.2] V w),
    IsBaseChange (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C.poly)) pb0 ∧
    IsBaseChange (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C C.polyInf)) pbInf ∧
    IsBaseChange (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C (toLaurentHom C.poly))) pb0Inf ∧
    (∀ e : E.bundle.M0, piStarE.loc0 (pb0 e) = pb0Inf (E.bundle.loc0 e)) ∧
    (∀ e : E.bundle.MInf, piStarE.locInf (pbInf e) = pb0Inf (E.bundle.locInf e)) ∧
    (∀ e : E.bundle.M0, F.tau0 (α.f0 (pb0 e)) = α.f0 (pb0 e)) ∧
    (∀ e : E.bundle.MInf, F.tauInf (α.fInf (pbInf e)) = α.fInf (pbInf e)) ∧
    (∀ e : E.bundle.M0Inf, F.tau0Inf (α.f0Inf (pb0Inf e)) = α.f0Inf (pb0Inf e)) ∧
    Function.Injective α.f0 ∧
    Function.Injective α.fInf ∧
    Function.Injective α.f0Inf ∧
    (∀ w : C.WeierstrassPoints, Function.Surjective (β0 w)) ∧
    (∀ w : C.WeierstrassPoints, Function.Surjective (βInf w)) ∧
    (∀ w : C.WeierstrassPoints, ∀ m : F.bundle.M0,
      β0 w m = 0 ↔
        m - F.tau0 m ∈ RingHom.ker (C.ev0 w.1 w.2) • (⊤ : Submodule C.A0 F.bundle.M0)) ∧
    (∀ w : C.WeierstrassPoints, ∀ m : F.bundle.MInf,
      βInf w m = 0 ↔
        m - F.tauInf m ∈ RingHom.ker (C.evInf w.1 w.2) • (⊤ : Submodule C.AInf F.bundle.MInf)) ∧
    (∀ f : ∀ w : C.WeierstrassPoints, V w, ∃ m : F.bundle.M0, ∀ w, β0 w m = f w) ∧
    (∀ f : ∀ w : C.WeierstrassPoints, V w, ∃ m : F.bundle.MInf, ∀ w, βInf w m = f w) ∧
    (∀ m : F.bundle.M0, (∀ w, β0 w m = 0) ↔ m ∈ Set.range α.f0) ∧
    (∀ m : F.bundle.MInf, (∀ w, βInf w m = 0) ↔ m ∈ Set.range α.fInf) ∧
    (∀ (w : C.WeierstrassPoints) (e : E.bundle.M0),
      e ∈ E.parFil0 w.1 w.2 ↔
        α.f0 (pb0 e) ∈ RingHom.ker (C.ev0 w.1 w.2) • (⊤ : Submodule C.A0 F.bundle.M0)) ∧
    (∀ (w : C.WeierstrassPoints) (e : E.bundle.MInf),
      e ∈ E.parFilInf w.1 w.2 ↔
        α.fInf (pbInf e) ∈ RingHom.ker (C.evInf w.1 w.2) • (⊤ : Submodule C.AInf F.bundle.MInf))

/-- Isomorphism `End(F) ≃ End(G)` of endomorphism sheaves as `𝒪`-modules. -/
def EndModuleIso {R0 RInf R0Inf : Type} [CommRing R0] [CommRing RInf] [CommRing R0Inf]
    {i0 : R0 →+* R0Inf} {iInf : RInf →+* R0Inf}
    (F G : VectorBundle i0 iInf) : Prop :=
  ∃ (e0 : Module.End R0 F.M0 ≃ₗ[R0] Module.End R0 G.M0)
    (eInf : Module.End RInf F.MInf ≃ₗ[RInf] Module.End RInf G.MInf)
    (e0Inf : Module.End R0Inf F.M0Inf ≃ₗ[R0Inf] Module.End R0Inf G.M0Inf),
    (∀ (φ : Module.End R0 F.M0) (ψ : Module.End R0Inf F.M0Inf),
      (∀ m, ψ (F.loc0 m) = F.loc0 (φ m)) →
      ∀ m, e0Inf ψ (G.loc0 m) = G.loc0 (e0 φ m)) ∧
    (∀ (φ : Module.End RInf F.MInf) (ψ : Module.End R0Inf F.M0Inf),
      (∀ m, ψ (F.locInf m) = F.locInf (φ m)) →
      ∀ m, e0Inf ψ (G.locInf m) = G.locInf (eInf φ m))

/-- Isomorphism `End(E) ≃ End(E')` of endomorphism sheaves as `𝒪`-algebras. -/
def EndAlgIso {R0 RInf R0Inf : Type} [CommRing R0] [CommRing RInf] [CommRing R0Inf]
    {i0 : R0 →+* R0Inf} {iInf : RInf →+* R0Inf}
    (E E' : VectorBundle i0 iInf) : Prop :=
  ∃ (e0 : Module.End R0 E.M0 ≃ₐ[R0] Module.End R0 E'.M0)
    (eInf : Module.End RInf E.MInf ≃ₐ[RInf] Module.End RInf E'.MInf)
    (e0Inf : Module.End R0Inf E.M0Inf ≃ₐ[R0Inf] Module.End R0Inf E'.M0Inf),
    (∀ (φ : Module.End R0 E.M0) (ψ : Module.End R0Inf E.M0Inf),
      (∀ m, ψ (E.loc0 m) = E.loc0 (φ m)) →
      ∀ m, e0Inf ψ (E'.loc0 m) = E'.loc0 (e0 φ m)) ∧
    (∀ (φ : Module.End RInf E.MInf) (ψ : Module.End R0Inf E.M0Inf),
      (∀ m, ψ (E.locInf m) = E.locInf (φ m)) →
      ∀ m, e0Inf ψ (E'.locInf m) = E'.locInf (eInf φ m))

/-- Submodule of parabolic endomorphisms of `E` on chart `U₀` (preserving every `parFil0 w`). -/
def parEnd0 (C : HyperellipticCurve) (E : ParabolicBundle C) :
    Submodule (Polynomial ℂ) (Module.End (Polynomial ℂ) E.bundle.M0) where
  carrier := Set.ofPred fun φ =>
    ∀ (w : ℂ) (hw : w ∈ C.WeierstrassPoints) (m : E.bundle.M0),
      m ∈ E.parFil0 w hw → φ m ∈ E.parFil0 w hw
  zero_mem' w hw _ _ := (E.parFil0 w hw).zero_mem
  add_mem' hφ hψ w hw m hm := (E.parFil0 w hw).add_mem (hφ w hw m hm) (hψ w hw m hm)
  smul_mem' r _ hφ w hw m hm := (E.parFil0 w hw).smul_mem r (hφ w hw m hm)

/-- Submodule of parabolic endomorphisms of `E` on chart `U_∞` (preserving every `parFilInf w`). -/
def parEndInf (C : HyperellipticCurve) (E : ParabolicBundle C) :
    Submodule (Polynomial ℂ) (Module.End (Polynomial ℂ) E.bundle.MInf) where
  carrier := Set.ofPred fun φ =>
    ∀ (w : ℂ) (hw : w ∈ C.WeierstrassPoints) (m : E.bundle.MInf),
      m ∈ E.parFilInf w hw → φ m ∈ E.parFilInf w hw
  zero_mem' w hw _ _ := (E.parFilInf w hw).zero_mem
  add_mem' hφ hψ w hw m hm := (E.parFilInf w hw).add_mem (hφ w hw m hm) (hψ w hw m hm)
  smul_mem' r _ hφ w hw m hm := (E.parFilInf w hw).smul_mem r (hφ w hw m hm)

/-- Submodule of parabolic endomorphisms of `E` on `U_{0∞}` (preserving every `parFil0Inf w`). -/
def parEnd0Inf (C : HyperellipticCurve) (E : ParabolicBundle C) :
    Submodule (LaurentPolynomial ℂ) (Module.End (LaurentPolynomial ℂ) E.bundle.M0Inf) where
  carrier := Set.ofPred fun φ =>
    ∀ (w : ℂ) (hw : w ∈ C.WeierstrassPoints) (m : E.bundle.M0Inf),
      m ∈ E.parFil0Inf w hw → φ m ∈ E.parFil0Inf w hw
  zero_mem' w hw _ _ := (E.parFil0Inf w hw).zero_mem
  add_mem' hφ hψ w hw m hm := (E.parFil0Inf w hw).add_mem (hφ w hw m hm) (hψ w hw m hm)
  smul_mem' r _ hφ w hw m hm := (E.parFil0Inf w hw).smul_mem r (hφ w hw m hm)

/-- Isomorphism `ParEnd(E) ≃ ParEnd(E')` of parabolic endomorphism sheaves as `𝒪_{ℙ¹}`-modules. -/
def ParEndModuleIso (C : HyperellipticCurve) (E E' : ParabolicBundle C) : Prop :=
  ∃ (e0 : parEnd0 C E ≃ₗ[Polynomial ℂ] parEnd0 C E')
    (eInf : parEndInf C E ≃ₗ[Polynomial ℂ] parEndInf C E')
    (e0Inf : parEnd0Inf C E ≃ₗ[LaurentPolynomial ℂ] parEnd0Inf C E'),
    (∀ (φ : parEnd0 C E) (ψ : parEnd0Inf C E),
      (∀ m, ψ.1 (E.bundle.loc0 m) = E.bundle.loc0 (φ.1 m)) →
      ∀ m, (e0Inf ψ).1 (E'.bundle.loc0 m) = E'.bundle.loc0 ((e0 φ).1 m)) ∧
    (∀ (φ : parEndInf C E) (ψ : parEnd0Inf C E),
      (∀ m, ψ.1 (E.bundle.locInf m) = E.bundle.locInf (φ.1 m)) →
      ∀ m, (e0Inf ψ).1 (E'.bundle.locInf m) = E'.bundle.locInf ((eInf φ).1 m))

/-- Question of MO 299682: for every smooth projective hyperelliptic curve `C` of genus `g ≥ 2`
over `ℂ`, and any two hyperelliptic-involution-invariant vector bundles `F, G` on `C` fitting in
the short exact sequences
`0 → π^* E → F → ⨁_{w ∈ W} F_w⁻ ⊗ 𝒪_w → 0` and
`0 → π^* E' → G → ⨁_{w ∈ W} G_w⁻ ⊗ 𝒪_w → 0`
for parabolic vector bundles `E, E'` on `ℙ¹`, if the endomorphism sheaves of `E` and `E'` are
isomorphic (both as `𝒪_{ℙ¹}`-algebras `End(E) ≃ End(E')` of the underlying bundles and as
`𝒪_{ℙ¹}`-modules `ParEnd(E) ≃ ParEnd(E')` of the parabolic endomorphism sheaves), then
`End(F) ≃ End(G)` as `𝒪_X`-modules. -/
theorem main :
    ∀ (C : HyperellipticCurve)
      (E E' : ParabolicBundle C)
      (F G : InvolutionBundle C),
      FitsInExactSeq C E F →
      FitsInExactSeq C E' G →
      EndAlgIso E.bundle E'.bundle →
      ParEndModuleIso C E E' →
      EndModuleIso F.bundle G.bundle := by
  sorry

end OMA.S_mo_299682
