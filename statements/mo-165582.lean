import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Module.Injective
import Mathlib.RingTheory.Noetherian.Defs

namespace OMA.S_mo_165582

/-- Alternating Koszul sign `(-1)^n` in `Z` attached to a cohomological degree `n : Z`. -/
def koszulSign (n : ℤ) : ℤ :=
  (((-1 : ℤˣ) ^ n : ℤˣ) : ℤ)

/-- Linear transport along an equality of cohomological degrees in a cochain complex of
`A`-modules. -/
def degreeCast {A : Type*} [CommRing A] (L : CochainComplex (ModuleCat A) ℤ)
    {i j : ℤ} (h : i = j) : L.X i →ₗ[A] L.X j :=
  h ▸ LinearMap.id

/-- Degree-`n` component `Prod_p Hom_A(K^p, L^{p+n})` of the internal Hom cochain complex of
two cochain complexes `K` and `L` of `A`-modules. -/
noncomputable def internalHomObj {A : Type*} [CommRing A]
    (K L : CochainComplex (ModuleCat A) ℤ) (n : ℤ) : ModuleCat A :=
  ModuleCat.of A (∀ p : ℤ, K.X p →ₗ[A] L.X (p + n))

/-- Single-step Koszul-signed differential `d^n(phi)_p = d_L o phi_p - (-1)^n phi_{p+1} o d_K`
from degree `n` to degree `m` when `n + 1 = m`. -/
noncomputable def internalHomStep {A : Type*} [CommRing A]
    (K L : CochainComplex (ModuleCat A) ℤ) {n m : ℤ} (h : n + 1 = m) :
    internalHomObj K L n →ₗ[A] internalHomObj K L m :=
  LinearMap.pi fun p =>
    (LinearMap.llcomp A (K.X p) (L.X (p + n)) (L.X (p + m)) (L.d (p + n) (p + m)).hom) ∘ₗ
      LinearMap.proj p -
      koszulSign n •
        ((LinearMap.llcomp A (K.X p) (L.X (p + 1 + n)) (L.X (p + m))
          (degreeCast L ((add_assoc p 1 n).trans
            (congrArg (p + ·) ((add_comm 1 n).trans h))))) ∘ₗ
          ((LinearMap.lcomp A (L.X (p + 1 + n)) (K.d p (p + 1)).hom) ∘ₗ
            LinearMap.proj (p + 1)))

/-- Differential `internalHomObj K L n -> internalHomObj K L m` of the internal Hom cochain
complex, equal to `internalHomStep` when `n + 1 = m` and `0` otherwise. -/
noncomputable def internalHomDiff {A : Type*} [CommRing A]
    (K L : CochainComplex (ModuleCat A) ℤ) (n m : ℤ) :
    internalHomObj K L n ⟶ internalHomObj K L m :=
  if h : n + 1 = m then ModuleCat.ofHom (internalHomStep K L h) else 0

/-- The internal Hom cochain complex `Hom_A(K, L)` of two cochain complexes of `A`-modules,
computing `RHom_A(K, L)` whenever `L` is a bounded complex of injective `A`-modules. -/
noncomputable def rHomComplex {A : Type*} [CommRing A]
    (K L : CochainComplex (ModuleCat A) ℤ) : CochainComplex (ModuleCat A) ℤ where
  X := internalHomObj K L
  d := internalHomDiff K L
  shape _ _ hij := dif_neg hij
  d_comp_d' i j k hij hjk :=
    (congrArg₂ CategoryTheory.CategoryStruct.comp (dif_pos hij) (dif_pos hjk)).trans
      (ModuleCat.hom_ext
        (LinearMap.ext fun (φ : ∀ p : ℤ, K.X p →ₗ[A] L.X (p + i)) =>
          funext fun p =>
            LinearMap.ext fun x =>
              let h1 : p + 1 + i = p + j :=
                (add_assoc p 1 i).trans (congrArg (p + ·) ((add_comm 1 i).trans hij))
              let h2 : p + 1 + j = p + k :=
                (add_assoc p 1 j).trans (congrArg (p + ·) ((add_comm 1 j).trans hjk))
              let h3 : p + 1 + 1 + i = p + 1 + j :=
                (add_assoc (p + 1) 1 i).trans
                  (congrArg ((p + 1) + ·) ((add_comm 1 i).trans hij))
              let hddL : (L.d (p + j) (p + k)).hom ((L.d (p + i) (p + j)).hom (φ p x)) = 0 :=
                LinearMap.congr_fun
                  (congrArg ModuleCat.Hom.hom (L.d_comp_d (p + i) (p + j) (p + k))) (φ p x)
              let hddK : (K.d (p + 1) (p + 1 + 1)).hom ((K.d p (p + 1)).hom x) = 0 :=
                LinearMap.congr_fun
                  (congrArg ModuleCat.Hom.hom (K.d_comp_d p (p + 1) (p + 1 + 1))) x
              let hcast :
                  (L.d (p + j) (p + k)).hom
                    (degreeCast L h1 (φ (p + 1) ((K.d p (p + 1)).hom x))) =
                    degreeCast L h2
                      ((L.d (p + 1 + i) (p + 1 + j)).hom (φ (p + 1) ((K.d p (p + 1)).hom x))) :=
                Eq.rec (motive := fun q (hq : p + 1 + i = q) =>
                  ∀ (r : ℤ) (hr : p + 1 + j = r),
                    (L.d q r).hom
                      (degreeCast L hq (φ (p + 1) ((K.d p (p + 1)).hom x))) =
                      degreeCast L hr
                        ((L.d (p + 1 + i) (p + 1 + j)).hom
                          (φ (p + 1) ((K.d p (p + 1)).hom x))))
                  (fun _ hr => Eq.rec (motive := fun r (hr : p + 1 + j = r) =>
                    (L.d (p + 1 + i) r).hom (φ (p + 1) ((K.d p (p + 1)).hom x)) =
                      degreeCast L hr
                        ((L.d (p + 1 + i) (p + 1 + j)).hom
                          (φ (p + 1) ((K.d p (p + 1)).hom x))))
                    rfl hr) h1 (p + k) h2
              let hsign : koszulSign j = -koszulSign i :=
                hij ▸ (congrArg Units.val (zpow_add_one (-1 : ℤˣ) i)).trans (mul_neg_one _)
              let u := degreeCast L h2
                ((L.d (p + 1 + i) (p + 1 + j)).hom (φ (p + 1) ((K.d p (p + 1)).hom x)))
              let t1 :
                  (L.d (p + j) (p + k)).hom ((internalHomStep K L hij φ) p x) =
                    -(koszulSign i • u) :=
                (map_sub (L.d (p + j) (p + k)).hom _ _).trans
                  ((congrArg₂ Sub.sub hddL
                    ((map_zsmul (L.d (p + j) (p + k)).hom (koszulSign i) _).trans
                      (congrArg (koszulSign i • ·) hcast))).trans
                    (zero_sub _))
              let t2 :
                  koszulSign j •
                    degreeCast L h2
                      ((internalHomStep K L hij φ) (p + 1) ((K.d p (p + 1)).hom x)) =
                    -(koszulSign i • u) :=
                (congrArg (koszulSign j • ·)
                  ((map_sub (degreeCast L h2) _ _).trans
                    ((congrArg₂ Sub.sub rfl
                      ((congrArg (degreeCast L h2)
                        ((congrArg (koszulSign i • ·)
                          ((congrArg (degreeCast L h3)
                            ((congrArg (φ (p + 1 + 1)) hddK).trans (map_zero _))).trans
                            (map_zero _))).trans (smul_zero _))).trans (map_zero _))).trans
                      (sub_zero _)))).trans
                  ((congrArg (· • u) hsign).trans (neg_smul (koszulSign i) u))
              (congrArg₂ Sub.sub t1 t2).trans (sub_self _)))

/-- The degree-`0` homothety linear map `A -> Hom_A(I, I)^0` sending `a` to scalar
multiplication by `a` in every cohomological degree. -/
noncomputable def homothetyDegZero {A : Type*} [CommRing A]
    (I : CochainComplex (ModuleCat A) ℤ) :
    ModuleCat.of A A →ₗ[A] internalHomObj I I 0 :=
  LinearMap.pi fun p =>
    LinearMap.smulRight (1 : ModuleCat.of A A →ₗ[A] A) (degreeCast I (add_zero p).symm)

/-- The canonical homothety cochain map `A[0] -> Hom_A(I, I)` from `A` placed in degree `0`
into the endomorphism complex of `I`. -/
noncomputable def homothetyMap {A : Type*} [CommRing A]
    (I : CochainComplex (ModuleCat A) ℤ) :
    (HomologicalComplex.single (ModuleCat A) (ComplexShape.up ℤ) 0).obj (ModuleCat.of A A) ⟶
      rHomComplex I I :=
  HomologicalComplex.mkHomFromSingle (ModuleCat.ofHom (homothetyDegZero I))
    (fun j hj =>
      let hj1 : j = 1 := hj.symm.trans (zero_add 1)
      hj1 ▸
        let h01 : (0 : ℤ) + 1 = 1 := zero_add 1
        (congrArg
        (CategoryTheory.CategoryStruct.comp (ModuleCat.ofHom (homothetyDegZero I)))
          (dif_pos h01)).trans
          (ModuleCat.hom_ext
            (LinearMap.ext fun (a : A) =>
              funext fun p =>
                LinearMap.ext fun x =>
                  let hd :
                      (I.d (p + 0) (p + 1)).hom (a • degreeCast I (add_zero p).symm x) =
                        a • (I.d (p + 0) (p + 1)).hom (degreeCast I (add_zero p).symm x) :=
                    map_smul _ a _
                  let hc :
                      degreeCast I ((add_assoc p 1 0).trans
                        (congrArg (p + ·) ((add_comm 1 0).trans h01)))
                        (degreeCast I (add_zero (p + 1)).symm ((I.d p (p + 1)).hom x)) =
                        (I.d (p + 0) (p + 1)).hom (degreeCast I (add_zero p).symm x) :=
                    Eq.rec (motive := fun q (hq : p = q) =>
                      ∀ (e1 : p + 1 + 0 = p + 1) (e2 : p + 1 = p + 1 + 0),
                        degreeCast I e1 (degreeCast I e2 ((I.d p (p + 1)).hom x)) =
                          (I.d q (p + 1)).hom (degreeCast I hq x))
                      (fun e1 e2 =>
                        Eq.rec (motive := fun r (hr : p + 1 = r) =>
                          ∀ (e1' : r = p + 1),
                            degreeCast I e1' (degreeCast I hr ((I.d p (p + 1)).hom x)) =
                              (I.d p (p + 1)).hom x)
                          (fun _ => rfl) e2 e1)
                      (add_zero p).symm _ _
                  (congrArg₂ Sub.sub hd
                    ((one_zsmul _).trans
                      ((map_smul _ a _).trans (congrArg (a • ·) hc)))).trans
                    (sub_self _))))

/-- Degree-`n` Koszul-signed evaluation map `M^n -> Hom_A(Hom_A(M, I), I)^n` sending
`x in M^n` to `phi |-> (-1)^{np} phi_n(x)` on `phi in Hom^p_A(M, I)`. -/
noncomputable def bidualityDeg {A : Type*} [CommRing A]
    (I M : CochainComplex (ModuleCat A) ℤ) (n : ℤ) :
    M.X n →ₗ[A] internalHomObj (rHomComplex M I) I n :=
  LinearMap.pi fun p =>
    { toFun := fun x =>
        koszulSign (n * p) •
          ((degreeCast I (add_comm n p)).comp
            ((LinearMap.proj (R := A)
              (φ := fun q : ℤ => M.X q →ₗ[A] I.X (q + p)) n).flip x))
      map_add' := fun x y =>
        LinearMap.ext fun (φ : ∀ q : ℤ, M.X q →ₗ[A] I.X (q + p)) =>
          (congrArg (koszulSign (n * p) • ·)
            ((congrArg (degreeCast I (add_comm n p)) (map_add (φ n) x y)).trans
              (map_add (degreeCast I (add_comm n p)) (φ n x) (φ n y)))).trans
            (smul_add (koszulSign (n * p)) _ _)
      map_smul' := fun a x =>
        LinearMap.ext fun (φ : ∀ q : ℤ, M.X q →ₗ[A] I.X (q + p)) =>
          (congrArg (koszulSign (n * p) • ·)
            ((congrArg (degreeCast I (add_comm n p)) (map_smul (φ n) a x)).trans
              (map_smul (degreeCast I (add_comm n p)) a (φ n x)))).trans
            (smul_comm (koszulSign (n * p)) a _) }

/-- The canonical derived-biduality cochain morphism `M -> Hom_A(Hom_A(M, I), I)`. -/
noncomputable def bidualityMap {A : Type*} [CommRing A]
    (I M : CochainComplex (ModuleCat A) ℤ) :
    M ⟶ rHomComplex (rHomComplex M I) I where
  f n := ModuleCat.ofHom (bidualityDeg I M n)
  comm' n _ hnm :=
    (congrArg (CategoryTheory.CategoryStruct.comp (ModuleCat.ofHom (bidualityDeg I M n)))
      (dif_pos hnm)).trans
      (Eq.rec (motive := fun m (hnm : n + 1 = m) =>
        CategoryTheory.CategoryStruct.comp
          (ModuleCat.ofHom (bidualityDeg I M n))
          (ModuleCat.ofHom (internalHomStep (rHomComplex M I) I hnm)) =
          CategoryTheory.CategoryStruct.comp (M.d n m) (ModuleCat.ofHom (bidualityDeg I M m)))
        (ModuleCat.hom_ext
          (LinearMap.ext fun x =>
            funext fun p =>
              LinearMap.ext fun (φ : ∀ q : ℤ, M.X q →ₗ[A] I.X (q + p)) =>
                let hc1 :
                    (I.d (p + n) (p + (n + 1))).hom (degreeCast I (add_comm n p) (φ n x)) =
                      degreeCast I (add_left_comm n p 1)
                        ((I.d (n + p) (n + (p + 1))).hom (φ n x)) :=
                  Eq.rec (motive := fun q1 (hq1 : n + p = q1) =>
                    ∀ (q2 : ℤ) (hq2 : n + (p + 1) = q2),
                      (I.d q1 q2).hom (degreeCast I hq1 (φ n x)) =
                        degreeCast I hq2 ((I.d (n + p) (n + (p + 1))).hom (φ n x)))
                    (fun _ hq2 => Eq.rec (motive := fun q2 (hq2 : n + (p + 1) = q2) =>
                      (I.d (n + p) q2).hom (φ n x) =
                        degreeCast I hq2 ((I.d (n + p) (n + (p + 1))).hom (φ n x)))
                      rfl hq2)
                    (add_comm n p) (p + (n + 1)) (add_left_comm n p 1)
                let hmul1 : koszulSign n * koszulSign (n * (p + 1)) = koszulSign (n * p) :=
                  congrArg Units.val
                    ((zpow_add (-1 : ℤˣ) n (n * (p + 1))).symm.trans
                      ((congrArg ((-1 : ℤˣ) ^ ·)
                        ((congrArg (n + ·)
                          ((mul_add n p 1).trans (congrArg (n * p + ·) (mul_one n)))).trans
                          ((add_left_comm n (n * p) n).trans
                            (congrArg (n * p + ·) (two_mul n).symm)))).trans
                        ((zpow_add (-1 : ℤˣ) (n * p) (2 * n)).trans
                          ((congrArg (_ * ·)
                            ((zpow_mul (-1 : ℤˣ) 2 n).trans (one_zpow n))).trans
                            (mul_one _)))))
                let hmul2 :
                    koszulSign (n * p) * koszulSign p = koszulSign ((n + 1) * p) :=
                  congrArg Units.val
                    ((zpow_add (-1 : ℤˣ) (n * p) p).symm.trans
                      (congrArg ((-1 : ℤˣ) ^ ·)
                        ((congrArg (n * p + ·) (one_mul p).symm).trans
                          (add_mul n 1 p).symm)))
                let hcast_eq :
                    ∀ {q1 q2 q3 : ℤ} (e1 : q1 = q2) (e2 : q2 = q3) (y : I.X q1),
                      degreeCast I e2 (degreeCast I e1 y) = degreeCast I (e1.trans e2) y :=
                  fun e1 e2 y =>
                    Eq.rec (motive := fun q2 (e1 : _ = q2) =>
                      ∀ {q3 : ℤ} (e2 : q2 = q3),
                        degreeCast I e2 (degreeCast I e1 y) = degreeCast I (e1.trans e2) y)
                      (fun e2 =>
                        Eq.rec (motive := fun q3 (e2 : _ = q3) =>
                          degreeCast I e2 y = degreeCast I ((Eq.refl _).trans e2) y)
                          rfl e2) e1 e2
                let u1 := degreeCast I (add_left_comm n p 1)
                  ((I.d (n + p) (n + (p + 1))).hom (φ n x))
                let u2 := degreeCast I (add_comm (n + 1) p)
                  (φ (n + 1) ((M.d n (n + 1)).hom x))
                let lhs1 :
                    (I.d (p + n) (p + (n + 1))).hom
                      (koszulSign (n * p) • degreeCast I (add_comm n p) (φ n x)) =
                      koszulSign (n * p) • u1 :=
                  (map_zsmul _ (koszulSign (n * p)) _).trans
                    (congrArg (koszulSign (n * p) • ·) hc1)
                let lhs2 :
                    koszulSign n •
                      degreeCast I ((add_assoc p 1 n).trans
                        (congrArg (p + ·) (add_comm 1 n)))
                        (koszulSign (n * (p + 1)) •
                          degreeCast I (add_comm n (p + 1))
                            ((internalHomStep M I (rfl : p + 1 = p + 1) φ) n x)) =
                      koszulSign (n * p) • u1 - koszulSign ((n + 1) * p) • u2 :=
                  (congrArg (koszulSign n • ·)
                    (map_zsmul _ (koszulSign (n * (p + 1))) _)).trans
                    ((smul_smul (koszulSign n) (koszulSign (n * (p + 1))) _).trans
                      ((congrArg (· • _) hmul1).trans
                        ((congrArg (koszulSign (n * p) • ·)
                          ((hcast_eq _ _ _).trans
                            ((map_sub _ _ _).trans
                              (congrArg₂ Sub.sub rfl
                                ((map_zsmul _ (koszulSign p) _).trans
                                  (congrArg (koszulSign p • ·) (hcast_eq _ _ _))))))).trans
                          ((smul_sub (koszulSign (n * p)) u1 (koszulSign p • u2)).trans
                            (congrArg (koszulSign (n * p) • u1 - ·)
                              ((smul_smul _ _ u2).trans (congrArg (· • u2) hmul2)))))))
                let hstep_eq :
                    ((internalHomDiff M I p (p + 1)).hom φ :
                      ∀ q : ℤ, M.X q →ₗ[A] I.X (q + (p + 1))) n x =
                      (internalHomStep M I (rfl : p + 1 = p + 1) φ) n x :=
                  congrArg
                    (fun (g : internalHomObj M I p ⟶ internalHomObj M I (p + 1)) =>
                      (g.hom φ : ∀ q : ℤ, M.X q →ₗ[A] I.X (q + (p + 1))) n x)
                    (dif_pos (rfl : p + 1 = p + 1))
                (congrArg₂ Sub.sub lhs1
                  ((congrArg (koszulSign n • ·)
                    (congrArg (degreeCast I _)
                      (congrArg (koszulSign (n * (p + 1)) • ·)
                        (congrArg (degreeCast I _) hstep_eq)))).trans lhs2)).trans
                  (sub_sub_cancel _ _)))
        hnm)

/-- A cochain complex of `A`-modules is bounded if its terms vanish outside a finite
interval `[a, b]` of cohomological degrees. -/
def IsBoundedComplex {A : Type*} [CommRing A]
    (K : CochainComplex (ModuleCat A) ℤ) : Prop :=
  ∃ a b : ℤ, ∀ n : ℤ, (n < a ∨ b < n) → CategoryTheory.Limits.IsZero (K.X n)

/-- A cochain complex of `A`-modules has bounded cohomology if its cohomology modules vanish
outside a finite interval `[a, b]` of degrees. -/
def HasBoundedCohomology {A : Type*} [CommRing A]
    (K : CochainComplex (ModuleCat A) ℤ) : Prop :=
  ∃ a b : ℤ, ∀ n : ℤ, (n < a ∨ b < n) → CategoryTheory.Limits.IsZero (K.homology n)

/-- A cochain complex of `A`-modules has finitely generated cohomology if `H^n(K)` is a
finitely generated `A`-module in every degree `n : Z`. -/
def HasFiniteCohomology {A : Type*} [CommRing A]
    (K : CochainComplex (ModuleCat A) ℤ) : Prop :=
  ∀ n : ℤ, Module.Finite A (K.homology n)

/-- A cochain complex of `A`-modules is bounded injective if it is bounded and every term is
an injective `A`-module. -/
def IsBoundedInjectiveComplex {A : Type*} [CommRing A]
    (I : CochainComplex (ModuleCat A) ℤ) : Prop :=
  IsBoundedComplex I ∧ ∀ n : ℤ, Module.Injective A (I.X n)

/-- A dualizing complex over a commutative ring `A` in `D(A)`: a cochain complex `R` with
bounded finitely generated cohomology, equipped with a bounded injective resolution `R -> I`
(witnessing finite injective dimension and computing `RHom_A(-, R)` as `Hom_A(-, I)`) such
that the canonical homothety morphism `A[0] -> RHom_A(R, R)` is an isomorphism in `D(A)`. -/
structure DualizingComplex (A : Type*) [CommRing A] [HasDerivedCategory (ModuleCat A)] where
  /-- The underlying cochain complex `R` of `A`-modules. -/
  complex : CochainComplex (ModuleCat A) ℤ
  /-- Every cohomology module `H^n(R)` is finitely generated over `A`. -/
  finiteCohomology : HasFiniteCohomology complex
  /-- The cohomology of `R` is bounded. -/
  boundedCohomology : HasBoundedCohomology complex
  /-- A bounded complex `I` of injective `A`-modules resolving `R`. -/
  injRes : CochainComplex (ModuleCat A) ℤ
  /-- Boundedness and termwise injectivity of `I`. -/
  boundedInjective : IsBoundedInjectiveComplex injRes
  /-- Resolution morphism `R -> I` inducing an isomorphism in `D(A)`. -/
  toInjRes : complex ⟶ injRes
  /-- The resolution morphism `R -> I` is an isomorphism in `D(A)`. -/
  isIso_toInjRes : CategoryTheory.IsIso (DerivedCategory.Q.map toInjRes)
  /-- The canonical homothety map `A[0] -> RHom_A(R, R)` is an isomorphism in `D(A)`. -/
  isIso_homothety : CategoryTheory.IsIso (DerivedCategory.Q.map (homothetyMap injRes))

/-- Let `A` be a commutative Noetherian ring with a dualizing complex `R`, and let
`D(-) = RHom_A(-, R)` be the associated dualizing functor on `D(A)`. If `M` is a bounded
complex of `A`-modules such that the canonical biduality morphism `M -> D(D(M))` is an
isomorphism in the derived category `D(A)`, must `M` have finitely generated cohomology? -/
theorem main :
    ∀ (A : Type) [CommRing A] [IsNoetherianRing A] [HasDerivedCategory (ModuleCat A)]
      (R : DualizingComplex A) (M : CochainComplex (ModuleCat A) ℤ),
      IsBoundedComplex M →
      CategoryTheory.IsIso (DerivedCategory.Q.map (bidualityMap R.injRes M)) →
      HasFiniteCohomology M := by
  sorry

end OMA.S_mo_165582
