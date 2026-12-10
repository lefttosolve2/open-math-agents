import OMAStatements.S_mo_359309

/-!
# Disproof of MathOverflow 359309 (Counting the image of a map of varieties via trace formula)

Source: https://mathoverflow.net/questions/359309
Credit: @shubhamphal

We refute the affirmative claim over every prime field `𝔽_p` (hence for arbitrarily large
characteristic and cardinality `Q₀`) using the finite free degree-4 Vieta morphism
`Spec B → Spec A` on affine 4-space `𝔸⁴` corresponding to factoring a monic quartic as
`(T - r)(T³ + a T² + b T + c) = T⁴ + e₀ T³ + e₁ T² + e₂ T + e₃`.
Its generic fiber has constant Galois group `S₄` (its Galois closure `Spec C = 𝔸⁴` is
geometrically integral over `𝔽_p`), and over every finite field `E` of cardinality `Q = |E|`
the exact image point count satisfies
`8 * |f(X(E))| = 5 Q⁴ + 2 Q³ - Q² + 2 Q`.
By power-sum decomposition of Frobenius traces over `AlgebraicClosure L` and Vandermonde
invertibility across `E = GaloisField p r` (`r ≥ 1`), the coefficient of `(p⁴)^r` forces
`8 * m = 5 * c` for an integer `m`, contradicting both `c = 1` and `c = deg(f) = 4`.
-/

open scoped TensorProduct

namespace MO359309Proof

noncomputable section

open Polynomial MvPolynomial

/-! ### Section 1: Affine 4-space Vieta morphism `Spec B → Spec A` and Galois closure `Spec C` -/

abbrev ARing (k : Type) [CommSemiring k] : Type := MvPolynomial (Fin 4) k

def BRing (k : Type) [CommSemiring k] : Type := MvPolynomial (Fin 4) k
def CRing (k : Type) [CommSemiring k] : Type := MvPolynomial (Fin 4) k

section Rings

variable (k : Type) [Field k]

instance : CommRing (BRing k) := inferInstanceAs (CommRing (MvPolynomial (Fin 4) k))
instance : IsDomain (BRing k) := inferInstanceAs (IsDomain (MvPolynomial (Fin 4) k))
instance : Algebra k (BRing k) := inferInstanceAs (Algebra k (MvPolynomial (Fin 4) k))
instance : Algebra.FiniteType k (BRing k) :=
  inferInstanceAs (Algebra.FiniteType k (MvPolynomial (Fin 4) k))
instance : Algebra.Smooth k (BRing k) :=
  ⟨inferInstanceAs (Algebra.FormallySmooth k (MvPolynomial (Fin 4) k)),
   inferInstanceAs (Algebra.FinitePresentation k (MvPolynomial (Fin 4) k))⟩

instance : Algebra.Smooth k (ARing k) :=
  ⟨inferInstanceAs (Algebra.FormallySmooth k (MvPolynomial (Fin 4) k)),
   inferInstanceAs (Algebra.FinitePresentation k (MvPolynomial (Fin 4) k))⟩

instance : CommRing (CRing k) := inferInstanceAs (CommRing (MvPolynomial (Fin 4) k))
instance : IsDomain (CRing k) := inferInstanceAs (IsDomain (MvPolynomial (Fin 4) k))
instance : Algebra k (CRing k) := inferInstanceAs (Algebra k (MvPolynomial (Fin 4) k))
instance : Algebra.FiniteType k (CRing k) :=
  inferInstanceAs (Algebra.FiniteType k (MvPolynomial (Fin 4) k))

def bX (i : Fin 4) : BRing k := MvPolynomial.X i
def cX (i : Fin 4) : CRing k := MvPolynomial.X i

def bToMv : BRing k ≃ₐ[k] MvPolynomial (Fin 4) k := AlgEquiv.refl
def cToMv : CRing k ≃ₐ[k] MvPolynomial (Fin 4) k := AlgEquiv.refl

lemma bToMv_bX (i : Fin 4) : bToMv k (bX k i) = MvPolynomial.X i := rfl
lemma cToMv_cX (i : Fin 4) : cToMv k (cX k i) = MvPolynomial.X i := rfl

lemma cRing_induction {P : CRing k → Prop}
    (hC : ∀ c : k, P (algebraMap k (CRing k) c))
    (hadd : ∀ p q : CRing k, P p → P q → P (p + q))
    (hmul : ∀ (p : CRing k) (i : Fin 4), P p → P (p * cX k i)) (x : CRing k) : P x := by
  have hx : (cToMv k).symm (cToMv k x) = x := (cToMv k).symm_apply_apply x
  rw [← hx]
  induction cToMv k x using MvPolynomial.induction_on with
  | C c =>
    have hc : (cToMv k).symm (MvPolynomial.C c) = algebraMap k (CRing k) c :=
      (cToMv k).symm.commutes c
    rw [hc]; exact hC c
  | add p q hp hq =>
    rw [map_add]; exact hadd _ _ hp hq
  | mul_X p i hp =>
    rw [map_mul]
    exact hmul _ i hp

/-- Vieta morphism `(r, a, b, c) ↦ (a - r, b - r a, c - r b, - r c)`. -/
def vietaHom : ARing k →ₐ[k] BRing k :=
  MvPolynomial.aeval (R := k) (S₁ := BRing k)
    ![bX k 1 - bX k 0, bX k 2 - bX k 0 * bX k 1, bX k 3 - bX k 0 * bX k 2, -bX k 0 * bX k 3]

/-- Splitting morphism `(x₀, x₁, x₂, x₃) ↦ (x₀, -(x₁+x₂+x₃), x₁x₂+x₁x₃+x₂x₃, -x₁x₂x₃)`. -/
def splitHom : BRing k →ₐ[k] CRing k :=
  (MvPolynomial.aeval (R := k) (S₁ := CRing k)
    ![cX k 0, -(cX k 1 + cX k 2 + cX k 3),
      cX k 1 * cX k 2 + cX k 1 * cX k 3 + cX k 2 * cX k 3,
      -(cX k 1 * cX k 2 * cX k 3)]).comp (bToMv k).toAlgHom

/-- Composite elementary symmetric morphism `A → C`. -/
def elemSymHom : ARing k →ₐ[k] CRing k :=
  (splitHom k).comp (vietaHom k)

instance instAlgAB : Algebra (ARing k) (BRing k) := (vietaHom k).toRingHom.toAlgebra
instance instAlgBC : Algebra (BRing k) (CRing k) := (splitHom k).toRingHom.toAlgebra
instance instAlgAC : Algebra (ARing k) (CRing k) := (elemSymHom k).toRingHom.toAlgebra

instance : IsScalarTower k (ARing k) (BRing k) :=
  IsScalarTower.of_algebraMap_eq fun c => ((vietaHom k).commutes c).symm

instance : IsScalarTower k (BRing k) (CRing k) :=
  IsScalarTower.of_algebraMap_eq fun c => ((splitHom k).commutes c).symm

instance : IsScalarTower k (ARing k) (CRing k) :=
  IsScalarTower.of_algebraMap_eq fun c => ((elemSymHom k).commutes c).symm

instance : IsScalarTower (ARing k) (BRing k) (CRing k) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

lemma isDomain_tensor_mvPoly (E : Type) [Field E] [Algebra k E] :
    IsDomain (E ⊗[k] MvPolynomial (Fin 4) k) :=
  Function.Injective.isDomain
    (MvPolynomial.algebraTensorAlgEquiv k E (σ := Fin 4)).toRingHom
    (MvPolynomial.algebraTensorAlgEquiv k E (σ := Fin 4)).injective

lemma vietaHom_X0 : vietaHom k (MvPolynomial.X 0) = bX k 1 - bX k 0 := by simp [vietaHom]
lemma vietaHom_X1 : vietaHom k (MvPolynomial.X 1) = bX k 2 - bX k 0 * bX k 1 := by simp [vietaHom]
lemma vietaHom_X2 : vietaHom k (MvPolynomial.X 2) = bX k 3 - bX k 0 * bX k 2 := by simp [vietaHom]
lemma vietaHom_X3 : vietaHom k (MvPolynomial.X 3) = -bX k 0 * bX k 3 := by simp [vietaHom]

lemma splitHom_X0 : splitHom k (bX k 0) = cX k 0 := by
  simp [splitHom, bToMv_bX]
lemma splitHom_X1 : splitHom k (bX k 1) = -(cX k 1 + cX k 2 + cX k 3) := by
  simp [splitHom, bToMv_bX]
lemma splitHom_X2 : splitHom k (bX k 2) =
    cX k 1 * cX k 2 + cX k 1 * cX k 3 + cX k 2 * cX k 3 := by
  simp [splitHom, bToMv_bX]
lemma splitHom_X3 : splitHom k (bX k 3) = -(cX k 1 * cX k 2 * cX k 3) := by
  simp [splitHom, bToMv_bX]

lemma elemSymHom_X0 : elemSymHom k (MvPolynomial.X 0) =
    -(cX k 0 + cX k 1 + cX k 2 + cX k 3) := by
  simp only [elemSymHom, AlgHom.comp_apply, vietaHom_X0, map_sub, splitHom_X0, splitHom_X1]
  ring

lemma elemSymHom_X1 : elemSymHom k (MvPolynomial.X 1) =
    cX k 0 * cX k 1 + cX k 0 * cX k 2 + cX k 0 * cX k 3 +
      cX k 1 * cX k 2 + cX k 1 * cX k 3 + cX k 2 * cX k 3 := by
  simp only [elemSymHom, AlgHom.comp_apply, vietaHom_X1, map_sub, map_mul, splitHom_X0,
    splitHom_X1, splitHom_X2]
  ring

lemma elemSymHom_X2 : elemSymHom k (MvPolynomial.X 2) =
    -(cX k 0 * cX k 1 * cX k 2 + cX k 0 * cX k 1 * cX k 3 +
      cX k 0 * cX k 2 * cX k 3 + cX k 1 * cX k 2 * cX k 3) := by
  simp only [elemSymHom, AlgHom.comp_apply, vietaHom_X2, map_sub, map_mul, splitHom_X0,
    splitHom_X2, splitHom_X3]
  ring

lemma elemSymHom_X3 : elemSymHom k (MvPolynomial.X 3) =
    cX k 0 * cX k 1 * cX k 2 * cX k 3 := by
  simp only [elemSymHom, AlgHom.comp_apply, vietaHom_X3, map_mul, map_neg, splitHom_X0, splitHom_X3]
  ring

/-! ### Section 2: `BRing k ≃ₐ[ARing k] AdjoinRoot (genericQuartic k)` -/

def genericQuartic : Polynomial (ARing k) :=
  Polynomial.X ^ 4 +
    (Polynomial.C (MvPolynomial.X 0) * Polynomial.X ^ 3 +
      Polynomial.C (MvPolynomial.X 1) * Polynomial.X ^ 2 +
      Polynomial.C (MvPolynomial.X 2) * Polynomial.X +
      Polynomial.C (MvPolynomial.X 3))

lemma genericQuartic_monic : (genericQuartic k).Monic := by
  unfold genericQuartic
  have h1 : (Polynomial.C (MvPolynomial.X (0 : Fin 4) : ARing k) * Polynomial.X ^ 3 +
      Polynomial.C (MvPolynomial.X 1) * Polynomial.X ^ 2 +
      Polynomial.C (MvPolynomial.X 2) * Polynomial.X +
      Polynomial.C (MvPolynomial.X 3)).degree <
      (Polynomial.X ^ 4 : Polynomial (ARing k)).degree := by
    rw [Polynomial.degree_X_pow]
    compute_degree!
  exact (Polynomial.monic_X_pow 4).add_of_left h1

lemma genericQuartic_natDegree : (genericQuartic k).natDegree = 4 := by
  unfold genericQuartic
  compute_degree!

lemma aeval_X0_genericQuartic :
    Polynomial.aeval (bX k 0) (genericQuartic k) = 0 := by
  simp only [genericQuartic, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  change bX k 0 ^ 4 + (vietaHom k (MvPolynomial.X 0) * bX k 0 ^ 3 +
      vietaHom k (MvPolynomial.X 1) * bX k 0 ^ 2 +
      vietaHom k (MvPolynomial.X 2) * bX k 0 + vietaHom k (MvPolynomial.X 3)) = 0
  rw [vietaHom_X0, vietaHom_X1, vietaHom_X2, vietaHom_X3]
  ring

lemma eval₂_X0_genericQuartic :
    Polynomial.eval₂ (algebraMap (ARing k) (BRing k)) (bX k 0) (genericQuartic k) = 0 := by
  simpa [Polynomial.aeval_def] using aeval_X0_genericQuartic k

def adjoinToB : AdjoinRoot (genericQuartic k) →ₐ[ARing k] BRing k :=
  { AdjoinRoot.lift (algebraMap (ARing k) (BRing k)) (bX k 0) (eval₂_X0_genericQuartic k) with
    commutes' := fun _ => AdjoinRoot.lift_of (eval₂_X0_genericQuartic k) }

lemma adjoinToB_root : adjoinToB k (AdjoinRoot.root (genericQuartic k)) = bX k 0 :=
  AdjoinRoot.lift_root (eval₂_X0_genericQuartic k)

def bToAdjoinK : BRing k →ₐ[k] AdjoinRoot (genericQuartic k) :=
  let r : AdjoinRoot (genericQuartic k) := AdjoinRoot.root (genericQuartic k)
  let e0 : AdjoinRoot (genericQuartic k) := AdjoinRoot.of (genericQuartic k) (MvPolynomial.X 0)
  let e1 : AdjoinRoot (genericQuartic k) := AdjoinRoot.of (genericQuartic k) (MvPolynomial.X 1)
  let e2 : AdjoinRoot (genericQuartic k) := AdjoinRoot.of (genericQuartic k) (MvPolynomial.X 2)
  (MvPolynomial.aeval (R := k) (S₁ := AdjoinRoot (genericQuartic k))
    ![r, e0 + r, e1 + e0 * r + r ^ 2, e2 + e1 * r + e0 * r ^ 2 + r ^ 3]).comp (bToMv k).toAlgHom

lemma bToAdjoinK_X0 : bToAdjoinK k (bX k 0) = AdjoinRoot.root (genericQuartic k) := by
  simp [bToAdjoinK, bToMv_bX]

lemma bToAdjoinK_X1 : bToAdjoinK k (bX k 1) =
    AdjoinRoot.of (genericQuartic k) (MvPolynomial.X 0) + AdjoinRoot.root (genericQuartic k) := by
  simp [bToAdjoinK, bToMv_bX]

lemma bToAdjoinK_X2 : bToAdjoinK k (bX k 2) =
    AdjoinRoot.of (genericQuartic k) (MvPolynomial.X 1) +
      AdjoinRoot.of (genericQuartic k) (MvPolynomial.X 0) * AdjoinRoot.root (genericQuartic k) +
      AdjoinRoot.root (genericQuartic k) ^ 2 := by
  simp [bToAdjoinK, bToMv_bX]

lemma bToAdjoinK_X3 : bToAdjoinK k (bX k 3) =
    AdjoinRoot.of (genericQuartic k) (MvPolynomial.X 2) +
      AdjoinRoot.of (genericQuartic k) (MvPolynomial.X 1) * AdjoinRoot.root (genericQuartic k) +
      AdjoinRoot.of (genericQuartic k) (MvPolynomial.X 0) *
        AdjoinRoot.root (genericQuartic k) ^ 2 +
      AdjoinRoot.root (genericQuartic k) ^ 3 := by
  simp [bToAdjoinK, bToMv_bX]

lemma bToAdjoinK_commutes (a : ARing k) :
    bToAdjoinK k (algebraMap (ARing k) (BRing k) a) = AdjoinRoot.of (genericQuartic k) a := by
  have hcomp : (bToAdjoinK k).comp (vietaHom k) =
      IsScalarTower.toAlgHom k (ARing k) (AdjoinRoot (genericQuartic k)) := by
    apply MvPolynomial.algHom_ext
    intro i
    have hroot : (AdjoinRoot.root (genericQuartic k)) ^ 4 +
        (AdjoinRoot.of (genericQuartic k) (MvPolynomial.X 0) *
          (AdjoinRoot.root (genericQuartic k)) ^ 3 +
        AdjoinRoot.of (genericQuartic k) (MvPolynomial.X 1) *
          (AdjoinRoot.root (genericQuartic k)) ^ 2 +
        AdjoinRoot.of (genericQuartic k) (MvPolynomial.X 2) *
          AdjoinRoot.root (genericQuartic k) +
        AdjoinRoot.of (genericQuartic k) (MvPolynomial.X 3)) = 0 := by
      have h0 : Polynomial.eval₂ (AdjoinRoot.of (genericQuartic k))
          (AdjoinRoot.root (genericQuartic k)) (genericQuartic k) = 0 :=
        AdjoinRoot.eval₂_root (genericQuartic k)
      conv at h0 => arg 1; arg 3; unfold genericQuartic
      simpa only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C] using h0
    fin_cases i
    · change bToAdjoinK k (vietaHom k (MvPolynomial.X 0)) =
        AdjoinRoot.of (genericQuartic k) (MvPolynomial.X 0)
      rw [vietaHom_X0, map_sub, bToAdjoinK_X1, bToAdjoinK_X0]; ring
    · change bToAdjoinK k (vietaHom k (MvPolynomial.X 1)) =
        AdjoinRoot.of (genericQuartic k) (MvPolynomial.X 1)
      rw [vietaHom_X1, map_sub, map_mul, bToAdjoinK_X2, bToAdjoinK_X1, bToAdjoinK_X0]; ring
    · change bToAdjoinK k (vietaHom k (MvPolynomial.X 2)) =
        AdjoinRoot.of (genericQuartic k) (MvPolynomial.X 2)
      rw [vietaHom_X2, map_sub, map_mul, bToAdjoinK_X3, bToAdjoinK_X2, bToAdjoinK_X0]; ring
    · change bToAdjoinK k (vietaHom k (MvPolynomial.X 3)) =
        AdjoinRoot.of (genericQuartic k) (MvPolynomial.X 3)
      rw [vietaHom_X3, map_mul, map_neg, bToAdjoinK_X0, bToAdjoinK_X3]
      linear_combination -hroot
  exact AlgHom.congr_fun hcomp a

def bToAdjoin : BRing k →ₐ[ARing k] AdjoinRoot (genericQuartic k) :=
  { (bToAdjoinK k).toRingHom with commutes' := bToAdjoinK_commutes k }

lemma bToAdjoin_comp_adjoinToB :
    (bToAdjoin k).comp (adjoinToB k) = AlgHom.id (ARing k) (AdjoinRoot (genericQuartic k)) := by
  apply AdjoinRoot.algHom_ext
  change bToAdjoinK k (adjoinToB k (AdjoinRoot.root (genericQuartic k))) =
    AdjoinRoot.root (genericQuartic k)
  rw [adjoinToB_root, bToAdjoinK_X0]

lemma adjoinToB_comp_bToAdjoin :
    (adjoinToB k).comp (bToAdjoin k) = AlgHom.id (ARing k) (BRing k) := by
  apply AlgHom.coe_ringHom_injective
  have hk : ((adjoinToB k).restrictScalars k).comp
      ((bToAdjoinK k).comp (bToMv k).symm.toAlgHom) = (bToMv k).symm.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    change adjoinToB k (bToAdjoinK k (bX k i)) = bX k i
    fin_cases i
    · change adjoinToB k (bToAdjoinK k (bX k 0)) = bX k 0
      rw [bToAdjoinK_X0, adjoinToB_root]
    · change adjoinToB k (bToAdjoinK k (bX k 1)) = bX k 1
      rw [bToAdjoinK_X1, map_add, adjoinToB_root]
      have hof : adjoinToB k (AdjoinRoot.of (genericQuartic k) (MvPolynomial.X 0)) =
          vietaHom k (MvPolynomial.X 0) := (adjoinToB k).commutes _
      rw [hof, vietaHom_X0]; ring
    · change adjoinToB k (bToAdjoinK k (bX k 2)) = bX k 2
      rw [bToAdjoinK_X2, map_add, map_add, map_mul, map_pow, adjoinToB_root]
      have h0 : adjoinToB k (AdjoinRoot.of (genericQuartic k) (MvPolynomial.X 0)) =
          vietaHom k (MvPolynomial.X 0) := (adjoinToB k).commutes _
      have h1 : adjoinToB k (AdjoinRoot.of (genericQuartic k) (MvPolynomial.X 1)) =
          vietaHom k (MvPolynomial.X 1) := (adjoinToB k).commutes _
      rw [h0, h1, vietaHom_X0, vietaHom_X1]; ring
    · change adjoinToB k (bToAdjoinK k (bX k 3)) = bX k 3
      rw [bToAdjoinK_X3, map_add, map_add, map_add, map_mul, map_mul, map_pow, map_pow,
        adjoinToB_root]
      have h0 : adjoinToB k (AdjoinRoot.of (genericQuartic k) (MvPolynomial.X 0)) =
          vietaHom k (MvPolynomial.X 0) := (adjoinToB k).commutes _
      have h1 : adjoinToB k (AdjoinRoot.of (genericQuartic k) (MvPolynomial.X 1)) =
          vietaHom k (MvPolynomial.X 1) := (adjoinToB k).commutes _
      have h2 : adjoinToB k (AdjoinRoot.of (genericQuartic k) (MvPolynomial.X 2)) =
          vietaHom k (MvPolynomial.X 2) := (adjoinToB k).commutes _
      rw [h0, h1, h2, vietaHom_X0, vietaHom_X1, vietaHom_X2]; ring
  ext x
  change adjoinToB k (bToAdjoinK k x) = x
  have := AlgHom.congr_fun hk (bToMv k x)
  simpa using this

def bEquivAdjoinRoot : BRing k ≃ₐ[ARing k] AdjoinRoot (genericQuartic k) :=
  AlgEquiv.ofAlgHom (bToAdjoin k) (adjoinToB k)
    (bToAdjoin_comp_adjoinToB k) (adjoinToB_comp_bToAdjoin k)

lemma bRing_finite : Module.Finite (ARing k) (BRing k) := by
  let pb := AdjoinRoot.powerBasis' (genericQuartic_monic k)
  have : Module.Finite (ARing k) (AdjoinRoot (genericQuartic k)) := Module.Finite.of_basis pb.basis
  exact Module.Finite.equiv ((bEquivAdjoinRoot k).symm.toLinearEquiv)

lemma bRing_free : Module.Free (ARing k) (BRing k) := by
  let pb := AdjoinRoot.powerBasis' (genericQuartic_monic k)
  have : Module.Free (ARing k) (AdjoinRoot (genericQuartic k)) := Module.Free.of_basis pb.basis
  exact Module.Free.of_equiv (bEquivAdjoinRoot k).symm.toLinearEquiv

lemma bRing_finrank : Module.finrank (ARing k) (BRing k) = 4 := by
  let pb := AdjoinRoot.powerBasis' (genericQuartic_monic k)
  have h1 : Module.finrank (ARing k) (BRing k) =
      Module.finrank (ARing k) (AdjoinRoot (genericQuartic k)) :=
    LinearEquiv.finrank_eq (bEquivAdjoinRoot k).toLinearEquiv
  rw [h1, Module.finrank_eq_card_basis pb.basis, Fintype.card_fin]
  simpa [pb] using genericQuartic_natDegree k

/-! ### Section 3: Constant generic Galois group of `A → B` via `CRing k` -/

lemma aeval_X_genericQuartic_C (i : Fin 4) :
    Polynomial.aeval (cX k i) (genericQuartic k) = 0 := by
  fin_cases i
  · change Polynomial.aeval (cX k 0) (genericQuartic k) = 0
    simp only [genericQuartic, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change cX k 0 ^ 4 + (elemSymHom k (MvPolynomial.X 0) * cX k 0 ^ 3 +
      elemSymHom k (MvPolynomial.X 1) * cX k 0 ^ 2 +
      elemSymHom k (MvPolynomial.X 2) * cX k 0 + elemSymHom k (MvPolynomial.X 3)) = 0
    rw [elemSymHom_X0, elemSymHom_X1, elemSymHom_X2, elemSymHom_X3]; ring
  · change Polynomial.aeval (cX k 1) (genericQuartic k) = 0
    simp only [genericQuartic, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change cX k 1 ^ 4 + (elemSymHom k (MvPolynomial.X 0) * cX k 1 ^ 3 +
      elemSymHom k (MvPolynomial.X 1) * cX k 1 ^ 2 +
      elemSymHom k (MvPolynomial.X 2) * cX k 1 + elemSymHom k (MvPolynomial.X 3)) = 0
    rw [elemSymHom_X0, elemSymHom_X1, elemSymHom_X2, elemSymHom_X3]; ring
  · change Polynomial.aeval (cX k 2) (genericQuartic k) = 0
    simp only [genericQuartic, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change cX k 2 ^ 4 + (elemSymHom k (MvPolynomial.X 0) * cX k 2 ^ 3 +
      elemSymHom k (MvPolynomial.X 1) * cX k 2 ^ 2 +
      elemSymHom k (MvPolynomial.X 2) * cX k 2 + elemSymHom k (MvPolynomial.X 3)) = 0
    rw [elemSymHom_X0, elemSymHom_X1, elemSymHom_X2, elemSymHom_X3]; ring
  · change Polynomial.aeval (cX k 3) (genericQuartic k) = 0
    simp only [genericQuartic, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change cX k 3 ^ 4 + (elemSymHom k (MvPolynomial.X 0) * cX k 3 ^ 3 +
      elemSymHom k (MvPolynomial.X 1) * cX k 3 ^ 2 +
      elemSymHom k (MvPolynomial.X 2) * cX k 3 + elemSymHom k (MvPolynomial.X 3)) = 0
    rw [elemSymHom_X0, elemSymHom_X1, elemSymHom_X2, elemSymHom_X3]; ring

lemma cRing_isIntegral : Algebra.IsIntegral (ARing k) (CRing k) := by
  refine ⟨fun p => ?_⟩
  refine cRing_induction k (P := fun x => IsIntegral (ARing k) x)
    (fun c => ?_) (fun _ _ hp hq => hp.add hq) (fun _ i hp => ?_) p
  · rw [IsScalarTower.algebraMap_apply k (ARing k) (CRing k) c]
    exact isIntegral_algebraMap
  · exact hp.mul ⟨genericQuartic k, genericQuartic_monic k, aeval_X_genericQuartic_C k i⟩

lemma cRing_finite : Module.Finite (ARing k) (CRing k) := by
  have : Algebra.IsIntegral (ARing k) (CRing k) := cRing_isIntegral k
  have : Algebra.FiniteType (ARing k) (CRing k) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k (ARing k) (CRing k)
  exact Algebra.IsIntegral.finite

lemma prod_four_X_sub_C {R : Type*} [CommRing R] (α : Fin 4 → R) :
    (∏ i : Fin 4, (Polynomial.X - Polynomial.C (α i))) =
      Polynomial.X ^ 4 +
        (Polynomial.C (-(α 0 + α 1 + α 2 + α 3)) * Polynomial.X ^ 3 +
        Polynomial.C (α 0 * α 1 + α 0 * α 2 + α 0 * α 3 +
          α 1 * α 2 + α 1 * α 3 + α 2 * α 3) * Polynomial.X ^ 2 +
        Polynomial.C (-(α 0 * α 1 * α 2 + α 0 * α 1 * α 3 +
          α 0 * α 2 * α 3 + α 1 * α 2 * α 3)) * Polynomial.X +
        Polynomial.C (α 0 * α 1 * α 2 * α 3)) := by
  rw [Fin.prod_univ_four]
  simp only [map_add, map_mul, map_neg]
  ring

lemma elemSymHom_injective : Function.Injective (elemSymHom k) := by
  let K := FractionRing (ARing k)
  let PK : Polynomial K := (genericQuartic k).map (algebraMap (ARing k) K)
  let S := PK.SplittingField
  have hPK_monic : PK.Monic := (genericQuartic_monic k).map _
  have hPK_deg : PK.natDegree = 4 := by
    rw [Polynomial.Monic.natDegree_map (genericQuartic_monic k), genericQuartic_natDegree k]
  let PS : Polynomial S := PK.map (algebraMap K S)
  have hPS_monic : PS.Monic := hPK_monic.map _
  have hPS_splits : PS.Splits := Polynomial.SplittingField.splits PK
  have hPS_deg : PS.natDegree = 4 := by
    rw [Polynomial.Monic.natDegree_map hPK_monic, hPK_deg]
  have hcard_roots : PS.roots.card = 4 := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hPS_splits, hPS_deg]
  have hlen : PS.roots.toList.length = 4 := by
    rw [Multiset.length_toList, hcard_roots]
  let α : Fin 4 → S := fun i => PS.roots.toList.get (i.cast hlen.symm)
  have hprod : (∏ i : Fin 4, (Polynomial.X - Polynomial.C (α i))) = PS := by
    have h1 : (PS.roots.map fun a => Polynomial.X - Polynomial.C a).prod = PS :=
      Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hPS_monic
        (hcard_roots.trans hPS_deg.symm)
    rw [← h1]
    have h2 : (∏ i : Fin 4, (Polynomial.X - Polynomial.C (α i))) =
        (PS.roots.toList.map fun a => Polynomial.X - Polynomial.C a).prod := by
      rw [← List.prod_ofFn]
      congr 1
      apply List.ext_getElem
      · simp [hlen]
      · intro n hn1 hn2
        simp only [List.length_ofFn] at hn1
        interval_cases n <;> simp [α]
    rw [h2, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
  have hPS_eq : PS = Polynomial.X ^ 4 +
      (Polynomial.C (algebraMap K S (algebraMap (ARing k) K (MvPolynomial.X 0))) *
        Polynomial.X ^ 3 +
      Polynomial.C (algebraMap K S (algebraMap (ARing k) K (MvPolynomial.X 1))) *
        Polynomial.X ^ 2 +
      Polynomial.C (algebraMap K S (algebraMap (ARing k) K (MvPolynomial.X 2))) *
        Polynomial.X +
      Polynomial.C (algebraMap K S (algebraMap (ARing k) K (MvPolynomial.X 3)))) := by
    simp only [PS, PK, genericQuartic, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C]
  let _ : Algebra k S := ((algebraMap K S).comp (algebraMap k K)).toAlgebra
  let ev : CRing k →ₐ[k] S := (MvPolynomial.aeval α).comp (cToMv k).toAlgHom
  have hAS_comm : ∀ c : k, ((algebraMap K S).comp (algebraMap (ARing k) K))
      (algebraMap k (ARing k) c) = algebraMap k S c := fun c => by
    change algebraMap K S (algebraMap (ARing k) K (algebraMap k (ARing k) c)) =
      algebraMap K S (algebraMap k K c)
    rw [← IsScalarTower.algebraMap_apply k (ARing k) K c]
  let mapAS : ARing k →ₐ[k] S :=
    { (algebraMap K S).comp (algebraMap (ARing k) K) with commutes' := hAS_comm }
  have hcomp : ev.comp (elemSymHom k) = mapAS := by
    apply MvPolynomial.algHom_ext
    intro i
    have hEq := (prod_four_X_sub_C α).symm.trans (hprod.trans hPS_eq)
    have hevX : ∀ j : Fin 4, ev (cX k j) = α j := fun j => by simp [ev, cToMv_cX]
    fin_cases i
    · have hc := congrArg (fun p => p.coeff 3) hEq
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at hc
      norm_num at hc
      change ev (elemSymHom k (MvPolynomial.X 0)) = mapAS (MvPolynomial.X 0)
      rw [elemSymHom_X0, map_neg, map_add, map_add, map_add, hevX, hevX, hevX, hevX]
      linear_combination hc
    · have hc := congrArg (fun p => p.coeff 2) hEq
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at hc
      norm_num at hc
      change ev (elemSymHom k (MvPolynomial.X 1)) = mapAS (MvPolynomial.X 1)
      rw [elemSymHom_X1]
      simp only [map_add, map_mul, hevX]
      linear_combination hc
    · have hc := congrArg (fun p => p.coeff 1) hEq
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at hc
      norm_num at hc
      change ev (elemSymHom k (MvPolynomial.X 2)) = mapAS (MvPolynomial.X 2)
      rw [elemSymHom_X2]
      simp only [map_neg, map_add, map_mul, hevX]
      linear_combination hc
    · have hc := congrArg (fun p => p.coeff 0) hEq
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at hc
      norm_num at hc
      change ev (elemSymHom k (MvPolynomial.X 3)) = mapAS (MvPolynomial.X 3)
      rw [elemSymHom_X3]
      simp only [map_mul, hevX]
      linear_combination hc
  have hinj_AS : Function.Injective mapAS :=
    (algebraMap K S).injective.comp (IsFractionRing.injective (ARing k) K)
  have hinj_comp : Function.Injective (ev.comp (elemSymHom k)) := by
    rw [hcomp]
    exact hinj_AS
  exact Function.Injective.of_comp (f := ev) hinj_comp

lemma splitHom_injective : Function.Injective (splitHom k) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro b hb
  by_contra hb0
  have : Module.Finite (ARing k) (BRing k) := bRing_finite k
  have hint : IsIntegral (ARing k) b := Algebra.IsIntegral.isIntegral b
  obtain ⟨P, hP_monic, hPb⟩ := hint
  have hex : ∃ n : ℕ, ∃ Q : Polynomial (ARing k), Q.natDegree = n ∧ Q ≠ 0 ∧
      Polynomial.aeval b Q = 0 :=
    ⟨P.natDegree, P, rfl, hP_monic.ne_zero, hPb⟩
  let n := Nat.find hex
  obtain ⟨Q, hQdeg, hQne, hQb⟩ := Nat.find_spec hex
  have hQ0 : Q.coeff 0 ≠ 0 := by
    intro h0
    have hX : Polynomial.X ∣ Q := Polynomial.X_dvd_iff.mpr h0
    obtain ⟨Q', rfl⟩ := hX
    have hQ'ne : Q' ≠ 0 := right_ne_zero_of_mul hQne
    have hQ'b : Polynomial.aeval b Q' = 0 := by
      have hmul : b * Polynomial.aeval b Q' = 0 := by
        simpa [map_mul] using hQb
      exact (mul_eq_zero.mp hmul).resolve_left hb0
    have hlt : Q'.natDegree < n := by
      dsimp only [n]
      rw [← hQdeg, Polynomial.natDegree_X_mul hQ'ne]
      omega
    exact Nat.find_min hex hlt ⟨Q', rfl, hQ'ne, hQ'b⟩
  have h0C : splitHom k (Polynomial.aeval b Q) = 0 := by rw [hQb, map_zero]
  have hmap : splitHom k (Polynomial.aeval b Q) = elemSymHom k (Q.coeff 0) := by
    have h1 : ∀ R : Polynomial (ARing k),
        splitHom k (Polynomial.aeval b R) =
          Polynomial.eval₂ (elemSymHom k).toRingHom (splitHom k b) R := by
      intro R
      rw [Polynomial.aeval_def]
      exact Polynomial.hom_eval₂ R (algebraMap (ARing k) (BRing k)) (splitHom k).toRingHom b
    rw [h1, hb, Polynomial.eval₂_at_zero]
    rfl
  rw [hmap] at h0C
  exact hQ0 (elemSymHom_injective k (h0C.trans (map_zero _).symm))

lemma hasConstantGenericGaloisGroup_vieta :
    OMA.S_mo_359309.HasConstantGenericGaloisGroup k (ARing k) (BRing k) := by
  refine ⟨CRing k, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ?_, cRing_finite k, elemSymHom_injective k,
    splitHom_injective k, ?_⟩
  · intro E _ _
    exact isDomain_tensor_mvPoly k E
  · let K := FractionRing (ARing k)
    let M := FractionRing (CRing k)
    have hle : nonZeroDivisors (ARing k) ≤
        Submonoid.comap (algebraMap (ARing k) (CRing k)) (nonZeroDivisors (CRing k)) := by
      intro a ha
      rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
      intro h0
      exact mem_nonZeroDivisors_iff_ne_zero.mp ha
        (elemSymHom_injective k (h0.trans (map_zero _).symm))
    let mapKM : K →+* M := IsLocalization.map M (algebraMap (ARing k) (CRing k)) hle
    let _ : Algebra K M := mapKM.toAlgebra
    have hcompat : ∀ a : ARing k,
        algebraMap K M (algebraMap (ARing k) K a) =
          algebraMap (CRing k) M (algebraMap (ARing k) (CRing k) a) := fun a =>
      IsLocalization.map_eq hle a
    refine ⟨inferInstance, hcompat, ?_⟩
    let PK : Polynomial K := (genericQuartic k).map (algebraMap (ARing k) K)
    let xM : Fin 4 → M := fun i => algebraMap (CRing k) M (cX k i)
    have hPM : PK.map (algebraMap K M) = ∏ i : Fin 4, (Polynomial.X - Polynomial.C (xM i)) := by
      rw [prod_four_X_sub_C xM]
      simp only [PK, genericQuartic, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, hcompat]
      have h0 : algebraMap (ARing k) (CRing k) (MvPolynomial.X 0) =
          -(cX k 0 + cX k 1 + cX k 2 + cX k 3) := elemSymHom_X0 k
      have h1 : algebraMap (ARing k) (CRing k) (MvPolynomial.X 1) =
          cX k 0 * cX k 1 + cX k 0 * cX k 2 + cX k 0 * cX k 3 +
            cX k 1 * cX k 2 + cX k 1 * cX k 3 + cX k 2 * cX k 3 := elemSymHom_X1 k
      have h2 : algebraMap (ARing k) (CRing k) (MvPolynomial.X 2) =
          -(cX k 0 * cX k 1 * cX k 2 + cX k 0 * cX k 1 * cX k 3 +
            cX k 0 * cX k 2 * cX k 3 + cX k 1 * cX k 2 * cX k 3) := elemSymHom_X2 k
      have h3 : algebraMap (ARing k) (CRing k) (MvPolynomial.X 3) =
          cX k 0 * cX k 1 * cX k 2 * cX k 3 := elemSymHom_X3 k
      rw [h0, h1, h2, h3]
      simp only [xM, map_add, map_mul, map_neg]
    have hxM_inj : Function.Injective xM :=
      (IsFractionRing.injective (CRing k) M).comp MvPolynomial.X_injective
    have hsepM : (PK.map (algebraMap K M)).Separable := by
      rw [hPM]
      exact Polynomial.separable_prod_X_sub_C_iff.mpr hxM_inj
    have hsepK : PK.Separable := (Polynomial.separable_map (algebraMap K M)).mp hsepM
    have : Polynomial.IsSplittingField K M PK := by
      refine ⟨?_, ?_⟩
      · rw [hPM]
        exact Polynomial.Splits.prod fun i _ => Polynomial.Splits.X_sub_C (xM i)
      · rw [eq_top_iff]
        intro z _
        let S : Subalgebra K M := Algebra.adjoin K (PK.rootSet M)
        have hx_mem : ∀ i : Fin 4, xM i ∈ S := by
          intro i
          apply Algebra.subset_adjoin
          rw [Polynomial.mem_rootSet_of_ne ((genericQuartic_monic k).map _).ne_zero]
          have h1 : Polynomial.aeval (xM i) PK = (PK.map (algebraMap K M)).eval (xM i) := by
            rw [Polynomial.aeval_def, Polynomial.eval_map]
          rw [h1, hPM, Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
        have hC_mem : ∀ c : CRing k, algebraMap (CRing k) M c ∈ S := by
          intro c
          refine cRing_induction k (P := fun x => algebraMap (CRing k) M x ∈ S)
            (fun a => ?_) (fun p q hp hq => ?_) (fun p i hp => ?_) c
          · have ha : algebraMap (CRing k) M (algebraMap k (CRing k) a) =
                algebraMap K M (algebraMap (ARing k) K (algebraMap k (ARing k) a)) := by
              rw [hcompat, ← IsScalarTower.algebraMap_apply k (ARing k) (CRing k) a]
            rw [ha]
            exact S.algebraMap_mem _
          · rw [map_add]
            exact S.add_mem hp hq
          · rw [map_mul]
            exact S.mul_mem hp (hx_mem i)
        have hS_int : Algebra.IsIntegral K S := by
          refine ⟨fun ⟨w, hw⟩ => ?_⟩
          have hw_int : IsIntegral K w := by
            induction hw using Algebra.adjoin_induction with
            | mem y hy =>
              rw [Polynomial.mem_rootSet_of_ne ((genericQuartic_monic k).map _).ne_zero] at hy
              exact ⟨PK, (genericQuartic_monic k).map _, hy⟩
            | algebraMap r => exact isIntegral_algebraMap
            | add _ _ _ _ ih1 ih2 => exact ih1.add ih2
            | mul _ _ _ _ ih1 ih2 => exact ih1.mul ih2
          exact (isIntegral_algHom_iff S.val Subtype.val_injective).mp hw_int
        have hS_inv : ∀ w ∈ S, w⁻¹ ∈ S := by
          intro w hw
          by_cases hw0 : w = 0
          · rw [hw0, inv_zero]; exact S.zero_mem
          · have hfield : IsField S :=
              (Algebra.IsIntegral.isField_iff_isField (R := K) (S := S)
                (algebraMap K S).injective).mp (Field.toIsField K)
            obtain ⟨⟨v, hv⟩, hvw⟩ := hfield.mul_inv_cancel (show (⟨w, hw⟩ : S) ≠ 0 by
              intro h; exact hw0 (congrArg Subtype.val h))
            have hv_eq : v = w⁻¹ := eq_inv_of_mul_eq_one_right (congrArg Subtype.val hvw)
            rwa [← hv_eq]
        obtain ⟨⟨num, den⟩, hsurj⟩ := IsLocalization.surj (nonZeroDivisors (CRing k)) z
        have hden : (algebraMap (CRing k) M den) ≠ 0 := by
          intro h0
          exact mem_nonZeroDivisors_iff_ne_zero.mp den.2
            ((IsFractionRing.injective (CRing k) M) (h0.trans (map_zero _).symm))
        have hz_eq : z = algebraMap (CRing k) M num * (algebraMap (CRing k) M den)⁻¹ :=
          (eq_mul_inv_iff_mul_eq₀ hden).mpr hsurj
        rw [hz_eq]
        exact S.mul_mem (hC_mem num) (hS_inv _ (hC_mem den))
    exact IsGalois.of_separable_splitting_field hsepK

end Rings

/-! ### Section 4: Exact finite-field count `8 * N(Q) = 5 Q⁴ + 2 Q³ - Q² + 2 Q` -/

section FiniteFieldCount

variable {E : Type} [Field E]

def poly2 (u : Fin 2 → E) : Polynomial E :=
  Polynomial.X ^ 2 + (Polynomial.C (u 0) * Polynomial.X + Polynomial.C (u 1))

def poly4 (e : Fin 4 → E) : Polynomial E :=
  Polynomial.X ^ 4 + (Polynomial.C (e 0) * Polynomial.X ^ 3 +
    Polynomial.C (e 1) * Polynomial.X ^ 2 +
    Polynomial.C (e 2) * Polynomial.X + Polynomial.C (e 3))

lemma poly2_monic (u : Fin 2 → E) : (poly2 u).Monic := by
  unfold poly2
  have h : (Polynomial.C (u 0) * Polynomial.X + Polynomial.C (u 1)).degree <
      (Polynomial.X ^ 2 : Polynomial E).degree := by
    rw [Polynomial.degree_X_pow]; compute_degree!
  exact (Polynomial.monic_X_pow 2).add_of_left h

lemma poly2_natDegree (u : Fin 2 → E) : (poly2 u).natDegree = 2 := by
  unfold poly2; compute_degree!

lemma poly2_injective : Function.Injective (poly2 (E := E)) := by
  intro u v h
  funext i
  fin_cases i
  · have hc := congrArg (fun p => p.coeff 1) h
    simp [poly2] at hc; exact hc
  · have hc := congrArg (fun p => p.coeff 0) h
    simp [poly2] at hc; exact hc

lemma exists_poly2_of_monic_deg2 {P : Polynomial E} (hM : P.Monic) (hD : P.natDegree = 2) :
    ∃ u : Fin 2 → E, poly2 u = P := by
  refine ⟨![P.coeff 1, P.coeff 0], ?_⟩
  ext n
  by_cases hn : n ≤ 2
  · interval_cases n
    · simp [poly2]
    · simp [poly2]
    · simp only [poly2, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
      exact (Polynomial.Monic.coeff_natDegree hM).symm.trans (by rw [hD])
  · have h1 : (poly2 ![P.coeff 1, P.coeff 0]).coeff n = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [poly2_natDegree]; omega)
    have h2 : P.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h1, h2]

lemma poly4_monic (e : Fin 4 → E) : (poly4 e).Monic := by
  unfold poly4
  have h : (Polynomial.C (e 0) * Polynomial.X ^ 3 + Polynomial.C (e 1) * Polynomial.X ^ 2 +
      Polynomial.C (e 2) * Polynomial.X + Polynomial.C (e 3)).degree <
      (Polynomial.X ^ 4 : Polynomial E).degree := by
    rw [Polynomial.degree_X_pow]; compute_degree!
  exact (Polynomial.monic_X_pow 4).add_of_left h

lemma poly4_natDegree (e : Fin 4 → E) : (poly4 e).natDegree = 4 := by
  unfold poly4; compute_degree!

lemma poly4_injective : Function.Injective (poly4 (E := E)) := by
  intro u v h
  funext i
  fin_cases i
  · have hc := congrArg (fun p => p.coeff 3) h; simp [poly4] at hc; exact hc
  · have hc := congrArg (fun p => p.coeff 2) h; simp [poly4] at hc; exact hc
  · have hc := congrArg (fun p => p.coeff 1) h; simp [poly4] at hc; exact hc
  · have hc := congrArg (fun p => p.coeff 0) h; simp [poly4] at hc; exact hc

lemma exists_poly4_of_monic_deg4 {P : Polynomial E} (hM : P.Monic) (hD : P.natDegree = 4) :
    ∃ e : Fin 4 → E, poly4 e = P := by
  refine ⟨![P.coeff 3, P.coeff 2, P.coeff 1, P.coeff 0], ?_⟩
  ext n
  by_cases hn : n ≤ 4
  · interval_cases n
    · simp [poly4]
    · simp [poly4]
    · simp [poly4]
    · simp [poly4]
    · simp only [poly4, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
      exact (Polynomial.Monic.coeff_natDegree hM).symm.trans (by rw [hD])
  · have h1 : (poly4 ![P.coeff 3, P.coeff 2, P.coeff 1, P.coeff 0]).coeff n = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [poly4_natDegree]; omega)
    have h2 : P.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h1, h2]

lemma isUnit_of_natDegree_eq_zero {P : Polynomial E} (h0 : P ≠ 0) (hd : P.natDegree = 0) :
    IsUnit P := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
  refine Polynomial.isUnit_C.mpr (IsUnit.mk0 _ fun hc => h0 ?_)
  rw [Polynomial.eq_C_of_natDegree_eq_zero hd, hc, map_zero]

lemma irreducible_poly2_iff_no_root (u : Fin 2 → E) :
    Irreducible (poly2 u) ↔ ∀ r : E, (poly2 u).eval r ≠ 0 := by
  constructor
  · intro hirr r hr
    have hdvd : Polynomial.X - Polynomial.C r ∣ poly2 u := Polynomial.dvd_iff_isRoot.mpr hr
    obtain ⟨q, hq⟩ := hdvd
    rcases hirr.isUnit_or_isUnit hq with h1 | h2
    · have := Polynomial.natDegree_eq_zero_of_isUnit h1
      simp at this
    · have hdeg : (poly2 u).natDegree = 1 + q.natDegree := by
        rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) (by
          intro hq0; rw [hq0, mul_zero] at hq; exact (poly2_monic u).ne_zero hq),
          Polynomial.natDegree_X_sub_C]
      rw [poly2_natDegree, Polynomial.natDegree_eq_zero_of_isUnit h2] at hdeg
      omega
  · intro hno
    rw [irreducible_iff]
    refine ⟨fun hu => by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [poly2_natDegree] at this; omega, fun a b hab => ?_⟩
    have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ (poly2_monic u).ne_zero)
    have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ (poly2_monic u).ne_zero)
    have hdeg : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, poly2_natDegree]
    by_cases ha : a.natDegree = 0
    · left; exact isUnit_of_natDegree_eq_zero ha0 ha
    · by_cases hb : b.natDegree = 0
      · right; exact isUnit_of_natDegree_eq_zero hb0 hb
      · have ha1 : a.natDegree = 1 := by omega
        let r : E := -(a.coeff 0) * (a.coeff 1)⁻¹
        have hc1 : a.coeff 1 ≠ 0 := by
          rw [← ha1]; exact Polynomial.leadingCoeff_ne_zero.mpr ha0
        have har : a.eval r = 0 := by
          rw [Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le ha1.le)]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, r]
          field_simp [hc1]
          ring
        exfalso
        exact hno r (by rw [hab, Polynomial.eval_mul, har, zero_mul])

variable [Fintype E]

open Classical in
noncomputable def irr2Finset (E : Type) [Field E] [Fintype E] : Finset (Fin 2 → E) :=
  Finset.univ.filter fun u => Irreducible (poly2 u)

open Classical in
noncomputable def rootless4Finset (E : Type) [Field E] [Fintype E] : Finset (Fin 4 → E) :=
  Finset.univ.filter fun e => ∀ r : E, (poly4 e).eval r ≠ 0

open Classical in
noncomputable def irr4Finset (E : Type) [Field E] [Fintype E] : Finset (Fin 4 → E) :=
  Finset.univ.filter fun e => Irreducible (poly4 e)

open Classical in
noncomputable def type22Finset (E : Type) [Field E] [Fintype E] : Finset (Fin 4 → E) :=
  rootless4Finset E \ irr4Finset E

lemma card_irr2 :
    2 * (irr2Finset E).card + Fintype.card E = (Fintype.card E) ^ 2 := by
  classical
  let red2 := Finset.univ.filter fun u : Fin 2 → E => ∃ r : E, (poly2 u).eval r = 0
  have hdisj : Disjoint (irr2Finset E) red2 := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact (irreducible_poly2_iff_no_root u).mp (Finset.mem_filter.mp hu1).2
      (Finset.mem_filter.mp hu2).2.choose (Finset.mem_filter.mp hu2).2.choose_spec
  have hunion : irr2Finset E ∪ red2 = Finset.univ := by
    ext u
    simp only [Finset.mem_union, irr2Finset, red2, Finset.mem_filter, Finset.mem_univ, true_and,
      irreducible_poly2_iff_no_root]
    by_cases h : ∃ r : E, (poly2 u).eval r = 0
    · simp [h]
    · push Not at h; simp [h]
  have hsum : (irr2Finset E).card + red2.card = (Fintype.card E) ^ 2 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
  have hred : red2.card = Fintype.card (Sym2 E) := by
    let φ : Sym2 E → (Fin 2 → E) := Sym2.lift ⟨fun a b => ![-(a + b), a * b], fun a b => by
      funext i; fin_cases i <;> simp [add_comm, mul_comm]⟩
    have hφ_poly : ∀ a b : E, poly2 (φ s(a, b)) = (Polynomial.X - Polynomial.C a) *
        (Polynomial.X - Polynomial.C b) := by
      intro a b
      simp only [φ, Sym2.lift_mk, poly2, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg,
        map_add, map_mul]
      ring
    have hφ_mem : ∀ s : Sym2 E, φ s ∈ red2 := by
      intro s
      induction s using Sym2.ind with
      | _ a b =>
        simp only [red2, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨a, by rw [hφ_poly, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, sub_self, zero_mul]⟩
    have hφ_inj : Function.Injective φ := by
      intro s₁ s₂ h
      induction s₁ using Sym2.ind with
      | _ a b =>
        induction s₂ using Sym2.ind with
        | _ c d =>
          have hp := congrArg poly2 h
          rw [hφ_poly, hφ_poly] at hp
          have ha : a = c ∨ a = d := by
            have := congrArg (Polynomial.eval a) hp
            simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C, sub_self, zero_mul, zero_eq_mul, sub_eq_zero] at this
            exact this
          rcases ha with rfl | rfl
          · have hbd : b = d := by
              have h1 := congrArg (fun f => f 0) h
              simp only [φ, Sym2.lift_mk, Matrix.cons_val_zero] at h1
              linear_combination -h1
            rw [hbd]
          · have hbc : b = c := by
              have h1 := congrArg (fun f => f 0) h
              simp only [φ, Sym2.lift_mk, Matrix.cons_val_zero] at h1
              linear_combination -h1
            rw [hbc, Sym2.eq_swap]
    have hφ_surj : ∀ u ∈ red2, ∃ s : Sym2 E, φ s = u := by
      intro u hu
      simp only [red2, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨a, ha⟩ := hu
      let b : E := -(u 0) - a
      refine ⟨s(a, b), poly2_injective ?_⟩
      rw [hφ_poly]
      have ha' : a ^ 2 + (u 0 * a + u 1) = 0 := by
        simpa [poly2] using ha
      have hu1 : u 1 = a * b := by
        dsimp [b]; linear_combination ha'
      have hu0 : u 0 = -(a + b) := by
        dsimp [b]; ring
      rw [poly2, hu0, hu1]
      simp only [map_neg, map_add, map_mul]
      ring
    have heq : red2 = Finset.univ.image φ := by
      ext u
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨hφ_surj u, fun ⟨s, hs⟩ => hs ▸ hφ_mem s⟩
    rw [heq, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ]
  rw [hred, Sym2.card] at hsum
  have hch : 2 * (Fintype.card E + 1).choose 2 = Fintype.card E * (Fintype.card E + 1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (Fintype.card E + 1)]
    exact Nat.mul_div_cancel' (Nat.even_mul_succ_self _).two_dvd
  nlinarith

lemma card_type22 :
    2 * (type22Finset E).card = (irr2Finset E).card * ((irr2Finset E).card + 1) := by
  classical
  let mulPair : Sym2 (irr2Finset E) → (Fin 4 → E) :=
    Sym2.lift ⟨fun u v =>
      ![u.1 0 + v.1 0, u.1 1 + u.1 0 * v.1 0 + v.1 1, u.1 0 * v.1 1 + u.1 1 * v.1 0,
        u.1 1 * v.1 1],
      fun u v => by funext i; fin_cases i <;> simp <;> ring⟩
  have hmul_poly : ∀ u v : irr2Finset E,
      poly4 (mulPair s(u, v)) = poly2 u.1 * poly2 v.1 := by
    intro u v
    simp only [mulPair, Sym2.lift_mk, poly4, poly2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      map_add, map_mul]
    ring
  have hmem : ∀ s : Sym2 (irr2Finset E), mulPair s ∈ type22Finset E := by
    intro s
    induction s using Sym2.ind with
    | _ u v =>
      have hu : Irreducible (poly2 u.1) := (Finset.mem_filter.mp u.2).2
      have hv : Irreducible (poly2 v.1) := (Finset.mem_filter.mp v.2).2
      simp only [type22Finset, Finset.mem_sdiff, rootless4Finset, irr4Finset, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨fun r hr => ?_, fun hirr => ?_⟩
      · rw [hmul_poly, Polynomial.eval_mul, mul_eq_zero] at hr
        rcases hr with h1 | h2
        · exact (irreducible_poly2_iff_no_root u.1).mp hu r h1
        · exact (irreducible_poly2_iff_no_root v.1).mp hv r h2
      · rcases hirr.isUnit_or_isUnit (hmul_poly u v) with h1 | h2
        · exact hu.not_isUnit h1
        · exact hv.not_isUnit h2
  have hinj : Function.Injective mulPair := by
    intro s₁ s₂ h
    induction s₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction s₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have hp : poly2 u₁.1 * poly2 v₁.1 = poly2 u₂.1 * poly2 v₂.1 := by
          rw [← hmul_poly, ← hmul_poly, h]
        have hu₁ : Irreducible (poly2 u₁.1) := (Finset.mem_filter.mp u₁.2).2
        have hu₂ : Irreducible (poly2 u₂.1) := (Finset.mem_filter.mp u₂.2).2
        have hv₂ : Irreducible (poly2 v₂.1) := (Finset.mem_filter.mp v₂.2).2
        have hdvd : poly2 u₁.1 ∣ poly2 u₂.1 * poly2 v₂.1 := ⟨poly2 v₁.1, hp.symm⟩
        rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hu₁).dvd_or_dvd hdvd with
          h1 | h2
        · obtain ⟨q, hq⟩ := h1
          have hqu : IsUnit q := (hu₂.isUnit_or_isUnit hq).resolve_left hu₁.not_isUnit
          have hassoc : Associated (poly2 u₁.1) (poly2 u₂.1) :=
            ⟨hqu.unit, hq.symm⟩
          have heq1 : u₁ = u₂ := Subtype.ext (poly2_injective
            (Polynomial.eq_of_monic_of_associated (poly2_monic _) (poly2_monic _) hassoc))
          subst heq1
          have hv : poly2 v₁.1 = poly2 v₂.1 :=
            mul_left_cancel₀ (poly2_monic u₁.1).ne_zero hp
          have heq2 : v₁ = v₂ := Subtype.ext (poly2_injective hv)
          rw [heq2]
        · obtain ⟨q, hq⟩ := h2
          have hqu : IsUnit q := (hv₂.isUnit_or_isUnit hq).resolve_left hu₁.not_isUnit
          have hassoc : Associated (poly2 u₁.1) (poly2 v₂.1) :=
            ⟨hqu.unit, hq.symm⟩
          have heq1 : u₁ = v₂ := Subtype.ext (poly2_injective
            (Polynomial.eq_of_monic_of_associated (poly2_monic _) (poly2_monic _) hassoc))
          subst heq1
          have hv : poly2 v₁.1 = poly2 u₂.1 :=
            mul_left_cancel₀ (poly2_monic u₁.1).ne_zero (hp.trans (mul_comm _ _))
          have heq2 : v₁ = u₂ := Subtype.ext (poly2_injective hv)
          rw [heq2, Sym2.eq_swap]
  have hsurj : ∀ e ∈ type22Finset E, ∃ s : Sym2 (irr2Finset E), mulPair s = e := by
    intro e he
    simp only [type22Finset, Finset.mem_sdiff, rootless4Finset, irr4Finset, Finset.mem_filter,
      Finset.mem_univ, true_and] at he
    obtain ⟨hno, hred⟩ := he
    rw [irreducible_iff] at hred
    push Not at hred
    have hnu : ¬ IsUnit (poly4 e) := fun hu => by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [poly4_natDegree] at this; omega
    obtain ⟨a, b, hab, ha_nu, hb_nu⟩ := hred hnu
    have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ (poly4_monic e).ne_zero)
    have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ (poly4_monic e).ne_zero)
    have hdeg_sum : a.natDegree + b.natDegree = 4 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, poly4_natDegree]
    have ha_pos : 0 < a.natDegree :=
      Nat.pos_of_ne_zero fun h => ha_nu (isUnit_of_natDegree_eq_zero ha0 h)
    have hb_pos : 0 < b.natDegree :=
      Nat.pos_of_ne_zero fun h => hb_nu (isUnit_of_natDegree_eq_zero hb0 h)
    have hdeg_ne1 : ∀ q : Polynomial E, q ∣ poly4 e → q.natDegree ≠ 1 := by
      intro q ⟨t, ht⟩ hq1
      have hq0 : q ≠ 0 := left_ne_zero_of_mul (ht ▸ (poly4_monic e).ne_zero)
      have hc1 : q.coeff 1 ≠ 0 := by rw [← hq1]; exact Polynomial.leadingCoeff_ne_zero.mpr hq0
      let r : E := -(q.coeff 0) * (q.coeff 1)⁻¹
      have hqr : q.eval r = 0 := by
        rw [Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le hq1.le)]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, r]
        field_simp [hc1]; ring
      exact hno r (by rw [ht, Polynomial.eval_mul, hqr, zero_mul])
    have ha2 : a.natDegree = 2 := by
      have h1 := hdeg_ne1 a ⟨b, hab⟩
      have h2 := hdeg_ne1 b ⟨a, hab.trans (mul_comm _ _)⟩
      omega
    have hb2 : b.natDegree = 2 := by omega
    let ca := a.leadingCoeff
    let cb := b.leadingCoeff
    have hca : ca ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr ha0
    have hcb : cb ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hb0
    have hcacb : ca * cb = 1 := by
      have h := congrArg Polynomial.leadingCoeff hab
      rw [Polynomial.leadingCoeff_mul, (poly4_monic e).leadingCoeff] at h
      exact h.symm
    let a' : Polynomial E := Polynomial.C ca⁻¹ * a
    let b' : Polynomial E := Polynomial.C cb⁻¹ * b
    have ha'_monic : a'.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      exact inv_mul_cancel₀ hca
    have hb'_monic : b'.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      exact inv_mul_cancel₀ hcb
    have ha'_deg : a'.natDegree = 2 := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero hca), ha2]
    have hb'_deg : b'.natDegree = 2 := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero hcb), hb2]
    have hab' : poly4 e = a' * b' := by
      dsimp [a', b']
      calc poly4 e = a * b := hab
        _ = Polynomial.C (ca * cb)⁻¹ * (a * b) := by rw [hcacb, inv_one, map_one, one_mul]
        _ = Polynomial.C ca⁻¹ * a * (Polynomial.C cb⁻¹ * b) := by
          rw [mul_inv, map_mul]; ring
    obtain ⟨u, hu⟩ := exists_poly2_of_monic_deg2 ha'_monic ha'_deg
    obtain ⟨v, hv⟩ := exists_poly2_of_monic_deg2 hb'_monic hb'_deg
    have hu_irr : u ∈ irr2Finset E := by
      simp only [irr2Finset, Finset.mem_filter, Finset.mem_univ, true_and,
        irreducible_poly2_iff_no_root]
      intro r hr
      exact hno r (by rw [hab', ← hu, Polynomial.eval_mul, hr, zero_mul])
    have hv_irr : v ∈ irr2Finset E := by
      simp only [irr2Finset, Finset.mem_filter, Finset.mem_univ, true_and,
        irreducible_poly2_iff_no_root]
      intro r hr
      exact hno r (by rw [hab', ← hv, Polynomial.eval_mul, hr, mul_zero])
    refine ⟨s(⟨u, hu_irr⟩, ⟨v, hv_irr⟩), poly4_injective ?_⟩
    rw [hmul_poly, hu, hv, ← hab']
  have heq : type22Finset E = Finset.univ.image mulPair := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨hsurj e, fun ⟨s, hs⟩ => hs ▸ hmem s⟩
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Sym2.card, Fintype.card_coe]
  rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm ((irr2Finset E).card + 1)]
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self _).two_dvd

lemma card_irr4 :
    4 * (irr4Finset E).card + (Fintype.card E) ^ 2 = (Fintype.card E) ^ 4 := by
  classical
  let Q := Fintype.card E
  have hQ_ge2 : 2 ≤ Q := Fintype.one_lt_card
  let p := ringChar E
  have hp_prime : p.Prime := CharP.char_is_prime E p
  have : Fact p.Prime := ⟨hp_prime⟩
  have : CharP E p := ringChar.charP E
  obtain ⟨m_pnat, _, hQ_pm⟩ := FiniteField.card E p
  let m : ℕ := m_pnat
  have hm_pos : 0 < m := m_pnat.pos
  have hQ_zero : ((Q : ℕ) : E) = 0 := by
    have hdvd : p ∣ Q := by
      have hQ_eq : Q = p ^ m := hQ_pm
      rw [hQ_eq]
      exact dvd_pow_self p (by omega)
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, Nat.cast_mul, CharP.cast_eq_zero E p, zero_mul]
  let P4 : Polynomial E := Polynomial.X ^ (Q ^ 4) - Polynomial.X
  let P2 : Polynomial E := Polynomial.X ^ (Q ^ 2) - Polynomial.X
  have hP4_deg : P4.natDegree = Q ^ 4 := by
    have hgt : (Polynomial.X : Polynomial E).natDegree <
        (Polynomial.X ^ (Q ^ 4) : Polynomial E).natDegree := by
      rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      have : 2 ^ 4 ≤ Q ^ 4 := Nat.pow_le_pow_left hQ_ge2 4
      omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hgt, Polynomial.natDegree_X_pow]
  have hP2_deg : P2.natDegree = Q ^ 2 := by
    have hgt : (Polynomial.X : Polynomial E).natDegree <
        (Polynomial.X ^ (Q ^ 2) : Polynomial E).natDegree := by
      rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      have : 2 ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left hQ_ge2 2
      omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hgt, Polynomial.natDegree_X_pow]
  have hP4_ne : P4 ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hP4_deg
    have : 0 < Q ^ 4 := by positivity
    omega
  have hP4_sep : P4.Separable := by
    refine ⟨0, -1, ?_⟩
    have hd : Polynomial.derivative P4 = -1 := by
      simp only [P4, map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
      have hcast : ((Q ^ 4 : ℕ) : E) = 0 := by rw [Nat.cast_pow, hQ_zero, zero_pow (by norm_num)]
      rw [hcast, map_zero, zero_mul, zero_sub]
    rw [hd]; ring
  have hP2_dvd_P4 : P2 ∣ P4 := by
    let n := Q ^ 2
    have hn : 2 ≤ n := by
      dsimp only [n]
      have : 2 ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left hQ_ge2 2
      omega
    have hpow : Q ^ 4 = n * n := by dsimp [n]; ring
    have hsub : n - 1 ∣ n * n - 1 := by
      refine ⟨n + 1, ?_⟩
      zify [show 1 ≤ n by omega, show 1 ≤ n * n by nlinarith]
      ring
    have h1 : (Polynomial.X ^ (n - 1) - 1 : Polynomial E) ∣ Polynomial.X ^ (n * n - 1) - 1 := by
      obtain ⟨t, ht⟩ := hsub
      rw [ht, pow_mul]
      exact sub_one_dvd_pow_sub_one (Polynomial.X ^ (n - 1)) t
    have h2 : P2 = Polynomial.X * (Polynomial.X ^ (n - 1) - 1) := by
      change Polynomial.X ^ n - Polynomial.X = Polynomial.X * (Polynomial.X ^ (n - 1) - 1)
      rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (show 1 ≤ n by omega)]
    have h3 : P4 = Polynomial.X * (Polynomial.X ^ (n * n - 1) - 1) := by
      change Polynomial.X ^ (Q ^ 4) - Polynomial.X =
        Polynomial.X * (Polynomial.X ^ (n * n - 1) - 1)
      rw [hpow, mul_sub, mul_one, ← pow_succ',
        Nat.sub_add_cancel (show 1 ≤ n * n by nlinarith)]
    rw [h2, h3]
    exact mul_dvd_mul_left Polynomial.X h1
  let F := P4.SplittingField
  have : CharP F p := charP_of_injective_algebraMap (algebraMap E F).injective p
  have : FiniteDimensional E F := inferInstance
  let _ : Fintype F := Fintype.ofFinite F
  have hpow4 : ∀ a : F, a ^ (Q ^ 4) = a := by
    let S : Subalgebra E F :=
      { carrier := {a : F | a ^ (Q ^ 4) = a}
        mul_mem' := fun {a b} ha hb => by
          change (a * b) ^ (Q ^ 4) = a * b
          rw [mul_pow, ha, hb]
        one_mem' := one_pow _
        add_mem' := fun {a b} ha hb => by
          have heq : Q ^ 4 = p ^ (4 * m) := by
            have hQ_eq : Q = p ^ m := hQ_pm
            rw [hQ_eq, ← pow_mul, mul_comm]
          change (a + b) ^ (Q ^ 4) = a + b
          rw [heq, add_pow_char_pow, ← heq, ha, hb]
        zero_mem' := zero_pow (by positivity)
        algebraMap_mem' := fun c => by
          change (algebraMap E F c) ^ (Q ^ 4) = algebraMap E F c
          rw [← map_pow]
          congr 1
          have hc : c ^ Q = c := FiniteField.pow_card c
          have h2 : c ^ (Q ^ 2) = c := by rw [sq, pow_mul, hc, hc]
          have h4 : c ^ (Q ^ 4) = c := by rw [show Q ^ 4 = Q ^ 2 * Q ^ 2 by ring, pow_mul, h2, h2]
          exact h4 }
    have htop : S = ⊤ := by
      rw [eq_top_iff, ← Polynomial.IsSplittingField.adjoin_rootSet F P4]
      rw [Algebra.adjoin_le_iff]
      intro a ha
      rw [Polynomial.mem_rootSet_of_ne hP4_ne] at ha
      have ha' : a ^ (Q ^ 4) - a = 0 := by
        simpa [P4] using ha
      exact sub_eq_zero.mp ha'
    intro a
    have : a ∈ S := htop ▸ Algebra.mem_top
    exact this
  have hP4F_splits : (P4.map (algebraMap E F)).Splits := Polynomial.SplittingField.splits P4
  have hP4F_sep : (P4.map (algebraMap E F)).Separable := hP4_sep.map
  have hP4F_ne : P4.map (algebraMap E F) ≠ 0 := Polynomial.map_ne_zero hP4_ne
  have hcardF : Fintype.card F = Q ^ 4 := by
    have hroots : (P4.map (algebraMap E F)).roots.toFinset = Finset.univ := by
      ext a
      simp only [Multiset.mem_toFinset, Polynomial.mem_roots hP4F_ne, Polynomial.IsRoot.def,
        Finset.mem_univ, iff_true]
      simp [P4, hpow4 a]
    have hnd : (P4.map (algebraMap E F)).roots.Nodup := Polynomial.nodup_roots hP4F_sep
    rw [← Finset.card_univ, ← hroots, Multiset.toFinset_card_of_nodup hnd,
      ← Polynomial.Splits.natDegree_eq_card_roots hP4F_splits,
      Polynomial.natDegree_map_eq_of_injective (algebraMap E F).injective, hP4_deg]
  have hfinrankF : Module.finrank E F = 4 := by
    have hcard_fr : Fintype.card F = Q ^ Module.finrank E F := by
      have := Module.card_eq_pow_finrank (K := E) (V := F)
      simpa [Q] using this
    rw [hcardF] at hcard_fr
    exact (Nat.pow_right_injective hQ_ge2) hcard_fr.symm
  let G2 : Finset F := Finset.univ.filter fun a : F => a ^ (Q ^ 2) = a
  let G4 : Finset F := Finset.univ.filter fun a : F => a ^ (Q ^ 2) ≠ a
  have hcardG2 : G2.card = Q ^ 2 := by
    have hP2F_dvd : P2.map (algebraMap E F) ∣ P4.map (algebraMap E F) :=
      Polynomial.map_dvd (algebraMap E F) hP2_dvd_P4
    have hP2F_ne : P2.map (algebraMap E F) ≠ 0 :=
      left_ne_zero_of_mul ((Polynomial.map_dvd (algebraMap E F) hP2_dvd_P4).choose_spec ▸ hP4F_ne)
    have hP2F_splits : (P2.map (algebraMap E F)).Splits :=
      Polynomial.Splits.of_dvd hP4F_splits hP4F_ne hP2F_dvd
    have hP2F_sep : (P2.map (algebraMap E F)).Separable := hP4F_sep.of_dvd hP2F_dvd
    have hroots2 : (P2.map (algebraMap E F)).roots.toFinset = G2 := by
      ext a
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP2F_ne, Polynomial.IsRoot.def]
      simp only [G2, Finset.mem_filter, Finset.mem_univ, true_and, P2, Polynomial.map_sub,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, sub_eq_zero]
    rw [← hroots2, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hP2F_sep),
      ← Polynomial.Splits.natDegree_eq_card_roots hP2F_splits,
      Polynomial.natDegree_map_eq_of_injective (algebraMap E F).injective, hP2_deg]
  have hcardG4 : G4.card + Q ^ 2 = Q ^ 4 := by
    have hdisj : Disjoint G4 G2 := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h1 h2
    have hunion : G4 ∪ G2 = Finset.univ := by
      ext a; simp only [Finset.mem_union, G4, G2, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [← hcardG2, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hcardF]
  -- Map each `a ∈ G4` to the coefficients of `minpoly E a`
  let coeffMap : F → (Fin 4 → E) := fun a =>
    ![(minpoly E a).coeff 3, (minpoly E a).coeff 2, (minpoly E a).coeff 1, (minpoly E a).coeff 0]
  have hmin_deg4 : ∀ a ∈ G4, (minpoly E a).natDegree = 4 := by
    intro a ha
    have ha_ne : a ^ (Q ^ 2) ≠ a := (Finset.mem_filter.mp ha).2
    have hint : IsIntegral E a := Algebra.IsIntegral.isIntegral a
    have hdeg_pos : 0 < (minpoly E a).natDegree := minpoly.natDegree_pos hint
    let L := IntermediateField.adjoin E ({a} : Set F)
    have hfr_L : Module.finrank E L = (minpoly E a).natDegree :=
      IntermediateField.adjoin.finrank hint
    have hdvd4 : (minpoly E a).natDegree ∣ 4 := by
      rw [← hfr_L, ← hfinrankF]
      exact ⟨Module.finrank L F, (Module.finrank_mul_finrank E L F).symm⟩
    have hd_cases : (minpoly E a).natDegree = 1 ∨ (minpoly E a).natDegree = 2 ∨
        (minpoly E a).natDegree = 4 := by
      have hle : (minpoly E a).natDegree ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd4
      interval_cases (minpoly E a).natDegree
      · left; rfl
      · right; left; rfl
      · exfalso; norm_num at hdvd4
      · right; right; rfl
    rcases hd_cases with hd1 | hd2 | hd4
    · exfalso
      let _ : Fintype L := Fintype.ofFinite L
      have hcardL : Fintype.card L = Q := by
        have := Module.card_eq_pow_finrank (K := E) (V := L)
        rw [hfr_L, hd1, pow_one] at this; simpa [Q] using this
      let aL : L := ⟨a, IntermediateField.mem_adjoin_simple_self E a⟩
      have h1 : aL ^ Q = aL := hcardL ▸ FiniteField.pow_card aL
      have h1' : a ^ Q = a := congrArg Subtype.val h1
      exact ha_ne (by rw [sq, pow_mul, h1', h1'])
    · exfalso
      let _ : Fintype L := Fintype.ofFinite L
      have hcardL : Fintype.card L = Q ^ 2 := by
        have := Module.card_eq_pow_finrank (K := E) (V := L)
        rw [hfr_L, hd2] at this; simpa [Q] using this
      let aL : L := ⟨a, IntermediateField.mem_adjoin_simple_self E a⟩
      have h2 : aL ^ (Q ^ 2) = aL := hcardL ▸ FiniteField.pow_card aL
      exact ha_ne (congrArg Subtype.val h2)
    · exact hd4
  have hpoly4_min : ∀ a ∈ G4, poly4 (coeffMap a) = minpoly E a := by
    intro a ha
    have hint : IsIntegral E a := Algebra.IsIntegral.isIntegral a
    obtain ⟨e, he⟩ := exists_poly4_of_monic_deg4 (minpoly.monic hint) (hmin_deg4 a ha)
    have hcoeff : coeffMap a = e := by
      funext i
      fin_cases i
      · have := congrArg (fun p => p.coeff 3) he; simp [coeffMap, poly4] at this ⊢; exact this.symm
      · have := congrArg (fun p => p.coeff 2) he; simp [coeffMap, poly4] at this ⊢; exact this.symm
      · have := congrArg (fun p => p.coeff 1) he; simp [coeffMap, poly4] at this ⊢; exact this.symm
      · have := congrArg (fun p => p.coeff 0) he; simp [coeffMap, poly4] at this ⊢; exact this.symm
    rw [hcoeff, he]
  have hmaps : ∀ a ∈ G4, coeffMap a ∈ irr4Finset E := by
    intro a ha
    simp only [irr4Finset, Finset.mem_filter, Finset.mem_univ, true_and, hpoly4_min a ha]
    exact minpoly.irreducible (Algebra.IsIntegral.isIntegral a)
  have hfiber : ∀ e ∈ irr4Finset E, (G4.filter fun a => coeffMap a = e).card = 4 := by
    intro e he
    have hirr : Irreducible (poly4 e) := (Finset.mem_filter.mp he).2
    have : Fact (Irreducible (poly4 e)) := ⟨hirr⟩
    let L := AdjoinRoot (poly4 e)
    let pb := AdjoinRoot.powerBasis' (poly4_monic e)
    have : Module.Finite E L := Module.Finite.of_basis pb.basis
    let _ : Fintype L := Fintype.ofEquiv (Fin pb.dim → E) pb.basis.equivFun.toEquiv.symm
    have hfrL : Module.finrank E L = 4 := by
      rw [Module.finrank_eq_card_basis pb.basis, Fintype.card_fin]
      simpa [pb] using poly4_natDegree e
    have hcardL : Fintype.card L = Q ^ 4 := by
      have := Module.card_eq_pow_finrank (K := E) (V := L)
      rw [hfrL] at this; simpa [Q] using this
    have hdvdP4 : poly4 e ∣ P4 := by
      let r : L := AdjoinRoot.root (poly4 e)
      have hrP4 : Polynomial.aeval r P4 = 0 := by
        simp only [P4, map_sub, map_pow, Polynomial.aeval_X]
        rw [← hcardL, FiniteField.pow_card r, sub_self]
      have hmin_r : minpoly E r = poly4 e :=
        (minpoly.eq_of_irreducible_of_monic hirr (AdjoinRoot.eval₂_root (poly4 e))
          (poly4_monic e)).symm
      rw [← hmin_r]
      exact minpoly.dvd E r hrP4
    have hPF_dvd : (poly4 e).map (algebraMap E F) ∣ P4.map (algebraMap E F) :=
      Polynomial.map_dvd (algebraMap E F) hdvdP4
    have hPF_ne : (poly4 e).map (algebraMap E F) ≠ 0 :=
      Polynomial.map_ne_zero (poly4_monic e).ne_zero
    have hPF_splits : ((poly4 e).map (algebraMap E F)).Splits :=
      Polynomial.Splits.of_dvd hP4F_splits hP4F_ne hPF_dvd
    have hPF_sep : ((poly4 e).map (algebraMap E F)).Separable := hP4F_sep.of_dvd hPF_dvd
    have hfib_eq : G4.filter (fun a => coeffMap a = e) =
        ((poly4 e).map (algebraMap E F)).roots.toFinset := by
      ext a
      simp only [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hPF_ne,
        Polynomial.IsRoot.def]
      constructor
      · rintro ⟨haG4, hce⟩
        have hmin : minpoly E a = poly4 e := by rw [← hce, hpoly4_min a haG4]
        have := minpoly.aeval E a
        rwa [hmin, Polynomial.aeval_def, ← Polynomial.eval_map] at this
      · intro hroot
        have haeval : Polynomial.aeval a (poly4 e) = 0 := by
          rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
        have hmin : minpoly E a = poly4 e :=
          (minpoly.eq_of_irreducible_of_monic hirr haeval (poly4_monic e)).symm
        have haG4 : a ∈ G4 := by
          simp only [G4, Finset.mem_filter, Finset.mem_univ, true_and]
          intro hsq
          let S2 : IntermediateField E F :=
            { carrier := {x : F | x ^ (Q ^ 2) = x}
              mul_mem' := fun {x y} hx hy => by
                change (x * y) ^ (Q ^ 2) = x * y
                rw [mul_pow, hx, hy]
              one_mem' := one_pow _
              add_mem' := fun {x y} hx hy => by
                have heq : Q ^ 2 = p ^ (2 * m) := by
                  have hQ_eq : Q = p ^ m := hQ_pm
                  rw [hQ_eq, ← pow_mul, mul_comm]
                change (x + y) ^ (Q ^ 2) = x + y
                rw [heq, add_pow_char_pow, ← heq, hx, hy]
              zero_mem' := zero_pow (by positivity)
              algebraMap_mem' := fun c => by
                change (algebraMap E F c) ^ (Q ^ 2) = algebraMap E F c
                rw [← map_pow]
                congr 1
                have hc : c ^ Q = c := FiniteField.pow_card c
                rw [sq, pow_mul, hc, hc]
              inv_mem' := fun {x} hx => by
                change x⁻¹ ^ (Q ^ 2) = x⁻¹
                rw [inv_pow, hx] }
          let _ : Fintype S2 := Fintype.ofFinite S2
          have hcardS2 : Fintype.card S2 = Q ^ 2 := by
            have hbij : (Finset.univ.image (Subtype.val : S2 → F)) = G2 := by
              ext x; simp [G2, S2]
            rw [← hcardG2, ← hbij, Finset.card_image_of_injective _ Subtype.val_injective,
              Finset.card_univ]
          let L1 := IntermediateField.adjoin E ({a} : Set F)
          have hsub : L1 ≤ S2 := by
            rw [IntermediateField.adjoin_le_iff]
            intro x hx
            rw [Set.mem_singleton_iff.mp hx]
            exact hsq
          let _ : Fintype L1 := Fintype.ofFinite L1
          have hcardL1 : Fintype.card L1 = Q ^ 4 := by
            have hint : IsIntegral E a := Algebra.IsIntegral.isIntegral a
            have hfrL1 : Module.finrank E L1 = 4 := by
              rw [IntermediateField.adjoin.finrank hint, hmin, poly4_natDegree]
            have := Module.card_eq_pow_finrank (K := E) (V := L1)
            rw [hfrL1] at this
            simpa [Q] using this
          have hle : Fintype.card L1 ≤ Fintype.card S2 :=
            Fintype.card_le_of_injective (IntermediateField.inclusion hsub)
              (IntermediateField.inclusion hsub).injective
          rw [hcardL1, hcardS2] at hle
          have hQ2_ge4 : 4 ≤ Q ^ 2 := by nlinarith
          nlinarith [show Q ^ 4 = Q ^ 2 * Q ^ 2 by ring]
        refine ⟨haG4, poly4_injective ?_⟩
        rw [hpoly4_min a haG4, hmin]
    rw [hfib_eq, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hPF_sep),
      ← Polynomial.Splits.natDegree_eq_card_roots hPF_splits,
      Polynomial.natDegree_map_eq_of_injective (algebraMap E F).injective, poly4_natDegree]
  have hsumG4 : G4.card = 4 * (irr4Finset E).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have : ∑ e ∈ irr4Finset E, (G4.filter fun a => coeffMap a = e).card =
        ∑ _e ∈ irr4Finset E, 4 := Finset.sum_congr rfl hfiber
    rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hsumG4]
  exact hcardG4

lemma imagePointCount_vieta (k : Type) [Field k] [Algebra k E] :
    (8 : ℤ) * (OMA.S_mo_359309.imagePointCount k (ARing k) (BRing k) E : ℤ) =
      5 * (Fintype.card E : ℤ) ^ 4 + 2 * (Fintype.card E : ℤ) ^ 3 -
        (Fintype.card E : ℤ) ^ 2 + 2 * (Fintype.card E : ℤ) := by
  classical
  -- Bijection `(ARing k →ₐ[k] E) ≃ (Fin 4 → E)`
  let eEquiv : (ARing k →ₐ[k] E) ≃ (Fin 4 → E) :=
    { toFun := fun f i => f (MvPolynomial.X i)
      invFun := fun e => MvPolynomial.aeval e
      left_inv := fun f => by apply MvPolynomial.algHom_ext; intro i; simp
      right_inv := fun e => by funext i; simp }
  let S_alg : Set (ARing k →ₐ[k] E) :=
    {y : ARing k →ₐ[k] E |
      ∃ x : BRing k →ₐ[k] E, x.comp (IsScalarTower.toAlgHom k (ARing k) (BRing k)) = y}
  let S_fin : Finset (Fin 4 → E) :=
    Finset.univ.filter fun e : Fin 4 → E => ∃ r : E, (poly4 e).eval r = 0
  have himg_eq : eEquiv '' S_alg = (S_fin : Set (Fin 4 → E)) := by
    ext e
    simp only [Set.mem_image, S_alg, Set.mem_ofPred, Finset.mem_coe, S_fin, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, ⟨x, rfl⟩, hy⟩
      refine ⟨x (bX k 0), ?_⟩
      have he : ∀ i : Fin 4, e i = x (vietaHom k (MvPolynomial.X i)) := fun i => by
        rw [← hy]; rfl
      simp only [poly4, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      rw [he 0, he 1, he 2, he 3, vietaHom_X0, vietaHom_X1, vietaHom_X2, vietaHom_X3]
      simp only [map_sub, map_mul, map_neg]
      ring
    · rintro ⟨r, hr⟩
      have hr' : r ^ 4 + (e 0 * r ^ 3 + e 1 * r ^ 2 + e 2 * r + e 3) = 0 := by
        simpa [poly4] using hr
      let x : BRing k →ₐ[k] E :=
        (MvPolynomial.aeval
          ![r, e 0 + r, e 1 + e 0 * r + r ^ 2, e 2 + e 1 * r + e 0 * r ^ 2 + r ^ 3]).comp
          (bToMv k).toAlgHom
      have hx0 : x (bX k 0) = r := by simp [x, bToMv_bX]
      have hx1 : x (bX k 1) = e 0 + r := by simp [x, bToMv_bX]
      have hx2 : x (bX k 2) = e 1 + e 0 * r + r ^ 2 := by simp [x, bToMv_bX]
      have hx3 : x (bX k 3) = e 2 + e 1 * r + e 0 * r ^ 2 + r ^ 3 := by simp [x, bToMv_bX]
      refine ⟨eEquiv.symm e, ⟨x, ?_⟩, eEquiv.apply_symm_apply e⟩
      apply MvPolynomial.algHom_ext
      intro i
      have htarget : (eEquiv.symm e) (MvPolynomial.X i) = e i := by simp [eEquiv]
      rw [htarget]
      change x (vietaHom k (MvPolynomial.X i)) = e i
      fin_cases i
      · change x (vietaHom k (MvPolynomial.X 0)) = e 0
        rw [vietaHom_X0, map_sub, hx1, hx0]; ring
      · change x (vietaHom k (MvPolynomial.X 1)) = e 1
        rw [vietaHom_X1, map_sub, map_mul, hx2, hx1, hx0]; ring
      · change x (vietaHom k (MvPolynomial.X 2)) = e 2
        rw [vietaHom_X2, map_sub, map_mul, hx3, hx2, hx0]; ring
      · change x (vietaHom k (MvPolynomial.X 3)) = e 3
        rw [vietaHom_X3, map_mul, map_neg, hx0, hx3]
        linear_combination -hr'
  have hncard : OMA.S_mo_359309.imagePointCount k (ARing k) (BRing k) E = S_fin.card := by
    unfold OMA.S_mo_359309.imagePointCount
    rw [← Set.ncard_image_of_injective S_alg eEquiv.injective, himg_eq, Set.ncard_coe_finset]
  rw [hncard]
  have hdisj : Disjoint S_fin (rootless4Finset E) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨r, hr⟩ := (Finset.mem_filter.mp he1).2
    exact (Finset.mem_filter.mp he2).2 r hr
  have hunion : S_fin ∪ rootless4Finset E = Finset.univ := by
    ext e
    simp only [Finset.mem_union, S_fin, rootless4Finset, Finset.mem_filter, Finset.mem_univ,
      true_and]
    by_cases h : ∃ r : E, (poly4 e).eval r = 0
    · simp [h]
    · push Not at h; simp [h]
  have htot : S_fin.card + (rootless4Finset E).card = (Fintype.card E) ^ 4 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
  have hirr_sub : irr4Finset E ⊆ rootless4Finset E := by
    intro e he
    simp only [irr4Finset, rootless4Finset, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    intro r hr
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
    rcases he.isUnit_or_isUnit hq with h1 | h2
    · have := Polynomial.natDegree_eq_zero_of_isUnit h1
      simp at this
    · have hdeg : (poly4 e).natDegree = 1 + q.natDegree := by
        rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) (by
          intro hq0; rw [hq0, mul_zero] at hq; exact (poly4_monic e).ne_zero hq),
          Polynomial.natDegree_X_sub_C]
      rw [poly4_natDegree, Polynomial.natDegree_eq_zero_of_isUnit h2] at hdeg
      omega
  have hrootless : (rootless4Finset E).card = (irr4Finset E).card + (type22Finset E).card := by
    rw [type22Finset, Finset.card_sdiff_of_subset hirr_sub]
    have := Finset.card_le_card hirr_sub
    omega
  have h2 := card_irr2 (E := E)
  have h22 := card_type22 (E := E)
  have h4 := card_irr4 (E := E)
  zify at htot hrootless h2 h22 h4
  nlinarith

end FiniteFieldCount

/-! ### Section 5: Frobenius trace power-sum decomposition and Vandermonde contradiction -/

section TraceVandermonde

lemma exists_matrix_trace_pow_eq_sum {K : Type} [Field K] [IsAlgClosed K] :
    ∀ (d : ℕ) (M : Matrix (Fin d) (Fin d) K),
      ∃ lam : Fin d → K, ∀ r : ℕ, (M ^ r).trace = ∑ j : Fin d, (lam j) ^ r
  | 0, M => ⟨Fin.elim0, fun r => by simp [Matrix.trace]⟩
  | d + 1, M => by
    classical
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue M.toLin'
    obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
    have hMv : M.mulVec v = c • v := by
      have := Module.End.mem_eigenspace_iff.mp hv_mem
      simpa using this
    have hli' : LinearIndepOn K id ({v} : Set (Fin (d + 1) → K)) :=
      LinearIndepOn.singleton hv0
    let s : Set (Fin (d + 1) → K) := hli'.extend (Set.subset_univ _)
    have hv_s : v ∈ s := hli'.subset_extend (Set.subset_univ _) (Set.mem_singleton v)
    let B0 : Module.Basis s K (Fin (d + 1) → K) := Module.Basis.extend hli'
    let _ : Fintype s := Set.Finite.fintype (B0.finite_index_of_rank_lt_aleph0
      (Module.rank_lt_aleph0 K (Fin (d + 1) → K)))
    have hcard_s : Fintype.card s = d + 1 := by
      have h1 := Module.finrank_eq_card_basis B0
      rw [Module.finrank_fin_fun] at h1
      exact h1.symm
    let e0 : Fin (d + 1) ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
    let swap0 : Equiv.Perm (Fin (d + 1)) := Equiv.swap 0 (e0.symm ⟨v, hv_s⟩)
    let e : Fin (d + 1) ≃ s := swap0.trans e0
    have he0 : e 0 = ⟨v, hv_s⟩ := by
      simp [e, swap0]
    let B : Module.Basis (Fin (d + 1)) K (Fin (d + 1) → K) := B0.reindex e.symm
    have hB0 : B 0 = v := by
      simp only [B, B0, Module.Basis.reindex_apply, Equiv.symm_symm, he0]
      exact Module.Basis.extend_apply_self hli' ⟨v, hv_s⟩
    let M' : Matrix (Fin (d + 1)) (Fin (d + 1)) K := LinearMap.toMatrix B B M.toLin'
    have hcol0 : ∀ i : Fin (d + 1), M' i 0 = if i = 0 then c else 0 := by
      intro i
      have h1 : M.toLin' (B 0) = c • B 0 := by rw [hB0]; exact hMv
      have h2 := LinearMap.toMatrix_apply B B M.toLin' i 0
      dsimp only [M']
      rw [h2, h1, map_smul, Finsupp.smul_apply, B.repr_self, smul_eq_mul, Finsupp.single_apply]
      by_cases hi : i = 0
      · subst hi; simp
      · simp [hi, Ne.symm hi]
    let N : Matrix (Fin d) (Fin d) K := fun i j => M' i.succ j.succ
    have hpow_block : ∀ r : ℕ,
        (M' ^ r) 0 0 = c ^ r ∧
        (∀ i : Fin d, (M' ^ r) i.succ 0 = 0) ∧
        (∀ i j : Fin d, (M' ^ r) i.succ j.succ = (N ^ r) i j) := by
      intro r
      induction r with
      | zero =>
        refine ⟨by simp, fun i => by simp [Fin.succ_ne_zero],
          fun i j => by simp [Matrix.one_apply]⟩
      | succ r ih =>
        obtain ⟨ih0, ihcol, ihN⟩ := ih
        refine ⟨?_, ?_, ?_⟩
        · rw [pow_succ, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ, ih0, hcol0 0]
          simp only [↓reduceIte]
          have hzero : ∑ x : Fin d, (M' ^ r) 0 x.succ * M' x.succ 0 = 0 :=
            Finset.sum_eq_zero fun x _ => by rw [hcol0 x.succ]; simp [Fin.succ_ne_zero]
          rw [hzero, add_zero]
        · intro i
          rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_succ, ihcol i, zero_mul, zero_add]
          exact Finset.sum_eq_zero fun x _ => by rw [hcol0 x.succ]; simp [Fin.succ_ne_zero]
        · intro i j
          rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_succ, ihcol i, zero_mul, zero_add,
            pow_succ, Matrix.mul_apply]
          exact Finset.sum_congr rfl fun x _ => by rw [ihN i x]
    obtain ⟨lamN, hlamN⟩ := exists_matrix_trace_pow_eq_sum d N
    refine ⟨Fin.cons c lamN, fun r => ?_⟩
    have htr_eq : (M ^ r).trace = (M' ^ r).trace := by
      have hM0 : LinearMap.toMatrix (Pi.basisFun K (Fin (d + 1)))
          (Pi.basisFun K (Fin (d + 1))) M.toLin' = M := by
        ext i j
        simp [Matrix.mulVec_single]
      have hpow1 : ∀ t : ℕ, LinearMap.toMatrix (Pi.basisFun K (Fin (d + 1)))
          (Pi.basisFun K (Fin (d + 1))) (M.toLin' ^ t) = M ^ t := by
        intro t
        induction t with
        | zero => simp
        | succ t ih => rw [pow_succ, pow_succ, LinearMap.toMatrix_mul, ih, hM0]
      have hpow2 : ∀ t : ℕ, LinearMap.toMatrix B B (M.toLin' ^ t) = M' ^ t := by
        intro t
        induction t with
        | zero => simp
        | succ t ih => rw [pow_succ, pow_succ, LinearMap.toMatrix_mul, ih]
      have h1 : (M ^ r).trace = LinearMap.trace K _ (M.toLin' ^ r) := by
        rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin (d + 1))), hpow1 r]
      have h2 : (M' ^ r).trace = LinearMap.trace K _ (M.toLin' ^ r) := by
        rw [LinearMap.trace_eq_matrix_trace K B, hpow2 r]
      exact h1.trans h2.symm
    rw [htr_eq, Matrix.trace, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Matrix.diag_apply, Fin.cons_zero, Fin.cons_succ]
    rw [(hpow_block r).1, ← hlamN r, Matrix.trace]
    congr 1
    exact Finset.sum_congr rfl fun i _ => (hpow_block r).2.2 i i

lemma exists_trace_pow_eq_sum {L K : Type} [Field L] [Field K] [IsAlgClosed K] [Algebra L K]
    {W : Type} [AddCommGroup W] [Module L W] [FiniteDimensional L W] (T : Module.End L W) :
    ∃ (n : ℕ) (lam : Fin n → K),
      ∀ r : ℕ, 1 ≤ r →
        (algebraMap L K) (LinearMap.trace L W (T ^ r)) =
          ∑ j : Fin n, (lam j) ^ r := by
  let d := Module.finrank L W
  let b : Module.Basis (Fin d) L W := Module.finBasis L W
  let M : Matrix (Fin d) (Fin d) L := LinearMap.toMatrix b b T
  let MK : Matrix (Fin d) (Fin d) K := M.map (algebraMap L K)
  obtain ⟨lam, hlam⟩ := exists_matrix_trace_pow_eq_sum d MK
  refine ⟨d, lam, fun r _ => ?_⟩
  have hpowM : ∀ t : ℕ, LinearMap.toMatrix b b (T ^ t) = M ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, pow_succ, LinearMap.toMatrix_mul, ih]
  have h1 : LinearMap.trace L W (T ^ r) = (M ^ r).trace := by
    rw [LinearMap.trace_eq_matrix_trace L b, hpowM r]
  rw [h1, ← hlam r]
  have h2 : MK ^ r = (M ^ r).map (algebraMap L K) := by
    rw [← RingHom.mapMatrix_apply, map_pow]
    rfl
  rw [h2, Matrix.trace, Matrix.trace, map_sum]
  rfl

lemma vandermonde_coeff_zero {K : Type} [Field K] (s : Finset K) (hs : ∀ u ∈ s, u ≠ 0)
    (c : K → K) (h : ∀ r : ℕ, 1 ≤ r → ∑ u ∈ s, c u * u ^ r = 0) :
    ∀ u ∈ s, c u = 0 := by
  classical
  let e : Fin s.card ≃ s := s.equivFin.symm
  let v : Fin s.card → K := fun j => (e j).1
  let w : Fin s.card → K := fun j => c (v j) * v j
  have hmul : (Matrix.vandermonde v).transpose.mulVec w = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    have hsum : ∑ j : Fin s.card, v j ^ (i : ℕ) * w j = ∑ u ∈ s, c u * u ^ ((i : ℕ) + 1) := by
      calc ∑ j : Fin s.card, v j ^ (i : ℕ) * w j
          = ∑ j : Fin s.card, c (e j).1 * (e j).1 ^ ((i : ℕ) + 1) :=
            Finset.sum_congr rfl fun j _ => by simp only [v, w, pow_succ]; ring
        _ = ∑ x : s, c x.1 * x.1 ^ ((i : ℕ) + 1) :=
            Fintype.sum_equiv e _ _ (fun _ => rfl)
        _ = ∑ u ∈ s, c u * u ^ ((i : ℕ) + 1) :=
            Finset.sum_coe_sort s (fun u => c u * u ^ ((i : ℕ) + 1))
    rw [hsum]
    exact h ((i : ℕ) + 1) (Nat.succ_pos _)
  have hdet : (Matrix.vandermonde v).transpose.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    simp only [Finset.mem_Ioi] at hj
    intro hsub
    have heq : v j = v i := sub_eq_zero.mp hsub
    have hij : j = i := e.injective (Subtype.ext heq)
    exact ne_of_gt hj hij
  have hw0 : w = 0 := by
    have hinv := Matrix.nonsing_inv_mul (Matrix.vandermonde v).transpose
      (isUnit_iff_ne_zero.mpr hdet)
    calc w = Matrix.mulVec (1 : Matrix (Fin s.card) (Fin s.card) K) w :=
          (Matrix.one_mulVec w).symm
      _ = Matrix.mulVec
            ((Matrix.vandermonde v).transpose⁻¹ * (Matrix.vandermonde v).transpose) w := by
        rw [hinv]
      _ = Matrix.mulVec (Matrix.vandermonde v).transpose⁻¹
            ((Matrix.vandermonde v).transpose.mulVec w) := by
        rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  intro u hu
  let j := e.symm ⟨u, hu⟩
  have hvj : v j = u := by simp [v, j]
  have hwj : c u * u = 0 := by
    have := congrFun hw0 j
    simpa [w, hvj] using this
  exact (mul_eq_zero.mp hwj).resolve_right (hs u hu)

lemma not_hasTraceFormulaCount_vieta_aux (p : ℕ) [Fact p.Prime] (c : ℕ) (hc : c = 1 ∨ c = 4)
    {L K : Type} [Field L] [Field K] [IsAlgClosed K] [CharZero K] [Algebra L K]
    {m : ℕ} {V : Fin m → Type} [(i : Fin m) → AddCommGroup (V i)]
    [(i : Fin m) → Module L (V i)] [∀ i, FiniteDimensional L (V i)]
    (F : (i : Fin m) → Module.End L (V i))
    (htrace : ∀ (r : ℕ), 1 ≤ r →
      ∀ (E : Type) [Field E] [Fintype E] [Algebra (ZMod p) E],
        Module.finrank (ZMod p) E = r →
        ∑ i : Fin m, ((-1 : L) ^ (i : ℕ)) * LinearMap.trace L (V i) (F i ^ r) =
          ((c * OMA.S_mo_359309.imagePointCount (ZMod p) (ARing (ZMod p)) (BRing (ZMod p)) E : ℕ) :
            L)) :
    False := by
  classical
  have hex : ∀ i : Fin m, ∃ (n : ℕ) (lam : Fin n → K),
      ∀ r : ℕ, 1 ≤ r →
        algebraMap L K (LinearMap.trace L (V i) (F i ^ r)) = ∑ j : Fin n, (lam j) ^ r :=
    fun i => exists_trace_pow_eq_sum (K := K) (F i)
  choose n lam hlam using hex
  let pK : K := (p : K)
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpK_ne : pK ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let targets : Finset K := {pK ^ 4, pK ^ 3, pK ^ 2, pK}
  let eigSet : Finset K :=
    (Finset.univ.biUnion fun i : Fin m => (Finset.univ.image (lam i))).filter (· ≠ 0)
  let s : Finset K := eigSet ∪ targets
  have hs_ne : ∀ u ∈ s, u ≠ 0 := by
    intro u hu
    rcases Finset.mem_union.mp hu with h1 | h2
    · exact (Finset.mem_filter.mp h1).2
    · simp only [targets, Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl | rfl | rfl
      · exact pow_ne_zero 4 hpK_ne
      · exact pow_ne_zero 3 hpK_ne
      · exact pow_ne_zero 2 hpK_ne
      · exact hpK_ne
  let mult : K → ℤ := fun u =>
    ∑ i : Fin m, ((-1 : ℤ) ^ (i : ℕ)) *
      (((Finset.univ.filter fun j : Fin (n i) => lam i j = u).card : ℕ) : ℤ)
  have hsum_eig : ∀ r : ℕ, 1 ≤ r →
      (∑ i : Fin m, ((-1 : K) ^ (i : ℕ)) *
          algebraMap L K (LinearMap.trace L (V i) (F i ^ r))) =
        ∑ u ∈ s, (mult u : K) * u ^ r := by
    intro r hr
    have hlhs : ∀ i : Fin m,
        algebraMap L K (LinearMap.trace L (V i) (F i ^ r)) =
          ∑ u ∈ s,
            (((Finset.univ.filter fun j : Fin (n i) => lam i j = u).card : ℕ) : K) * u ^ r := by
      intro i
      rw [hlam i r hr]
      have hsplit : ∑ j : Fin (n i), (lam i j) ^ r =
          ∑ j ∈ Finset.univ.filter (fun j => lam i j ≠ 0), (lam i j) ^ r := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro j _ hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
        rw [hj, zero_pow (by omega)]
      rw [hsplit]
      have hmaps : ∀ j ∈ Finset.univ.filter (fun j : Fin (n i) => lam i j ≠ 0), lam i j ∈ s := by
        intro j hj
        apply Finset.mem_union_left
        simp only [eigSet, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_image]
        exact ⟨⟨i, j, rfl⟩, (Finset.mem_filter.mp hj).2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hfilt : (Finset.univ.filter (fun j : Fin (n i) => lam i j ≠ 0)).filter
          (fun j => lam i j = u) = Finset.univ.filter (fun j => lam i j = u) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hs_ne u hu, h⟩⟩
      rw [hfilt]
      calc ∑ j ∈ Finset.univ.filter (fun j => lam i j = u), (lam i j) ^ r
          = ∑ _j ∈ Finset.univ.filter (fun j => lam i j = u), u ^ r :=
            Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    calc (∑ i : Fin m, ((-1 : K) ^ (i : ℕ)) *
            algebraMap L K (LinearMap.trace L (V i) (F i ^ r)))
        = ∑ i : Fin m, ((-1 : K) ^ (i : ℕ)) *
            ∑ u ∈ s, (((Finset.univ.filter fun j : Fin (n i) => lam i j = u).card : ℕ) : K) *
              u ^ r := Finset.sum_congr rfl fun i _ => by rw [hlhs i]
      _ = ∑ i : Fin m, ∑ u ∈ s,
            ((-1 : K) ^ (i : ℕ)) *
              (((Finset.univ.filter fun j : Fin (n i) => lam i j = u).card : ℕ) : K) * u ^ r :=
            Finset.sum_congr rfl fun i _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
      _ = ∑ u ∈ s, ∑ i : Fin m,
            ((-1 : K) ^ (i : ℕ)) *
              (((Finset.univ.filter fun j : Fin (n i) => lam i j = u).card : ℕ) : K) * u ^ r :=
            Finset.sum_comm
      _ = ∑ u ∈ s, (mult u : K) * u ^ r := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_mul]
            congr 1
            simp only [mult, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
              Int.cast_natCast]
  let rhsCoeff : K → K := fun u =>
    if u = pK ^ 4 then (5 * c : K)
    else if u = pK ^ 3 then (2 * c : K)
    else if u = pK ^ 2 then (-(c : K))
    else if u = pK then (2 * c : K)
    else 0
  have hpow_ne : ∀ a b : ℕ, a ≠ b → pK ^ a ≠ pK ^ b := by
    intro a b hab h
    have hnat : ((p ^ a : ℕ) : K) = ((p ^ b : ℕ) : K) := by simpa [pK] using h
    have heq : p ^ a = p ^ b := Nat.cast_injective hnat
    exact hab (Nat.pow_right_injective hp_ge2 heq)
  have hvanish : ∀ r : ℕ, 1 ≤ r → ∑ u ∈ s, (8 * (mult u : K) - rhsCoeff u) * u ^ r = 0 := by
    intro r hr
    have hr_ne : r ≠ 0 := by omega
    let E := GaloisField p r
    let _ : Fintype E := Fintype.ofFinite E
    have hfr : Module.finrank (ZMod p) E = r := GaloisField.finrank p hr_ne
    have hcardE : Fintype.card E = p ^ r := by
      have hcard := GaloisField.card p r hr_ne
      rwa [Nat.card_eq_fintype_card] at hcard
    have htr := htrace r hr E hfr
    have htrK : (∑ i : Fin m, ((-1 : K) ^ (i : ℕ)) *
        algebraMap L K (LinearMap.trace L (V i) (F i ^ r))) =
        ((c * OMA.S_mo_359309.imagePointCount (ZMod p) (ARing (ZMod p))
          (BRing (ZMod p)) E : ℕ) : K) := by
      have := congrArg (algebraMap L K) htr
      simpa only [map_sum, map_mul, map_pow, map_neg, map_one, map_natCast] using this
    rw [hsum_eig r hr] at htrK
    have hcnt := imagePointCount_vieta (E := E) (ZMod p)
    have hcntK : (8 : K) * (OMA.S_mo_359309.imagePointCount (ZMod p) (ARing (ZMod p))
        (BRing (ZMod p)) E : K) =
        5 * (pK ^ 4) ^ r + 2 * (pK ^ 3) ^ r - (pK ^ 2) ^ r + 2 * pK ^ r := by
      have hcast := congrArg (Int.cast (R := K)) hcnt
      rw [hcardE] at hcast
      simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_sub, Int.cast_pow,
        Int.cast_natCast, Nat.cast_pow] at hcast
      have hp4 : (pK ^ r) ^ 4 = (pK ^ 4) ^ r := by rw [← pow_mul, ← pow_mul, mul_comm]
      have hp3 : (pK ^ r) ^ 3 = (pK ^ 3) ^ r := by rw [← pow_mul, ← pow_mul, mul_comm]
      have hp2 : (pK ^ r) ^ 2 = (pK ^ 2) ^ r := by rw [← pow_mul, ← pow_mul, mul_comm]
      dsimp only [pK] at hp4 hp3 hp2 ⊢
      rw [hp4, hp3, hp2] at hcast
      exact hcast
    have hrhs_sum : ∑ u ∈ s, rhsCoeff u * u ^ r =
        (c : K) * (5 * (pK ^ 4) ^ r + 2 * (pK ^ 3) ^ r - (pK ^ 2) ^ r + 2 * pK ^ r) := by
      have hsub : targets ⊆ s := Finset.subset_union_right
      rw [← Finset.sum_subset hsub (fun u _ hu => by
        have h1 : u ≠ pK ^ 4 := fun h => hu (by simp [targets, h])
        have h2 : u ≠ pK ^ 3 := fun h => hu (by simp [targets, h])
        have h3 : u ≠ pK ^ 2 := fun h => hu (by simp [targets, h])
        have h4 : u ≠ pK := fun h => hu (by simp [targets, h])
        simp [rhsCoeff, h1, h2, h3, h4])]
      have h43 : pK ^ 4 ≠ pK ^ 3 := hpow_ne 4 3 (by decide)
      have h42 : pK ^ 4 ≠ pK ^ 2 := hpow_ne 4 2 (by decide)
      have h41 : pK ^ 4 ≠ pK := by simpa using hpow_ne 4 1 (by decide)
      have h32 : pK ^ 3 ≠ pK ^ 2 := hpow_ne 3 2 (by decide)
      have h31 : pK ^ 3 ≠ pK := by simpa using hpow_ne 3 1 (by decide)
      have h21 : pK ^ 2 ≠ pK := by simpa using hpow_ne 2 1 (by decide)
      simp only [targets, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.sum_singleton, h43, h42, h41, h32, h31, h21, or_self, not_false_eq_true]
      simp only [rhsCoeff, ↓reduceIte, h43.symm, h42.symm, h41.symm, h32.symm, h31.symm, h21.symm]
      ring
    calc ∑ u ∈ s, (8 * (mult u : K) - rhsCoeff u) * u ^ r
        = 8 * (∑ u ∈ s, (mult u : K) * u ^ r) - ∑ u ∈ s, rhsCoeff u * u ^ r := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun u _ => by ring
      _ = 8 * ((c : K) * (OMA.S_mo_359309.imagePointCount (ZMod p) (ARing (ZMod p))
            (BRing (ZMod p)) E : K)) -
            (c : K) * (5 * (pK ^ 4) ^ r + 2 * (pK ^ 3) ^ r - (pK ^ 2) ^ r + 2 * pK ^ r) := by
          rw [htrK, hrhs_sum, Nat.cast_mul]
      _ = (c : K) * ((8 : K) * (OMA.S_mo_359309.imagePointCount (ZMod p) (ARing (ZMod p))
            (BRing (ZMod p)) E : K) -
            (5 * (pK ^ 4) ^ r + 2 * (pK ^ 3) ^ r - (pK ^ 2) ^ r + 2 * pK ^ r)) := by ring
      _ = 0 := by rw [hcntK, sub_self, mul_zero]
  have hp4_mem : pK ^ 4 ∈ s := Finset.mem_union_right _ (by simp [targets])
  have hc0 := vandermonde_coeff_zero s hs_ne (fun u => 8 * (mult u : K) - rhsCoeff u) hvanish
    (pK ^ 4) hp4_mem
  simp only [rhsCoeff, ↓reduceIte] at hc0
  have hint_eq : ((8 * mult (pK ^ 4) : ℤ) : K) = ((5 * (c : ℤ) : ℤ) : K) := by
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    linear_combination hc0
  have hZ : 8 * mult (pK ^ 4) = 5 * (c : ℤ) := Int.cast_injective hint_eq
  rcases hc with rfl | rfl <;> omega

lemma not_hasTraceFormulaCount_vieta (p : ℕ) [Fact p.Prime] (c : ℕ) (hc : c = 1 ∨ c = 4) :
    ¬ OMA.S_mo_359309.HasTraceFormulaCount (ZMod p) (ARing (ZMod p)) (BRing (ZMod p)) c := by
  rintro ⟨L, _, _, m, V, _, _, _, F, htrace⟩
  have : CharZero (AlgebraicClosure L) :=
    charZero_of_injective_algebraMap (algebraMap L (AlgebraicClosure L)).injective
  exact not_hasTraceFormulaCount_vieta_aux p c hc (K := AlgebraicClosure L) F htrace

end TraceVandermonde

end

end MO359309Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359309.main) := by
  rintro ⟨Q₀, hmain⟩
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes Q₀
  have : Fact p.Prime := ⟨hp_prime⟩
  have hrc : Q₀ ≤ ringChar (ZMod p) := by rwa [ZMod.ringChar_zmod_n]
  have hcard : Q₀ ≤ Fintype.card (ZMod p) := by rwa [ZMod.card]
  have hres := hmain (ZMod p) hrc hcard (MO359309Proof.ARing (ZMod p))
    (MO359309Proof.BRing (ZMod p))
    (fun E _ _ => ⟨MO359309Proof.isDomain_tensor_mvPoly (ZMod p) E,
      MO359309Proof.isDomain_tensor_mvPoly (ZMod p) E⟩)
    (MO359309Proof.bRing_finite (ZMod p))
    (MO359309Proof.bRing_free (ZMod p))
    (by rw [MO359309Proof.bRing_finrank]; norm_num)
    (MO359309Proof.hasConstantGenericGaloisGroup_vieta (ZMod p))
  rw [MO359309Proof.bRing_finrank] at hres
  rcases hres with h1 | h4
  · exact MO359309Proof.not_hasTraceFormulaCount_vieta p 1 (Or.inl rfl) h1
  · exact MO359309Proof.not_hasTraceFormulaCount_vieta p 4 (Or.inr rfl) h4
