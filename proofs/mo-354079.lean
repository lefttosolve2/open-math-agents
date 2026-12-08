import OMAStatements.S_mo_354079
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Disproof of MathOverflow 354079

We disprove Sebastien Palcoux's question on the extended cyclotomic criterion for noncommutative
complex unitary fusion categories.

For any finite group `G` and subgroup `H ≤ G` (equipped with a left-coset transversal containing
`1`), we construct the complex unitary fusion category `Bimod G H` of finite-dimensional
`G`-graded Hilbert `(ℂ[H], ℂ[H])`-bimodules (equivalently, unitary representations of the action
groupoid `(H × H) ⋉ G`), endowed with the balanced convolution tensor product, operator `C*`-norm,
Hilbert-space dagger, abelian structure, and unitary duals solving the conjugate equations.

Specializing to the alternating group `G = A₅` of order `60` and the order-`2` subgroup
`H = {1, (0 1)(2 3)}`, we obtain a rank-`18` complex unitary fusion category with noncommutative
Grothendieck ring. For the simple bimodule `X₅` supported on the double coset of the `5`-cycle
`(0 2 4 3 1)`, the fusion matrix `M` satisfies `(M³ + M² + M - 2 I) (e₆ - e₄) = 0`, so the
irreducible cubic `f(X) = X³ + X² + X - 2 ∈ ℚ[X]` (discriminant `-139`, Galois group `S₃`) divides
the characteristic polynomial of `M`. The unique real root `r ∈ (0, 1)` of `f` is therefore an
eigenvalue of `M` that does not belong to any cyclotomic field `ℚ(ζ_n)` (every irreducible
polynomial over `ℚ` having a real root in an abelian Galois extension of `ℚ` is totally real,
whereas `f` is strictly increasing on `ℝ`), hence is not a cyclotomic integer.
-/

open CategoryTheory CategoryTheory.Limits Matrix Polynomial
open scoped MonoidalCategory ComplexConjugate ComplexOrder IntermediateField Matrix.Norms.L2Operator

namespace MO354079

/-! ## Section 1: The `C*`-category of finite-dimensional `G`-graded unitary `(H, H)`-bimodules -/

section GeneralBimod

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
variable {H : Subgroup G} [Fintype H] [DecidableEq H]

/-- Finite-dimensional `G`-graded complex Hilbert space with unitary grading-compatible
`(H × H)`-action (`(h₁, h₂)` shifts degree `g` to `h₁ g h₂⁻¹`). -/
structure Bimod (G : Type) [Group G] (H : Subgroup G) : Type where
  n : ℕ
  grade : Fin n → G
  act : H → H → Matrix (Fin n) (Fin n) ℂ
  act_one : act 1 1 = 1
  act_mul : ∀ h₁ k₁ h₂ k₂, act (h₁ * k₁) (h₂ * k₂) = act h₁ h₂ * act k₁ k₂
  act_conj : ∀ h₁ h₂, (act h₁ h₂)ᴴ = act h₁⁻¹ h₂⁻¹
  act_grade : ∀ h₁ h₂ i j, act h₁ h₂ i j ≠ 0 → grade i = h₁.1 * grade j * h₂.1⁻¹

namespace Bimod

lemma act_conj_mul_self (X : Bimod G H) (h₁ h₂ : H) :
    (X.act h₁ h₂)ᴴ * X.act h₁ h₂ = 1 := by
  rw [X.act_conj, ← X.act_mul, inv_mul_cancel, inv_mul_cancel, X.act_one]

lemma act_mul_conj_self (X : Bimod G H) (h₁ h₂ : H) :
    X.act h₁ h₂ * (X.act h₁ h₂)ᴴ = 1 := by
  rw [X.act_conj, ← X.act_mul, mul_inv_cancel, mul_inv_cancel, X.act_one]

/-- Grading-preserving `(H × H)`-equivariant linear maps between `X` and `Y`. -/
structure Hom (X Y : Bimod G H) : Type where
  mat : Matrix (Fin Y.n) (Fin X.n) ℂ
  grade_eq : ∀ i j, mat i j ≠ 0 → Y.grade i = X.grade j
  comm : ∀ h₁ h₂, mat * X.act h₁ h₂ = Y.act h₁ h₂ * mat

lemma Hom.ext {X Y : Bimod G H} {f g : Hom X Y} (h : f.mat = g.mat) : f = g := by
  cases f; cases g; cases h; rfl

instance instCategory : Category.{0} (Bimod G H) where
  Hom := Hom
  id X :=
    { mat := 1
      grade_eq := fun i j h => by
        by_cases hij : i = j
        · subst hij; rfl
        · exact absurd (Matrix.one_apply_ne hij) h
      comm := fun _ _ => by simp }
  comp f g :=
    { mat := g.mat * f.mat
      grade_eq := fun i j h => by
        rw [Matrix.mul_apply] at h
        obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        exact (g.grade_eq i k (left_ne_zero_of_mul hk)).trans
          (f.grade_eq k j (right_ne_zero_of_mul hk))
      comm := fun h₁ h₂ => by rw [Matrix.mul_assoc, f.comm, ← Matrix.mul_assoc, g.comm,
        Matrix.mul_assoc] }
  id_comp f := Hom.ext (Matrix.mul_one f.mat)
  comp_id f := Hom.ext (Matrix.one_mul f.mat)
  assoc f g h := Hom.ext (Matrix.mul_assoc h.mat g.mat f.mat).symm

@[simp] lemma id_mat (X : Bimod G H) : Hom.mat (𝟙 X) = 1 := rfl
@[simp] lemma comp_mat {X Y Z : Bimod G H} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).mat = g.mat * f.mat := rfl

instance instAddCommGroupHom (X Y : Bimod G H) : AddCommGroup (X ⟶ Y) where
  zero := ⟨0, fun _ _ h => absurd rfl h, fun _ _ => by simp⟩
  add f g :=
    { mat := f.mat + g.mat
      grade_eq := fun i j h => by
        by_cases hf : f.mat i j = 0
        · exact g.grade_eq i j fun hg => h (by simp [hf, hg])
        · exact f.grade_eq i j hf
      comm := fun h₁ h₂ => by rw [Matrix.add_mul, Matrix.mul_add, f.comm, g.comm] }
  neg f :=
    { mat := -f.mat
      grade_eq := fun i j h => f.grade_eq i j (by simpa using h)
      comm := fun h₁ h₂ => by simp [f.comm] }
  sub f g :=
    { mat := f.mat - g.mat
      grade_eq := fun i j h => by
        rw [Matrix.sub_apply, sub_ne_zero] at h
        by_cases hf : f.mat i j = 0
        · exact g.grade_eq i j (fun hg => h (hf.trans hg.symm))
        · exact f.grade_eq i j hf
      comm := fun h₁ h₂ => by rw [Matrix.sub_mul, Matrix.mul_sub, f.comm, g.comm] }
  nsmul k f :=
    { mat := k • f.mat
      grade_eq := fun i j h => f.grade_eq i j fun hf => h (by simp [hf])
      comm := fun h₁ h₂ => by simp [Matrix.smul_mul, Matrix.mul_smul, f.comm] }
  zsmul k f :=
    { mat := k • f.mat
      grade_eq := fun i j h => f.grade_eq i j fun hf => h (by simp [hf])
      comm := fun h₁ h₂ => by simp [Matrix.smul_mul, Matrix.mul_smul, f.comm] }
  add_assoc _ _ _ := Hom.ext (add_assoc _ _ _)
  zero_add _ := Hom.ext (zero_add _)
  add_zero _ := Hom.ext (add_zero _)
  add_comm _ _ := Hom.ext (add_comm _ _)
  neg_add_cancel _ := Hom.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := Hom.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := Hom.ext (zero_smul ℕ _)
  nsmul_succ _ _ := Hom.ext (succ_nsmul _ _)
  zsmul_zero' _ := Hom.ext (zero_smul ℤ _)
  zsmul_succ' _ _ := Hom.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Hom.ext (SubNegMonoid.zsmul_neg' _ _)

@[simp] lemma zero_mat (X Y : Bimod G H) : (0 : X ⟶ Y).mat = 0 := rfl
@[simp] lemma add_mat {X Y : Bimod G H} (f g : X ⟶ Y) : (f + g).mat = f.mat + g.mat := rfl
@[simp] lemma neg_mat {X Y : Bimod G H} (f : X ⟶ Y) : (-f).mat = -f.mat := rfl
@[simp] lemma sub_mat {X Y : Bimod G H} (f g : X ⟶ Y) : (f - g).mat = f.mat - g.mat := rfl

instance instPreadditive : Preadditive (Bimod G H) where
  homGroup := instAddCommGroupHom
  add_comp _ _ _ _ _ _ := Hom.ext (Matrix.mul_add _ _ _)
  comp_add _ _ _ _ _ _ := Hom.ext (Matrix.add_mul _ _ _)

instance instModuleHom (X Y : Bimod G H) : Module ℂ (X ⟶ Y) where
  smul c f :=
    { mat := c • f.mat
      grade_eq := fun i j h => f.grade_eq i j fun hf => h (by simp [hf])
      comm := fun h₁ h₂ => by simp [Matrix.smul_mul, Matrix.mul_smul, f.comm] }
  one_smul _ := Hom.ext (one_smul ℂ _)
  mul_smul _ _ _ := Hom.ext (mul_smul _ _ _)
  smul_zero _ := Hom.ext (smul_zero _)
  smul_add _ _ _ := Hom.ext (smul_add _ _ _)
  add_smul _ _ _ := Hom.ext (add_smul _ _ _)
  zero_smul _ := Hom.ext (zero_smul ℂ _)

@[simp] lemma smul_mat {X Y : Bimod G H} (c : ℂ) (f : X ⟶ Y) : (c • f).mat = c • f.mat := rfl

instance instLinear : Linear ℂ (Bimod G H) where
  homModule := instModuleHom
  smul_comp _ _ _ _ _ _ := Hom.ext (Matrix.mul_smul _ _ _)
  comp_smul _ _ _ _ _ _ := Hom.ext (Matrix.smul_mul _ _ _)

/-- Linear embedding of `X ⟶ Y` into `Matrix (Fin Y.n) (Fin X.n) ℂ`. -/
def homToMat (X Y : Bimod G H) : (X ⟶ Y) →ₗ[ℂ] Matrix (Fin Y.n) (Fin X.n) ℂ where
  toFun f := f.mat
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance instFiniteDimensionalHom (X Y : Bimod G H) : FiniteDimensional ℂ (X ⟶ Y) :=
  FiniteDimensional.of_injective (homToMat X Y) fun _ _ => Hom.ext

/-- Hilbert-space adjoint on morphisms. -/
def dagger {X Y : Bimod G H} (f : X ⟶ Y) : Y ⟶ X where
  mat := f.matᴴ
  grade_eq i j h := (f.grade_eq j i (by simpa using h)).symm
  comm h₁ h₂ := by
    have := congrArg Matrix.conjTranspose (f.comm h₁⁻¹ h₂⁻¹)
    simp only [Matrix.conjTranspose_mul, X.act_conj, Y.act_conj, inv_inv] at this
    exact this.symm

@[simp] lemma dagger_mat {X Y : Bimod G H} (f : X ⟶ Y) : (dagger f).mat = f.matᴴ := rfl

/-- The positive semidefinite square root of `f ≫ dagger f` is a self-adjoint morphism. -/
noncomputable def posSqrt {X Y : Bimod G H} (f : X ⟶ Y) : X ⟶ X := by
  let P : Matrix (Fin X.n) (Fin X.n) ℂ := f.matᴴ * f.mat
  have hP : P.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self f.mat
  have hH : P.IsHermitian := hP.isHermitian
  let U : Matrix (Fin X.n) (Fin X.n) ℂ := (hH.eigenvectorUnitary : Matrix (Fin X.n) (Fin X.n) ℂ)
  have hU₁ : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU₂ : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  let d : Fin X.n → ℂ := fun i => ((hH.eigenvalues i : ℝ) : ℂ)
  let s : Fin X.n → ℂ := fun i => ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ)
  have hspec : P = U * Matrix.diagonal d * Uᴴ := by
    simpa [U, d, Function.comp_def, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.mul_assoc] using hH.spectral_theorem
  let Q : Matrix (Fin X.n) (Fin X.n) ℂ := U * Matrix.diagonal s * Uᴴ
  have hcomm : ∀ B : Matrix (Fin X.n) (Fin X.n) ℂ, P * B = B * P → Q * B = B * Q := by
    intro B hPB
    have hdiag : Matrix.diagonal d * (Uᴴ * B * U) = (Uᴴ * B * U) * Matrix.diagonal d := by
      calc Matrix.diagonal d * (Uᴴ * B * U)
          = Uᴴ * (U * Matrix.diagonal d * Uᴴ * B) * U := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU₁, Matrix.one_mul]
        _ = Uᴴ * (B * (U * Matrix.diagonal d * Uᴴ)) * U := by rw [← hspec, hPB, hspec]
        _ = (Uᴴ * B * U) * Matrix.diagonal d := by
            simp only [Matrix.mul_assoc, hU₁, Matrix.mul_one]
    have hsdiag : Matrix.diagonal s * (Uᴴ * B * U) = (Uᴴ * B * U) * Matrix.diagonal s := by
      ext i j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hij : (Uᴴ * B * U) i j = 0
      · simp [hij]
      · have h1 := congrFun (congrFun hdiag i) j
        simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm _ (d j)] at h1
        have hd : d i = d j := mul_right_cancel₀ hij h1
        have hev : hH.eigenvalues i = hH.eigenvalues j := Complex.ofReal_injective hd
        simp [s, hev, mul_comm]
    calc Q * B = U * (Matrix.diagonal s * (Uᴴ * B * U)) * Uᴴ := by
          simp only [Q, Matrix.mul_assoc]; rw [hU₂, Matrix.mul_one]
      _ = U * ((Uᴴ * B * U) * Matrix.diagonal s) * Uᴴ := by rw [hsdiag]
      _ = B * Q := by
          simp only [Q, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc U Uᴴ, hU₂, Matrix.one_mul]
  refine ⟨Q, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    let Eg : Matrix (Fin X.n) (Fin X.n) ℂ :=
      Matrix.diagonal (fun k => if X.grade k = X.grade i then 1 else 0)
    have hPE : P * Eg = Eg * P := by
      ext a b
      simp only [Eg, Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hab : P a b = 0
      · simp [hab]
      · have hg : X.grade a = X.grade b := (f ≫ dagger f).grade_eq a b hab
        simp [hg]
    have hQE := congrFun (congrFun (hcomm Eg hPE) i) j
    simp only [Eg, Matrix.mul_diagonal, Matrix.diagonal_mul, ↓reduceIte, if_neg (Ne.symm hne),
      mul_zero, one_mul] at hQE
    exact hij hQE.symm
  · intro h₁ h₂
    exact hcomm (X.act h₁ h₂) ((f ≫ dagger f).comm h₁ h₂)

lemma posSqrt_spec {X Y : Bimod G H} (f : X ⟶ Y) :
    dagger (posSqrt f) = posSqrt f ∧ f ≫ dagger f = posSqrt f ≫ dagger (posSqrt f) := by
  let P : Matrix (Fin X.n) (Fin X.n) ℂ := f.matᴴ * f.mat
  have hP : P.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self f.mat
  have hH : P.IsHermitian := hP.isHermitian
  let U : Matrix (Fin X.n) (Fin X.n) ℂ := (hH.eigenvectorUnitary : Matrix (Fin X.n) (Fin X.n) ℂ)
  have hU₁ : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  let s : Fin X.n → ℂ := fun i => ((Real.sqrt (hH.eigenvalues i) : ℝ) : ℂ)
  have hs_conj : (Matrix.diagonal s)ᴴ = Matrix.diagonal s := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [s]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  have hQ_conj : (posSqrt f).matᴴ = (posSqrt f).mat := by
    change (U * Matrix.diagonal s * Uᴴ)ᴴ = U * Matrix.diagonal s * Uᴴ
    simp [Matrix.conjTranspose_mul, hs_conj, Matrix.mul_assoc]
  refine ⟨Hom.ext hQ_conj, Hom.ext ?_⟩
  simp only [comp_mat, dagger_mat, hQ_conj]
  change P = (U * Matrix.diagonal s * Uᴴ) * (U * Matrix.diagonal s * Uᴴ)
  have hss : Matrix.diagonal s * Matrix.diagonal s =
      Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    simp only [s]; exact_mod_cast Real.mul_self_sqrt (hP.eigenvalues_nonneg i)
  have hmid : (U * Matrix.diagonal s * Uᴴ) * (U * Matrix.diagonal s * Uᴴ) =
      U * (Matrix.diagonal s * Matrix.diagonal s) * Uᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU₁, Matrix.one_mul]
  rw [hmid, hss]
  simpa [U, Function.comp_def, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.mul_assoc] using hH.spectral_theorem

/-! ## Section 2: Finite biproducts, invariant subobjects, and `Abelian (Bimod G H)` -/

/-- The zero bimodule (`n = 0`). -/
def zeroObj : Bimod G H where
  n := 0
  grade := Fin.elim0
  act _ _ := 0
  act_one := Subsingleton.elim _ _
  act_mul _ _ _ _ := Subsingleton.elim _ _
  act_conj _ _ := Subsingleton.elim _ _
  act_grade _ _ i := i.elim0

lemma isZero_zeroObj : IsZero (zeroObj : Bimod G H) where
  unique_to X := ⟨⟨0⟩, fun f => Hom.ext (Matrix.ext fun _ j => j.elim0)⟩
  unique_from X := ⟨⟨0⟩, fun f => Hom.ext (Matrix.ext fun i _ => i.elim0)⟩

instance instHasZeroObject : HasZeroObject (Bimod G H) := ⟨⟨zeroObj, isZero_zeroObj⟩⟩

/-- Direct sum of two bimodules. -/
def biprodObj (X Y : Bimod G H) : Bimod G H where
  n := X.n + Y.n
  grade k := Sum.elim X.grade Y.grade (finSumFinEquiv.symm k)
  act h₁ h₂ := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (X.act h₁ h₂) 0 0 (Y.act h₁ h₂))
  act_one := by
    ext i j; obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    have heq : finSumFinEquiv i = finSumFinEquiv j ↔ i = j := finSumFinEquiv.injective.eq_iff
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.one_apply, heq]
    cases i <;> cases j <;> simp [X.act_one, Y.act_one, Matrix.one_apply]
  act_mul h₁ k₁ h₂ k₂ := by
    ext i j; obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp finSumFinEquiv]
    cases i <;> cases j <;> simp [Fintype.sum_sum_type, X.act_mul, Y.act_mul, Matrix.mul_apply]
  act_conj h₁ h₂ := by
    ext i j; obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    cases i <;> cases j <;> simp [← X.act_conj, ← Y.act_conj]
  act_grade h₁ h₂ i j hij := by
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    simp only [Equiv.symm_apply_apply, Matrix.reindex_apply, Matrix.submatrix_apply] at hij ⊢
    cases i <;> cases j
    · exact X.act_grade h₁ h₂ _ _ hij
    · exact absurd rfl hij
    · exact absurd rfl hij
    · exact Y.act_grade h₁ h₂ _ _ hij

/-- Binary biproduct data for `X` and `Y`. -/
def binaryBiproductData (X Y : Bimod G H) : BinaryBiproductData X Y := by
  let inlM : Matrix (Fin (X.n + Y.n)) (Fin X.n) ℂ := fun i j =>
    match finSumFinEquiv.symm i with | Sum.inl i' => if i' = j then 1 else 0 | Sum.inr _ => 0
  let inrM : Matrix (Fin (X.n + Y.n)) (Fin Y.n) ℂ := fun i j =>
    match finSumFinEquiv.symm i with | Sum.inl _ => 0 | Sum.inr i' => if i' = j then 1 else 0
  let hinl : X ⟶ biprodObj X Y :=
    { mat := inlM
      grade_eq := fun i j h => by
        obtain ⟨i' | i', rfl⟩ := finSumFinEquiv.surjective i <;> simp [inlM] at h
        subst h; simp [biprodObj]
      comm := fun h₁ h₂ => by
        ext i j; obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
        change (∑ k, inlM _ k * X.act h₁ h₂ k j) = ∑ k, (biprodObj X Y).act h₁ h₂ _ k * inlM k j
        symm; refine (Fintype.sum_equiv finSumFinEquiv.symm _ (fun k => (biprodObj X Y).act h₁ h₂ (finSumFinEquiv i') (finSumFinEquiv k) * inlM (finSumFinEquiv k) j) (fun k => by simp)).trans ?_
        cases i' <;> simp [inlM, biprodObj, Fintype.sum_sum_type] }
  let hinr : Y ⟶ biprodObj X Y :=
    { mat := inrM
      grade_eq := fun i j h => by
        obtain ⟨i' | i', rfl⟩ := finSumFinEquiv.surjective i <;> simp [inrM] at h
        subst h; simp [biprodObj]
      comm := fun h₁ h₂ => by
        ext i j; obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
        change (∑ k, inrM _ k * Y.act h₁ h₂ k j) = ∑ k, (biprodObj X Y).act h₁ h₂ _ k * inrM k j
        symm; refine (Fintype.sum_equiv finSumFinEquiv.symm _ (fun k => (biprodObj X Y).act h₁ h₂ (finSumFinEquiv i') (finSumFinEquiv k) * inrM (finSumFinEquiv k) j) (fun k => by simp)).trans ?_
        cases i' <;> simp [inrM, biprodObj, Fintype.sum_sum_type] }
  let bc : BinaryBicone X Y :=
    { pt := biprodObj X Y
      fst := dagger hinl
      snd := dagger hinr
      inl := hinl
      inr := hinr
      inl_fst := Hom.ext <| by
        ext i j; change ∑ k, star (inlM k i) * inlM k j = (1 : Matrix _ _ ℂ) i j
        rw [← Equiv.sum_comp finSumFinEquiv]; simp [inlM, Matrix.one_apply, eq_comm]
      inl_snd := Hom.ext <| by
        ext i j; change ∑ k, star (inrM k i) * inlM k j = 0
        rw [← Equiv.sum_comp finSumFinEquiv]; simp [inlM, inrM]
      inr_fst := Hom.ext <| by
        ext i j; change ∑ k, star (inlM k i) * inrM k j = 0
        rw [← Equiv.sum_comp finSumFinEquiv]; simp [inlM, inrM]
      inr_snd := Hom.ext <| by
        ext i j; change ∑ k, star (inrM k i) * inrM k j = (1 : Matrix _ _ ℂ) i j
        rw [← Equiv.sum_comp finSumFinEquiv]; simp [inrM, Matrix.one_apply, eq_comm] }
  have htotal : bc.fst ≫ bc.inl + bc.snd ≫ bc.inr = 𝟙 bc.pt := Hom.ext <| by
    ext i j
    obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j
    change (∑ k, inlM (finSumFinEquiv i') k * star (inlM (finSumFinEquiv j') k)) +
        (∑ k, inrM (finSumFinEquiv i') k * star (inrM (finSumFinEquiv j') k)) =
      if finSumFinEquiv i' = finSumFinEquiv j' then 1 else 0
    simp only [finSumFinEquiv.injective.eq_iff]
    cases i' <;> cases j' <;> simp [inlM, inrM]
  exact
    { bicone := bc
      isBilimit :=
        { isLimit := BinaryFan.IsLimit.mk _ (fun f g => f ≫ bc.inl + g ≫ bc.inr)
            (fun f g => by simp [Preadditive.add_comp, Category.assoc, bc.inl_fst, bc.inr_fst])
            (fun f g => by simp [Preadditive.add_comp, Category.assoc, bc.inl_snd, bc.inr_snd])
            (fun f g m h1 h2 => by
              let m' : _ ⟶ bc.pt := m
              have h1' : m' ≫ bc.fst = f := h1; have h2' : m' ≫ bc.snd = g := h2
              calc m' = m' ≫ 𝟙 bc.pt := (Category.comp_id m').symm
                _ = m' ≫ (bc.fst ≫ bc.inl + bc.snd ≫ bc.inr) := congrArg (m' ≫ ·) htotal.symm
                _ = (m' ≫ bc.fst) ≫ bc.inl + (m' ≫ bc.snd) ≫ bc.inr := by
                    rw [Preadditive.comp_add, Category.assoc, Category.assoc]
                _ = f ≫ bc.inl + g ≫ bc.inr := by rw [h1', h2'])
          isColimit := BinaryCofan.IsColimit.mk _ (fun f g => bc.fst ≫ f + bc.snd ≫ g)
            (fun f g => by simp [Preadditive.comp_add, ← Category.assoc, bc.inl_fst, bc.inl_snd])
            (fun f g => by simp [Preadditive.comp_add, ← Category.assoc, bc.inr_fst, bc.inr_snd])
            (fun f g m h1 h2 => by
              let m' : bc.pt ⟶ _ := m
              have h1' : bc.inl ≫ m' = f := h1; have h2' : bc.inr ≫ m' = g := h2
              calc m' = 𝟙 bc.pt ≫ m' := (Category.id_comp m').symm
                _ = (bc.fst ≫ bc.inl + bc.snd ≫ bc.inr) ≫ m' := congrArg (· ≫ m') htotal.symm
                _ = bc.fst ≫ (bc.inl ≫ m') + bc.snd ≫ (bc.inr ≫ m') := by
                    rw [Preadditive.add_comp, Category.assoc, Category.assoc]
                _ = bc.fst ≫ f + bc.snd ≫ g := by rw [h1', h2']) } }

instance instHasBinaryBiproducts : HasBinaryBiproducts (Bimod G H) :=
  HasBinaryBiproducts.mk fun X Y => ⟨⟨binaryBiproductData X Y⟩⟩

instance instHasFiniteProducts : HasFiniteProducts (Bimod G H) :=
  hasFiniteProducts_of_has_binary_and_terminal

instance instHasFiniteBiproducts : HasFiniteBiproducts (Bimod G H) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- The `g`-homogeneous subspace of `EuclideanSpace ℂ (Fin X.n)`. -/
noncomputable def gradeSub (X : Bimod G H) (g : G) :
    Submodule ℂ (EuclideanSpace ℂ (Fin X.n)) where
  carrier := { v | ∀ i, X.grade i ≠ g → v i = 0 }
  zero_mem' _ _ := rfl
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  smul_mem' c _ ha i hi := by simp [ha i hi]

/-- Grade- and `(H × H)`-invariance predicate on a subspace of `EuclideanSpace ℂ (Fin X.n)`. -/
def IsInvSub (X : Bimod G H) (W : Submodule ℂ (EuclideanSpace ℂ (Fin X.n))) : Prop :=
  (∀ g : G, ∀ v ∈ W, (WithLp.equiv 2 (Fin X.n → ℂ)).symm
    (fun i => if X.grade i = g then v i else 0) ∈ W) ∧
  (∀ h₁ h₂ : H, ∀ v ∈ W, Matrix.toEuclideanLin (X.act h₁ h₂) v ∈ W)

/-- Isometric inclusion of an invariant subspace `W` as a `Bimod G H` subobject. -/
noncomputable def subBimodOfInv (X : Bimod G H) (W : Submodule ℂ (EuclideanSpace ℂ (Fin X.n)))
    (hW : IsInvSub X W) :
    Σ' (S : Bimod G H) (ι : S ⟶ X),
      ι.matᴴ * ι.mat = 1 ∧ LinearMap.range (Matrix.toEuclideanLin ι.mat) = W ∧
      S.n ≤ X.n := by
  let Wg : G → Submodule ℂ (EuclideanSpace ℂ (Fin X.n)) := fun g => W ⊓ gradeSub X g
  let onb : ∀ g : G, OrthonormalBasis (Fin (Module.finrank ℂ (Wg g))) ℂ (Wg g) :=
    fun g => stdOrthonormalBasis ℂ (Wg g)
  let J : Type := Σ g : G, Fin (Module.finrank ℂ (Wg g))
  let m : ℕ := Fintype.card J
  let e : Fin m ≃ J := (Fintype.equivFin J).symm
  let vec : Fin m → EuclideanSpace ℂ (Fin X.n) := fun a => ((onb (e a).1 (e a).2) : _)
  have hvec_W : ∀ a, vec a ∈ W := fun a => (onb (e a).1 (e a).2).2.1
  have hvec_gr : ∀ a i, vec a i ≠ 0 → X.grade i = (e a).1 := fun a i h => by
    by_contra hne; exact h ((onb (e a).1 (e a).2).2.2 i hne)
  have horth : Orthonormal ℂ vec := by
    rw [orthonormal_iff_ite]
    intro a b
    by_cases hg : (e a).1 = (e b).1
    · rcases ha_eq : e a with ⟨ga, ia⟩
      rcases hb_eq : e b with ⟨gb, ib⟩
      simp only [ha_eq, hb_eq] at hg
      subst hg
      have h1 := orthonormal_iff_ite.mp (onb ga).orthonormal ia ib
      have heq : a = b ↔ ia = ib :=
        ⟨fun h => eq_of_heq (Sigma.mk.inj_iff.mp ((ha_eq.symm.trans (congrArg e h)).trans hb_eq)).2,
         fun h => e.injective (by rw [ha_eq, hb_eq, h])⟩
      have hva : vec a = ((onb ga ia) : _) := by dsimp only [vec]; rw [ha_eq]
      have hvb : vec b = ((onb ga ib) : _) := by dsimp only [vec]; rw [hb_eq]
      rw [hva, hvb]
      refine h1.trans ?_
      by_cases h : a = b
      · rw [if_pos h, if_pos (heq.mp h)]
      · rw [if_neg h, if_neg (mt heq.mpr h)]
    · rw [if_neg (fun h => hg (by rw [h])), EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hbi : vec b i = 0
      · simp [hbi]
      · have hai : vec a i = 0 := by
          by_contra hai
          exact hg ((hvec_gr a i hai).symm.trans (hvec_gr b i hbi))
        simp [hai]
  let M : Matrix (Fin X.n) (Fin m) ℂ := fun i a => vec a i
  have hMM : Mᴴ * M = 1 := by
    ext a b
    have h1 := orthonormal_iff_ite.mp horth a b
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h1
    change ∑ i, star (M i a) * M i b = if a = b then 1 else 0
    rw [← h1]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hcol : ∀ a, Matrix.toEuclideanLin M (EuclideanSpace.single a 1) = vec a := by
    intro a; ext i
    change (M *ᵥ (EuclideanSpace.single a (1 : ℂ)).ofLp) i = (vec a).ofLp i
    simp [Matrix.mulVec, dotProduct, M]
  have hrange : LinearMap.range (Matrix.toEuclideanLin M) = W := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      have hu : u = ∑ a : Fin m, u.ofLp a • EuclideanSpace.single a 1 := by
        ext a; rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single a]
        · simp [EuclideanSpace.single_apply]
        · intro b _ hb; simp [EuclideanSpace.single_apply, Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [hu, map_sum]
      exact Submodule.sum_mem W fun a _ => by rw [map_smul, hcol]; exact W.smul_mem _ (hvec_W a)
    · intro v hv
      have hv_decomp : v = ∑ g : G, (WithLp.equiv 2 (Fin X.n → ℂ)).symm
          (fun i => if X.grade i = g then v i else 0) := by
        ext i
        rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single (X.grade i)]
        · simp
        · intro g _ hg; simp [Ne.symm hg]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hv_decomp]
      refine Submodule.sum_mem _ fun g _ => ?_
      let vg : Wg g := ⟨_, hW.1 g v hv, fun i hi => if_neg hi⟩
      have hvg := (onb g).sum_repr vg
      have hvg' : (WithLp.equiv 2 (Fin X.n → ℂ)).symm
          (fun i => if X.grade i = g then v i else 0) =
          ∑ k, (onb g).repr vg k • ((onb g k) : EuclideanSpace ℂ (Fin X.n)) := by
        simpa [vg] using (congrArg Subtype.val hvg).symm
      rw [hvg']
      refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
      refine ⟨EuclideanSpace.single (e.symm ⟨g, k⟩) 1, ?_⟩
      rw [hcol]; dsimp only [vec]; rw [e.apply_symm_apply]
  have hproj : ∀ v ∈ W, (M * Mᴴ) *ᵥ v.ofLp = v.ofLp := by
    intro v hv
    rw [← hrange] at hv
    obtain ⟨u, rfl⟩ := hv
    change (M * Mᴴ) *ᵥ (M *ᵥ u.ofLp) = M *ᵥ u.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hMM, Matrix.mul_one]
  have hinter : ∀ h₁ h₂ : H, X.act h₁ h₂ * M = M * (Mᴴ * X.act h₁ h₂ * M) := by
    intro h₁ h₂
    ext i a
    have hw : Matrix.toEuclideanLin (X.act h₁ h₂) (vec a) ∈ W := hW.2 h₁ h₂ _ (hvec_W a)
    have hp := congrFun (hproj _ hw) i
    have hca : M *ᵥ Pi.single a (1 : ℂ) = (vec a).ofLp := by
      ext j; simp [Matrix.mulVec, dotProduct, M, Pi.single_apply]
    have h1 : (X.act h₁ h₂ * M) *ᵥ Pi.single a (1 : ℂ) =
        (M * (Mᴴ * X.act h₁ h₂ * M)) *ᵥ Pi.single a (1 : ℂ) := by
      rw [← Matrix.mulVec_mulVec, hca]
      have : (M * (Mᴴ * X.act h₁ h₂ * M)) *ᵥ Pi.single a (1 : ℂ) =
          (M * Mᴴ) *ᵥ (X.act h₁ h₂ *ᵥ (vec a).ofLp) := by
        have hM : (M * (Mᴴ * X.act h₁ h₂ * M)) = (M * Mᴴ) * X.act h₁ h₂ * M := by
          simp [Matrix.mul_assoc]
        rw [hM, ← Matrix.mulVec_mulVec, hca, Matrix.mulVec_mulVec]
      rw [this]
      exact (hproj _ hw).symm
    have hmul : ∀ A : Matrix (Fin X.n) (Fin m) ℂ, (A *ᵥ Pi.single a 1) i = A i a := fun A => by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    simpa [hmul] using congrFun h1 i
  let S : Bimod G H :=
    { n := m
      grade := fun a => (e a).1
      act := fun h₁ h₂ => Mᴴ * X.act h₁ h₂ * M
      act_one := by rw [X.act_one, Matrix.mul_one, hMM]
      act_mul := fun h₁ k₁ h₂ k₂ => by
        rw [X.act_mul]
        calc Mᴴ * (X.act h₁ h₂ * X.act k₁ k₂) * M
            = Mᴴ * X.act h₁ h₂ * (X.act k₁ k₂ * M) := by simp [Matrix.mul_assoc]
          _ = Mᴴ * X.act h₁ h₂ * (M * (Mᴴ * X.act k₁ k₂ * M)) := by rw [hinter]
          _ = (Mᴴ * X.act h₁ h₂ * M) * (Mᴴ * X.act k₁ k₂ * M) := by simp [Matrix.mul_assoc]
      act_conj := fun h₁ h₂ => by
        simp [Matrix.conjTranspose_mul, X.act_conj, Matrix.mul_assoc]
      act_grade := fun h₁ h₂ a b hab => by
        simp only [Matrix.mul_apply] at hab
        obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hab
        have h1 := left_ne_zero_of_mul hj
        have h2 := right_ne_zero_of_mul hj
        obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
        have hia : vec a i ≠ 0 := fun h0 => left_ne_zero_of_mul hi (by change (starRingEnd ℂ) ((vec a).ofLp i) = 0; simp [h0])
        have hij : X.act h₁ h₂ i j ≠ 0 := right_ne_zero_of_mul hi
        have hjb : vec b j ≠ 0 := h2
        rw [← hvec_gr a i hia, ← hvec_gr b j hjb]
        exact X.act_grade h₁ h₂ i j hij }
  let ι : S ⟶ X :=
    { mat := M
      grade_eq := fun i a h => hvec_gr a i h
      comm := fun h₁ h₂ => (hinter h₁ h₂).symm }
  have hle : m ≤ X.n := by
    have hli := horth.linearIndependent
    simpa [finrank_euclideanSpace] using hli.fintype_card_le_finrank
  exact ⟨S, ι, hMM, hrange, hle⟩

lemma isInvSub_ker {X Y : Bimod G H} (f : X ⟶ Y) :
    IsInvSub X (LinearMap.ker (Matrix.toEuclideanLin f.mat)) := by
  refine ⟨fun g v hv => ?_, fun h₁ h₂ v hv => ?_⟩
  · rw [LinearMap.mem_ker] at hv ⊢
    ext i
    simp only [Matrix.toLpLin_apply, WithLp.equiv_symm_apply, Matrix.mulVec, dotProduct,
      WithLp.ofLp_zero, Pi.zero_apply]
    by_cases hig : Y.grade i = g
    · have : ∑ j, f.mat i j * (if X.grade j = g then v.ofLp j else 0) =
          ∑ j, f.mat i j * v.ofLp j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hfj : f.mat i j = 0
        · simp [hfj]
        · rw [if_pos ((f.grade_eq i j hfj).symm.trans hig)]
      rw [this]
      exact congrFun (congrArg WithLp.ofLp hv) i
    · refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hfj : f.mat i j = 0
      · simp [hfj]
      · rw [if_neg (fun hj => hig ((f.grade_eq i j hfj).trans hj)), mul_zero]
  · rw [LinearMap.mem_ker] at hv ⊢
    have h1 : f.mat *ᵥ (X.act h₁ h₂ *ᵥ v.ofLp) = Y.act h₁ h₂ *ᵥ (f.mat *ᵥ v.ofLp) := by
      rw [Matrix.mulVec_mulVec, f.comm, ← Matrix.mulVec_mulVec]
    have hv0 : f.mat *ᵥ v.ofLp = 0 := congrArg WithLp.ofLp hv
    ext i
    simpa [Matrix.toLpLin_apply, hv0] using congrFun h1 i

lemma range_orth_eq_ker_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    (LinearMap.range (Matrix.toEuclideanLin A))ᗮ =
      LinearMap.ker (Matrix.toEuclideanLin Aᴴ) := by
  ext v
  simp only [Submodule.mem_orthogonal, LinearMap.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, LinearMap.mem_ker]
  have hadj : ∀ u : EuclideanSpace ℂ (Fin n),
      @inner ℂ _ _ (Matrix.toEuclideanLin A u) v =
        @inner ℂ _ _ u (Matrix.toEuclideanLin Aᴴ v) := fun u => by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  constructor
  · intro h
    apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
    rw [← hadj]; exact h _
  · intro h u; rw [hadj, h, inner_zero_right]

lemma isInvSub_range_orth {X Y : Bimod G H} (f : X ⟶ Y) :
    IsInvSub Y (LinearMap.range (Matrix.toEuclideanLin f.mat))ᗮ := by
  rw [range_orth_eq_ker_conjTranspose]
  exact isInvSub_ker (dagger f)

lemma mat_eq_of_proj_range {X Y Z : Bimod G H} (ι : Z ⟶ X) (g : Y ⟶ X)
    (hι : ι.matᴴ * ι.mat = 1)
    (hrg : ∀ u, Matrix.toEuclideanLin g.mat u ∈ LinearMap.range (Matrix.toEuclideanLin ι.mat)) :
    ι.mat * (ι.matᴴ * g.mat) = g.mat := by
  apply Matrix.toEuclideanLin.injective
  ext u i
  obtain ⟨w, hw⟩ := hrg u
  have h1 : (ι.mat * ι.matᴴ) *ᵥ (ι.mat *ᵥ w.ofLp) = ι.mat *ᵥ w.ofLp := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hι, Matrix.mul_one]
  have hgw : ι.mat *ᵥ w.ofLp = g.mat *ᵥ u.ofLp := congrArg WithLp.ofLp hw
  rw [hgw, ← Matrix.mulVec_mulVec] at h1
  simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc] using congrFun h1 i

instance instHasKernels : HasKernels (Bimod G H) :=
  ⟨fun {X Y} f => HasLimit.mk <| by
    obtain ⟨K, ι, hι, hrg, _⟩ := subBimodOfInv X _ (isInvSub_ker f)
    have hw : ι ≫ f = 0 := Hom.ext <| Matrix.toEuclideanLin.injective <| LinearMap.ext fun u => by
      have hu : Matrix.toEuclideanLin ι.mat u ∈ LinearMap.ker (Matrix.toEuclideanLin f.mat) := by
        rw [← hrg]; exact ⟨u, rfl⟩
      ext i; simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using
        congrFun (congrArg WithLp.ofLp hu) i
    refine
      { cone := KernelFork.ofι ι hw
        isLimit := Fork.IsLimit.mk _
          (fun s => s.ι ≫ dagger ι)
          (fun s => Hom.ext <| mat_eq_of_proj_range ι s.ι hι fun u => by
            rw [hrg, LinearMap.mem_ker]
            have hc : f.mat * s.ι.mat = 0 := congrArg Hom.mat (s.condition.trans Limits.comp_zero)
            ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hc])
          (fun s m hm => Hom.ext <| by
            have := congrArg (fun A => ι.matᴴ * A) (congrArg Hom.mat hm)
            simpa [← Matrix.mul_assoc, hι] using this) }⟩

instance instHasCokernels : HasCokernels (Bimod G H) :=
  ⟨fun {X Y} f => HasColimit.mk <| by
    obtain ⟨Q, ι, hι, hrg, _⟩ := subBimodOfInv Y _ (isInvSub_range_orth f)
    have hrg' : LinearMap.range (Matrix.toEuclideanLin ι.mat) =
        LinearMap.ker (Matrix.toEuclideanLin f.matᴴ) := by
      rw [hrg, ← range_orth_eq_ker_conjTranspose]
    have hw : f ≫ dagger ι = 0 := by
      apply Hom.ext; rw [← Matrix.conjTranspose_inj]
      simp only [comp_mat, dagger_mat, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        zero_mat, Matrix.conjTranspose_zero]
      apply Matrix.toEuclideanLin.injective; ext u i
      have hu : Matrix.toEuclideanLin ι.mat u ∈ LinearMap.ker (Matrix.toEuclideanLin f.matᴴ) := by
        rw [← hrg']; exact ⟨u, rfl⟩
      simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using
        congrFun (congrArg WithLp.ofLp hu) i
    refine
      { cocone := CokernelCofork.ofπ (dagger ι) hw
        isColimit := Cofork.IsColimit.mk _
          (fun s => ι ≫ s.π)
          (fun s => Hom.ext <| by
            rw [← Matrix.conjTranspose_inj]
            change (s.π.mat * ι.mat * ι.matᴴ)ᴴ = s.π.matᴴ
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
            exact mat_eq_of_proj_range ι (dagger s.π) hι fun u => by
              rw [hrg', LinearMap.mem_ker]
              have hc : f.matᴴ * s.π.matᴴ = 0 := by
                have h0 : s.π.mat * f.mat = 0 := congrArg Hom.mat (s.condition.trans Limits.zero_comp)
                simpa using congrArg Matrix.conjTranspose h0
              ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hc])
          (fun s m hm => Hom.ext <| by
            have := congrArg (fun A => A * ι.mat) (congrArg Hom.mat hm)
            simpa [Matrix.mul_assoc, hι] using this) }⟩

lemma ker_eq_bot_of_mono {X Y : Bimod G H} (f : X ⟶ Y) [Mono f] :
    LinearMap.ker (Matrix.toEuclideanLin f.mat) = ⊥ := by
  obtain ⟨K, ι, _, hrg, _⟩ := subBimodOfInv X _ (isInvSub_ker f)
  have hw : ι ≫ f = 0 ≫ f := by
    rw [Limits.zero_comp]; apply Hom.ext; apply Matrix.toEuclideanLin.injective; ext u i
    have hu : Matrix.toEuclideanLin ι.mat u ∈ LinearMap.ker (Matrix.toEuclideanLin f.mat) := by
      rw [← hrg]; exact ⟨u, rfl⟩
    simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using
      congrFun (congrArg WithLp.ofLp hu) i
  have h0 : ι = 0 := (cancel_mono f).mp hw
  rw [← hrg, h0, zero_mat, map_zero, LinearMap.range_zero]

instance instIsNormalMonoCategory : IsNormalMonoCategory (Bimod G H) :=
  ⟨fun {X Y} f _ => ⟨by
    obtain ⟨Q, ι, hι, hrg, _⟩ := subBimodOfInv Y _ (isInvSub_range_orth f)
    have hinj : Function.Injective (Matrix.toEuclideanLin f.mat) :=
      LinearMap.ker_eq_bot.mp (ker_eq_bot_of_mono f)
    have hw : f ≫ dagger ι = 0 := by
      apply Hom.ext; rw [← Matrix.conjTranspose_inj]
      simp only [comp_mat, dagger_mat, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        zero_mat, Matrix.conjTranspose_zero]
      apply Matrix.toEuclideanLin.injective; ext u i
      have hu : Matrix.toEuclideanLin ι.mat u ∈
          LinearMap.ker (Matrix.toEuclideanLin f.matᴴ) := by
        rw [← Bimod.range_orth_eq_ker_conjTranspose, ← hrg]
        exact ⟨u, rfl⟩
      simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using
        congrFun (congrArg WithLp.ofLp hu) i
    have hker_pi : ∀ {Z : Bimod G H} (s : Z ⟶ Y), s ≫ dagger ι = 0 →
        ∀ u, ∃! v, Matrix.toEuclideanLin f.mat v = Matrix.toEuclideanLin s.mat u := by
      intro Z s hs u
      have horth : Matrix.toEuclideanLin s.mat u ∈
          (LinearMap.range (Matrix.toEuclideanLin f.mat))ᗮᗮ := by
        rw [← hrg, Submodule.mem_orthogonal]
        rintro _ ⟨w, rfl⟩
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        have hsw : ι.matᴴ *ᵥ (s.mat *ᵥ u.ofLp) = 0 := by
          simpa [Matrix.mulVec_mulVec] using congrArg (fun A => A *ᵥ u.ofLp) (congrArg Hom.mat hs)
        change dotProduct (s.mat *ᵥ u.ofLp) (star (ι.mat *ᵥ w.ofLp)) = 0
        have h1 : dotProduct (star (ι.mat *ᵥ w.ofLp)) (s.mat *ᵥ u.ofLp) =
            dotProduct (star w.ofLp) (ι.matᴴ *ᵥ (s.mat *ᵥ u.ofLp)) := by
          let z : Fin Y.n → ℂ := s.mat *ᵥ u.ofLp
          change dotProduct (star (ι.mat *ᵥ w.ofLp)) z = dotProduct (star w.ofLp) (ι.matᴴ *ᵥ z)
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
            Finset.sum_mul, Finset.mul_sum, Matrix.conjTranspose_apply]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
            rw [mul_comm (star (ι.mat i j)), mul_assoc]
        rw [dotProduct_comm, h1, hsw, dotProduct_zero]
      rw [Submodule.orthogonal_orthogonal] at horth
      obtain ⟨v, hv⟩ := horth
      exact ⟨v, hv, fun v' hv' => hinj (hv'.trans hv.symm)⟩
    have hlift : ∀ {Z : Bimod G H} (s : Z ⟶ Y), s ≫ dagger ι = 0 →
        { m : Z ⟶ X // m ≫ f = s } := by
      intro Z s hs
      let pick : EuclideanSpace ℂ (Fin Z.n) → EuclideanSpace ℂ (Fin X.n) :=
        fun u => (hker_pi s hs u).choose
      have hch : ∀ u, Matrix.toEuclideanLin f.mat (pick u) =
          Matrix.toEuclideanLin s.mat u := fun u => (hker_pi s hs u).choose_spec.1
      let L : EuclideanSpace ℂ (Fin Z.n) →ₗ[ℂ] EuclideanSpace ℂ (Fin X.n) :=
        { toFun := pick
          map_add' := fun u₁ u₂ => hinj <| by
            rw [LinearMap.map_add, hch, hch, hch, LinearMap.map_add]
          map_smul' := fun c u => hinj <| by
            rw [LinearMap.map_smul, RingHom.id_apply, hch, hch, LinearMap.map_smul] }
      let M : Matrix (Fin X.n) (Fin Z.n) ℂ := Matrix.toEuclideanLin.symm L
      have hLM : Matrix.toEuclideanLin M = L := Matrix.toEuclideanLin.apply_symm_apply L
      have hfM : f.mat * M = s.mat := by
        apply Matrix.toEuclideanLin.injective; apply LinearMap.ext; intro u
        have h1 : Matrix.toEuclideanLin f.mat (Matrix.toEuclideanLin M u) =
            Matrix.toEuclideanLin s.mat u := by
          rw [hLM]; exact (hker_pi s hs u).choose_spec.1
        ext i; simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using
          congrFun (congrArg WithLp.ofLp h1) i
      have hcomm : ∀ h₁ h₂, M * Z.act h₁ h₂ = X.act h₁ h₂ * M := by
        intro h₁ h₂
        have h2 : f.mat * (M * Z.act h₁ h₂) = f.mat * (X.act h₁ h₂ * M) := by
          rw [← Matrix.mul_assoc, hfM, s.comm, ← hfM, ← Matrix.mul_assoc, ← f.comm, Matrix.mul_assoc]
        apply Matrix.toEuclideanLin.injective; apply LinearMap.ext; intro u
        refine hinj ?_
        ext i; simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using
          congrFun (congrArg (fun A => A *ᵥ u.ofLp) h2) i
      have hgr : ∀ a b, M a b ≠ 0 → X.grade a = Z.grade b := by
        intro a b hab
        let g0 := Z.grade b
        let u := EuclideanSpace.single b (1 : ℂ)
        let v := Matrix.toEuclideanLin M u
        let vg : EuclideanSpace ℂ (Fin X.n) := (WithLp.equiv 2 _).symm
          (fun k => if X.grade k = g0 then v k else 0)
        have hfv0 : Matrix.toEuclideanLin f.mat v = Matrix.toEuclideanLin s.mat u := by
          ext i; simpa [v, Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using
            congrFun (congrArg (fun A => A *ᵥ u.ofLp) hfM) i
        have hfv : Matrix.toEuclideanLin f.mat vg = Matrix.toEuclideanLin s.mat u := by
          ext i
          by_cases hig : Y.grade i = g0
          · have h1 : (f.mat *ᵥ vg.ofLp) i = (f.mat *ᵥ v.ofLp) i := by
              simp only [Matrix.mulVec, dotProduct]
              refine Finset.sum_congr rfl fun k _ => ?_
              by_cases hfk : f.mat i k = 0
              · simp [hfk]
              · have hk : X.grade k = g0 := (f.grade_eq i k hfk).symm.trans hig
                change f.mat i k * (if X.grade k = g0 then v.ofLp k else 0) = f.mat i k * v.ofLp k
                rw [if_pos hk]
            exact h1.trans (congrFun (congrArg WithLp.ofLp hfv0) i)
          · have hsu : (s.mat *ᵥ u.ofLp) i = 0 := by
              have h2 : (s.mat *ᵥ u.ofLp) i = s.mat i b := by
                simp [u, Matrix.mulVec, dotProduct]
              rw [h2]; by_contra hsb; exact hig (s.grade_eq i b hsb)
            have hfvg : (f.mat *ᵥ vg.ofLp) i = 0 := by
              simp only [Matrix.mulVec, dotProduct]
              refine Finset.sum_eq_zero fun k _ => ?_
              by_cases hfk : f.mat i k = 0
              · simp [hfk]
              · have hne : X.grade k ≠ g0 := fun hk => hig ((f.grade_eq i k hfk).trans hk)
                change f.mat i k * (if X.grade k = g0 then v.ofLp k else 0) = 0
                rw [if_neg hne, mul_zero]
            exact hfvg.trans hsu.symm
        have hvg_eq : vg = v := hinj (hfv.trans hfv0.symm)
        have hva : v a = M a b := by
          simp [v, u, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            EuclideanSpace.single_apply]
        by_contra hne
        have : vg a = 0 := if_neg hne
        rw [hvg_eq, hva] at this
        exact hab this
      exact ⟨⟨M, hgr, hcomm⟩, Hom.ext hfM⟩
    exact
      { Z := Q
        g := dagger ι
        w := hw
        isLimit := Fork.IsLimit.mk _
          (fun s => (hlift s.ι (by simpa [Limits.zero_comp] using s.condition)).1)
          (fun s => (hlift s.ι (by simpa [Limits.zero_comp] using s.condition)).2)
          (fun s m hm => (cancel_mono f).mp (hm.trans
            (hlift s.ι (by simpa [Limits.zero_comp] using s.condition)).2.symm)) }⟩⟩

@[simp] lemma dagger_comp' {X Y Z : Bimod G H} (f : X ⟶ Y) (g : Y ⟶ Z) :
    dagger (f ≫ g) = dagger g ≫ dagger f := Hom.ext (Matrix.conjTranspose_mul _ _)

@[simp] lemma dagger_dagger' {X Y : Bimod G H} (f : X ⟶ Y) : dagger (dagger f) = f :=
  Hom.ext (Matrix.conjTranspose_conjTranspose _)

@[simp] lemma dagger_zero' (X Y : Bimod G H) : dagger (0 : X ⟶ Y) = 0 :=
  Hom.ext Matrix.conjTranspose_zero

instance instIsNormalEpiCategory : IsNormalEpiCategory (Bimod G H) :=
  ⟨fun {X Y} f _ => ⟨by
    have hmono : Mono (dagger f) :=
      ⟨fun g h hgh => by
        have h1 : f ≫ dagger g = f ≫ dagger h := by simpa using congrArg dagger hgh
        simpa using congrArg dagger ((cancel_epi f).mp h1)⟩
    have hnm : NormalMono (dagger f) := normalMonoOfMono (dagger f)
    have hw : dagger hnm.g ≫ f = 0 := by simpa using congrArg dagger hnm.w
    have hcond : ∀ s : CokernelCofork (dagger hnm.g), dagger s.π ≫ hnm.g = 0 := fun s => by
      apply Hom.ext
      have h0 : s.π.mat * (hnm.g.mat)ᴴ = 0 := congrArg Hom.mat s.condition
      simpa using congrArg Matrix.conjTranspose h0
    let liftD : ∀ s : CokernelCofork (dagger hnm.g), Y ⟶ s.pt := fun s =>
      dagger (hnm.isLimit.lift (KernelFork.ofι (dagger s.π) (hcond s)))
    have hfac : ∀ s : CokernelCofork (dagger hnm.g), f ≫ liftD s = s.π := fun s => by
      have h1 : hnm.isLimit.lift (KernelFork.ofι (dagger s.π) (hcond s)) ≫ dagger f =
          dagger s.π := Fork.IsLimit.lift_ι hnm.isLimit
      simpa [liftD] using congrArg dagger h1
    exact
      { W := hnm.Z
        g := dagger hnm.g
        w := hw
        isColimit := Cofork.IsColimit.mk _ liftD hfac
          (fun s m hm => (cancel_epi f).mp (hm.trans (hfac s).symm)) }⟩⟩

instance instAbelian : Abelian (Bimod G H) where

/-! ## Section 3: Unitary monoidal structure and unitary rigidity -/

/-- A left-coset transversal of `G / H` containing `1`. -/
structure Transversal (G : Type) [Group G] (H : Subgroup G) where
  isRep : G → Prop
  [dec : DecidablePred isRep]
  one_mem : isRep 1
  existsUnique : ∀ g : G, ∃! h : H, isRep (g * h.1⁻¹)

instance Transversal.instDec (tr : Transversal G H) : DecidablePred tr.isRep := tr.dec

section Monoidal

variable (tr : Transversal G H)

/-- Unique `h : H` with `g * h⁻¹` in the transversal `tr`. -/
noncomputable def Transversal.toH (g : G) : H := (tr.existsUnique g).choose

lemma Transversal.isRep_mul_inv (g : G) : tr.isRep (g * (tr.toH g).1⁻¹) :=
  (tr.existsUnique g).choose_spec.1

lemma Transversal.toH_eq_of_isRep {g : G} {h : H} (hr : tr.isRep (g * h.1⁻¹)) : tr.toH g = h :=
  ((tr.existsUnique g).choose_spec.2 h hr).symm

lemma Transversal.toH_of_isRep {g : G} (hr : tr.isRep g) : tr.toH g = 1 :=
  tr.toH_eq_of_isRep (by simpa using hr)

lemma Transversal.toH_of_mem (h : H) : tr.toH h.1 = h :=
  tr.toH_eq_of_isRep (by simpa using tr.one_mem)

lemma Transversal.toH_mul_right (g : G) (k : H) : tr.toH (g * k.1) = tr.toH g * k :=
  tr.toH_eq_of_isRep (by
    have : g * k.1 * (tr.toH g * k).1⁻¹ = g * (tr.toH g).1⁻¹ := by simp [mul_assoc]
    rw [this]; exact tr.isRep_mul_inv g)

lemma Transversal.eq_one_of_isRep_mul {g : G} {h : H} (hg : tr.isRep g)
    (hgh : tr.isRep (g * h.1)) : h = 1 := by
  have h1 := tr.toH_of_isRep hgh
  rw [tr.toH_mul_right, tr.toH_of_isRep hg, one_mul] at h1
  exact h1

/-- Lightweight matrix reindexing avoiding `LinearEquiv` elaboration overhead. -/
def rmat {α β α' β' : Type} (e₁ : α ≃ α') (e₂ : β ≃ β') (M : α → β → ℂ) : Matrix α' β' ℂ :=
  Matrix.of fun i j => M (e₁.symm i) (e₂.symm j)

@[simp] lemma rmat_apply {α β α' β' : Type} (e₁ : α ≃ α') (e₂ : β ≃ β') (M : α → β → ℂ)
    (a : α) (b : β) : rmat e₁ e₂ M (e₁ a) (e₂ b) = M a b := by simp [rmat]

@[simp] lemma rmat_refl_left {β α' β' : Type} (e₂ : β ≃ β') (M : α' → β → ℂ)
    (i : α') (b : β) : rmat (Equiv.refl α') e₂ M i (e₂ b) = M i b := by simp [rmat]

@[simp] lemma rmat_refl_right {α α' β' : Type} (e₁ : α ≃ α') (M : α → β' → ℂ)
    (a : α) (j : β') : rmat e₁ (Equiv.refl β') M (e₁ a) j = M a j := by simp [rmat]

lemma rmat_raw {α β α' β' : Type} (e₁ : α ≃ α') (e₂ : β ≃ β') (M : α → β → ℂ)
    (i : α') (j : β') : rmat e₁ e₂ M i j = M (e₁.symm i) (e₂.symm j) := rfl

lemma rmat_mul {α β γ α' β' γ' : Type} [Fintype β] [Fintype β']
    (e₁ : α ≃ α') (e₂ : β ≃ β') (e₃ : γ ≃ γ') (M : α → β → ℂ) (N : β → γ → ℂ) :
    rmat e₁ e₂ M * rmat e₂ e₃ N = rmat e₁ e₃ (fun a c => ∑ b : β, M a b * N b c) := by
  ext i k; simp only [Matrix.mul_apply, rmat]
  exact (Equiv.sum_comp e₂.symm fun b => M (e₁.symm i) b * N b (e₃.symm k))

lemma rmat_mul_sq {α α' : Type} [Fintype α] [Fintype α']
    (e : α ≃ α') (M N : α → α → ℂ) :
    rmat e e M * rmat e e N = rmat e e (fun a c => ∑ b : α, M a b * N b c) :=
  rmat_mul e e e M N

@[simp] lemma rmat_conj {α β α' β' : Type} (e₁ : α ≃ α') (e₂ : β ≃ β') (M : α → β → ℂ) :
    (rmat e₁ e₂ M)ᴴ = rmat e₂ e₁ (fun b a => star (M a b)) := rfl

lemma rmat_congr {α β α' β' : Type} (e₁ : α ≃ α') (e₂ : β ≃ β') {M N : α → β → ℂ}
    (h : ∀ a b, M a b = N a b) : rmat e₁ e₂ M = rmat e₁ e₂ N := by
  ext i j; exact h _ _

/-- Basis index type of the balanced tensor product `X ⊗ Y`. -/
abbrev TIdx (X Y : Bimod G H) : Type := { q : Fin X.n × Fin Y.n // tr.isRep (X.grade q.1) }

def tensorN (X Y : Bimod G H) : ℕ := Fintype.card (TIdx tr X Y)

noncomputable def tEquiv (X Y : Bimod G H) : TIdx tr X Y ≃ Fin (tensorN tr X Y) :=
  Fintype.equivFin _

lemma sum_tidx {X Y : Bimod G H} (F : Fin X.n × Fin Y.n → ℂ)
    (hF : ∀ a b, ¬ tr.isRep (X.grade a) → F (a, b) = 0) :
    ∑ r : TIdx tr X Y, F r.1 = ∑ a : Fin X.n, ∑ b : Fin Y.n, F (a, b) := by
  rw [← Fintype.sum_prod_type]
  have h1 : ∑ r : TIdx tr X Y, F r.1 =
      ∑ r ∈ Finset.univ.filter (fun r : Fin X.n × Fin Y.n => tr.isRep (X.grade r.1)), F r :=
    (Finset.sum_subtype _ (fun _ => by simp) F).symm
  rw [h1, Finset.sum_filter]
  exact Finset.sum_congr rfl fun ⟨a, b⟩ _ => by
    by_cases h : tr.isRep (X.grade a) <;> simp [h, hF]

lemma sum_tidx_dite {X Y : Bimod G H} (f : TIdx tr X Y → ℂ) :
    ∑ r : TIdx tr X Y, f r =
      ∑ a : Fin X.n, ∑ b : Fin Y.n, if h : tr.isRep (X.grade a) then f ⟨(a, b), h⟩ else 0 := by
  rw [← Fintype.sum_prod_type']
  symm
  calc (∑ q : Fin X.n × Fin Y.n, if h : tr.isRep (X.grade q.1) then f ⟨q, h⟩ else 0)
      = ∑ q ∈ Finset.univ.filter (fun q : Fin X.n × Fin Y.n => tr.isRep (X.grade q.1)),
          if h : tr.isRep (X.grade q.1) then f ⟨q, h⟩ else 0 := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_
        rw [Finset.mem_filter] at hq; exact dif_neg fun h => hq ⟨Finset.mem_univ _, h⟩
    _ = ∑ r : TIdx tr X Y, f r :=
        Finset.sum_bij (fun q hq => ⟨q, (Finset.mem_filter.mp hq).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun r _ => ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, Subtype.ext rfl⟩)
          (fun q hq => dif_pos (Finset.mem_filter.mp hq).2)

lemma ite_zero_eq {P : Prop} {inst : Decidable P} {x : ℂ} (h : ¬ P → x = 0) :
    @ite ℂ P inst x 0 = x := by
  let _ := inst; by_cases hp : P <;> simp [hp, h]

lemma ite_clean {P : Prop} {d : Decidable P} (x y : ℂ) :
    @ite ℂ P d x y = @ite ℂ P (Classical.propDecidable P) x y := by
  convert rfl

lemma icn {P : Prop} (h : ¬ P) (x y : ℂ) :
    @ite ℂ P (Classical.propDecidable P) x y = y := by
  cases Classical.propDecidable P with
  | isFalse _ => rfl
  | isTrue hp => exact absurd hp h

lemma icp {P : Prop} (h : P) (x y : ℂ) :
    @ite ℂ P (Classical.propDecidable P) x y = x := by
  cases Classical.propDecidable P with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

/-- Raw `(H × H)`-action matrix on `TIdx tr X Y`. -/
noncomputable def tensorActRaw (X Y : Bimod G H) (h₁ h₂ : H) :
    TIdx tr X Y → TIdx tr X Y → ℂ := fun p q =>
  let k := tr.toH (h₁.1 * X.grade q.1.1)
  X.act h₁ k p.1.1 q.1.1 * Y.act k h₂ p.1.2 q.1.2

lemma tensorActRaw_mul (X Y : Bimod G H) (h₁ m₁ h₂ m₂ : H) (p q : TIdx tr X Y) :
    tensorActRaw tr X Y (h₁ * m₁) (h₂ * m₂) p q =
      ∑ r : TIdx tr X Y, tensorActRaw tr X Y h₁ h₂ p r * tensorActRaw tr X Y m₁ m₂ r q := by
  dsimp only [tensorActRaw]
  let k₂ := tr.toH (m₁.1 * X.grade q.1.1)
  have hrep : ∀ a, X.act m₁ k₂ a q.1.1 ≠ 0 →
      X.grade a = m₁.1 * X.grade q.1.1 * k₂.1⁻¹ ∧ tr.isRep (X.grade a) := fun a ha => by
    have hg := X.act_grade m₁ k₂ a q.1.1 ha
    exact ⟨hg, hg ▸ tr.isRep_mul_inv (m₁.1 * X.grade q.1.1)⟩
  let k₁ := tr.toH (h₁.1 * (m₁.1 * X.grade q.1.1 * k₂.1⁻¹))
  have hk : tr.toH ((h₁ * m₁).1 * X.grade q.1.1) = k₁ * k₂ := by
    have : k₁ = tr.toH (h₁.1 * m₁.1 * X.grade q.1.1) * k₂⁻¹ := by
      simpa [k₁, mul_assoc] using tr.toH_mul_right (h₁.1 * m₁.1 * X.grade q.1.1) k₂⁻¹
    simp [this, mul_assoc]
  symm
  calc ∑ r : TIdx tr X Y,
        X.act h₁ (tr.toH (h₁.1 * X.grade r.1.1)) p.1.1 r.1.1 *
          Y.act (tr.toH (h₁.1 * X.grade r.1.1)) h₂ p.1.2 r.1.2 *
          (X.act m₁ k₂ r.1.1 q.1.1 * Y.act k₂ m₂ r.1.2 q.1.2)
      = ∑ a : Fin X.n, ∑ b : Fin Y.n,
          X.act h₁ (tr.toH (h₁.1 * X.grade a)) p.1.1 a *
            Y.act (tr.toH (h₁.1 * X.grade a)) h₂ p.1.2 b *
            (X.act m₁ k₂ a q.1.1 * Y.act k₂ m₂ b q.1.2) :=
        sum_tidx tr (fun r => X.act h₁ (tr.toH (h₁.1 * X.grade r.1)) p.1.1 r.1 *
          Y.act (tr.toH (h₁.1 * X.grade r.1)) h₂ p.1.2 r.2 *
          (X.act m₁ k₂ r.1 q.1.1 * Y.act k₂ m₂ r.2 q.1.2)) fun a b hnr => by
          by_cases ha : X.act m₁ k₂ a q.1.1 = 0
          · simp [ha]
          · exact absurd (hrep a ha).2 hnr
    _ = ∑ a : Fin X.n, ∑ b : Fin Y.n,
          (X.act h₁ k₁ p.1.1 a * X.act m₁ k₂ a q.1.1) *
            (Y.act k₁ h₂ p.1.2 b * Y.act k₂ m₂ b q.1.2) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        by_cases ha : X.act m₁ k₂ a q.1.1 = 0
        · simp [ha]
        · have hka : tr.toH (h₁.1 * X.grade a) = k₁ := by rw [(hrep a ha).1]
          rw [hka]; ring
    _ = X.act (h₁ * m₁) (tr.toH ((h₁ * m₁).1 * X.grade q.1.1)) p.1.1 q.1.1 *
          Y.act (tr.toH ((h₁ * m₁).1 * X.grade q.1.1)) (h₂ * m₂) p.1.2 q.1.2 := by
        rw [hk, X.act_mul, Y.act_mul, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum]

/-- Balanced convolution tensor product `X ⊠_H Y`. -/
noncomputable def tensorObj (X Y : Bimod G H) : Bimod G H where
  n := tensorN tr X Y
  grade i := let q := (tEquiv tr X Y).symm i; X.grade q.1.1 * Y.grade q.1.2
  act h₁ h₂ := rmat (tEquiv tr X Y) (tEquiv tr X Y) (tensorActRaw tr X Y h₁ h₂)
  act_one := by
    ext i j
    obtain ⟨p, rfl⟩ := (tEquiv tr X Y).surjective i
    obtain ⟨q, rfl⟩ := (tEquiv tr X Y).surjective j
    have hk : tr.toH ((1 : H).1 * X.grade q.1.1) = 1 := by
      simpa using tr.toH_of_isRep q.2
    have heq : tEquiv tr X Y p = tEquiv tr X Y q ↔ p.1.1 = q.1.1 ∧ p.1.2 = q.1.2 := by
      rw [(tEquiv tr X Y).injective.eq_iff, Subtype.ext_iff, Prod.ext_iff]
    rw [rmat_apply, Matrix.one_apply]; dsimp only [tensorActRaw]
    rw [hk, X.act_one, Y.act_one, Matrix.one_apply, Matrix.one_apply]
    by_cases hpq : tEquiv tr X Y p = tEquiv tr X Y q
    · obtain ⟨h1, h2⟩ := heq.mp hpq; simp [hpq, h1, h2]
    · rw [if_neg hpq]; by_cases h1 : p.1.1 = q.1.1
      · have h2 : p.1.2 ≠ q.1.2 := fun h2 => hpq (heq.mpr ⟨h1, h2⟩); simp [h1, h2]
      · simp [h1]
  act_mul h₁ m₁ h₂ m₂ := by
    rw [rmat_mul_sq]; exact rmat_congr _ _ fun p q =>
      tensorActRaw_mul tr X Y h₁ m₁ h₂ m₂ p q
  act_conj h₁ h₂ := by
    ext i j
    obtain ⟨p, rfl⟩ := (tEquiv tr X Y).surjective i
    obtain ⟨q, rfl⟩ := (tEquiv tr X Y).surjective j
    rw [rmat_conj, rmat_apply, rmat_apply]; dsimp only [tensorActRaw]
    have hX : star (X.act h₁ (tr.toH (h₁.1 * X.grade p.1.1)) q.1.1 p.1.1) =
        X.act h₁⁻¹ (tr.toH (h₁.1 * X.grade p.1.1))⁻¹ p.1.1 q.1.1 := by rw [← X.act_conj]; rfl
    have hY : star (Y.act (tr.toH (h₁.1 * X.grade p.1.1)) h₂ q.1.2 p.1.2) =
        Y.act (tr.toH (h₁.1 * X.grade p.1.1))⁻¹ h₂⁻¹ p.1.2 q.1.2 := by rw [← Y.act_conj]; rfl
    rw [star_mul', mul_comm, hX, hY]
    by_cases h0 : X.act h₁⁻¹ (tr.toH (h₁.1 * X.grade p.1.1))⁻¹ p.1.1 q.1.1 = 0
    · by_cases h0' : X.act h₁⁻¹ (tr.toH (h₁⁻¹.1 * X.grade q.1.1)) p.1.1 q.1.1 = 0
      · rw [h0, h0', mul_zero, zero_mul]
      · have hgr := X.act_grade _ _ _ _ h0'
        have hk : (tr.toH (h₁.1 * X.grade p.1.1))⁻¹ = tr.toH (h₁⁻¹.1 * X.grade q.1.1) := by
          have h1 : tr.toH (h₁.1 * X.grade p.1.1) = (tr.toH (h₁⁻¹.1 * X.grade q.1.1))⁻¹ := by
            rw [hgr]
            have h2 : h₁.1 * (h₁⁻¹.1 * X.grade q.1.1 * (tr.toH (h₁⁻¹.1 * X.grade q.1.1)).1⁻¹) =
                X.grade q.1.1 * ((tr.toH (h₁⁻¹.1 * X.grade q.1.1))⁻¹ : H).1 := by simp [mul_assoc]
            rw [h2, tr.toH_mul_right, tr.toH_of_isRep q.2, one_mul]
          rw [h1, inv_inv]
        have h0'' : X.act h₁⁻¹ (tr.toH (h₁⁻¹.1 * X.grade q.1.1)) p.1.1 q.1.1 = 0 := hk ▸ h0
        exact absurd h0'' h0'
    · have hgr := X.act_grade _ _ _ _ h0
      have hk : tr.toH (h₁⁻¹.1 * X.grade q.1.1) = (tr.toH (h₁.1 * X.grade p.1.1))⁻¹ :=
        tr.toH_eq_of_isRep (by
          have h1 : h₁⁻¹.1 * X.grade q.1.1 * ((tr.toH (h₁.1 * X.grade p.1.1))⁻¹ : H).1⁻¹ =
              X.grade p.1.1 := hgr.symm
          rw [h1]; exact p.2)
      rw [hk, mul_comm]
  act_grade h₁ h₂ i j hij := by
    obtain ⟨p, rfl⟩ := (tEquiv tr X Y).surjective i
    obtain ⟨q, rfl⟩ := (tEquiv tr X Y).surjective j
    rw [rmat_apply] at hij; dsimp only [tensorActRaw] at hij
    have h1 := X.act_grade _ _ _ _ (left_ne_zero_of_mul hij)
    have h2 := Y.act_grade _ _ _ _ (right_ne_zero_of_mul hij)
    dsimp only; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, h1, h2]; (try simp only [OneMemClass.coe_one, Subgroup.coe_inv]); group

lemma tensorObj_n (X Y : Bimod G H) : (tensorObj tr X Y).n = tensorN tr X Y := rfl
noncomputable def tEq (X Y : Bimod G H) : TIdx tr X Y ≃ Fin (tensorObj tr X Y).n :=
  tEquiv tr X Y
@[simp] lemma tensorObj_grade {X Y : Bimod G H} (p : TIdx tr X Y) :
    (tensorObj tr X Y).grade (tEq tr X Y p) = X.grade p.1.1 * Y.grade p.1.2 := by
  change X.grade ((tEquiv tr X Y).symm (tEquiv tr X Y p)).1.1 *
    Y.grade ((tEquiv tr X Y).symm (tEquiv tr X Y p)).1.2 = _
  rw [Equiv.symm_apply_apply]


lemma tensorObj_grade_apply (X Y : Bimod G H) (i : Fin (tensorObj tr X Y).n) :
    (tensorObj tr X Y).grade i =
      X.grade ((tEq tr X Y).symm i).1.1 * Y.grade ((tEq tr X Y).symm i).1.2 := rfl

lemma tensorObj_act (X Y : Bimod G H) (h₁ h₂ : H) :
    (tensorObj tr X Y).act h₁ h₂ = rmat (tEq tr X Y) (tEq tr X Y)
      (tensorActRaw tr X Y h₁ h₂) := rfl

/-- Tensor product of morphisms `f ⊗ₘ g`. -/
noncomputable def tensorHom {W X Y Z : Bimod G H} (f : W ⟶ X) (g : Y ⟶ Z) :
    tensorObj tr W Y ⟶ tensorObj tr X Z where
  mat := rmat (tEq tr X Z) (tEq tr W Y) fun p q =>
    f.mat p.1.1 q.1.1 * g.mat p.1.2 q.1.2
  grade_eq i j hij := by
    obtain ⟨p, rfl⟩ := (tEq tr X Z).surjective i
    obtain ⟨q, rfl⟩ := (tEq tr W Y).surjective j
    simp only [rmat_apply] at hij
    rw [tensorObj_grade, tensorObj_grade]
    rw [f.grade_eq _ _ (left_ne_zero_of_mul hij), g.grade_eq _ _ (right_ne_zero_of_mul hij)]
  comm h₁ h₂ := by
    rw [tensorObj_act, tensorObj_act, rmat_mul, rmat_mul]
    apply rmat_congr; intro p q
    dsimp only [tensorActRaw]
    have hL := sum_tidx tr (X := W) (Y := Y) (fun r =>
      f.mat p.1.1 r.1 * g.mat p.1.2 r.2 *
        (W.act h₁ (tr.toH (h₁.1 * W.grade q.1.1)) r.1 q.1.1 *
          Y.act (tr.toH (h₁.1 * W.grade q.1.1)) h₂ r.2 q.1.2))
      fun a b hnr => by
        by_cases ha : W.act h₁ (tr.toH (h₁.1 * W.grade q.1.1)) a q.1.1 = 0
        · simp [ha]
        · exact absurd (W.act_grade _ _ _ _ ha ▸ tr.isRep_mul_inv _) hnr
    have hR := sum_tidx tr (X := X) (Y := Z) (fun r =>
      X.act h₁ (tr.toH (h₁.1 * X.grade r.1)) p.1.1 r.1 *
        Z.act (tr.toH (h₁.1 * X.grade r.1)) h₂ p.1.2 r.2 *
        (f.mat r.1 q.1.1 * g.mat r.2 q.1.2))
      fun a b hnr => by
        by_cases ha : f.mat a q.1.1 = 0
        · simp [ha]
        · exact absurd ((f.grade_eq a q.1.1 ha).symm ▸ q.2) hnr
    rw [hL, hR]
    let k := tr.toH (h₁.1 * W.grade q.1.1)
    have hL' : (∑ a, ∑ b, f.mat p.1.1 a * g.mat p.1.2 b *
        (W.act h₁ k a q.1.1 * Y.act k h₂ b q.1.2)) =
        (f.mat * W.act h₁ k) p.1.1 q.1.1 * (g.mat * Y.act k h₂) p.1.2 q.1.2 := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hR' : (∑ a, ∑ b, X.act h₁ (tr.toH (h₁.1 * X.grade a)) p.1.1 a *
        Z.act (tr.toH (h₁.1 * X.grade a)) h₂ p.1.2 b * (f.mat a q.1.1 * g.mat b q.1.2)) =
        (X.act h₁ k * f.mat) p.1.1 q.1.1 * (Z.act k h₂ * g.mat) p.1.2 q.1.2 := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases ha : f.mat a q.1.1 = 0
      · simp [ha]
      · rw [f.grade_eq a q.1.1 ha]; change _ = (X.act h₁ k p.1.1 a * _) * _; ring
    change (∑ a, ∑ b, f.mat p.1.1 a * g.mat p.1.2 b *
      (W.act h₁ k a q.1.1 * Y.act k h₂ b q.1.2)) = _
    rw [hL', hR', f.comm, g.comm]

lemma id_tensorHom_id (X Y : Bimod G H) :
    tensorHom tr (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj tr X Y) := by
  apply Hom.ext; ext i j
  obtain ⟨p, rfl⟩ := (tEq tr X Y).surjective i
  obtain ⟨q, rfl⟩ := (tEq tr X Y).surjective j
  have heq : tEq tr X Y p = tEq tr X Y q ↔ p.1.1 = q.1.1 ∧ p.1.2 = q.1.2 := by
    rw [(tEq tr X Y).injective.eq_iff, Subtype.ext_iff, Prod.ext_iff]
  simp only [tensorHom, id_mat, rmat_apply, Matrix.one_apply, heq]
  by_cases h1 : p.1.1 = q.1.1 <;> by_cases h2 : p.1.2 = q.1.2 <;> simp [h1, h2]

lemma tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Bimod G H}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
    tensorHom tr f₁ f₂ ≫ tensorHom tr g₁ g₂ = tensorHom tr (f₁ ≫ g₁) (f₂ ≫ g₂) := by
  apply Hom.ext
  simp only [comp_mat, tensorHom]; rw [rmat_mul]
  apply rmat_congr; intro p q
  rw [sum_tidx_dite tr]; dsimp only; (conv_lhs => arg 2; ext a; arg 2; ext b; simp only [Matrix.one_apply, ite_clean, dite_eq_ite]; tactic => exact ite_zero_eq (fun hnr => by classical
    by_cases ha : f₁.mat a q.1.1 = 0
    · simp [ha]
    · exact absurd ((f₁.grade_eq a q.1.1 ha).symm ▸ q.2) hnr))
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma dagger_tensorHom {W X Y Z : Bimod G H} (f : W ⟶ X) (g : Y ⟶ Z) :
    dagger (tensorHom tr f g) = tensorHom tr (dagger f) (dagger g) := by
  apply Hom.ext; ext i j
  obtain ⟨p, rfl⟩ := (tEq tr W Y).surjective i
  obtain ⟨q, rfl⟩ := (tEq tr X Z).surjective j
  simp only [dagger_mat, tensorHom, rmat_conj, rmat_apply, Matrix.conjTranspose_apply, star_mul, mul_comm]

/-- Tensor unit `ℓ²(H)`. -/
noncomputable def unitEquiv : H ≃ Fin (Fintype.card H) := Fintype.equivFin H

noncomputable def unitObj : Bimod G H where
  n := Fintype.card H
  grade i := ((unitEquiv (H := H)).symm i).1
  act h₁ h₂ := rmat unitEquiv unitEquiv fun a b =>
    if a = h₁ * b * h₂⁻¹ then 1 else 0
  act_one := by
    ext i j
    obtain ⟨a, rfl⟩ := unitEquiv.surjective i
    obtain ⟨b, rfl⟩ := unitEquiv.surjective j
    simp [Matrix.one_apply]
  act_mul h₁ m₁ h₂ m₂ := by
    rw [rmat_mul_sq]; apply rmat_congr; intro a b
    simp [mul_assoc]
  act_conj h₁ h₂ := by
    ext i j
    obtain ⟨a, rfl⟩ := unitEquiv.surjective i
    obtain ⟨b, rfl⟩ := unitEquiv.surjective j
    have : (b = h₁ * a * h₂⁻¹) ↔ (a = h₁⁻¹ * b * h₂⁻¹⁻¹) :=
      ⟨fun h => by subst h; group, fun h => by subst h; group⟩
    simp [this]
  act_grade h₁ h₂ i j hij := by
    obtain ⟨a, rfl⟩ := unitEquiv.surjective i
    obtain ⟨b, rfl⟩ := unitEquiv.surjective j
    simp only [rmat_apply, Equiv.symm_apply_apply, ne_eq,
      ite_eq_right_iff, one_ne_zero, imp_false, Decidable.not_not] at hij
    change (unitEquiv.symm (unitEquiv a)).1 = _ * (unitEquiv.symm (unitEquiv b)).1 * _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hij]; simp

lemma unitObj_n : (unitObj (G := G) (H := H)).n = Fintype.card H := rfl
noncomputable abbrev uEq : H ≃ Fin (unitObj (G := G) (H := H)).n := unitEquiv
@[simp] lemma uEq_symm (h : H) : (uEq (G := G) (H := H)).symm (uEq (G := G) (H := H) h) = h :=
  unitEquiv.symm_apply_apply h
lemma uEq_apply (i : Fin (unitObj (G := G) (H := H)).n) :
    uEq (G := G) (H := H) ((uEq (G := G) (H := H)).symm i) = i :=
  unitEquiv.apply_symm_apply i
@[simp] lemma unitObj_grade (i : Fin (unitObj (G := G) (H := H)).n) :
    (unitObj (G := G) (H := H)).grade i = (uEq.symm i).1 := rfl
lemma unitObj_act (h₁ h₂ : H) :
    (unitObj (G := G) (H := H)).act h₁ h₂ =
      rmat uEq uEq (fun a b => if a = h₁ * b * h₂⁻¹ then 1 else 0) := rfl

/-- Unitary left unitor `λ_ X : 𝟙_ ⊗ X ≅ X`. -/
noncomputable def leftUnitorHom (X : Bimod G H) : tensorObj tr unitObj X ⟶ X where
  mat := rmat (Equiv.refl _) (tEq tr unitObj X) fun i q =>
    if uEq.symm q.1.1 = 1 ∧ i = q.1.2 then 1 else 0
  grade_eq i j hij := by
    obtain ⟨q, rfl⟩ := (tEq tr unitObj X).surjective j
    simp only [rmat_refl_left, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      Decidable.not_not] at hij
    rw [tensorObj_grade, unitObj_grade, hij.1, hij.2]; simp
  comm h₁ h₂ := by
    ext i j
    obtain ⟨q, rfl⟩ := (tEq tr unitObj X).surjective j
    have hq1 : uEq.symm q.1.1 = 1 :=
      tr.eq_one_of_isRep_mul tr.one_mem (by rw [one_mul]; exact q.2)
    change (rmat (Equiv.refl (Fin X.n)) (tEq tr unitObj X) _ * (tensorObj tr unitObj X).act h₁ h₂) i _ = _
    rw [tensorObj_act, rmat_mul, rmat_refl_left]; dsimp only [tensorActRaw]
    have hk : tr.toH (h₁.1 * unitObj.grade q.1.1) = h₁ := by
      rw [unitObj_grade, hq1, OneMemClass.coe_one, mul_one]; exact tr.toH_of_mem h₁
    rw [hk, sum_tidx_dite tr]; dsimp only; (conv_lhs => arg 2; ext a; arg 2; ext b; simp only [Matrix.one_apply, ite_clean, dite_eq_ite]; tactic => exact ite_zero_eq (fun hnr => by classical
      by_cases ha : uEq.symm a = 1
      · exact absurd (by rw [unitObj_grade, ha]; exact tr.one_mem) hnr
      · rw [icn (fun h : _ ∧ _ => ha h.1) _ _, zero_mul]))
    rw [Finset.sum_eq_single (uEq 1) (fun a _ ha => by
        have : uEq.symm a ≠ 1 := fun h => ha (by rw [← h, Equiv.apply_symm_apply])
        exact Finset.sum_eq_zero fun _ _ => by rw [icn (fun h : _ ∧ _ => this h.1) _ _, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single i (fun b _ hb => by first | simp only [icn (fun h : uEq.symm (uEq 1) = 1 ∧ i = b => hb h.2.symm), zero_mul, mul_zero] | simp only [icn hb, icn (Ne.symm hb), if_neg hb, if_neg (Ne.symm hb), zero_mul, mul_zero, star_zero, Finset.sum_const_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
    have hu1 : unitObj.act h₁ h₁ (uEq 1) q.1.1 = 1 := by
      rw [unitObj_act]; obtain ⟨a, ha⟩ := uEq.surjective q.1.1
      have ha1 : a = 1 := by rwa [← ha, uEq_symm] at hq1
      subst ha1; rw [← ha, rmat_apply]; simp
    rw [icp (⟨uEq_symm (G := G) 1, rfl⟩ : uEq.symm (uEq 1) = 1 ∧ i = i), one_mul, hu1, one_mul, Matrix.mul_apply, Finset.sum_eq_single q.1.2 (fun b _ hb => by rw [rmat_refl_left, if_neg (fun h : uEq.symm q.1.1 = 1 ∧ b = q.1.2 => hb h.2), mul_zero]) (fun h => absurd (Finset.mem_univ _) h), rmat_refl_left, if_pos (⟨hq1, rfl⟩ : uEq.symm q.1.1 = 1 ∧ q.1.2 = q.1.2), mul_one]

lemma leftUnitor_unitary (X : Bimod G H) :
    leftUnitorHom tr X ≫ dagger (leftUnitorHom tr X) = 𝟙 _ ∧
    dagger (leftUnitorHom tr X) ≫ leftUnitorHom tr X = 𝟙 _ := by
  have h1mem : tr.isRep (unitObj.grade (uEq (1 : H))) := by change tr.isRep (unitEquiv.symm (unitEquiv (1 : H))).1; rw [Equiv.symm_apply_apply]; exact tr.one_mem
  constructor
  · apply Hom.ext; ext i j
    obtain ⟨p, rfl⟩ := (tEq tr unitObj X).surjective i
    obtain ⟨q, rfl⟩ := (tEq tr unitObj X).surjective j
    have hp1 : uEq.symm p.1.1 = 1 :=
      tr.eq_one_of_isRep_mul tr.one_mem (by rw [one_mul]; exact p.2)
    have hq1 : uEq.symm q.1.1 = 1 :=
      tr.eq_one_of_isRep_mul tr.one_mem (by rw [one_mul]; exact q.2)
    have hpq : p.1.1 = q.1.1 := uEq.symm.injective (hp1.trans hq1.symm)
    have heq : tEq tr unitObj X p = tEq tr unitObj X q ↔ p.1.2 = q.1.2 := by
      rw [(tEq tr unitObj X).injective.eq_iff, Subtype.ext_iff, Prod.ext_iff]; simp [hpq]
    simp only [comp_mat, dagger_mat, leftUnitorHom, id_mat]
    rw [rmat_conj, rmat_mul, rmat_apply, Matrix.one_apply]
    simp only [hp1, hq1, true_and, apply_ite star, star_one, star_zero]
    rw [Finset.sum_eq_single p.1.2 (fun k _ hk => by simp [hk])
      (fun h => absurd (Finset.mem_univ _) h)]
    by_cases hpq' : tEq tr unitObj X p = tEq tr unitObj X q
    · have hp2 : p.1.2 = q.1.2 := heq.mp hpq'
      rw [if_pos rfl, if_pos hp2, if_pos hpq', mul_one]
    · have hp2 : p.1.2 ≠ q.1.2 := fun h => hpq' (heq.mpr h)
      rw [if_neg hp2, if_neg hpq', mul_zero]
  · apply Hom.ext; ext i j
    change (rmat (Equiv.refl (Fin X.n)) (tEq tr unitObj X) _ *
      (rmat (Equiv.refl (Fin X.n)) (tEq tr unitObj X) _)ᴴ) i j =
      (1 : Matrix (Fin X.n) (Fin X.n) ℂ) i j
    rw [rmat_conj, rmat_mul, rmat_raw, Matrix.one_apply]
    dsimp only [Equiv.refl_symm, Equiv.refl_apply]
    rw [Finset.sum_eq_single ⟨(uEq 1, i), h1mem⟩]
    · simp only [Equiv.symm_apply_apply, true_and, and_true]; by_cases hij : i = j <;> simp [hij, eq_comm]
    · intro q _ hq
      by_cases h1 : uEq.symm q.1.1 = 1
      · have h2 : i ≠ q.1.2 := fun h2 => hq <| Subtype.ext <| Prod.ext
          (uEq.symm.injective (h1.trans (uEq_symm (G := G) 1).symm)) h2.symm
        change (if uEq.symm q.1.1 = 1 ∧ i = q.1.2 then (1 : ℂ) else 0) * _ = 0
        rw [if_neg (fun h => h2 h.2), zero_mul]
      · change (if uEq.symm q.1.1 = 1 ∧ i = q.1.2 then (1 : ℂ) else 0) * _ = 0
        rw [if_neg (fun h => h1 h.1), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

noncomputable def leftUnitorIso (X : Bimod G H) : tensorObj tr unitObj X ≅ X where
  hom := leftUnitorHom tr X
  inv := dagger (leftUnitorHom tr X)
  hom_inv_id := (leftUnitor_unitary tr X).1
  inv_hom_id := (leftUnitor_unitary tr X).2

/-- Unitary right unitor `ρ_ X : X ⊗ 𝟙_ ≅ X`. -/
noncomputable def rightUnitorHom (X : Bimod G H) : tensorObj tr X unitObj ⟶ X where
  mat := rmat (Equiv.refl _) (tEq tr X unitObj) fun i q =>
    X.act 1 (uEq.symm q.1.2)⁻¹ i q.1.1
  grade_eq i j hij := by
    obtain ⟨q, rfl⟩ := (tEq tr X unitObj).surjective j
    simp only [rmat_refl_left] at hij
    rw [tensorObj_grade_apply, unitObj_grade, X.act_grade _ _ _ _ hij]; simp [mul_assoc]
  comm h₁ h₂ := by
    ext i j
    obtain ⟨q, rfl⟩ := (tEq tr X unitObj).surjective j
    change (rmat (Equiv.refl (Fin X.n)) (tEq tr X unitObj) _ * (tensorObj tr X unitObj).act h₁ h₂) i _ = _
    rw [tensorObj_act, rmat_mul, rmat_refl_left]; dsimp only [tensorActRaw]
    symm; rw [Matrix.mul_apply]; simp only [rmat_refl_left]; symm
    let k := tr.toH (h₁.1 * X.grade q.1.1)
    let h0 := uEq.symm q.1.2
    rw [sum_tidx_dite tr]; dsimp only; (conv_lhs => arg 2; ext a; arg 2; ext b; simp only [Matrix.one_apply, ite_clean, dite_eq_ite]; tactic => exact ite_zero_eq (fun hnr => by classical
      by_cases ha : X.act h₁ k a q.1.1 = 0
      · simp [k, ha]
      · exact absurd (X.act_grade _ _ _ _ ha ▸ tr.isRep_mul_inv _) hnr))
    have hL : (∑ a : Fin X.n, ∑ b : Fin (unitObj (G := G) (H := H)).n,
        X.act 1 (uEq.symm b)⁻¹ i a *
          (X.act h₁ k a q.1.1 * unitObj.act k h₂ b q.1.2)) =
        (X.act 1 (k * h0 * h₂⁻¹)⁻¹ * X.act h₁ k) i q.1.1 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single (uEq (k * h0 * h₂⁻¹))]
      · have ha : (unitObj (G := G) (H := H)).act k h₂ (uEq (k * h0 * h₂⁻¹)) q.1.2 = 1 := by
          rw [unitObj_act, show q.1.2 = uEq (G := G) (H := H) h0 from (uEq_apply q.1.2).symm,
            rmat_apply, if_pos rfl]
        rw [uEq_symm, ha, mul_one]
      · intro b _ hb
        have hne : uEq.symm b ≠ k * h0 * h₂⁻¹ := fun h => hb (by rw [← h]; exact (uEq_apply b).symm)
        obtain ⟨b', rfl⟩ := uEq.surjective b
        have ha : (unitObj (G := G) (H := H)).act k h₂ (uEq b') q.1.2 = 0 := by
          rw [unitObj_act, show q.1.2 = uEq (G := G) (H := H) h0 from (uEq_apply q.1.2).symm,
            rmat_apply, if_neg (by rwa [uEq_symm] at hne)]
        rw [ha, mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    change (∑ a, ∑ b, X.act 1 (uEq.symm b)⁻¹ i a *
      (X.act h₁ k a q.1.1 * unitObj.act k h₂ b q.1.2)) = _
    rw [hL, ← X.act_mul]
    have hR : (∑ a, X.act h₁ h₂ i a * X.act 1 h0⁻¹ a q.1.1) =
        (X.act (h₁ * 1) (h₂ * h0⁻¹)) i q.1.1 := by rw [X.act_mul, Matrix.mul_apply]
    rw [hR]
    have h11 : (1 : H) * h₁ = h₁ * 1 := by group
    have h22 : (k * h0 * h₂⁻¹)⁻¹ * k = h₂ * h0⁻¹ := by group
    rw [h11, h22]

lemma rightUnitor_unitary (X : Bimod G H) :
    rightUnitorHom tr X ≫ dagger (rightUnitorHom tr X) = 𝟙 _ ∧
    dagger (rightUnitorHom tr X) ≫ rightUnitorHom tr X = 𝟙 _ := by
  constructor
  · apply Hom.ext; ext i j
    obtain ⟨p, rfl⟩ := (tEq tr X unitObj).surjective i
    obtain ⟨q, rfl⟩ := (tEq tr X unitObj).surjective j
    simp only [comp_mat, dagger_mat, rightUnitorHom, id_mat]
    rw [rmat_conj, rmat_mul, rmat_apply, Matrix.one_apply]
    have hiff : (if tEq tr X unitObj p = tEq tr X unitObj q then (1 : ℂ) else 0) = if p = q then 1 else 0 := by
      by_cases h : p = q
      · subst h; simp
      · rw [if_neg h, if_neg (fun h' => h ((tEq tr X unitObj).injective h'))]
    rw [hiff]
    have hsum : (∑ a, star (X.act 1 (uEq.symm p.1.2)⁻¹ a p.1.1) *
        X.act 1 (uEq.symm q.1.2)⁻¹ a q.1.1) =
        X.act 1 (uEq.symm p.1.2 * (uEq.symm q.1.2)⁻¹) p.1.1 q.1.1 := by
      have : X.act 1 (uEq.symm p.1.2 * (uEq.symm q.1.2)⁻¹) =
          (X.act 1 (uEq.symm p.1.2)⁻¹)ᴴ * X.act 1 (uEq.symm q.1.2)⁻¹ := by
        rw [X.act_conj, ← X.act_mul]; simp
      rw [this, Matrix.mul_apply]
      rfl
    rw [hsum]
    by_cases hh : p.1.2 = q.1.2
    · rw [hh, mul_inv_cancel, X.act_one, Matrix.one_apply]
      have hpq : p = q ↔ p.1.1 = q.1.1 := by rw [Subtype.ext_iff, Prod.ext_iff]; simp [hh]
      by_cases h1 : p.1.1 = q.1.1 <;> simp [hpq, h1]
    · rw [if_neg (fun h => hh (congrArg (fun r : TIdx tr X unitObj => r.1.2) h))]
      by_contra h0
      have hgr := X.act_grade _ _ _ _ h0
      have hgr' : X.grade p.1.1 = X.grade q.1.1 * (uEq.symm q.1.2 * (uEq.symm p.1.2)⁻¹ : H).1 := by
        rw [hgr]; simp [mul_assoc]
      have h1 : uEq.symm q.1.2 * (uEq.symm p.1.2)⁻¹ = 1 :=
        tr.eq_one_of_isRep_mul q.2 (by have hp2 := p.2; rwa [hgr'] at hp2)
      exact hh (uEq.symm.injective (eq_of_mul_inv_eq_one h1).symm)
  · apply Hom.ext; ext i j
    change (rmat (Equiv.refl (Fin X.n)) (tEq tr X unitObj) _ *
      (rmat (Equiv.refl (Fin X.n)) (tEq tr X unitObj) _)ᴴ) i j = if i = j then 1 else 0
    rw [rmat_conj, rmat_mul, rmat_raw]; dsimp only [Equiv.refl_symm, Equiv.refl_apply]
    let h0 := tr.toH (X.grade j)
    have honly : ∀ q : TIdx tr X unitObj,
        star (X.act 1 (uEq.symm q.1.2)⁻¹ j q.1.1) ≠ 0 → q.1.2 = uEq h0 := by
      intro q hne
      have hne' : X.act 1 (uEq.symm q.1.2) q.1.1 j ≠ 0 := by
        have h1 : star (X.act 1 (uEq.symm q.1.2)⁻¹ j q.1.1) = X.act 1 (uEq.symm q.1.2) q.1.1 j := by
          rw [← Matrix.conjTranspose_apply, X.act_conj, inv_one, inv_inv]
        rwa [h1] at hne
      have hgr := X.act_grade _ _ _ _ hne'
      have hh : h0 = uEq.symm q.1.2 :=
        tr.toH_eq_of_isRep (by have hq2 := q.2; rw [hgr] at hq2; simpa using hq2)
      exact uEq.symm.injective (by rw [uEq_symm]; exact hh.symm)
    calc ∑ q : TIdx tr X unitObj, X.act 1 (uEq.symm q.1.2)⁻¹ i q.1.1 *
            star (X.act 1 (uEq.symm q.1.2)⁻¹ j q.1.1)
        = ∑ q : TIdx tr X unitObj,
            (if q.1.2 = uEq h0 then
              X.act 1 h0⁻¹ i q.1.1 * X.act 1 h0 q.1.1 j else 0) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          by_cases hne : star (X.act 1 (uEq.symm q.1.2)⁻¹ j q.1.1) = 0
          · have h0' : q.1.2 = uEq h0 → X.act 1 h0 q.1.1 j = 0 := fun hq => by
              have : star (X.act 1 h0⁻¹ j q.1.1) = 0 := by have hu0 : uEq.symm (uEq h0) = h0 := Equiv.symm_apply_apply unitEquiv h0; rwa [hq, hu0] at hne
              rw [← Matrix.conjTranspose_apply, X.act_conj, inv_one, inv_inv] at this; exact this
            by_cases hq : q.1.2 = uEq h0
            · rw [if_pos hq, hne, mul_zero, h0' hq, mul_zero]
            · rw [if_neg hq, hne, mul_zero]
          · have hq := honly q hne
            have hs : star (X.act 1 h0⁻¹ j q.1.1) = X.act 1 h0 q.1.1 j := by
              rw [← Matrix.conjTranspose_apply, X.act_conj, inv_one, inv_inv]
            have hu0 : uEq.symm (uEq h0) = h0 := Equiv.symm_apply_apply unitEquiv h0
            rw [if_pos hq, hq, hu0, hs]
      _ = ∑ a : Fin X.n, ∑ b : Fin (unitObj (G := G) (H := H)).n,
            (if b = uEq h0 then X.act 1 h0⁻¹ i a * X.act 1 h0 a j else 0) :=
          sum_tidx tr (fun r => if r.2 = uEq h0 then X.act 1 h0⁻¹ i r.1 * X.act 1 h0 r.1 j else 0) fun a b hnr => by
            by_cases hb : b = uEq h0
            · by_cases ha : X.act 1 h0 a j = 0
              · rw [if_pos hb, ha, mul_zero]
              · have hgr := X.act_grade _ _ _ _ ha
                exact absurd (by rw [hgr]; simpa [h0] using tr.isRep_mul_inv (X.grade j)) hnr
            · exact if_neg hb
      _ = (if i = j then 1 else 0) := by
          simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
          rw [← Matrix.mul_apply, ← X.act_mul, one_mul, inv_mul_cancel, X.act_one,
            Matrix.one_apply]

noncomputable def rightUnitorIso (X : Bimod G H) : tensorObj tr X unitObj ≅ X where
  hom := rightUnitorHom tr X
  inv := dagger (rightUnitorHom tr X)
  hom_inv_id := (rightUnitor_unitary tr X).1
  inv_hom_id := (rightUnitor_unitary tr X).2

/-- Raw matrix entry of the unitary associator `α_ X Y Z`. -/
noncomputable def assocEntry (X Y Z : Bimod G H)
    (p : TIdx tr X (tensorObj tr Y Z)) (q : TIdx tr (tensorObj tr X Y) Z) : ℂ :=
  let ab : TIdx tr X Y := (tEq tr X Y).symm q.1.1
  let bc : TIdx tr Y Z := (tEq tr Y Z).symm p.1.2
  let k : H := tr.toH (Y.grade ab.1.2)
  (if p.1.1 = ab.1.1 then 1 else 0) * Y.act 1 k bc.1.1 ab.1.2 * Z.act k 1 bc.1.2 q.1.2

lemma assocHom_grade (X Y Z : Bimod G H) (i : Fin (tensorObj tr X (tensorObj tr Y Z)).n)
    (j : Fin (tensorObj tr (tensorObj tr X Y) Z).n)
    (hij : rmat (tEq tr X (tensorObj tr Y Z)) (tEq tr (tensorObj tr X Y) Z)
      (assocEntry tr X Y Z) i j ≠ 0) :
    (tensorObj tr X (tensorObj tr Y Z)).grade i =
      (tensorObj tr (tensorObj tr X Y) Z).grade j := by
  obtain ⟨p, rfl⟩ := (tEq tr X (tensorObj tr Y Z)).surjective i
  obtain ⟨q, rfl⟩ := (tEq tr (tensorObj tr X Y) Z).surjective j
  rw [rmat_apply] at hij; dsimp only [assocEntry] at hij
  have h12 := left_ne_zero_of_mul hij
  have h3 := right_ne_zero_of_mul hij
  have h1 := left_ne_zero_of_mul h12
  have h2 := right_ne_zero_of_mul h12
  have hpa : p.1.1 = ((tEq tr X Y).symm q.1.1).1.1 := by by_contra hne; exact h1 (if_neg hne)
  rw [tensorObj_grade, tensorObj_grade, tensorObj_grade_apply, tensorObj_grade_apply]
  rw [hpa, Y.act_grade _ _ _ _ h2, Z.act_grade _ _ _ _ h3]; simp [mul_assoc]

lemma assocHom_comm (X Y Z : Bimod G H) (h₁ h₂ : H) :
    rmat (tEq tr X (tensorObj tr Y Z)) (tEq tr (tensorObj tr X Y) Z) (assocEntry tr X Y Z) *
        (tensorObj tr (tensorObj tr X Y) Z).act h₁ h₂ =
      (tensorObj tr X (tensorObj tr Y Z)).act h₁ h₂ *
        rmat (tEq tr X (tensorObj tr Y Z)) (tEq tr (tensorObj tr X Y) Z)
          (assocEntry tr X Y Z) := by
  rw [tensorObj_act, tensorObj_act, rmat_mul, rmat_mul]
  apply rmat_congr; intro p q
  obtain ⟨bc, hbc⟩ := (tEq tr Y Z).surjective p.1.2
  obtain ⟨ab, hab⟩ := (tEq tr X Y).surjective q.1.1
  dsimp only [assocEntry, tensorActRaw]
  simp only [← hbc, ← hab, Equiv.symm_apply_apply, tensorObj_grade]
  let m₁ := tr.toH (h₁.1 * (X.grade ab.1.1 * Y.grade ab.1.2))
  let m₂ := tr.toH (h₁.1 * X.grade ab.1.1)
  let k₀ := tr.toH (Y.grade ab.1.2)
  let k₁ := tr.toH (m₂.1 * Y.grade ab.1.2)
  have hL : (∑ r : TIdx tr (tensorObj tr X Y) Z,
      (if p.1.1 = ((tEq tr X Y).symm r.1.1).1.1 then (1 : ℂ) else 0) *
        Y.act 1 (tr.toH (Y.grade ((tEq tr X Y).symm r.1.1).1.2)) bc.1.1
          ((tEq tr X Y).symm r.1.1).1.2 *
        Z.act (tr.toH (Y.grade ((tEq tr X Y).symm r.1.1).1.2)) 1 bc.1.2 r.1.2 *
      ((tensorObj tr X Y).act h₁ m₁ r.1.1 (tEq tr X Y ab) *
        Z.act m₁ h₂ r.1.2 q.1.2)) =
      X.act h₁ m₂ p.1.1 ab.1.1 * Y.act m₂ k₁ bc.1.1 ab.1.2 *
        Z.act k₁ h₂ bc.1.2 q.1.2 := by
    rw [sum_tidx_dite tr]; dsimp only; (conv_lhs => arg 2; ext u; arg 2; ext c; simp only [Matrix.one_apply, ite_clean, dite_eq_ite]; tactic => exact ite_zero_eq (fun hnr => by classical
      by_cases hu : (tensorObj tr X Y).act h₁ m₁ u (tEq tr X Y ab) = 0
      · simp only [hu, zero_mul, mul_zero]
      · have hgr := (tensorObj tr X Y).act_grade _ _ _ _ hu
        have hgr' : (tensorObj tr X Y).grade u =
            h₁.1 * (X.grade ab.1.1 * Y.grade ab.1.2) * m₁.1⁻¹ :=
          hgr.trans (by rw [tensorObj_grade])
        exact absurd (by rw [hgr']; exact tr.isRep_mul_inv _) hnr))
    rw [Fintype.sum_equiv (tEq tr X Y).symm _ (fun s => ∑ c : Fin Z.n,
      (if p.1.1 = s.1.1 then (1 : ℂ) else 0) *
        Y.act 1 (tr.toH (Y.grade s.1.2)) bc.1.1 s.1.2 *
        Z.act (tr.toH (Y.grade s.1.2)) 1 bc.1.2 c *
      (X.act h₁ m₂ s.1.1 ab.1.1 * Y.act m₂ m₁ s.1.2 ab.1.2 *
        Z.act m₁ h₂ c q.1.2)) (fun u => by
          refine Finset.sum_congr rfl fun c _ => ?_
          obtain ⟨s, rfl⟩ := (tEq tr X Y).surjective u; simp [tensorObj_act, tensorActRaw, m₁, m₂, ite_clean])]
    rw [sum_tidx_dite tr]; dsimp only; (conv_lhs => arg 2; ext a; arg 2; ext b; simp only [Matrix.one_apply, ite_clean, dite_eq_ite]; tactic => exact ite_zero_eq (fun hnr => by classical
      by_cases ha : X.act h₁ m₂ a ab.1.1 = 0
      · simp [ha]
      · exact absurd (X.act_grade _ _ _ _ ha ▸ tr.isRep_mul_inv _) hnr))
    have hk_eq : ∀ b, Y.act m₂ m₁ b ab.1.2 ≠ 0 → tr.toH (Y.grade b) = k₁ * m₁⁻¹ := fun b hb => by
      rw [Y.act_grade _ _ _ _ hb]
      simpa [k₁, mul_assoc] using tr.toH_mul_right (m₂.1 * Y.grade ab.1.2) m₁⁻¹
    calc ∑ a, ∑ b, ∑ c,
          @ite ℂ (p.1.1 = a) (Classical.propDecidable _) 1 0 * Y.act 1 (tr.toH (Y.grade b)) bc.1.1 b *
            Z.act (tr.toH (Y.grade b)) 1 bc.1.2 c *
          (X.act h₁ m₂ a ab.1.1 * Y.act m₂ m₁ b ab.1.2 * Z.act m₁ h₂ c q.1.2)
        = ∑ a, (if p.1.1 = a then X.act h₁ m₂ a ab.1.1 else 0) *
            (∑ b, (Y.act 1 (k₁ * m₁⁻¹) bc.1.1 b * Y.act m₂ m₁ b ab.1.2) *
              (∑ c, Z.act (k₁ * m₁⁻¹) 1 bc.1.2 c * Z.act m₁ h₂ c q.1.2)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          by_cases hb : Y.act m₂ m₁ b ab.1.2 = 0
          · simp [hb]
          · rw [hk_eq b hb]; split_ifs <;> ring
      _ = X.act h₁ m₂ p.1.1 ab.1.1 * Y.act m₂ k₁ bc.1.1 ab.1.2 *
            Z.act k₁ h₂ bc.1.2 q.1.2 := by
          have hZ : (∑ c, Z.act (k₁ * m₁⁻¹) 1 bc.1.2 c * Z.act m₁ h₂ c q.1.2) =
              Z.act k₁ h₂ bc.1.2 q.1.2 := by
            rw [← Matrix.mul_apply, ← Z.act_mul]; simp
          have hY : (∑ b, Y.act 1 (k₁ * m₁⁻¹) bc.1.1 b * Y.act m₂ m₁ b ab.1.2) =
              Y.act m₂ k₁ bc.1.1 ab.1.2 := by
            rw [← Matrix.mul_apply, ← Y.act_mul]; simp
          simp_rw [hZ, ← Finset.sum_mul, hY]
          simp [mul_assoc]
  have hR : (∑ r : TIdx tr X (tensorObj tr Y Z),
      X.act h₁ (tr.toH (h₁.1 * X.grade r.1.1)) p.1.1 r.1.1 *
        (tensorObj tr Y Z).act (tr.toH (h₁.1 * X.grade r.1.1)) h₂ (tEq tr Y Z bc) r.1.2 *
      ((if r.1.1 = ab.1.1 then (1 : ℂ) else 0) *
        Y.act 1 k₀ ((tEq tr Y Z).symm r.1.2).1.1 ab.1.2 *
        Z.act k₀ 1 ((tEq tr Y Z).symm r.1.2).1.2 q.1.2)) =
      X.act h₁ m₂ p.1.1 ab.1.1 * Y.act m₂ k₁ bc.1.1 ab.1.2 *
        Z.act k₁ h₂ bc.1.2 q.1.2 := by
    rw [sum_tidx_dite tr]; dsimp only; (conv_lhs => arg 2; ext a; arg 2; ext v; simp only [Matrix.one_apply, ite_clean, dite_eq_ite]; tactic => exact ite_zero_eq (fun hnr => by classical
      by_cases ha : a = ab.1.1
      · exact absurd (ha ▸ ab.2) hnr
      · first | simp only [icn ha, zero_mul, mul_zero, star_zero] | simp only [icn hcond, zero_mul, mul_zero, star_zero] | simp only [icn hab, zero_mul, mul_zero, star_zero]))
    rw [Finset.sum_eq_single ab.1.1 (fun a _ ha => by simp only [icn ha, icn (Ne.symm ha), zero_mul, mul_zero, Finset.sum_const_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [icp rfl, if_true, one_mul, mul_one]
    rw [Fintype.sum_equiv (tEq tr Y Z).symm _ (fun s =>
      X.act h₁ m₂ p.1.1 ab.1.1 *
        (Y.act m₂ (tr.toH (m₂.1 * Y.grade s.1.1)) bc.1.1 s.1.1 *
          Z.act (tr.toH (m₂.1 * Y.grade s.1.1)) h₂ bc.1.2 s.1.2) *
        (Y.act 1 k₀ s.1.1 ab.1.2 * Z.act k₀ 1 s.1.2 q.1.2))
      (fun v => by obtain ⟨s, rfl⟩ := (tEq tr Y Z).surjective v; simp [tensorObj_act, tensorActRaw, m₂, ite_clean])]
    rw [sum_tidx_dite tr]; dsimp only; (conv_lhs => arg 2; ext b; arg 2; ext c; simp only [Matrix.one_apply, ite_clean, dite_eq_ite]; tactic => exact ite_zero_eq (fun hnr => by classical
      by_cases hb : Y.act 1 k₀ b ab.1.2 = 0
      · simp [hb]
      · have hgr := Y.act_grade _ _ _ _ hb
        rw [OneMemClass.coe_one, one_mul] at hgr
        exact absurd (hgr ▸ tr.isRep_mul_inv (Y.grade ab.1.2)) hnr))
    have hk_eq : ∀ b, Y.act 1 k₀ b ab.1.2 ≠ 0 → tr.toH (m₂.1 * Y.grade b) = k₁ * k₀⁻¹ :=
      fun b hb => by
        rw [Y.act_grade _ _ _ _ hb]
        simpa [k₁, mul_assoc] using tr.toH_mul_right (m₂.1 * Y.grade ab.1.2) k₀⁻¹
    calc ∑ b, ∑ c, X.act h₁ m₂ p.1.1 ab.1.1 *
          (Y.act m₂ (tr.toH (m₂.1 * Y.grade b)) bc.1.1 b *
            Z.act (tr.toH (m₂.1 * Y.grade b)) h₂ bc.1.2 c) *
          (Y.act 1 k₀ b ab.1.2 * Z.act k₀ 1 c q.1.2)
        = X.act h₁ m₂ p.1.1 ab.1.1 *
            (∑ b, Y.act m₂ (k₁ * k₀⁻¹) bc.1.1 b * Y.act 1 k₀ b ab.1.2) *
            (∑ c, Z.act (k₁ * k₀⁻¹) h₂ bc.1.2 c * Z.act k₀ 1 c q.1.2) := by
          rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          by_cases hb : Y.act 1 k₀ b ab.1.2 = 0
          · simp [hb]
          · rw [hk_eq b hb]; ring
      _ = X.act h₁ m₂ p.1.1 ab.1.1 * Y.act m₂ k₁ bc.1.1 ab.1.2 *
            Z.act k₁ h₂ bc.1.2 q.1.2 := by
          simp_rw [← Matrix.mul_apply, ← Y.act_mul, ← Z.act_mul]; simp
  exact hL.trans hR.symm

noncomputable def assocHom (X Y Z : Bimod G H) :
    tensorObj tr (tensorObj tr X Y) Z ⟶ tensorObj tr X (tensorObj tr Y Z) where
  mat := rmat (tEq tr X (tensorObj tr Y Z)) (tEq tr (tensorObj tr X Y) Z)
    (assocEntry tr X Y Z)
  grade_eq := assocHom_grade tr X Y Z
  comm := assocHom_comm tr X Y Z

lemma assoc_unitary (X Y Z : Bimod G H) :
    assocHom tr X Y Z ≫ dagger (assocHom tr X Y Z) = 𝟙 _ ∧
    dagger (assocHom tr X Y Z) ≫ assocHom tr X Y Z = 𝟙 _ := by
  constructor
  · apply Hom.ext; ext i j
    obtain ⟨p, rfl⟩ := (tEq tr (tensorObj tr X Y) Z).surjective i
    obtain ⟨q, rfl⟩ := (tEq tr (tensorObj tr X Y) Z).surjective j
    obtain ⟨ab₁, hab₁⟩ := (tEq tr X Y).surjective p.1.1
    obtain ⟨ab₂, hab₂⟩ := (tEq tr X Y).surjective q.1.1
    have hmul : (assocHom tr X Y Z ≫ dagger (assocHom tr X Y Z)).mat
        (tEq tr (tensorObj tr X Y) Z p) (tEq tr (tensorObj tr X Y) Z q) =
        ∑ r : TIdx tr X (tensorObj tr Y Z),
          star (assocEntry tr X Y Z r p) * assocEntry tr X Y Z r q := by
      simp only [comp_mat, dagger_mat, assocHom]
      rw [rmat_conj, rmat_mul, rmat_apply]
    rw [hmul, id_mat, Matrix.one_apply]; dsimp only [assocEntry]
    simp only [(tEq tr (tensorObj tr X Y) Z).injective.eq_iff, ← hab₁, ← hab₂,
      Equiv.symm_apply_apply]
    let k₁ := tr.toH (Y.grade ab₁.1.2)
    let k₂ := tr.toH (Y.grade ab₂.1.2)
    rw [sum_tidx_dite tr]; dsimp only; (conv_lhs => arg 2; ext a; arg 2; ext v; simp only [Matrix.one_apply, ite_clean, dite_eq_ite]; tactic => exact ite_zero_eq (fun hnr => by classical
      by_cases ha : a = ab₁.1.1
      · exact absurd (ha ▸ ab₁.2) hnr
      · first | simp only [icn ha, zero_mul, mul_zero, star_zero] | simp only [icn hcond, zero_mul, mul_zero, star_zero] | simp only [icn hab, zero_mul, mul_zero, star_zero]))
    rw [Finset.sum_eq_single ab₁.1.1 _ (fun h => absurd (Finset.mem_univ _) h)]; swap
    · intro a _ ha; simp [ha]
    by_cases ha : ab₁.1.1 = ab₂.1.1; swap
    · have hpq : p ≠ q := fun h => ha (by
        have := congrArg (fun s : TIdx tr (tensorObj tr X Y) Z => (tEq tr X Y).symm s.1.1) h
        rw [← hab₁, ← hab₂, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this; exact congrArg (fun t : TIdx tr X Y => t.1.1) this)
      simp [ha, hpq]
    simp only [if_true, ha, star_mul', star_one, one_mul]
    rw [Fintype.sum_equiv (tEq tr Y Z).symm _ (fun s =>
      star (Y.act 1 k₁ s.1.1 ab₁.1.2) * star (Z.act k₁ 1 s.1.2 p.1.2) *
        (Y.act 1 k₂ s.1.1 ab₂.1.2 * Z.act k₂ 1 s.1.2 q.1.2)) (fun v => by obtain ⟨s, rfl⟩ := (tEq tr Y Z).surjective v; simp [k₁, k₂, ite_clean])]
    rw [sum_tidx_dite tr]; dsimp only; (conv_lhs => arg 2; ext b; arg 2; ext c; simp only [Matrix.one_apply, ite_clean, dite_eq_ite]; tactic => exact ite_zero_eq (fun hnr => by classical
      by_cases hb : Y.act 1 k₂ b ab₂.1.2 = 0
      · simp [hb]
      · have hgr := Y.act_grade _ _ _ _ hb
        rw [OneMemClass.coe_one, one_mul] at hgr
        exact absurd (hgr ▸ tr.isRep_mul_inv (Y.grade ab₂.1.2)) hnr))
    have hfact : (∑ b, ∑ c, star (Y.act 1 k₁ b ab₁.1.2) * star (Z.act k₁ 1 c p.1.2) *
        (Y.act 1 k₂ b ab₂.1.2 * Z.act k₂ 1 c q.1.2)) =
        Y.act 1 (k₁⁻¹ * k₂) ab₁.1.2 ab₂.1.2 * Z.act (k₁⁻¹ * k₂) 1 p.1.2 q.1.2 := by
      have hY : Y.act 1 (k₁⁻¹ * k₂) = (Y.act 1 k₁)ᴴ * Y.act 1 k₂ := by
        rw [Y.act_conj, ← Y.act_mul]; simp
      have hZ : Z.act (k₁⁻¹ * k₂) 1 = (Z.act k₁ 1)ᴴ * Z.act k₂ 1 := by
        rw [Z.act_conj, ← Z.act_mul]; simp
      rw [hY, hZ, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
        simp only [Matrix.conjTranspose_apply]; ring
    rw [hfact]
    by_cases hk : k₁ = k₂
    · rw [hk, inv_mul_cancel, Y.act_one, Z.act_one]
      have hpq : p = q ↔ ab₁.1.2 = ab₂.1.2 ∧ p.1.2 = q.1.2 := by
        rw [Subtype.ext_iff, Prod.ext_iff, ← hab₁, ← hab₂, (tEq tr X Y).injective.eq_iff, Subtype.ext_iff, Prod.ext_iff]; simp [ha]
      simp only [Matrix.one_apply, hpq]; by_cases h1 : ab₁.1.2 = ab₂.1.2 <;> by_cases h2 : p.1.2 = q.1.2 <;> simp [h1, h2]
    · have hpq : p ≠ q := fun h => hk (by
        have := congrArg (fun s : TIdx tr (tensorObj tr X Y) Z => (tEq tr X Y).symm s.1.1) h
        have hb : ab₁.1.2 = ab₂.1.2 := by
          rw [← hab₁, ← hab₂, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this; exact congrArg (fun t : TIdx tr X Y => t.1.2) this
        simp [k₁, k₂, hb])
      rw [if_neg hpq]
      by_cases hY0 : Y.act 1 (k₁⁻¹ * k₂) ab₁.1.2 ab₂.1.2 = 0
      · simp [hY0]
      · exfalso; apply hk
        have hgr := Y.act_grade _ _ _ _ hY0
        have hp_rep : tr.isRep (X.grade ab₂.1.1 * Y.grade ab₁.1.2) := by
          simpa [tensorObj_grade, ← hab₁, ha] using p.2
        have hq_rep : tr.isRep (X.grade ab₂.1.1 * Y.grade ab₂.1.2) := by
          simpa [tensorObj_grade, ← hab₂] using q.2
        have : X.grade ab₂.1.1 * Y.grade ab₁.1.2 =
            X.grade ab₂.1.1 * Y.grade ab₂.1.2 * (k₂⁻¹ * k₁).1 := by
          rw [hgr]; simp [mul_assoc]
        rw [this] at hp_rep
        exact (eq_of_inv_mul_eq_one (tr.eq_one_of_isRep_mul hq_rep hp_rep)).symm
  · apply Hom.ext; ext i j
    obtain ⟨p, rfl⟩ := (tEq tr X (tensorObj tr Y Z)).surjective i
    obtain ⟨q, rfl⟩ := (tEq tr X (tensorObj tr Y Z)).surjective j
    obtain ⟨bc₁, hbc₁⟩ := (tEq tr Y Z).surjective p.1.2
    obtain ⟨bc₂, hbc₂⟩ := (tEq tr Y Z).surjective q.1.2
    have hmul : (dagger (assocHom tr X Y Z) ≫ assocHom tr X Y Z).mat
        (tEq tr X (tensorObj tr Y Z) p) (tEq tr X (tensorObj tr Y Z) q) =
        ∑ r : TIdx tr (tensorObj tr X Y) Z,
          assocEntry tr X Y Z p r * star (assocEntry tr X Y Z q r) := by
      simp only [comp_mat, dagger_mat, assocHom]
      rw [rmat_conj, rmat_mul, rmat_apply]
    rw [hmul, id_mat, Matrix.one_apply]; dsimp only [assocEntry]
    simp only [(tEq tr X (tensorObj tr Y Z)).injective.eq_iff, ← hbc₁, ← hbc₂,
      Equiv.symm_apply_apply]
    by_cases hpq1 : p.1.1 = q.1.1; swap
    · rw [if_neg (fun h => hpq1 (congrArg (fun r : TIdx tr X (tensorObj tr Y Z) => r.1.1) h))]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases h1 : p.1.1 = ((tEq tr X Y).symm r.1.1).1.1
      · have h2 : q.1.1 ≠ ((tEq tr X Y).symm r.1.1).1.1 := fun h2 => hpq1 (h1.trans h2.symm)
        simp only [assocEntry, h2, ↓reduceIte, zero_mul, star_zero, mul_zero]
      · simp only [assocEntry, h1, ↓reduceIte, zero_mul]
    let k0 := tr.toH (X.grade q.1.1 * Y.grade bc₂.1.1)⁻¹
    -- Unique `k` with `isRep (X.grade q.1.1 * (Y.grade bc₂.1.1 * k))`:
    let m0 := (tr.toH (X.grade q.1.1 * Y.grade bc₂.1.1))⁻¹
    have hm0_rep : tr.isRep (X.grade q.1.1 * (Y.grade bc₂.1.1 * m0.1)) := by
      simpa [m0, mul_assoc] using tr.isRep_mul_inv (X.grade q.1.1 * Y.grade bc₂.1.1)
    have hkm0 : ∀ r : TIdx tr (tensorObj tr X Y) Z,
        let ab := (tEq tr X Y).symm r.1.1
        q.1.1 = ab.1.1 → Y.act 1 (tr.toH (Y.grade ab.1.2)) bc₂.1.1 ab.1.2 ≠ 0 →
        tr.toH (Y.grade ab.1.2) = m0 := by
      intro r ab hqa hY
      have hgr := Y.act_grade _ _ _ _ hY
      have hy : Y.grade ab.1.2 = Y.grade bc₂.1.1 * (tr.toH (Y.grade ab.1.2)).1 := by
        rw [hgr]; simp [mul_assoc]
      have hr : tr.isRep (X.grade q.1.1 * Y.grade ab.1.2) := by
        have hr0 : tr.isRep ((tensorObj tr X Y).grade r.1.1) := r.2
        rw [← (tEq tr X Y).apply_symm_apply r.1.1, tensorObj_grade] at hr0
        change tr.isRep (X.grade ab.1.1 * Y.grade ab.1.2) at hr0
        rw [← hqa] at hr0; exact hr0
      rw [hy, ← mul_assoc] at hr
      have := tr.toH_eq_of_isRep (g := X.grade q.1.1 * Y.grade bc₂.1.1)
        (h := (tr.toH (Y.grade ab.1.2))⁻¹) (by simpa using hr)
      simp [m0, this]
    calc ∑ r : TIdx tr (tensorObj tr X Y) Z,
          ((if p.1.1 = ((tEq tr X Y).symm r.1.1).1.1 then (1 : ℂ) else 0) *
            Y.act 1 (tr.toH (Y.grade ((tEq tr X Y).symm r.1.1).1.2)) bc₁.1.1
              ((tEq tr X Y).symm r.1.1).1.2 *
            Z.act (tr.toH (Y.grade ((tEq tr X Y).symm r.1.1).1.2)) 1 bc₁.1.2 r.1.2) *
          star ((if q.1.1 = ((tEq tr X Y).symm r.1.1).1.1 then (1 : ℂ) else 0) *
            Y.act 1 (tr.toH (Y.grade ((tEq tr X Y).symm r.1.1).1.2)) bc₂.1.1
              ((tEq tr X Y).symm r.1.1).1.2 *
            Z.act (tr.toH (Y.grade ((tEq tr X Y).symm r.1.1).1.2)) 1 bc₂.1.2 r.1.2)
        = ∑ r : TIdx tr (tensorObj tr X Y) Z,
            (if q.1.1 = ((tEq tr X Y).symm r.1.1).1.1 ∧
                tr.toH (Y.grade ((tEq tr X Y).symm r.1.1).1.2) = m0 then
              (Y.act 1 m0 bc₁.1.1 ((tEq tr X Y).symm r.1.1).1.2 *
                star (Y.act 1 m0 bc₂.1.1 ((tEq tr X Y).symm r.1.1).1.2)) *
              (Z.act m0 1 bc₁.1.2 r.1.2 * star (Z.act m0 1 bc₂.1.2 r.1.2)) else 0) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hpq1]
          by_cases hqa : q.1.1 = ((tEq tr X Y).symm r.1.1).1.1; swap
          · rw [if_neg hqa, zero_mul, zero_mul, zero_mul, if_neg (fun h => hqa h.1)]
          rw [if_pos hqa, one_mul, one_mul]
          by_cases hY : Y.act 1 (tr.toH (Y.grade ((tEq tr X Y).symm r.1.1).1.2))
              bc₂.1.1 ((tEq tr X Y).symm r.1.1).1.2 = 0
          · by_cases hm : tr.toH (Y.grade ((tEq tr X Y).symm r.1.1).1.2) = m0
            · rw [if_pos ⟨hqa, hm⟩]; rw [hm] at hY ⊢
              rw [hY, zero_mul, star_zero, mul_zero, mul_zero, zero_mul]
            · rw [if_neg (fun h => hm h.2), hY, zero_mul, star_zero, mul_zero]
          · have hm := hkm0 r hqa hY
            rw [if_pos ⟨hqa, hm⟩, hm, star_mul']; ring
      _ = ∑ b : Fin Y.n, ∑ c : Fin Z.n,
            (Y.act 1 m0 bc₁.1.1 b * star (Y.act 1 m0 bc₂.1.1 b)) *
              (Z.act m0 1 bc₁.1.2 c * star (Z.act m0 1 bc₂.1.2 c)) := by
          rw [sum_tidx_dite tr]; dsimp only; (conv_lhs => arg 2; ext u; arg 2; ext c; simp only [Matrix.one_apply, ite_clean, dite_eq_ite]; tactic => exact ite_zero_eq (fun hnr => by classical
            by_cases hcond : q.1.1 = ((tEq tr X Y).symm u).1.1 ∧
                tr.toH (Y.grade ((tEq tr X Y).symm u).1.2) = m0; swap
            · simp only [icn hcond]
            by_cases hY : Y.act 1 m0 bc₂.1.1 ((tEq tr X Y).symm u).1.2 = 0
            · rw [icp hcond, hY, star_zero, mul_zero, zero_mul]
            · have hgr := Y.act_grade _ _ _ _ hY
              have hy : Y.grade ((tEq tr X Y).symm u).1.2 = Y.grade bc₂.1.1 * m0.1 := by
                rw [hgr]; simp [mul_assoc]
              exact absurd (by rw [tensorObj_grade_apply, ← hcond.1, hy]; exact hm0_rep) hnr))
          rw [Fintype.sum_equiv (tEq tr X Y).symm _ (fun ab => ∑ c : Fin Z.n,
            if q.1.1 = ab.1.1 ∧ tr.toH (Y.grade ab.1.2) = m0 then
              (Y.act 1 m0 bc₁.1.1 ab.1.2 * star (Y.act 1 m0 bc₂.1.1 ab.1.2)) *
              (Z.act m0 1 bc₁.1.2 c * star (Z.act m0 1 bc₂.1.2 c)) else 0)
            (fun _ => by simp only [ite_clean])]
          rw [sum_tidx_dite tr]; dsimp only; (conv_lhs => arg 2; ext a; arg 2; ext b; simp only [Matrix.one_apply, ite_clean, dite_eq_ite]; tactic => exact ite_zero_eq (fun hnr => by classical
            by_cases ha : q.1.1 = a
            · exact absurd (ha ▸ q.2) hnr
            · exact Finset.sum_eq_zero fun _ _ => icn (fun h : q.1.1 = a ∧ tr.toH (Y.grade b) = m0 => ha h.1) _ _))
          rw [Finset.sum_eq_single q.1.1 _ (fun h => absurd (Finset.mem_univ _) h)]; swap
          · intro a _ ha; exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun _ _ => icn (fun h : q.1.1 = a ∧ tr.toH (Y.grade b) = m0 => ha h.1.symm) _ _
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
          by_cases hY : Y.act 1 m0 bc₂.1.1 b = 0
          · simp [hY]
          · have hgr := Y.act_grade _ _ _ _ hY
            have hm : tr.toH (Y.grade b) = m0 := by
              have : Y.grade b = Y.grade bc₂.1.1 * m0.1 := by rw [hgr]; simp [mul_assoc]
              rw [this, tr.toH_mul_right, tr.toH_of_isRep bc₂.2, one_mul]
            simp [hm]
      _ = if p = q then 1 else 0 := by
          rw [← Finset.sum_mul_sum]
          have hY : (∑ b, Y.act 1 m0 bc₁.1.1 b * star (Y.act 1 m0 bc₂.1.1 b)) =
              (Y.act 1 m0 * (Y.act 1 m0)ᴴ) bc₁.1.1 bc₂.1.1 := by
            simp [Matrix.mul_apply]
          have hZ : (∑ c, Z.act m0 1 bc₁.1.2 c * star (Z.act m0 1 bc₂.1.2 c)) =
              (Z.act m0 1 * (Z.act m0 1)ᴴ) bc₁.1.2 bc₂.1.2 := by
            simp [Matrix.mul_apply]
          rw [hY, hZ, Y.act_mul_conj_self, Z.act_mul_conj_self]
          have hpq : p = q ↔ bc₁.1.1 = bc₂.1.1 ∧ bc₁.1.2 = bc₂.1.2 := by
            rw [Subtype.ext_iff, Prod.ext_iff, ← hbc₁, ← hbc₂, (tEq tr Y Z).injective.eq_iff,
              Subtype.ext_iff, Prod.ext_iff]
            simp [hpq1]
          simp only [Matrix.one_apply, hpq]
          by_cases h1 : bc₁.1.1 = bc₂.1.1 <;> by_cases h2 : bc₁.1.2 = bc₂.1.2 <;> simp [h1, h2]

noncomputable def assocIso (X Y Z : Bimod G H) :
    tensorObj tr (tensorObj tr X Y) Z ≅ tensorObj tr X (tensorObj tr Y Z) where
  hom := assocHom tr X Y Z
  inv := dagger (assocHom tr X Y Z)
  hom_inv_id := (assoc_unitary tr X Y Z).1
  inv_hom_id := (assoc_unitary tr X Y Z).2

lemma assoc_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Bimod G H}
    (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    tensorHom tr (tensorHom tr f₁ f₂) f₃ ≫ assocHom tr Y₁ Y₂ Y₃ =
      assocHom tr X₁ X₂ X₃ ≫ tensorHom tr f₁ (tensorHom tr f₂ f₃) := by
  apply Hom.ext
  simp only [comp_mat, assocHom, tensorHom]
  rw [rmat_mul, rmat_mul]; apply rmat_congr; intro p q
  obtain ⟨bc, hbc⟩ := (tEq tr Y₂ Y₃).surjective p.1.2
  obtain ⟨ab, hab⟩ := (tEq tr X₁ X₂).surjective q.1.1
  dsimp only [assocEntry]
  simp only [← hbc, ← hab, Equiv.symm_apply_apply]
  let k := tr.toH (X₂.grade ab.1.2)
  have hL : (∑ r : TIdx tr (tensorObj tr Y₁ Y₂) Y₃,
      (if p.1.1 = ((tEq tr Y₁ Y₂).symm r.1.1).1.1 then (1 : ℂ) else 0) *
        Y₂.act 1 (tr.toH (Y₂.grade ((tEq tr Y₁ Y₂).symm r.1.1).1.2)) bc.1.1
          ((tEq tr Y₁ Y₂).symm r.1.1).1.2 *
        Y₃.act (tr.toH (Y₂.grade ((tEq tr Y₁ Y₂).symm r.1.1).1.2)) 1 bc.1.2 r.1.2 *
      ((rmat (tEq tr Y₁ Y₂) (tEq tr X₁ X₂)
        (fun u v => f₁.mat u.1.1 v.1.1 * f₂.mat u.1.2 v.1.2)) r.1.1 (tEq tr X₁ X₂ ab) *
        f₃.mat r.1.2 q.1.2)) =
      f₁.mat p.1.1 ab.1.1 * (Y₂.act 1 k * f₂.mat) bc.1.1 ab.1.2 *
        (Y₃.act k 1 * f₃.mat) bc.1.2 q.1.2 := by
    rw [sum_tidx_dite tr]; dsimp only; (conv_lhs => arg 2; ext u; arg 2; ext c; simp only [Matrix.one_apply, ite_clean, dite_eq_ite]; tactic => exact ite_zero_eq (fun hnr => by classical
      obtain ⟨s, rfl⟩ := (tEq tr Y₁ Y₂).surjective u
      rw [rmat_apply]
      by_cases h1 : f₁.mat s.1.1 ab.1.1 = 0
      · simp [h1]
      · by_cases h2 : f₂.mat s.1.2 ab.1.2 = 0
        · simp [h2]
        · exact absurd (by simpa [tensorObj_grade, f₁.grade_eq _ _ h1, f₂.grade_eq _ _ h2, ← hab]
            using q.2) hnr))
    rw [Fintype.sum_equiv (tEq tr Y₁ Y₂).symm _ (fun s => ∑ c,
      (if p.1.1 = s.1.1 then (1 : ℂ) else 0) *
        Y₂.act 1 (tr.toH (Y₂.grade s.1.2)) bc.1.1 s.1.2 *
        Y₃.act (tr.toH (Y₂.grade s.1.2)) 1 bc.1.2 c *
      (f₁.mat s.1.1 ab.1.1 * f₂.mat s.1.2 ab.1.2 * f₃.mat c q.1.2))
      (fun u => by obtain ⟨s, rfl⟩ := (tEq tr _ _).surjective u; simp [rmat_apply, ite_clean])]
    rw [sum_tidx_dite tr]; dsimp only; (conv_lhs => arg 2; ext a; arg 2; ext b; simp only [Matrix.one_apply, ite_clean, dite_eq_ite]; tactic => exact ite_zero_eq (fun hnr => by classical
      by_cases h1 : f₁.mat a ab.1.1 = 0
      · simp [h1]
      · exact absurd ((f₁.grade_eq _ _ h1).symm ▸ ab.2) hnr))
    rw [Finset.sum_eq_single p.1.1 (fun a _ ha => by simp only [icn ha, icn (Ne.symm ha), zero_mul, mul_zero, Finset.sum_const_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Matrix.mul_apply, Matrix.mul_apply, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h2 : f₂.mat b ab.1.2 = 0
    · simp [h2]
    · simp only [if_true, one_mul]; rw [f₂.grade_eq _ _ h2]; change _ = f₁.mat p.1.1 ab.1.1 *
        ((Y₂.act 1 k bc.1.1 b * _) * (Y₃.act k 1 bc.1.2 c * _)); ring
  have hR : (∑ r : TIdx tr X₁ (tensorObj tr X₂ X₃),
      f₁.mat p.1.1 r.1.1 *
        (rmat (tEq tr Y₂ Y₃) (tEq tr X₂ X₃)
          (fun u v => f₂.mat u.1.1 v.1.1 * f₃.mat u.1.2 v.1.2)) (tEq tr Y₂ Y₃ bc) r.1.2 *
      ((if r.1.1 = ab.1.1 then (1 : ℂ) else 0) *
        X₂.act 1 k ((tEq tr X₂ X₃).symm r.1.2).1.1 ab.1.2 *
        X₃.act k 1 ((tEq tr X₂ X₃).symm r.1.2).1.2 q.1.2)) =
      f₁.mat p.1.1 ab.1.1 * (f₂.mat * X₂.act 1 k) bc.1.1 ab.1.2 *
        (f₃.mat * X₃.act k 1) bc.1.2 q.1.2 := by
    rw [sum_tidx_dite tr]; dsimp only; (conv_lhs => arg 2; ext a; arg 2; ext v; simp only [Matrix.one_apply, ite_clean, dite_eq_ite]; tactic => exact ite_zero_eq (fun hnr => by classical
      by_cases ha : a = ab.1.1
      · exact absurd (ha ▸ ab.2) hnr
      · first | simp only [icn ha, zero_mul, mul_zero, star_zero] | simp only [icn hcond, zero_mul, mul_zero, star_zero] | simp only [icn hab, zero_mul, mul_zero, star_zero]))
    rw [Finset.sum_eq_single ab.1.1 (fun a _ ha => by simp only [icn ha, icn (Ne.symm ha), zero_mul, mul_zero, Finset.sum_const_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Fintype.sum_equiv (tEq tr X₂ X₃).symm _ (fun s =>
      f₁.mat p.1.1 ab.1.1 * (f₂.mat bc.1.1 s.1.1 * f₃.mat bc.1.2 s.1.2) *
        (X₂.act 1 k s.1.1 ab.1.2 * X₃.act k 1 s.1.2 q.1.2)) (fun v => by obtain ⟨s, rfl⟩ := (tEq tr X₂ X₃).surjective v; simp [rmat_apply, ite_clean])]
    rw [sum_tidx_dite tr]; dsimp only; (conv_lhs => arg 2; ext b; arg 2; ext c; simp only [Matrix.one_apply, ite_clean, dite_eq_ite]; tactic => exact ite_zero_eq (fun hnr => by classical
      by_cases hb : X₂.act 1 k b ab.1.2 = 0
      · simp [hb]
      · have hgr := X₂.act_grade _ _ _ _ hb
        rw [OneMemClass.coe_one, one_mul] at hgr
        exact absurd (hgr ▸ tr.isRep_mul_inv (X₂.grade ab.1.2)) hnr))
    rw [Matrix.mul_apply, Matrix.mul_apply, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [hL, hR, f₂.comm, f₃.comm]

lemma pentagon_eq (W X Y Z : Bimod G H) :
    tensorHom tr (assocHom tr W X Y) (𝟙 Z) ≫ assocHom tr W (tensorObj tr X Y) Z ≫
        tensorHom tr (𝟙 W) (assocHom tr X Y Z) =
      assocHom tr (tensorObj tr W X) Y Z ≫ assocHom tr W X (tensorObj tr Y Z) := by
  apply Hom.ext; ext i j
  obtain ⟨p, rfl⟩ := (tEq tr W (tensorObj tr X (tensorObj tr Y Z))).surjective i
  obtain ⟨q, rfl⟩ := (tEq tr (tensorObj tr (tensorObj tr W X) Y) Z).surjective j
  obtain ⟨xyz, hxyz⟩ := (tEq tr X (tensorObj tr Y Z)).surjective p.1.2
  obtain ⟨yz, hyz⟩ := (tEq tr Y Z).surjective xyz.1.2
  obtain ⟨wxy, hwxy⟩ := (tEq tr (tensorObj tr W X) Y).surjective q.1.1
  obtain ⟨wx, hwx⟩ := (tEq tr W X).surjective wxy.1.1
  let k₁ := tr.toH (X.grade wx.1.2)
  let k₂ := tr.toH (k₁.1 * Y.grade wxy.1.2)
  have hRHS : (assocHom tr (tensorObj tr W X) Y Z ≫ assocHom tr W X (tensorObj tr Y Z)).mat
      (tEq tr W (tensorObj tr X (tensorObj tr Y Z)) p)
      (tEq tr (tensorObj tr (tensorObj tr W X) Y) Z q) =
      (if p.1.1 = wx.1.1 then 1 else 0) * X.act 1 k₁ xyz.1.1 wx.1.2 *
        Y.act k₁ k₂ yz.1.1 wxy.1.2 * Z.act k₂ 1 yz.1.2 q.1.2 := by
    simp only [comp_mat, assocHom]
    rw [rmat_mul, rmat_apply]; dsimp only [assocEntry]
    simp only [← hxyz, ← hyz, ← hwxy, ← hwx, Equiv.symm_apply_apply]
    let m₁ := tr.toH (Y.grade wxy.1.2)
    rw [sum_tidx_dite tr]; dsimp only; (conv_lhs => arg 2; ext u; arg 2; ext v; simp only [Matrix.one_apply, ite_clean, dite_eq_ite]; tactic => exact ite_zero_eq (fun hnr => by classical
      by_cases hu : u = tEq tr W X wx
      · exact absurd ((hu.trans hwx) ▸ wxy.2) hnr
      · simp only [icn hu, zero_mul, mul_zero]))
    rw [Finset.sum_eq_single (tEq tr W X wx) (fun u _ hu => by simp only [icn hu, zero_mul, mul_zero, Finset.sum_const_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [Equiv.symm_apply_apply, icp rfl, one_mul]
    rw [Fintype.sum_equiv (tEq tr Y Z).symm _ (fun s =>
      (if p.1.1 = wx.1.1 then (1 : ℂ) else 0) * X.act 1 k₁ xyz.1.1 wx.1.2 *
        (Y.act k₁ (tr.toH (k₁.1 * Y.grade s.1.1)) yz.1.1 s.1.1 *
          Z.act (tr.toH (k₁.1 * Y.grade s.1.1)) 1 yz.1.2 s.1.2) *
      (Y.act 1 m₁ s.1.1 wxy.1.2 * Z.act m₁ 1 s.1.2 q.1.2))
      (fun v => by
        obtain ⟨s, rfl⟩ := (tEq tr Y Z).surjective v
        simp [tensorObj_act, tensorActRaw, k₁, m₁, ← hyz, ite_clean])]
    rw [sum_tidx_dite tr]; dsimp only; (conv_lhs => arg 2; ext c; arg 2; ext d; simp only [Matrix.one_apply, ite_clean, dite_eq_ite]; tactic => exact ite_zero_eq (fun hnr => by classical
      by_cases hc : Y.act 1 m₁ c wxy.1.2 = 0
      · simp [hc]
      · have hgr := Y.act_grade _ _ _ _ hc
        exact absurd (by rw [hgr]; simpa [m₁] using tr.isRep_mul_inv _) hnr))
    have hfact : (∑ c, ∑ d, (if p.1.1 = wx.1.1 then (1 : ℂ) else 0) *
        X.act 1 k₁ xyz.1.1 wx.1.2 *
        (Y.act k₁ (tr.toH (k₁.1 * Y.grade c)) yz.1.1 c *
          Z.act (tr.toH (k₁.1 * Y.grade c)) 1 yz.1.2 d) *
        (Y.act 1 m₁ c wxy.1.2 * Z.act m₁ 1 d q.1.2)) =
        (if p.1.1 = wx.1.1 then 1 else 0) * X.act 1 k₁ xyz.1.1 wx.1.2 *
          (Y.act k₁ (k₂ * m₁⁻¹) * Y.act 1 m₁) yz.1.1 wxy.1.2 *
          (Z.act (k₂ * m₁⁻¹) 1 * Z.act m₁ 1) yz.1.2 q.1.2 := by
      rw [Matrix.mul_apply, Matrix.mul_apply, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hc : Y.act 1 m₁ c wxy.1.2 = 0
      · simp [hc]
      · have hk : tr.toH (k₁.1 * Y.grade c) = k₂ * m₁⁻¹ := by
          rw [Y.act_grade _ _ _ _ hc]
          simpa [k₂, mul_assoc] using tr.toH_mul_right (k₁.1 * Y.grade wxy.1.2) m₁⁻¹
        rw [hk]; ring
    simp only [ite_clean] at hfact ⊢; rw [hfact, ← Y.act_mul, ← Z.act_mul]; simp
  rw [hRHS]
  simp only [comp_mat, assocHom, tensorHom, id_mat]
  rw [Matrix.mul_assoc, rmat_mul, rmat_mul, rmat_apply]; dsimp only [assocEntry]
  simp only [← hxyz, ← hyz, ← hwxy, ← hwx, Equiv.symm_apply_apply]
  -- Simplify outer sum over `r₁ : TIdx tr W (tensorObj tr (tensorObj tr X Y) Z)`
  rw [sum_tidx_dite tr]; dsimp only; (conv_lhs => arg 2; ext a; arg 2; ext u; simp only [Matrix.one_apply, ite_clean, dite_eq_ite]; tactic => exact ite_zero_eq (fun hnr => by classical
    by_cases ha : p.1.1 = a
    · exact absurd (ha ▸ p.2) hnr
    · first | simp only [icn ha, zero_mul, mul_zero, star_zero] | simp only [icn hcond, zero_mul, mul_zero, star_zero] | simp only [icn hab, zero_mul, mul_zero, star_zero]))
  rw [Finset.sum_eq_single p.1.1 (fun a _ ha => by simp only [icn ha, icn (Ne.symm ha), zero_mul, mul_zero, Finset.sum_const_zero])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [icp rfl, if_true, one_mul, mul_one]
  let n₂ := tr.toH (X.grade wx.1.2 * Y.grade wxy.1.2)
  -- Simplify inner sum over `r₂ : TIdx tr (tensorObj tr W (tensorObj tr X Y)) Z`
  have hinner : ∀ u : Fin (tensorObj tr (tensorObj tr X Y) Z).n,
      let s := (tEq tr (tensorObj tr X Y) Z).symm u
      let xy := (tEq tr X Y).symm s.1.1
      (∑ r₂ : TIdx tr (tensorObj tr W (tensorObj tr X Y)) Z,
        (if p.1.1 = ((tEq tr W (tensorObj tr X Y)).symm r₂.1.1).1.1 then (1 : ℂ) else 0) *
          (tensorObj tr X Y).act 1
            (tr.toH ((tensorObj tr X Y).grade ((tEq tr W (tensorObj tr X Y)).symm r₂.1.1).1.2))
            s.1.1 ((tEq tr W (tensorObj tr X Y)).symm r₂.1.1).1.2 *
          Z.act
            (tr.toH ((tensorObj tr X Y).grade ((tEq tr W (tensorObj tr X Y)).symm r₂.1.1).1.2))
            1 s.1.2 r₂.1.2 *
        (rmat (tEq tr W (tensorObj tr X Y)) (tEq tr (tensorObj tr W X) Y)
          (assocEntry tr W X Y) r₂.1.1 (tEq tr (tensorObj tr W X) Y wxy) *
          (1 : Matrix (Fin Z.n) (Fin Z.n) ℂ) r₂.1.2 q.1.2)) =
      (if p.1.1 = wx.1.1 then 1 else 0) * X.act 1 k₁ xy.1.1 wx.1.2 *
        Y.act k₁ n₂ xy.1.2 wxy.1.2 * Z.act n₂ 1 s.1.2 q.1.2 := by
    intro u s xy
    rw [sum_tidx_dite tr]; dsimp only; (conv_lhs => arg 2; ext v; arg 2; ext d; simp only [Matrix.one_apply, ite_clean, dite_eq_ite]; tactic => exact ite_zero_eq (fun hnr => by classical
      obtain ⟨t, rfl⟩ := (tEq tr W (tensorObj tr X Y)).surjective v
      obtain ⟨xy', hxy'⟩ := (tEq tr X Y).surjective t.1.2
      simp only [rmat_apply, assocEntry, Equiv.symm_apply_apply, ← hwx, ← hxy']
      by_cases ht : t.1.1 = wx.1.1; swap
      · simp [ht]
      by_cases hX : X.act 1 k₁ xy'.1.1 wx.1.2 = 0
      · simp [k₁, hX]
      · by_cases hY : Y.act k₁ 1 xy'.1.2 wxy.1.2 = 0
        · simp [k₁, hY]
        · have hgr : W.grade t.1.1 * (X.grade xy'.1.1 * Y.grade xy'.1.2) =
              W.grade wx.1.1 * X.grade wx.1.2 * Y.grade wxy.1.2 := by
            rw [ht, X.act_grade _ _ _ _ hX, Y.act_grade _ _ _ _ hY]; (try simp only [OneMemClass.coe_one, Subgroup.coe_inv]); group
          exact absurd (by simpa [tensorObj_grade, ← hxy', hgr, ← hwxy, ← hwx] using q.2) hnr))
    rw [Fintype.sum_equiv (tEq tr W (tensorObj tr X Y)).symm _ (fun t =>
      let xy' := (tEq tr X Y).symm t.1.2
      let m := tr.toH (X.grade xy'.1.1 * Y.grade xy'.1.2)
      (if p.1.1 = t.1.1 then (1 : ℂ) else 0) *
        (X.act 1 (tr.toH ((1 : H).1 * X.grade xy'.1.1)) xy.1.1 xy'.1.1 *
          Y.act (tr.toH ((1 : H).1 * X.grade xy'.1.1)) m xy.1.2 xy'.1.2) *
        Z.act m 1 s.1.2 q.1.2 *
      ((if t.1.1 = wx.1.1 then 1 else 0) * X.act 1 k₁ xy'.1.1 wx.1.2 *
        Y.act k₁ 1 xy'.1.2 wxy.1.2)) (fun v => by
          rw [Finset.sum_eq_single q.1.2 (fun d _ hd => by simp [Matrix.one_apply, hd])
            (fun h => absurd (Finset.mem_univ _) h)]
          obtain ⟨t, rfl⟩ := (tEq tr W (tensorObj tr X Y)).surjective v
          simp [tensorObj_act, tensorObj_grade_apply, tensorActRaw, rmat_raw, assocEntry, k₁,
            ← hwx, xy, s, ite_clean])]
    rw [sum_tidx_dite tr]; dsimp only; (conv_lhs => arg 2; ext a; arg 2; ext v; simp only [Matrix.one_apply, ite_clean, dite_eq_ite]; tactic => exact ite_zero_eq (fun hnr => by classical
      by_cases ha : a = wx.1.1
      · exact absurd (ha ▸ wx.2) hnr
      · first | simp only [icn ha, zero_mul, mul_zero, star_zero] | simp only [icn hcond, zero_mul, mul_zero, star_zero] | simp only [icn hab, zero_mul, mul_zero, star_zero]))
    rw [Finset.sum_eq_single wx.1.1 (fun a _ ha => by simp only [icn ha, icn (Ne.symm ha), zero_mul, mul_zero, Finset.sum_const_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Fintype.sum_equiv (tEq tr X Y).symm _ (fun xy' =>
      let m := tr.toH (X.grade xy'.1.1 * Y.grade xy'.1.2)
      (if p.1.1 = wx.1.1 then (1 : ℂ) else 0) *
        (X.act 1 1 xy.1.1 xy'.1.1 * Y.act 1 m xy.1.2 xy'.1.2) *
        Z.act m 1 s.1.2 q.1.2 *
      (X.act 1 k₁ xy'.1.1 wx.1.2 * Y.act k₁ 1 xy'.1.2 wxy.1.2)) (fun v => by
        obtain ⟨xy', rfl⟩ := (tEq tr X Y).surjective v
        have h1 : tr.toH (X.grade xy'.1.1) = 1 := tr.toH_of_isRep xy'.2
        simp [tensorObj_act, tensorActRaw, rmat_apply, h1, xy, s, ite_clean])]
    rw [sum_tidx_dite tr]; dsimp only; (conv_lhs => arg 2; ext b; arg 2; ext c; simp only [Matrix.one_apply, ite_clean, dite_eq_ite]; tactic => exact ite_zero_eq (fun hnr => by classical
      by_cases hb : X.act 1 k₁ b wx.1.2 = 0
      · simp [hb]
      · have hgr := X.act_grade _ _ _ _ hb
        rw [OneMemClass.coe_one, one_mul] at hgr
        exact absurd (hgr ▸ tr.isRep_mul_inv (X.grade wx.1.2)) hnr))
    simp only [X.act_one, Matrix.one_apply]
    rw [Finset.sum_eq_single xy.1.1 (fun b _ hb => by first | simp only [icn (fun h : uEq.symm (uEq 1) = 1 ∧ i = b => hb h.2.symm), zero_mul, mul_zero] | simp only [icn hb, icn (Ne.symm hb), if_neg hb, if_neg (Ne.symm hb), zero_mul, mul_zero, star_zero, Finset.sum_const_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
    have hsum : (∑ c, (if p.1.1 = wx.1.1 then (1 : ℂ) else 0) *
        (1 * Y.act 1 (tr.toH (X.grade xy.1.1 * Y.grade c)) xy.1.2 c) *
        Z.act (tr.toH (X.grade xy.1.1 * Y.grade c)) 1 s.1.2 q.1.2 *
        (X.act 1 k₁ xy.1.1 wx.1.2 * Y.act k₁ 1 c wxy.1.2)) =
        (if p.1.1 = wx.1.1 then 1 else 0) * X.act 1 k₁ xy.1.1 wx.1.2 *
          (∑ c, Y.act 1 n₂ xy.1.2 c * Y.act k₁ 1 c wxy.1.2) * Z.act n₂ 1 s.1.2 q.1.2 := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hX : X.act 1 k₁ xy.1.1 wx.1.2 = 0
      · rw [hX]; ring
      · by_cases hY : Y.act k₁ 1 c wxy.1.2 = 0
        · rw [hY]; ring
        · have hm : tr.toH (X.grade xy.1.1 * Y.grade c) = n₂ := by
            have : X.grade xy.1.1 * Y.grade c = X.grade wx.1.2 * Y.grade wxy.1.2 := by
              rw [X.act_grade _ _ _ _ hX, Y.act_grade _ _ _ _ hY]; (try simp only [OneMemClass.coe_one, Subgroup.coe_inv]); group
            rw [this]
          rw [hm]; ring
    simp only [if_true, ite_clean] at hsum ⊢
    have hYm : (∑ c, Y.act 1 n₂ xy.1.2 c * Y.act k₁ 1 c wxy.1.2) = Y.act k₁ n₂ xy.1.2 wxy.1.2 := by
      rw [← Matrix.mul_apply, ← Y.act_mul]; simp
    rw [hsum, hYm]
  (conv_lhs => arg 2; ext u; arg 2; tactic => refine (Finset.sum_congr rfl fun r₂ _ => ?_).trans (hinner u); simp [rmat_raw, Matrix.one_apply, ite_clean])
  rw [Fintype.sum_equiv (tEq tr (tensorObj tr X Y) Z).symm _ (fun s =>
    let xy := (tEq tr X Y).symm s.1.1
    ((if xyz.1.1 = xy.1.1 then (1 : ℂ) else 0) *
      Y.act 1 (tr.toH (Y.grade xy.1.2)) yz.1.1 xy.1.2 *
      Z.act (tr.toH (Y.grade xy.1.2)) 1 yz.1.2 s.1.2) *
    ((if p.1.1 = wx.1.1 then 1 else 0) * X.act 1 k₁ xy.1.1 wx.1.2 *
      Y.act k₁ n₂ xy.1.2 wxy.1.2 * Z.act n₂ 1 s.1.2 q.1.2))
    (fun u => by obtain ⟨s, rfl⟩ := (tEq tr (tensorObj tr X Y) Z).surjective u; simp [rmat_apply, assocEntry, ← hyz, ite_clean])]
  rw [sum_tidx_dite tr]; dsimp only; (conv_lhs => arg 2; ext v; arg 2; ext d; simp only [Matrix.one_apply, ite_clean, dite_eq_ite]; tactic => exact ite_zero_eq (fun hnr => by classical
    obtain ⟨xy, rfl⟩ := (tEq tr X Y).surjective v
    simp only [Equiv.symm_apply_apply]
    by_cases hX : X.act 1 k₁ xy.1.1 wx.1.2 = 0
    · simp [hX]
    · by_cases hY : Y.act k₁ n₂ xy.1.2 wxy.1.2 = 0
      · simp [hY]
      · have hgr : X.grade xy.1.1 * Y.grade xy.1.2 =
            X.grade wx.1.2 * Y.grade wxy.1.2 * n₂.1⁻¹ := by
          rw [X.act_grade _ _ _ _ hX, Y.act_grade _ _ _ _ hY]; (try simp only [OneMemClass.coe_one, Subgroup.coe_inv]); group
        exact absurd (by simpa [tensorObj_grade, hgr, n₂] using tr.isRep_mul_inv _) hnr))
  rw [Fintype.sum_equiv (tEq tr X Y).symm _ (fun xy => ∑ d,
    ((if xyz.1.1 = xy.1.1 then (1 : ℂ) else 0) *
      Y.act 1 (tr.toH (Y.grade xy.1.2)) yz.1.1 xy.1.2 *
      Z.act (tr.toH (Y.grade xy.1.2)) 1 yz.1.2 d) *
    ((if p.1.1 = wx.1.1 then 1 else 0) * X.act 1 k₁ xy.1.1 wx.1.2 *
      Y.act k₁ n₂ xy.1.2 wxy.1.2 * Z.act n₂ 1 d q.1.2)) (fun _ => by simp only [ite_clean])]
  rw [sum_tidx_dite tr]; dsimp only; (conv_lhs => arg 2; ext b; arg 2; ext c; simp only [Matrix.one_apply, ite_clean, dite_eq_ite]; tactic => exact ite_zero_eq (fun hnr => by classical
    by_cases hb : xyz.1.1 = b
    · exact absurd (hb ▸ xyz.2) hnr
    · simp only [icn hb, zero_mul, Finset.sum_const_zero]))
  rw [Finset.sum_eq_single xyz.1.1 (fun b _ hb => by first | simp only [icn (fun h : uEq.symm (uEq 1) = 1 ∧ i = b => hb h.2.symm), zero_mul, mul_zero] | simp only [icn hb, icn (Ne.symm hb), if_neg hb, if_neg (Ne.symm hb), zero_mul, mul_zero, star_zero, Finset.sum_const_zero])
    (fun h => absurd (Finset.mem_univ _) h)]
  have hfin : (∑ c, ∑ d, (1 * Y.act 1 (tr.toH (Y.grade c)) yz.1.1 c *
      Z.act (tr.toH (Y.grade c)) 1 yz.1.2 d) *
      ((if p.1.1 = wx.1.1 then 1 else 0) * X.act 1 k₁ xyz.1.1 wx.1.2 *
        Y.act k₁ n₂ c wxy.1.2 * Z.act n₂ 1 d q.1.2)) =
      (if p.1.1 = wx.1.1 then 1 else 0) * X.act 1 k₁ xyz.1.1 wx.1.2 *
        (Y.act 1 (k₂ * n₂⁻¹) * Y.act k₁ n₂) yz.1.1 wxy.1.2 *
        (Z.act (k₂ * n₂⁻¹) 1 * Z.act n₂ 1) yz.1.2 q.1.2 := by
    rw [Matrix.mul_apply, Matrix.mul_apply, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hc : Y.act k₁ n₂ c wxy.1.2 = 0
    · simp [hc]
    · have hk : tr.toH (Y.grade c) = k₂ * n₂⁻¹ := by
        rw [Y.act_grade _ _ _ _ hc]
        simpa [k₂, mul_assoc] using tr.toH_mul_right (k₁.1 * Y.grade wxy.1.2) n₂⁻¹
      rw [hk]; ring
  exact (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by
      by_cases hp : p.1.1 = wx.1.1 <;> simp [hp, icp, icn]).trans
    (hfin.trans (by rw [← Y.act_mul, ← Z.act_mul]; simp))

lemma triangle_eq (X Y : Bimod G H) :
    assocHom tr X unitObj Y ≫ tensorHom tr (𝟙 X) (leftUnitorHom tr Y) =
      tensorHom tr (rightUnitorHom tr X) (𝟙 Y) := by
  apply Hom.ext
  simp only [comp_mat, assocHom, tensorHom, leftUnitorHom, rightUnitorHom, id_mat]
  rw [rmat_mul]; apply rmat_congr; intro p q
  obtain ⟨ah, hah⟩ := (tEq tr X unitObj).surjective q.1.1
  have hh1 : uEq.symm ah.1.2 = 1 :=
    tr.eq_one_of_isRep_mul ah.2 (by
      have hq2 := q.2; rw [← hah, tensorObj_grade, unitObj_grade] at hq2; exact hq2)
  dsimp only [assocEntry]
  simp only [rmat_refl_left, ← hah, Equiv.symm_apply_apply, hh1, inv_one, X.act_one]
  rw [sum_tidx_dite tr]; dsimp only; (conv_lhs => arg 2; ext a; arg 2; ext v; simp only [Matrix.one_apply, ite_clean, dite_eq_ite]; tactic => exact ite_zero_eq (fun hnr => by classical
    by_cases ha : p.1.1 = a
    · exact absurd (ha ▸ p.2) hnr
    · first | simp only [icn ha, zero_mul, mul_zero, star_zero] | simp only [icn hcond, zero_mul, mul_zero, star_zero] | simp only [icn hab, zero_mul, mul_zero, star_zero]))
  rw [Finset.sum_eq_single p.1.1 (fun a _ ha => by simp only [icn ha, icn (Ne.symm ha), zero_mul, mul_zero, Finset.sum_const_zero])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [Fintype.sum_equiv (tEq tr unitObj Y).symm _ (fun s =>
    (if uEq.symm s.1.1 = 1 ∧ p.1.2 = s.1.2 then (1 : ℂ) else 0) *
      ((if p.1.1 = ah.1.1 then 1 else 0) * unitObj.act 1 1 s.1.1 ah.1.2 *
        Y.act 1 1 s.1.2 q.1.2)) (fun v => by
          have : tr.toH (unitObj.grade ah.1.2) = 1 := by
            rw [unitObj_grade, hh1, OneMemClass.coe_one]; exact tr.toH_of_isRep tr.one_mem
          obtain ⟨s, rfl⟩ := (tEq tr unitObj Y).surjective v
          simp [unitObj_grade, hh1, tr.toH_of_isRep tr.one_mem, rmat_refl_left, ite_clean])]
  have h1mem : tr.isRep (unitObj.grade (uEq (1 : H))) := by change tr.isRep (unitEquiv.symm (unitEquiv (1 : H))).1; rw [Equiv.symm_apply_apply]; exact tr.one_mem
  rw [Finset.sum_eq_single ⟨(uEq 1, p.1.2), h1mem⟩ _ (fun h => absurd (Finset.mem_univ _) h)]
  · have hah' : uEq 1 = ah.1.2 := uEq.symm.injective ((uEq_symm (G := G) 1).trans hh1.symm)
    dsimp only; rw [if_pos ⟨uEq_symm 1, rfl⟩, one_mul]; simp only [unitObj.act_one, Y.act_one, hah', Matrix.one_apply, if_true, mul_one, ite_clean]; 
  · intro s _ hs
    by_cases h1 : uEq.symm s.1.1 = 1
    · have h2 : p.1.2 ≠ s.1.2 := fun h2 => hs <| Subtype.ext <| Prod.ext
        (uEq.symm.injective (h1.trans (uEq_symm (G := G) 1).symm)) h2.symm
      rw [if_neg (fun h : _ ∧ _ => h2 h.2), zero_mul]
    · rw [if_neg (fun h : _ ∧ _ => h1 h.1), zero_mul]

lemma leftUnitor_nat {X Y : Bimod G H} (f : X ⟶ Y) :
    tensorHom tr (𝟙 unitObj) f ≫ leftUnitorHom tr Y = leftUnitorHom tr X ≫ f := by
  apply Hom.ext; ext i j
  obtain ⟨q, rfl⟩ := (tEq tr unitObj X).surjective j
  have hq1 : uEq.symm q.1.1 = 1 :=
    tr.eq_one_of_isRep_mul tr.one_mem (by rw [one_mul]; exact q.2)
  have h1mem : tr.isRep (unitObj.grade (uEq (1 : H))) := by change tr.isRep (unitEquiv.symm (unitEquiv (1 : H))).1; rw [Equiv.symm_apply_apply]; exact tr.one_mem
  simp only [comp_mat, tensorHom, leftUnitorHom, id_mat]
  rw [rmat_mul, rmat_refl_left]
  have hR : (f.mat * rmat (Equiv.refl _) (tEq tr unitObj X)
      (fun a r => if uEq.symm r.1.1 = 1 ∧ a = r.1.2 then (1 : ℂ) else 0)) i
      (tEq tr unitObj X q) = f.mat i q.1.2 := by
    rw [Matrix.mul_apply]; simp only [rmat_refl_left, hq1, true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hR]
  rw [Finset.sum_eq_single ⟨(uEq 1, i), h1mem⟩]
  · have hq' : uEq (G := G) (H := H) 1 = q.1.1 :=
      uEq.symm.injective ((uEq_symm (G := G) 1).trans hq1.symm)
    have h11 : (1 : Matrix (Fin (unitObj (G := G) (H := H)).n) (Fin (unitObj (G := G) (H := H)).n) ℂ)
        (uEq 1) q.1.1 = 1 := by rw [hq', Matrix.one_apply_eq]
    have hu1 : (uEq (G := G) (H := H)).symm (uEq 1) = 1 := uEq_symm 1
    dsimp only; rw [hu1, h11, one_mul]; simp
  · intro r _ hr
    by_cases h1 : uEq.symm r.1.1 = 1
    · have h2 : i ≠ r.1.2 := fun h2 => hr <| Subtype.ext <| Prod.ext
        (uEq.symm.injective (h1.trans (uEq_symm (G := G) 1).symm)) h2.symm
      rw [if_neg (fun h => h2 h.2), zero_mul]
    · rw [if_neg (fun h => h1 h.1), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma rightUnitor_nat {X Y : Bimod G H} (f : X ⟶ Y) :
    tensorHom tr f (𝟙 unitObj) ≫ rightUnitorHom tr Y = rightUnitorHom tr X ≫ f := by
  apply Hom.ext; ext i j
  obtain ⟨q, rfl⟩ := (tEq tr X unitObj).surjective j
  simp only [comp_mat, tensorHom, rightUnitorHom, id_mat]
  rw [rmat_mul, rmat_refl_left]
  symm; rw [Matrix.mul_apply]; simp only [rmat_refl_left]; symm
  rw [sum_tidx_dite tr]; dsimp only; (conv_lhs => arg 2; ext a; arg 2; ext b; simp only [Matrix.one_apply, ite_clean, dite_eq_ite]; tactic => exact ite_zero_eq (fun hnr => by classical
    by_cases ha : f.mat a q.1.1 = 0
    · simp [ha]
    · exact absurd ((f.grade_eq _ _ ha).symm ▸ q.2) hnr))
  trans (Y.act 1 (uEq.symm q.1.2)⁻¹ * f.mat) i q.1.1
  · rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single q.1.2 (fun b _ hb => by first | simp only [icn (fun h : uEq.symm (uEq 1) = 1 ∧ i = b => hb h.2.symm), zero_mul, mul_zero] | simp only [icn hb, icn (Ne.symm hb), if_neg hb, if_neg (Ne.symm hb), zero_mul, mul_zero, star_zero, Finset.sum_const_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  · rw [← f.comm, Matrix.mul_apply]

noncomputable def mkMonoidalStruct : MonoidalCategoryStruct (Bimod G H) where
  tensorObj := tensorObj tr
  whiskerLeft X _ _ f := tensorHom tr (𝟙 X) f
  whiskerRight f Y := tensorHom tr f (𝟙 Y)
  tensorHom := tensorHom tr
  tensorUnit := unitObj
  associator := assocIso tr
  leftUnitor := leftUnitorIso tr
  rightUnitor := rightUnitorIso tr

noncomputable def mkMonoidalCategory : MonoidalCategory (Bimod G H) :=
  letI := mkMonoidalStruct tr
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := id_tensorHom_id tr)
    (tensorHom_comp_tensorHom := tensorHom_comp_tensorHom tr)
    (associator_naturality := assoc_naturality tr)
    (leftUnitor_naturality := leftUnitor_nat tr)
    (rightUnitor_naturality := rightUnitor_nat tr)
    (pentagon := pentagon_eq tr)
    (triangle := triangle_eq tr)

lemma mkMonoidalPreadditive :
    letI := mkMonoidalCategory tr; MonoidalPreadditive (Bimod G H) := by
  letI := mkMonoidalCategory tr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y Z; exact Hom.ext (by
      change (tensorHom tr (𝟙 X) (0 : Y ⟶ Z)).mat = 0
      ext i j; simp only [tensorHom, rmat, Matrix.of_apply, zero_mat, Matrix.zero_apply, mul_zero])
  · intro X Y Z; exact Hom.ext (by
      change (tensorHom tr (0 : Y ⟶ Z) (𝟙 X)).mat = 0
      ext i j; simp only [tensorHom, rmat, Matrix.of_apply, zero_mat, Matrix.zero_apply, zero_mul])
  · intro X Y Z f g; exact Hom.ext (by
      change (tensorHom tr (𝟙 X) (f + g)).mat = (tensorHom tr (𝟙 X) f).mat + (tensorHom tr (𝟙 X) g).mat
      ext i j; dsimp only [tensorHom, rmat, Matrix.of_apply, add_mat, Matrix.add_apply]; ring)
  · intro X Y Z f g; exact Hom.ext (by
      change (tensorHom tr (f + g) (𝟙 X)).mat = (tensorHom tr f (𝟙 X)).mat + (tensorHom tr g (𝟙 X)).mat
      ext i j; dsimp only [tensorHom, rmat, Matrix.of_apply, add_mat, Matrix.add_apply]; ring)

lemma mkMonoidalLinear :
    letI := mkMonoidalCategory tr
    letI := mkMonoidalPreadditive tr
    MonoidalLinear ℂ (Bimod G H) := by
  letI := mkMonoidalCategory tr
  letI := mkMonoidalPreadditive tr
  refine ⟨?_, ?_⟩
  · intro X Y Z c f; exact Hom.ext (by
      change (tensorHom tr (𝟙 X) (c • f)).mat = c • (tensorHom tr (𝟙 X) f).mat
      ext i j; dsimp only [tensorHom, rmat, Matrix.of_apply, smul_mat, Matrix.smul_apply, smul_eq_mul]; ring)
  · intro c Y Z f X; exact Hom.ext (by
      change (tensorHom tr (c • f) (𝟙 X)).mat = c • (tensorHom tr f (𝟙 X)).mat
      ext i j; dsimp only [tensorHom, rmat, Matrix.of_apply, smul_mat, Matrix.smul_apply, smul_eq_mul]; ring)

/-- Contragredient dual bimodule `X*`. -/
def dualObj (X : Bimod G H) : Bimod G H where
  n := X.n
  grade i := (X.grade i)⁻¹
  act h₁ h₂ := (X.act h₂ h₁).map star
  act_one := by ext i j; simp [X.act_one, Matrix.one_apply]
  act_mul h₁ k₁ h₂ k₂ := by
    ext i j; simp [X.act_mul, Matrix.mul_apply]
  act_conj h₁ h₂ := by
    ext i j
    have := congrFun (congrFun (X.act_conj h₂ h₁) i) j
    simpa [Matrix.conjTranspose_apply] using congrArg star this
  act_grade h₁ h₂ i j hij := by
    have hij' : X.act h₂ h₁ i j ≠ 0 := by simpa using hij
    rw [X.act_grade h₂ h₁ i j hij']; (try simp only [OneMemClass.coe_one, Subgroup.coe_inv]); group

lemma dualObj_dualObj (X : Bimod G H) : dualObj (dualObj X) = X := by
  cases X; simp only [dualObj, inv_inv, Bimod.mk.injEq, heq_eq_eq, true_and]; funext _ _; ext _ _; simp

/-- Standard unitary coevaluation `R_X : 𝟙_ ⟶ X ⊗ X*`. -/
noncomputable def coevalHom (X : Bimod G H) : unitObj ⟶ tensorObj tr X (dualObj X) where
  mat := rmat (tEq tr X (dualObj X)) (Equiv.refl _) fun p u =>
    star (X.act (uEq.symm u)⁻¹ 1 p.1.2 p.1.1)
  grade_eq i u hiu := by
    obtain ⟨p, rfl⟩ := (tEq tr X (dualObj X)).surjective i
    simp only [rmat_refl_right, ne_eq, star_eq_zero] at hiu
    rw [tensorObj_grade, unitObj_grade]; dsimp only [dualObj]
    rw [X.act_grade _ _ _ _ hiu]; simp [mul_assoc]
  comm h₁ h₂ := by
    ext i u
    obtain ⟨p, rfl⟩ := (tEq tr X (dualObj X)).surjective i
    let h0 := uEq.symm u
    change (rmat (tEq tr X (dualObj X)) (Equiv.refl (Fin (unitObj (G := G) (H := H)).n)) _ * unitObj.act h₁ h₂) _ u =
      ((tensorObj tr X (dualObj X)).act h₁ h₂ * rmat (tEq tr X (dualObj X)) (Equiv.refl (Fin (unitObj (G := G) (H := H)).n)) _) _ u
    rw [tensorObj_act, rmat_mul, rmat_refl_right, Matrix.mul_apply]
    simp only [rmat_refl_right, tensorActRaw]

    have hL : (∑ v, star (X.act (uEq.symm v)⁻¹ 1 p.1.2 p.1.1) * unitObj.act h₁ h₂ v u) =
        star (X.act (h₂ * h0⁻¹ * h₁⁻¹) 1 p.1.2 p.1.1) := by
      rw [Finset.sum_eq_single (uEq (h₁ * h0 * h₂⁻¹))]
      · have : (h₁ * h0 * h₂⁻¹)⁻¹ = h₂ * h0⁻¹ * h₁⁻¹ := by group
        have hu : uEq.symm (uEq (h₁ * h0 * h₂⁻¹)) = h₁ * h0 * h₂⁻¹ := Equiv.symm_apply_apply unitEquiv _
        have ha : (unitObj (G := G) (H := H)).act h₁ h₂ (uEq (h₁ * h0 * h₂⁻¹)) u = 1 := by
          rw [unitObj_act, show u = uEq (G := G) (H := H) h0 from (uEq_apply u).symm, rmat_apply, if_pos rfl]
        rw [hu, ha, mul_one, this]
      · intro v _ hv
        have hne : uEq.symm v ≠ h₁ * h0 * h₂⁻¹ := fun h =>
          hv (by rw [← h]; exact (uEq_apply v).symm)
        have ha : (unitObj (G := G) (H := H)).act h₁ h₂ v u = 0 := by
          obtain ⟨hv', rfl⟩ := uEq.surjective v
          rw [unitObj_act, show u = uEq (G := G) (H := H) h0 from (uEq_apply u).symm, rmat_apply,
            if_neg (by rwa [uEq_symm] at hne)]
        rw [ha, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    let k := (tr.toH (h₁⁻¹.1 * X.grade p.1.1))⁻¹
    let p1 : Fin X.n := p.1.1
    let p2 : Fin X.n := p.1.2
    have hR : (∑ q : TIdx tr X (dualObj X),
        X.act h₁ (tr.toH (h₁.1 * X.grade q.1.1)) p1 q.1.1 *
          star (X.act h₂ (tr.toH (h₁.1 * X.grade q.1.1)) p2 q.1.2) *
          star (X.act h0⁻¹ 1 q.1.2 q.1.1)) =
        ∑ a : Fin X.n, ∑ b : Fin X.n,
          X.act h₁ k p1 a * star (X.act h₂ k p2 b) * star (X.act h0⁻¹ 1 b a) := by
      have hk_of : ∀ a, X.act h₁ (tr.toH (h₁.1 * X.grade a)) p1 a ≠ 0 →
          tr.isRep (X.grade a) → tr.toH (h₁.1 * X.grade a) = k := fun a ha hrep => by
        have hgr := X.act_grade _ _ _ _ ha
        have h1 : tr.toH (h₁⁻¹.1 * X.grade p1) = (tr.toH (h₁.1 * X.grade a))⁻¹ :=
          tr.toH_eq_of_isRep (by
            have heq : h₁⁻¹.1 * X.grade p1 * ((tr.toH (h₁.1 * X.grade a))⁻¹).1⁻¹ =
                X.grade a := by
              rw [hgr, Subgroup.coe_inv, Subgroup.coe_inv]; (try simp only [OneMemClass.coe_one, Subgroup.coe_inv]); group
            rw [heq]; exact hrep)
        exact ((congrArg Inv.inv h1).trans (inv_inv _)).symm
      trans ∑ q : TIdx tr X (dualObj X),
          X.act h₁ k p1 q.1.1 * star (X.act h₂ k p2 q.1.2) * star (X.act h0⁻¹ 1 q.1.2 q.1.1)
      · refine Finset.sum_congr rfl fun q _ => ?_
        by_cases ha : X.act h₁ (tr.toH (h₁.1 * X.grade q.1.1)) p1 q.1.1 = 0
        · by_cases ha' : X.act h₁ k p1 q.1.1 = 0
          · rw [ha, ha', zero_mul, zero_mul, zero_mul, zero_mul]
          · have hgr := X.act_grade _ _ _ _ ha'
            have hkeq : tr.toH (h₁.1 * X.grade q.1.1) = k := tr.toH_eq_of_isRep (by
              have heq : h₁.1 * X.grade q.1.1 * k.1⁻¹ = X.grade p1 := hgr.symm
              rw [heq]; exact p.2)
            rw [hkeq] at ha; exact absurd ha ha'
        · rw [hk_of q.1.1 ha q.2]
      · exact sum_tidx tr (X := X) (Y := dualObj X)
          (fun ab => X.act h₁ k p1 ab.1 * star (X.act h₂ k p2 ab.2) * star (X.act h0⁻¹ 1 ab.2 ab.1))
          fun a b hnr => by
            by_cases ha : X.act h₁ k p1 a = 0
            · rw [ha, zero_mul, zero_mul]
            · have hgr := X.act_grade _ _ _ _ ha
              have heq : X.grade a =
                  h₁⁻¹.1 * X.grade p1 * (tr.toH (h₁⁻¹.1 * X.grade p1)).1⁻¹ := by
                have hkcoe : (tr.toH (h₁⁻¹.1 * X.grade p1)).1⁻¹ = k.1 := rfl
                rw [hkcoe, hgr, Subgroup.coe_inv]; (try simp only [OneMemClass.coe_one, Subgroup.coe_inv]); group
              exact absurd (heq ▸ tr.isRep_mul_inv _) hnr
    have hcalc : (∑ a : Fin X.n, ∑ b : Fin X.n,
        X.act h₁ k p1 a * star (X.act h₂ k p2 b) * star (X.act h0⁻¹ 1 b a)) =
        star (X.act (h₂ * h0⁻¹ * h₁⁻¹) 1 p2 p1) := by
      have hmul : X.act (h₂ * h0⁻¹) k = X.act h₂ k * X.act h0⁻¹ 1 := by
        rw [← X.act_mul, mul_one]
      have h1 : (∑ a : Fin X.n, ∑ b : Fin X.n,
          X.act h₁ k p1 a * star (X.act h₂ k p2 b) * star (X.act h0⁻¹ 1 b a)) =
          (X.act h₁ k * (X.act (h₂ * h0⁻¹) k)ᴴ) p1 p2 := by
        rw [hmul, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Matrix.conjTranspose_apply, Matrix.mul_apply, star_sum, star_mul',
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      have h2 : (X.act h₁ k * (X.act (h₂ * h0⁻¹) k)ᴴ) p1 p2 =
          X.act (h₁ * (h₂ * h0⁻¹)⁻¹) 1 p1 p2 := by
        rw [X.act_conj, ← X.act_mul, mul_inv_cancel]
      have h3 : star (X.act (h₂ * h0⁻¹ * h₁⁻¹) 1 p2 p1) =
          X.act (h₁ * (h₂ * h0⁻¹)⁻¹) 1 p1 p2 := by
        change (X.act (h₂ * h0⁻¹ * h₁⁻¹) 1)ᴴ p1 p2 = _
        rw [X.act_conj, inv_one]
        have hgp : (h₂ * h0⁻¹ * h₁⁻¹)⁻¹ = h₁ * (h₂ * h0⁻¹)⁻¹ := by group
        rw [hgp]
      exact h1.trans (h2.trans h3.symm)
    exact hL.trans (hR.trans hcalc).symm

/-- Standard unitary evaluation `R̄_X† : X* ⊗ X ⟶ 𝟙_`. -/
noncomputable def rbarHom (X : Bimod G H) : unitObj ⟶ tensorObj tr (dualObj X) X :=
  cast (by rw [dualObj_dualObj]) (coevalHom tr (dualObj X))

lemma rbarHom_mat (X : Bimod G H) (p : TIdx tr (dualObj X) X) (u : Fin (unitObj (G := G) (H := H)).n) :
    (rbarHom tr X).mat (tEq tr (dualObj X) X p) u =
      X.act 1 (uEq.symm u)⁻¹ p.1.2 p.1.1 := by
  have hcast : ∀ (Y : Bimod G H) (hY : dualObj (dualObj X) = Y)
      (f : unitObj ⟶ tensorObj tr (dualObj X) Y),
      HEq f (coevalHom tr (dualObj X)) →
      ∀ (q : TIdx tr (dualObj X) Y),
        f.mat (tEq tr (dualObj X) Y q) u =
          star ((dualObj X).act (uEq.symm u)⁻¹ 1
            (Fin.cast (by rw [← hY]; rfl) q.1.2) q.1.1) := by
    rintro _ rfl _ rfl q; dsimp only [coevalHom]; rw [rmat_refl_right]; rfl
  simpa [dualObj] using hcast X (dualObj_dualObj X) (rbarHom tr X) (cast_heq _ _) p

/-- The standard conjugate equation for `X` and `dualObj X`. -/
lemma conjugate_eq (X : Bimod G H) :
    tensorHom tr (coevalHom tr X) (𝟙 X) ≫ assocHom tr X (dualObj X) X ≫
        tensorHom tr (𝟙 X) (dagger (rbarHom tr X)) =
      leftUnitorHom tr X ≫ dagger (rightUnitorHom tr X) := by
  apply Hom.ext; ext i j
  obtain ⟨p, rfl⟩ := (tEq tr X unitObj).surjective i
  obtain ⟨q, rfl⟩ := (tEq tr unitObj X).surjective j
  have hq1 : uEq.symm q.1.1 = 1 :=
    tr.eq_one_of_isRep_mul tr.one_mem (by rw [one_mul]; exact q.2)
  have hRHS : (leftUnitorHom tr X ≫ dagger (rightUnitorHom tr X)).mat
      (tEq tr X unitObj p) (tEq tr unitObj X q) =
      star (X.act 1 (uEq.symm p.1.2)⁻¹ q.1.2 p.1.1) := by
    simp only [comp_mat, dagger_mat, rightUnitorHom, leftUnitorHom]
    rw [rmat_conj, rmat_mul, rmat_apply]
    simp only [hq1, true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hRHS]
  have hR : star (X.act 1 (uEq.symm p.1.2)⁻¹ q.1.2 p.1.1) =
      X.act 1 (uEq.symm p.1.2) p.1.1 q.1.2 := by
    rw [← Matrix.conjTranspose_apply, X.act_conj]; simp
  rw [hR]
  simp only [comp_mat, tensorHom, assocHom, coevalHom, dagger_mat, id_mat]
  rw [Matrix.mul_assoc, rmat_mul, rmat_mul, rmat_apply]
  dsimp only [assocEntry, rmat]; simp only [Equiv.symm_apply_apply, Equiv.refl_symm, Equiv.refl_apply]
  rw [sum_tidx_dite tr]; dsimp only; (conv_lhs => arg 2; ext a; arg 2; ext v; simp only [Matrix.one_apply, ite_clean, dite_eq_ite]; tactic => exact ite_zero_eq (fun hnr => by classical
    by_cases ha : p.1.1 = a
    · exact absurd (ha ▸ p.2) hnr
    · first | simp only [icn ha, zero_mul, mul_zero, star_zero] | simp only [icn hcond, zero_mul, mul_zero, star_zero] | simp only [icn hab, zero_mul, mul_zero, star_zero]))
  rw [Finset.sum_eq_single p.1.1 (fun a _ ha => by simp only [icn ha, icn (Ne.symm ha), zero_mul, mul_zero, Finset.sum_const_zero])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [icp rfl, if_true, one_mul, mul_one]
  let h0 := uEq.symm p.1.2
  have hinner : ∀ v : Fin (tensorObj tr (dualObj X) X).n,
      let s := (tEq tr (dualObj X) X).symm v
      (∑ r : TIdx tr (tensorObj tr X (dualObj X)) X,
        (if p.1.1 = ((tEq tr X (dualObj X)).symm r.1.1).1.1 then (1 : ℂ) else 0) *
          (dualObj X).act 1 (tr.toH ((dualObj X).grade ((tEq tr X (dualObj X)).symm r.1.1).1.2))
            s.1.1 ((tEq tr X (dualObj X)).symm r.1.1).1.2 *
          X.act (tr.toH ((dualObj X).grade ((tEq tr X (dualObj X)).symm r.1.1).1.2)) 1
            s.1.2 r.1.2 *
        (star (X.act 1 1 ((tEq tr X (dualObj X)).symm r.1.1).1.2
            ((tEq tr X (dualObj X)).symm r.1.1).1.1) *
          (1 : Matrix (Fin X.n) (Fin X.n) ℂ) r.1.2 q.1.2)) =
      let k := tr.toH (X.grade p.1.1)⁻¹
      star (X.act k 1 s.1.1 p.1.1) * X.act k 1 s.1.2 q.1.2 := by
    intro v s
    rw [sum_tidx_dite tr]; dsimp only; (conv_lhs => arg 2; ext u; arg 2; ext c; simp only [Matrix.one_apply, ite_clean, dite_eq_ite]; tactic => exact ite_zero_eq (fun hnr => by classical
      obtain ⟨ab, rfl⟩ := (tEq tr X (dualObj X)).surjective u
      simp only [Equiv.symm_apply_apply, X.act_one, Matrix.one_apply]
      by_cases hab : ab.1.2 = ab.1.1
      · exact absurd (by rw [tensorObj_grade]; change tr.isRep (X.grade ab.1.1 * (X.grade ab.1.2)⁻¹); rw [hab, mul_inv_cancel]; exact tr.one_mem) hnr
      · let b0 : Fin X.n := ab.1.2
        have h0 : star ((1 : Matrix (Fin X.n) (Fin X.n) ℂ) b0 ab.1.1) = 0 := by
          rw [Matrix.one_apply, if_neg (show b0 ≠ ab.1.1 from hab), star_zero]
        exact mul_eq_zero_of_right _ (mul_eq_zero_of_left h0 _)))
    rw [Fintype.sum_equiv (tEq tr X (dualObj X)).symm _ (fun ab =>
      (if p.1.1 = ab.1.1 then (1 : ℂ) else 0) *
        star (X.act (tr.toH (X.grade ab.1.2)⁻¹) 1 s.1.1 ab.1.2) *
        X.act (tr.toH (X.grade ab.1.2)⁻¹) 1 s.1.2 q.1.2 *
        star (if ab.1.2.1 = ab.1.1.1 then (1 : ℂ) else 0)) (fun u => by
          rw [Finset.sum_eq_single q.1.2 (fun c _ hc => by simp [Matrix.one_apply, hc])
            (fun h => absurd (Finset.mem_univ _) h)]
          obtain ⟨ab, rfl⟩ := (tEq tr X (dualObj X)).surjective u
          simp only [Equiv.symm_apply_apply]
          have hst : star ((1 : Matrix (Fin X.n) (Fin X.n) ℂ) ab.1.2 ab.1.1) =
              star (if ab.1.2.1 = ab.1.1.1 then (1 : ℂ) else 0) := by
            let b0 : Fin X.n := ab.1.2
            change star ((1 : Matrix (Fin X.n) (Fin X.n) ℂ) b0 ab.1.1) =
              star (if b0.1 = ab.1.1.1 then (1 : ℂ) else 0)
            rw [Matrix.one_apply]
            by_cases h1 : b0.1 = ab.1.1.1
            · rw [if_pos h1, if_pos (Fin.ext h1)]
            · rw [if_neg h1, if_neg (fun h => h1 (congrArg Fin.val h))]
          rw [X.act_one, hst]
          simp [dualObj, Matrix.one_apply, s, ite_clean])]
    rw [sum_tidx_dite tr]; dsimp only; (conv_lhs => arg 2; ext a; arg 2; ext b; simp only [Matrix.one_apply, ite_clean, dite_eq_ite]; tactic => exact ite_zero_eq (fun hnr => by classical
      by_cases ha : p.1.1 = a
      · exact absurd (ha ▸ p.2) hnr
      · rw [icn ha, zero_mul, zero_mul, zero_mul]))
    rw [Finset.sum_eq_single p.1.1 (fun a _ ha => by simp only [icn ha, icn (Ne.symm ha), zero_mul, mul_zero, Finset.sum_const_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
    refine (Finset.sum_eq_single (p.1.1 : Fin (dualObj X).n)
      (fun b _ hb => by
        have hbv : b.1 ≠ p.1.1.1 := fun h => hb (Fin.ext h)
        simp only [if_neg hbv, icn hbv, star_zero, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)).trans ?_
    have hpv : (p.1.1 : Fin (dualObj X).n).1 = p.1.1.1 := rfl
    simp only [hpv, if_true, icp rfl, star_one, mul_one, one_mul]
  (conv_lhs => arg 2; ext v; arg 2; tactic => refine (Finset.sum_congr rfl fun r _ => ?_).trans (hinner v); simp [hq1, inv_one, Matrix.one_apply, ite_clean, rmat_raw])
  let k := tr.toH (X.grade p.1.1)⁻¹
  rw [Fintype.sum_equiv (tEq tr (dualObj X) X).symm _ (fun s =>
    star (X.act 1 h0⁻¹ s.1.2 s.1.1) * (star (X.act k 1 s.1.1 p.1.1) * X.act k 1 s.1.2 q.1.2))
    (fun v => by
      obtain ⟨s, rfl⟩ := (tEq tr (dualObj X) X).surjective v
      simp [Matrix.conjTranspose_apply, rbarHom_mat, h0, k, ite_clean])]
  rw [sum_tidx_dite tr]; dsimp only; (conv_lhs => arg 2; ext b; arg 2; ext c; simp only [Matrix.one_apply, ite_clean, dite_eq_ite]; tactic => exact ite_zero_eq (fun hnr => by classical
    by_cases hb : X.act k 1 b p.1.1 = 0
    · simp [hb]
    · have hgr : (X.grade b)⁻¹ = (X.grade p.1.1)⁻¹ * k.1⁻¹ := by
        rw [X.act_grade _ _ _ _ hb]; (try simp only [OneMemClass.coe_one, Subgroup.coe_inv]); group
      have hdg : (dualObj X).grade b = (X.grade b)⁻¹ := rfl
      exact absurd (by rw [hdg, hgr]; exact tr.isRep_mul_inv _) hnr))
  calc ∑ b, ∑ c, star (X.act 1 h0⁻¹ c b) *
        (star (X.act k 1 b p.1.1) * X.act k 1 c q.1.2)
      = ∑ b, star (X.act k 1 b p.1.1) *
          (∑ c, (X.act 1 h0⁻¹)ᴴ b c * X.act k 1 c q.1.2) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by simp only [Matrix.conjTranspose_apply]; ring
    _ = ((X.act k 1)ᴴ * (X.act 1 h0 * X.act k 1)) p.1.1 q.1.2 := by
        have hc : ∀ b, (∑ c, (X.act 1 h0⁻¹)ᴴ b c * X.act k 1 c q.1.2) = (X.act 1 h0 * X.act k 1) b q.1.2 := fun b => by
          rw [X.act_conj, inv_inv, inv_one, Matrix.mul_apply]
        simp_rw [hc]; rw [Matrix.mul_apply]; rfl
    _ = X.act 1 h0 p.1.1 q.1.2 := by
        rw [X.act_conj, ← X.act_mul, ← X.act_mul]; simp

lemma conjugate_eq_dual (X : Bimod G H) :
    tensorHom tr (rbarHom tr X) (𝟙 (dualObj X)) ≫ assocHom tr (dualObj X) X (dualObj X) ≫
        tensorHom tr (𝟙 (dualObj X)) (dagger (coevalHom tr X)) =
      leftUnitorHom tr (dualObj X) ≫ dagger (rightUnitorHom tr (dualObj X)) := by
  have hgen : ∀ (Y : Bimod G H) (hY : dualObj (dualObj X) = Y)
      (rb : unitObj ⟶ tensorObj tr (dualObj X) Y)
      (cb : unitObj ⟶ tensorObj tr Y (dualObj X)),
      rb = hY ▸ coevalHom tr (dualObj X) →
      cb = hY ▸ rbarHom tr (dualObj X) →
      tensorHom tr rb (𝟙 (dualObj X)) ≫ assocHom tr (dualObj X) Y (dualObj X) ≫
          tensorHom tr (𝟙 (dualObj X)) (dagger cb) =
        leftUnitorHom tr (dualObj X) ≫ dagger (rightUnitorHom tr (dualObj X)) := by
    rintro _ rfl _ _ rfl rfl
    exact conjugate_eq tr (dualObj X)
  have hgen' : ∀ (Y : Bimod G H) (hY : dualObj (dualObj X) = Y)
      (rb : unitObj ⟶ tensorObj tr (dualObj X) Y)
      (cb : unitObj ⟶ tensorObj tr Y (dualObj X)),
      HEq rb (coevalHom tr (dualObj X)) →
      (∀ (q : TIdx tr Y (dualObj X)) (u : Fin (unitObj (G := G) (H := H)).n),
        cb.mat (tEq tr Y (dualObj X) q) u =
          (dualObj X).act 1 (uEq.symm u)⁻¹ q.1.2
            (Fin.cast (by rw [← hY]; rfl) q.1.1)) →
      tensorHom tr rb (𝟙 (dualObj X)) ≫ assocHom tr (dualObj X) Y (dualObj X) ≫
          tensorHom tr (𝟙 (dualObj X)) (dagger cb) =
        leftUnitorHom tr (dualObj X) ≫ dagger (rightUnitorHom tr (dualObj X)) := by
    rintro _ rfl rb cb hrb hcb
    cases eq_of_heq hrb
    have hcb' : cb = rbarHom tr (dualObj X) := Hom.ext <| by
      ext i u; obtain ⟨q, rfl⟩ := (tEq tr _ _).surjective i
      exact (hcb q u).trans (rbarHom_mat tr (dualObj X) q u).symm
    rw [hcb']; exact conjugate_eq tr (dualObj X)
  clear hgen
  exact hgen' X (dualObj_dualObj X) (rbarHom tr X) (coevalHom tr X) (cast_heq _ _)
    fun q u => by simp only [coevalHom, rmat_refl_right]; rfl

lemma mkUnitaries (X : Bimod G H) :
    letI := mkMonoidalCategory tr
    ∃ (Y : Bimod G H) (r : 𝟙_ (Bimod G H) ⟶ X ⊗ Y) (rbar : 𝟙_ (Bimod G H) ⟶ Y ⊗ X),
      r ▷ X ≫ (α_ X Y X).hom ≫ X ◁ dagger rbar = (λ_ X).hom ≫ (ρ_ X).inv ∧
      rbar ▷ Y ≫ (α_ Y X Y).hom ≫ Y ◁ dagger r = (λ_ Y).hom ≫ (ρ_ Y).inv :=
  letI := mkMonoidalCategory tr
  ⟨dualObj X, coevalHom tr X, rbarHom tr X, conjugate_eq tr X, conjugate_eq_dual tr X⟩

noncomputable def mkExactPairing (X : Bimod G H) :
    letI := mkMonoidalCategory tr
    ExactPairing X (dualObj X) := by
  letI := mkMonoidalCategory tr
  refine
    { coevaluation' := coevalHom tr X
      evaluation' := dagger (rbarHom tr X)
      evaluation_coevaluation' := conjugate_eq tr X
      coevaluation_evaluation' := ?_ }
  have hd := congrArg dagger (conjugate_eq_dual tr X)
  have hdag_comp : ∀ {A B C : Bimod G H} (f : A ⟶ B) (g : B ⟶ C),
      dagger (f ≫ g) = dagger g ≫ dagger f := fun _ _ => Hom.ext (Matrix.conjTranspose_mul _ _)
  have hdag_dag : ∀ {A B : Bimod G H} (f : A ⟶ B), dagger (dagger f) = f :=
    fun _ => Hom.ext (Matrix.conjTranspose_conjTranspose _)
  have hdag_id : ∀ A : Bimod G H, dagger (𝟙 A) = 𝟙 A :=
    fun _ => Hom.ext Matrix.conjTranspose_one
  change tensorHom tr (𝟙 (dualObj X)) (coevalHom tr X) ≫ dagger (assocHom tr (dualObj X) X _) ≫
      tensorHom tr (dagger (rbarHom tr X)) (𝟙 (dualObj X)) =
    rightUnitorHom tr (dualObj X) ≫ dagger (leftUnitorHom tr (dualObj X))
  simpa only [hdag_comp, dagger_tensorHom, hdag_dag, hdag_id, Category.assoc] using hd

noncomputable def mkRigidCategory :
    letI := mkMonoidalCategory tr
    RigidCategory (Bimod G H) := by
  letI := mkMonoidalCategory tr
  exact
    { rightDual := fun X => { rightDual := dualObj X, exact := mkExactPairing tr X }
      leftDual := fun X =>
        { leftDual := dualObj X
          exact := by
            have h : ∀ (Y : Bimod G H), dualObj (dualObj X) = Y → ExactPairing (dualObj X) Y := by
              rintro _ rfl; exact mkExactPairing tr (dualObj X)
            exact h X (dualObj_dualObj X) } }

end Monoidal
end Bimod
end GeneralBimod

/-! ## Section 4: The rank-`18` unitary fusion category `Bimod A₅ C₂` and its fusion matrix -/

abbrev A5 : Type := ↥(alternatingGroup (Fin 5))

def tauPerm : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 2 3

lemma tauPerm_mem : tauPerm ∈ alternatingGroup (Fin 5) :=
  Equiv.Perm.mem_alternatingGroup.mpr (by decide)

def tau : A5 := ⟨tauPerm, tauPerm_mem⟩

lemma tau_mul_tau : tau * tau = 1 := by decide
lemma tau_inv : tau⁻¹ = tau := by decide
lemma tau_ne_one : tau ≠ 1 := by decide

/-- Order-`2` subgroup `H = {1, (0 1)(2 3)} ≤ A₅`. -/
def H2 : Subgroup A5 where
  carrier := { g | g = 1 ∨ g = tau }
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp [tau_mul_tau]
  inv_mem' := by
    rintro _ (rfl | rfl) <;> simp [tau_inv]

instance instDecidablePredH2 : DecidablePred (· ∈ H2) := fun g =>
  inferInstanceAs (Decidable (g = 1 ∨ g = tau))

instance instFintypeH2 : Fintype H2 := Subtype.fintype (· ∈ H2)

lemma h2_cases (h : H2) : h = 1 ∨ h = ⟨tau, Or.inr rfl⟩ := by
  rcases h.2 with h1 | ht
  · exact Or.inl (Subtype.ext h1)
  · exact Or.inr (Subtype.ext ht)

/-- Lexicographic comparison `g < g * tau` gives a left-coset transversal of `A₅ / H₂`. -/
def permCode (p : Equiv.Perm (Fin 5)) : ℕ :=
  (p 0).1 * 625 + (p 1).1 * 125 + (p 2).1 * 25 + (p 3).1 * 5 + (p 4).1

lemma permCode_injective : Function.Injective permCode := by
  intro p q h
  ext i
  have h0 : (p 0).1 < 5 ∧ (q 0).1 < 5 := ⟨(p 0).2, (q 0).2⟩
  have h1 : (p 1).1 < 5 ∧ (q 1).1 < 5 := ⟨(p 1).2, (q 1).2⟩
  have h2 : (p 2).1 < 5 ∧ (q 2).1 < 5 := ⟨(p 2).2, (q 2).2⟩
  have h3 : (p 3).1 < 5 ∧ (q 3).1 < 5 := ⟨(p 3).2, (q 3).2⟩
  have h4 : (p 4).1 < 5 ∧ (q 4).1 < 5 := ⟨(p 4).2, (q 4).2⟩
  dsimp only [permCode] at h
  fin_cases i <;> simp <;> omega

def isRepA5 (g : A5) : Prop := permCode g.1 < permCode (g * tau).1

instance instDecidableIsRepA5 : DecidablePred isRepA5 := fun g =>
  inferInstanceAs (Decidable (permCode g.1 < permCode (g * tau).1))

def trA5 : Bimod.Transversal A5 H2 where
  isRep := isRepA5
  one_mem := by decide
  existsUnique g := by
    have hne : permCode g.1 ≠ permCode (g * tau).1 := fun h =>
      tau_ne_one (mul_left_cancel (a := g) (by
        simpa using (Subtype.ext (permCode_injective h)).symm))
    let ht : H2 := ⟨tau, Or.inr rfl⟩
    have hgt : g * tau * tau = g := by rw [mul_assoc, tau_mul_tau, mul_one]
    rcases lt_or_gt_of_ne hne with hlt | hgt'
    · refine ⟨1, by simpa [isRepA5] using hlt, fun h hh => ?_⟩
      rcases h2_cases h with rfl | rfl
      · rfl
      · exfalso
        have : permCode (g * tau).1 < permCode g.1 := by
          simpa [ht, isRepA5, tau_inv, hgt] using hh
        omega
    · refine ⟨ht, by simpa [ht, isRepA5, tau_inv, hgt] using hgt', fun h hh => ?_⟩
      rcases h2_cases h with rfl | rfl
      · exfalso
        have : permCode g.1 < permCode (g * tau).1 := by simpa [isRepA5] using hh
        omega
      · rfl

abbrev CatA5 : Type := Bimod A5 H2

noncomputable instance instMonoidalCatA5 : MonoidalCategory CatA5 :=
  Bimod.mkMonoidalCategory trA5

instance instMonoidalPreadditiveCatA5 : MonoidalPreadditive CatA5 :=
  Bimod.mkMonoidalPreadditive trA5

instance instMonoidalLinearCatA5 : MonoidalLinear ℂ CatA5 :=
  Bimod.mkMonoidalLinear trA5

noncomputable instance instRigidCatA5 : RigidCategory CatA5 :=
  Bimod.mkRigidCategory trA5

/-- Double-coset representative permutation for each of the `18` simple objects of `CatA5`. -/
def sPerm : Fin 18 → Equiv.Perm (Fin 5)
  | 0 => 1
  | 1 => 1
  | 2 => Equiv.swap 3 4 * Equiv.swap 2 4
  | 3 => Equiv.swap 3 4 * Equiv.swap 1 2
  | 4 => Equiv.swap 2 3 * Equiv.swap 1 3
  | 5 => Equiv.swap 2 4 * Equiv.swap 1 4
  | 6 => Equiv.swap 2 3 * Equiv.swap 1 2
  | 7 => Equiv.swap 3 4 * Equiv.swap 1 4
  | 8 => Equiv.swap 2 4 * Equiv.swap 1 3
  | 9 => Equiv.swap 2 4 * Equiv.swap 1 2
  | 10 => Equiv.swap 3 4 * Equiv.swap 1 3
  | 11 => Equiv.swap 2 3 * Equiv.swap 1 4
  | 12 => Equiv.swap 1 3 * Equiv.swap 0 2
  | 13 => Equiv.swap 1 3 * Equiv.swap 0 2
  | 14 => Equiv.swap 3 4 * Equiv.swap 2 4 * Equiv.swap 1 2 * Equiv.swap 0 4
  | 15 => Equiv.swap 1 4 * Equiv.swap 0 2
  | 16 => Equiv.swap 3 4 * Equiv.swap 2 3 * Equiv.swap 1 2 * Equiv.swap 0 3
  | 17 => Equiv.swap 3 4 * Equiv.swap 2 4 * Equiv.swap 1 3 * Equiv.swap 0 4
  | ⟨_ + 18, h⟩ => absurd h (by omega)

lemma sPerm_mem (i : Fin 18) : sPerm i ∈ alternatingGroup (Fin 5) :=
  Equiv.Perm.mem_alternatingGroup.mpr (by revert i; decide)

def sRep (i : Fin 18) : A5 := ⟨sPerm i, sPerm_mem i⟩

def sSmall : Fin 18 → Bool
  | 0 | 1 | 12 | 13 => true
  | _ => false

def sNeg : Fin 18 → Bool
  | 1 | 13 => true
  | _ => false

lemma sSmall_comm : ∀ i : Fin 18, sSmall i = true → tau * sRep i = sRep i * tau := by decide

lemma sLarge_distinct : ∀ i : Fin 18, sSmall i = false →
    let g := sRep i
    g ≠ tau * g ∧ g ≠ g * tau ∧ g ≠ tau * g * tau ∧
    tau * g ≠ g * tau ∧ tau * g ≠ tau * g * tau ∧ g * tau ≠ tau * g * tau := by decide

/-- Size-`2` simple bimodule on a centralizing coset `{g, tau * g}` with sign `neg`. -/
def mkSmall (g : A5) (hcomm : tau * g = g * tau) (neg : Bool) : CatA5 :=
  let sgn : H2 → ℂ := fun h => if neg && decide (h ≠ 1) then -1 else 1
  let flip : H2 → H2 → Fin 2 → Fin 2 := fun h₁ h₂ a =>
    if xor (decide (h₁ ≠ 1)) (decide (h₂ ≠ 1)) then 1 - a else a
  { n := 2
    grade := fun a => if a = 0 then g else tau * g
    act := fun h₁ h₂ a b => if a = flip h₁ h₂ b then sgn h₂ else 0
    act_one := by ext a b; fin_cases a <;> fin_cases b <;> simp [flip, sgn, Matrix.one_apply]
    act_mul := fun h₁ k₁ h₂ k₂ => by
      have ht : (⟨tau, Or.inr rfl⟩ : H2) ≠ 1 := fun h => tau_ne_one (congrArg Subtype.val h)
      have htm : (⟨tau, Or.inr rfl⟩ : H2) * ⟨tau, Or.inr rfl⟩ = 1 := Subtype.ext tau_mul_tau
      have hsgn : sgn (h₂ * k₂) = sgn h₂ * sgn k₂ := by
        rcases h2_cases h₂ with rfl | rfl <;> rcases h2_cases k₂ with rfl | rfl <;>
          cases neg <;> simp [sgn, ht, htm]
      have hfl : ∀ b, flip (h₁ * k₁) (h₂ * k₂) b = flip h₁ h₂ (flip k₁ k₂ b) := by
        rcases h2_cases h₁ with rfl | rfl <;> rcases h2_cases k₁ with rfl | rfl <;>
          rcases h2_cases h₂ with rfl | rfl <;> rcases h2_cases k₂ with rfl | rfl <;>
          intro b <;> fin_cases b <;> simp [flip, ht, htm]
      ext (a : Fin 2) (b : Fin 2); change _ = ∑ c : Fin 2, (if a = flip h₁ h₂ c then sgn h₂ else 0) * (if c = flip k₁ k₂ b then sgn k₂ else 0); simp [hsgn, hfl]
    act_conj := fun h₁ h₂ => by
      have ht : (⟨tau, Or.inr rfl⟩ : H2) ≠ 1 := fun h => tau_ne_one (congrArg Subtype.val h)
      have hti : (⟨tau, Or.inr rfl⟩ : H2)⁻¹ = ⟨tau, Or.inr rfl⟩ := Subtype.ext tau_inv
      ext a b; change star (if b = flip h₁ h₂ a then sgn h₂ else 0) = _
      have hs : star (sgn h₂) = sgn h₂⁻¹ := by
        rcases h2_cases h₂ with rfl | rfl <;> cases neg <;> simp [sgn, ht, hti]
      have hf : (b = flip h₁ h₂ a) ↔ (a = flip h₁⁻¹ h₂⁻¹ b) := by
        rcases h2_cases h₁ with rfl | rfl <;> rcases h2_cases h₂ with rfl | rfl <;>
          fin_cases a <;> fin_cases b <;> simp [flip, ht, hti]
      by_cases h : b = flip h₁ h₂ a
      · rw [if_pos h, if_pos (hf.mp h), hs]
      · rw [if_neg h, if_neg (mt hf.mpr h), star_zero]
    act_grade := fun h₁ h₂ a b hab => by
      have ht : (⟨tau, Or.inr rfl⟩ : H2) ≠ 1 := fun h => tau_ne_one (congrArg Subtype.val h)
      have ha : a = flip h₁ h₂ b := by by_contra h; exact hab (if_neg h)
      subst ha
      have hg1 : g * tau = tau * g := hcomm.symm
      have hg2 : tau * (tau * g) = g := by rw [← mul_assoc, tau_mul_tau, one_mul]
      rcases h2_cases h₁ with rfl | rfl <;> rcases h2_cases h₂ with rfl | rfl <;>
        fin_cases b <;> simp [flip, ht, tau_inv, hg1, hg2, mul_assoc] }

/-- Size-`4` simple bimodule on a free double coset `{g, tau * g, g * tau, tau * g * tau}`. -/
def mkLarge (g : A5) : CatA5 :=
  let gr : Fin 4 → A5 := ![g, tau * g, g * tau, tau * g * tau]
  let flL : Fin 4 → Fin 4 := ![1, 0, 3, 2]
  let flR : Fin 4 → Fin 4 := ![2, 3, 0, 1]
  let actIdx : H2 → H2 → Fin 4 → Fin 4 := fun h₁ h₂ b =>
    (if h₁ ≠ 1 then flL else id) ((if h₂ ≠ 1 then flR else id) b)
  { n := 4
    grade := gr
    act := fun h₁ h₂ a b => if a = actIdx h₁ h₂ b then 1 else 0
    act_one := by ext a b; fin_cases a <;> fin_cases b <;> simp [actIdx, Matrix.one_apply]
    act_mul := fun h₁ k₁ h₂ k₂ => by
      have ht : (⟨tau, Or.inr rfl⟩ : H2) ≠ 1 := fun h => tau_ne_one (congrArg Subtype.val h)
      have htm : (⟨tau, Or.inr rfl⟩ : H2) * ⟨tau, Or.inr rfl⟩ = 1 := Subtype.ext tau_mul_tau
      have hL : ∀ c, flL (flL c) = c := fun c => by fin_cases c <;> rfl
      have hR : ∀ c, flR (flR c) = c := fun c => by fin_cases c <;> rfl
      have hLR : ∀ c, flR (flL c) = flL (flR c) := fun c => by fin_cases c <;> rfl
      have hfl : ∀ b, actIdx (h₁ * k₁) (h₂ * k₂) b = actIdx h₁ h₂ (actIdx k₁ k₂ b) := by
        rcases h2_cases h₁ with rfl | rfl <;> rcases h2_cases k₁ with rfl | rfl <;>
          rcases h2_cases h₂ with rfl | rfl <;> rcases h2_cases k₂ with rfl | rfl <;>
          intro b <;> simp [actIdx, ht, htm, hL, hR, hLR]
      ext (a : Fin 4) (b : Fin 4); change _ = ∑ c : Fin 4, (if a = actIdx h₁ h₂ c then (1 : ℂ) else 0) * (if c = actIdx k₁ k₂ b then 1 else 0); simp [hfl]
    act_conj := fun h₁ h₂ => by
      have ht : (⟨tau, Or.inr rfl⟩ : H2) ≠ 1 := fun h => tau_ne_one (congrArg Subtype.val h)
      have hti : (⟨tau, Or.inr rfl⟩ : H2)⁻¹ = ⟨tau, Or.inr rfl⟩ := Subtype.ext tau_inv
      have hL : ∀ c, flL (flL c) = c := fun c => by fin_cases c <;> rfl
      have hR : ∀ c, flR (flR c) = c := fun c => by fin_cases c <;> rfl
      have hLR : ∀ c, flR (flL c) = flL (flR c) := fun c => by fin_cases c <;> rfl
      have hinv : ∀ u v : H2, ∀ c, actIdx u⁻¹ v⁻¹ (actIdx u v c) = c := by
        intro u v; rcases h2_cases u with rfl | rfl <;> rcases h2_cases v with rfl | rfl <;>
          intro c <;> simp [actIdx, ht, hti, hL, hR, hLR]
      ext a b; change star (if b = actIdx h₁ h₂ a then (1 : ℂ) else 0) = _
      have hf : (b = actIdx h₁ h₂ a) ↔ (a = actIdx h₁⁻¹ h₂⁻¹ b) :=
        ⟨fun h => by rw [h, hinv], fun h => by rw [h]; have h0 := hinv h₁⁻¹ h₂⁻¹ b; simp only [inv_inv] at h0; exact h0.symm⟩
      simp [apply_ite star, hf]
    act_grade := fun h₁ h₂ a b hab => by
      have ht : (⟨tau, Or.inr rfl⟩ : H2) ≠ 1 := fun h => tau_ne_one (congrArg Subtype.val h)
      have ha : a = actIdx h₁ h₂ b := by by_contra h; exact hab (if_neg h)
      subst ha
      have htl : ∀ x : A5, tau * (tau * x) = x := fun x => by rw [← mul_assoc, tau_mul_tau, one_mul]
      have htr : ∀ x : A5, x * tau * tau = x := fun x => by rw [mul_assoc, tau_mul_tau, mul_one]
      rcases h2_cases h₁ with rfl | rfl <;> rcases h2_cases h₂ with rfl | rfl <;>
        fin_cases b <;> simp [actIdx, flL, flR, gr, ht, tau_inv, htl, htr, mul_assoc] }

/-- The `18` simple objects of `CatA5`. -/
def simpleObj (i : Fin 18) : CatA5 :=
  if h : sSmall i = true then mkSmall (sRep i) (sSmall_comm i h) (sNeg i)
  else mkLarge (sRep i)

lemma simpleObj_grade_inj (i : Fin 18) : Function.Injective (simpleObj i).grade := by
  intro a b hab; revert a b hab; unfold simpleObj
  by_cases hs : sSmall i = true
  · rw [dif_pos hs]; intro (a : Fin 2) (b : Fin 2) hab
    have hne : sRep i ≠ tau * sRep i := fun h =>
      tau_ne_one (mul_right_cancel (b := sRep i) (by simpa using h.symm))
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; simp [mkSmall, hne, hne.symm] at hab)
  · rw [dif_neg hs]; intro (a : Fin 4) (b : Fin 4) hab
    have hd := sLarge_distinct i (Bool.eq_false_iff.mpr hs)
    fin_cases a <;> fin_cases b <;> first | rfl |
      (exfalso; dsimp [mkLarge] at hab; tauto)

lemma sRep_disjoint : ∀ i j : Fin 18, i ≠ j →
    (sRep i = sRep j → sSmall i = true ∧ sSmall j = true ∧ sNeg i ≠ sNeg j) ∧
    (sRep i ≠ sRep j →
      sRep i ≠ tau * sRep j ∧ sRep i ≠ sRep j * tau ∧ sRep i ≠ tau * sRep j * tau) := by decide

/-- Schur's lemma on the `18` simple objects: distinct indices have zero Hom-space. -/
lemma hom_simple_eq_zero {i j : Fin 18} (hij : i ≠ j) (f : simpleObj i ⟶ simpleObj j) :
    f = 0 := by
  let ht : H2 := ⟨tau, Or.inr rfl⟩
  have ht_ne : ht ≠ 1 := Subtype.coe_ne_coe.mp tau_ne_one
  by_cases hrep : sRep i = sRep j
  · obtain ⟨hsi, hsj, hneg⟩ := (sRep_disjoint i j hij).1 hrep
    apply Bimod.Hom.ext; ext a b
    have hcL := f.comm ht 1
    have hcR := f.comm 1 ht
    revert f a b hcL hcR
    rw [show simpleObj i = mkSmall (sRep j) (sSmall_comm j hsj) (sNeg i) by
      simp [simpleObj, dif_pos hsi, hrep]]
    rw [show simpleObj j = mkSmall (sRep j) (sSmall_comm j hsj) (sNeg j) by
      simp [simpleObj, dif_pos hsj]]
    intro f (a : Fin 2) (b : Fin 2) hcL hcR
    let z0 : Fin 2 := 0
    let z1 : Fin 2 := 1
    have h00_L := congrFun (congrFun hcL z1) z0
    have h00_R := congrFun (congrFun hcR z1) z0
    have h01 : f.mat z0 z1 = 0 := by
      by_contra h0; have := f.grade_eq z0 z1 h0
      exact tau_ne_one (mul_right_cancel (b := sRep j) (by simpa [z0, z1, mkSmall] using this.symm))
    have h10 : f.mat z1 z0 = 0 := by
      by_contra h0; have := f.grade_eq z1 z0 h0
      exact tau_ne_one (mul_right_cancel (b := sRep j) (by simpa [z0, z1, mkSmall] using this))
    have htn : (⟨tau, Or.inr rfl⟩ : H2) ≠ 1 := ht_ne
    have h00_L' : f.mat z0 z0 = f.mat z1 z1 := by
      change (∑ c : Fin 2, f.mat z1 c * (mkSmall (sRep j) (sSmall_comm j hsj) (sNeg i)).act ht 1 c z0) =
        ∑ c : Fin 2, (mkSmall (sRep j) (sSmall_comm j hsj) (sNeg j)).act ht 1 z1 c * f.mat c z0 at h00_L
      rw [Fin.sum_univ_two, Fin.sum_univ_two] at h00_L
      simpa [z0, z1, h10, mkSmall, ht, ht_ne, htn] using h00_L.symm
    have h00_R' : (if sNeg j then (-1 : ℂ) else 1) * f.mat z0 z0 =
        f.mat z1 z1 * (if sNeg i then (-1 : ℂ) else 1) := by
      change (∑ c : Fin 2, f.mat z1 c * (mkSmall (sRep j) (sSmall_comm j hsj) (sNeg i)).act 1 ht c z0) =
        ∑ c : Fin 2, (mkSmall (sRep j) (sSmall_comm j hsj) (sNeg j)).act 1 ht z1 c * f.mat c z0 at h00_R
      rw [Fin.sum_univ_two, Fin.sum_univ_two] at h00_R
      simpa [z0, z1, h10, mkSmall, ht, ht_ne, htn] using h00_R.symm
    rw [← h00_L'] at h00_R'
    have h00 : f.mat z0 z0 = 0 := by
      have haux : ∀ (bi bj : Bool) (x : ℂ), bi ≠ bj →
          (if bj then (-1 : ℂ) else 1) * x = x * (if bi then (-1 : ℂ) else 1) → x = 0 := by
        intro bi bj x hne hx; cases bi <;> cases bj
        · exact absurd rfl hne
        · simp at hx; linear_combination -hx / 2
        · simp at hx; linear_combination hx / 2
        · exact absurd rfl hne
      exact haux (sNeg i) (sNeg j) (f.mat z0 z0) hneg h00_R'
    have h11 : f.mat z1 z1 = 0 := h00_L'.symm.trans h00
    change f.mat a b = 0; fin_cases a <;> fin_cases b <;> assumption
  · -- Disjoint double cosets: `simpleObj j` and `simpleObj i` share no grade!
    have hdisj : ∀ a b, (simpleObj j).grade a ≠ (simpleObj i).grade b := by
      intro a b hgr
      have ⟨h2, h3, h4⟩ := (sRep_disjoint i j hij).2 hrep
      have hmem : ∀ (k : Fin 18) (c : Fin (simpleObj k).n),
          let g := (simpleObj k).grade c
          g = sRep k ∨ g = tau * sRep k ∨ g = sRep k * tau ∨ g = tau * sRep k * tau := by
        intro k c; revert c; unfold simpleObj
        by_cases hk : sSmall k = true
        · rw [dif_pos hk]; intro (c : Fin 2); fin_cases c <;> simp [mkSmall]
        · rw [dif_neg hk]; intro (c : Fin 4); fin_cases c <;> simp [mkLarge]
      have htl : ∀ x : A5, tau * (tau * x) = x := fun x => by
        rw [← mul_assoc, tau_mul_tau, one_mul]
      have htr : ∀ x : A5, x * tau * tau = x := fun x => by
        rw [mul_assoc, tau_mul_tau, mul_one]
      have hsi : sRep i = (simpleObj i).grade b ∨ sRep i = tau * (simpleObj i).grade b ∨
          sRep i = (simpleObj i).grade b * tau ∨ sRep i = tau * (simpleObj i).grade b * tau := by
        rcases hmem i b with h | h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inl (by rw [h, htl]))
        · exact Or.inr (Or.inr (Or.inl (by rw [h, htr])))
        · exact Or.inr (Or.inr (Or.inr (by rw [h, ← mul_assoc, htl, htr])))
      rw [← hgr] at hsi
      rcases hmem j a with ha | ha | ha | ha <;> rw [ha] at hsi <;>
        rcases hsi with h | h | h | h <;>
        (try simp only [htl, htr, mul_assoc, tau_mul_tau, mul_one] at h) <;>
        first | exact hrep h | exact h2 h | exact h3 (by simpa [mul_assoc] using h) |
          exact h4 (by simpa [mul_assoc] using h)
    apply Bimod.Hom.ext; ext a b
    by_contra h0; exact hdisj a b (f.grade_eq a b h0)

/-- Schur's lemma: every endomorphism of `simpleObj i` is scalar. -/
lemma hom_simple_self (i : Fin 18) (f : simpleObj i ⟶ simpleObj i) :
    ∃ c : ℂ, f = c • 𝟙 (simpleObj i) := by
  let ht : H2 := ⟨tau, Or.inr rfl⟩
  have ht_ne : ht ≠ 1 := Subtype.coe_ne_coe.mp tau_ne_one
  have hdiag : ∀ a b, a ≠ b → f.mat a b = 0 := fun a b hab => by
    by_contra h0; exact hab (simpleObj_grade_inj i (f.grade_eq a b h0))
  have hcL := f.comm ht 1
  have hcR := f.comm 1 ht
  refine ⟨f.mat ⟨0, by unfold simpleObj; by_cases h : sSmall i = true <;> simp [h, mkSmall, mkLarge]⟩
    ⟨0, by unfold simpleObj; by_cases h : sSmall i = true <;> simp [h, mkSmall, mkLarge]⟩, Bimod.Hom.ext ?_⟩
  ext a b
  by_cases hab : a = b; swap
  · simp [hdiag a b hab, Matrix.one_apply_ne hab]
  subst hab
  simp only [Bimod.smul_mat, Bimod.id_mat, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one]
  have hgen : ∀ (A : CatA5) (hA : 0 < A.n) (f : A ⟶ A),
      A = simpleObj i →
      (∀ x y : Fin A.n, x ≠ y → f.mat x y = 0) →
      ∀ a : Fin A.n, f.mat a a = f.mat ⟨0, hA⟩ ⟨0, hA⟩ := by
    intro A hA f heq hd a
    have htn : (⟨tau, Or.inr rfl⟩ : H2) ≠ 1 := ht_ne
    by_cases hs : sSmall i = true
    · have hA' : A = mkSmall (sRep i) (sSmall_comm i hs) (sNeg i) := heq.trans (dif_pos hs)
      subst hA'
      let z0 : Fin 2 := 0; let z1 : Fin 2 := 1
      have hc := congrFun (congrFun (f.comm ht 1) z1) z0
      change (∑ c : Fin 2, f.mat z1 c * (mkSmall (sRep i) (sSmall_comm i hs) (sNeg i)).act ht 1 c z0) =
        ∑ c : Fin 2, (mkSmall (sRep i) (sSmall_comm i hs) (sNeg i)).act ht 1 z1 c * f.mat c z0 at hc
      rw [Fin.sum_univ_two, Fin.sum_univ_two] at hc
      have h10 : f.mat z1 z1 = f.mat z0 z0 := by
        have h10z : z1 ≠ z0 := Fin.ne_of_val_ne (by decide)
        simpa [z0, z1, hd z1 z0 h10z, mkSmall, ht, ht_ne, htn] using hc
      fin_cases a
      · rfl
      · exact h10
    · have hA' : A = mkLarge (sRep i) := heq.trans (dif_neg hs)
      subst hA'
      let z0 : Fin 4 := 0; let z1 : Fin 4 := 1; let z2 : Fin 4 := 2; let z3 : Fin 4 := 3
      have h10 : f.mat z1 z1 = f.mat z0 z0 := by
        have hc := congrFun (congrFun (f.comm ht 1) z1) z0
        change (∑ c : Fin 4, f.mat z1 c * (mkLarge (sRep i)).act ht 1 c z0) =
          ∑ c : Fin 4, (mkLarge (sRep i)).act ht 1 z1 c * f.mat c z0 at hc
        rw [Fin.sum_univ_four, Fin.sum_univ_four] at hc
        simpa [z0, z1, mkLarge, ht, ht_ne, htn] using hc
      have h20 : f.mat z2 z2 = f.mat z0 z0 := by
        have hc := congrFun (congrFun (f.comm 1 ht) z2) z0
        change (∑ c : Fin 4, f.mat z2 c * (mkLarge (sRep i)).act 1 ht c z0) =
          ∑ c : Fin 4, (mkLarge (sRep i)).act 1 ht z2 c * f.mat c z0 at hc
        rw [Fin.sum_univ_four, Fin.sum_univ_four] at hc
        simpa [z0, z2, mkLarge, ht, ht_ne, htn] using hc
      have h30 : f.mat z3 z3 = f.mat z0 z0 := by
        have hc := congrFun (congrFun (f.comm ht ht) z3) z0
        change (∑ c : Fin 4, f.mat z3 c * (mkLarge (sRep i)).act ht ht c z0) =
          ∑ c : Fin 4, (mkLarge (sRep i)).act ht ht z3 c * f.mat c z0 at hc
        rw [Fin.sum_univ_four, Fin.sum_univ_four] at hc
        simpa [z0, z3, mkLarge, ht, ht_ne, htn] using hc
      fin_cases a
      · rfl
      · exact h10
      · exact h20
      · exact h30
  exact hgen (simpleObj i) (by unfold simpleObj; by_cases h : sSmall i = true <;> simp [h, mkSmall, mkLarge]) f rfl hdiag a

def dcAll : List A5 :=
  (List.finRange 18).flatMap fun i =>
    if sNeg i then [] else
      if sSmall i then [sRep i, tau * sRep i]
      else [sRep i, tau * sRep i, sRep i * tau, tau * sRep i * tau]

def dcCodes : List ℕ :=
  (List.finRange 18).flatMap fun i =>
    if sNeg i then [] else
      if sSmall i then [permCode (sPerm i), permCode (tauPerm * sPerm i)]
      else [permCode (sPerm i), permCode (tauPerm * sPerm i),
            permCode (sPerm i * tauPerm), permCode (tauPerm * sPerm i * tauPerm)]

lemma dcCodes_len : dcCodes.length = 60 := by decide
lemma dcCodes_nodup : dcCodes.Nodup := by decide

lemma every_A5_in_dc (g : A5) : ∃ (i : Fin 18) (h₁ h₂ : H2),
    sNeg i = false ∧ g = h₁.1 * sRep i * h₂.1⁻¹ := by
  have hcard : Fintype.card A5 = 60 := by
    have h2 : 2 * Fintype.card A5 = Fintype.card (Equiv.Perm (Fin 5)) :=
      two_mul_card_alternatingGroup
    rw [Fintype.card_perm, Fintype.card_fin] at h2
    have hf : Nat.factorial 5 = 120 := by decide
    omega
  have hmap : dcAll.map (fun x : A5 => permCode x.1) = dcCodes := by
    unfold dcAll dcCodes
    rw [List.map_flatMap]
    congr 1; ext i
    cases sNeg i <;> cases sSmall i <;> rfl
  have hnd : dcAll.Nodup := List.Nodup.of_map _ (hmap.symm ▸ dcCodes_nodup)
  have hlen : dcAll.length = 60 := by
    have := congrArg List.length hmap; rw [List.length_map, dcCodes_len] at this; exact this
  have huniv : dcAll.toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ ((List.toFinset_card_of_nodup hnd).trans (hlen.trans hcard.symm))
  have hmem : g ∈ dcAll := List.mem_toFinset.mp (huniv.symm ▸ Finset.mem_univ g)
  simp only [dcAll, List.mem_flatMap, List.mem_finRange, true_and] at hmem
  obtain ⟨i, hi⟩ := hmem
  cases hni : sNeg i
  · let ht : H2 := ⟨tau, Or.inr rfl⟩
    cases hsi : sSmall i
    · simp only [hni, hsi, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact ⟨i, 1, 1, hni, by simp⟩
      · exact ⟨i, ht, 1, hni, by simp [ht]⟩
      · exact ⟨i, 1, ht, hni, by simp [ht, tau_inv]⟩
      · exact ⟨i, ht, ht, hni, by simp [ht, tau_inv, mul_assoc]⟩
    · simp only [hni, hsi, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false] at hi
      rcases hi with rfl | rfl
      · exact ⟨i, 1, 1, hni, by simp⟩
      · exact ⟨i, ht, 1, hni, by simp [ht]⟩
  · simp [hni] at hi

/-- Any nonzero bimodule admits an isometric embedding from some `simpleObj i`. -/
lemma exists_simple_isometry (X : CatA5) (hX : 0 < X.n) :
    ∃ (i : Fin 18) (ι : simpleObj i ⟶ X), ι.matᴴ * ι.mat = 1 := by
  let ht : H2 := ⟨tau, Or.inr rfl⟩
  have ht_ne : ht ≠ 1 := Subtype.coe_ne_coe.mp tau_ne_one
  have ht_mul : ht * ht = 1 := Subtype.ext tau_mul_tau
  have ht_inv : ht⁻¹ = ht := Subtype.ext tau_inv
  let i0 : Fin X.n := ⟨0, hX⟩
  obtain ⟨k, h₁, h₂, hkneg, hgk⟩ := every_A5_in_dc (X.grade i0)
  -- Apply `X.act h₁⁻¹ h₂⁻¹` to `single i0 1` to obtain a unit vector of grade `sRep k`.
  let v0 : EuclideanSpace ℂ (Fin X.n) :=
    Matrix.toEuclideanLin (X.act h₁⁻¹ h₂⁻¹) (EuclideanSpace.single i0 1)
  have hv0_gr : ∀ a, v0 a ≠ 0 → X.grade a = sRep k := fun a ha => by
    have ha' : X.act h₁⁻¹ h₂⁻¹ a i0 ≠ 0 := by
      simpa [v0, Matrix.toLpLin_apply, Matrix.mulVec] using ha
    rw [X.act_grade _ _ _ _ ha', hgk]; simp [mul_assoc]
  have hv0_norm : dotProduct (star v0.ofLp) v0.ofLp = 1 := by
    change dotProduct (star (X.act h₁⁻¹ h₂⁻¹ *ᵥ (EuclideanSpace.single i0 (1 : ℂ)).ofLp))
      (X.act h₁⁻¹ h₂⁻¹ *ᵥ (EuclideanSpace.single i0 (1 : ℂ)).ofLp) = 1
    have h1 : dotProduct (star (X.act h₁⁻¹ h₂⁻¹ *ᵥ (EuclideanSpace.single i0 (1 : ℂ)).ofLp))
        (X.act h₁⁻¹ h₂⁻¹ *ᵥ (EuclideanSpace.single i0 (1 : ℂ)).ofLp) =
        ((X.act h₁⁻¹ h₂⁻¹)ᴴ * X.act h₁⁻¹ h₂⁻¹) i0 i0 := by
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        EuclideanSpace.single_apply]
    rw [h1, X.act_conj_mul_self, Matrix.one_apply_eq]
  have hv0_ne : v0 ≠ 0 := fun h => by simp [h] at hv0_norm
  have act_unit : ∀ (m₁ m₂ : H2) (u : EuclideanSpace ℂ (Fin X.n)),
      dotProduct (star (X.act m₁ m₂ *ᵥ u.ofLp)) (X.act m₁ m₂ *ᵥ u.ofLp) =
        dotProduct (star u.ofLp) u.ofLp := fun m₁ m₂ u => by
    calc dotProduct (star (X.act m₁ m₂ *ᵥ u.ofLp)) (X.act m₁ m₂ *ᵥ u.ofLp)
        = dotProduct (star u.ofLp) (((X.act m₁ m₂)ᴴ * X.act m₁ m₂) *ᵥ u.ofLp) := by
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
      _ = dotProduct (star u.ofLp) u.ofLp := by rw [X.act_conj_mul_self, Matrix.one_mulVec]
  have act_gr : ∀ (m₁ m₂ : H2) (u : EuclideanSpace ℂ (Fin X.n)) (g : A5),
      (∀ a, u a ≠ 0 → X.grade a = g) →
      ∀ a, (X.act m₁ m₂ *ᵥ u.ofLp) a ≠ 0 → X.grade a = m₁.1 * g * m₂.1⁻¹ := by
    intro m₁ m₂ u g hu a ha
    rw [Matrix.mulVec, dotProduct] at ha; obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    rw [X.act_grade _ _ _ _ (left_ne_zero_of_mul hb), hu b (right_ne_zero_of_mul hb)]
  have orth_of_gr : ∀ (u w : Fin X.n → ℂ) (g₁ g₂ : A5), g₁ ≠ g₂ →
      (∀ a, u a ≠ 0 → X.grade a = g₁) → (∀ a, w a ≠ 0 → X.grade a = g₂) →
      dotProduct (star u) w = 0 := by
    intro u w g₁ g₂ hne hu hw
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hwa : w a = 0
    · simp [hwa]
    · have hua : u a = 0 := by by_contra hua; exact hne ((hu a hua).symm.trans (hw a hwa))
      simp [hua]
  by_cases hs : sSmall k = true
  · -- `T = X.act ht ht` is an involution preserving grade `sRep k`.
    let tv : EuclideanSpace ℂ (Fin X.n) := Matrix.toEuclideanLin (X.act ht ht) v0
    have hsum : (v0 + tv) + (v0 - tv) = (2 : ℂ) • v0 := by module
    have hex : ∃ (neg : Bool) (w : EuclideanSpace ℂ (Fin X.n)),
        w ≠ 0 ∧ (∀ a, w a ≠ 0 → X.grade a = sRep k) ∧
        X.act ht ht *ᵥ w.ofLp = (if neg then (-1 : ℂ) else 1) • w.ofLp := by
      have htv_gr : ∀ a, tv a ≠ 0 → X.grade a = sRep k := fun a ha => by
        have := act_gr ht ht v0 (sRep k) hv0_gr a ha
        rw [this]; change X.grade a = _ at this; simp [ht, tau_inv, mul_assoc, ← sSmall_comm k hs]; rw [← mul_assoc, tau_mul_tau, one_mul]
      have hTT : X.act ht ht *ᵥ tv.ofLp = v0.ofLp := by
        change X.act ht ht *ᵥ (X.act ht ht *ᵥ v0.ofLp) = v0.ofLp
        rw [Matrix.mulVec_mulVec, ← X.act_mul, ht_mul, X.act_one, Matrix.one_mulVec]
      by_cases hp : v0 + tv ≠ 0
      · refine ⟨false, v0 + tv, hp, fun a ha => ?_, ?_⟩
        · rw [WithLp.ofLp_add, Pi.add_apply] at ha
          by_cases h1 : v0.ofLp a = 0
          · exact htv_gr a fun h2 => ha (by rw [h1, h2, add_zero])
          · exact hv0_gr a h1

        · change X.act ht ht *ᵥ (v0.ofLp + tv.ofLp) = (1 : ℂ) • (v0.ofLp + tv.ofLp)
          rw [Matrix.mulVec_add, hTT, one_smul]; change tv.ofLp + v0.ofLp = v0.ofLp + tv.ofLp; exact add_comm _ _
      · push_neg at hp
        have hm : v0 - tv ≠ 0 := fun hm => hv0_ne <| by
          have h0 : (2 : ℂ) • v0 = 0 := by rw [← hsum, hp, hm, add_zero]
          exact (smul_eq_zero.mp h0).resolve_left two_ne_zero
        refine ⟨true, v0 - tv, hm, fun a ha => ?_, ?_⟩
        · rw [WithLp.ofLp_sub, Pi.sub_apply, sub_ne_zero] at ha
          by_cases h1 : v0 a = 0
          · exact htv_gr a (fun h2 => ha (h1.trans h2.symm))
          · exact hv0_gr a h1
        · change X.act ht ht *ᵥ (v0.ofLp - tv.ofLp) = (-1 : ℂ) • (v0.ofLp - tv.ofLp)
          rw [Matrix.mulVec_sub, hTT]; ext a; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; change tv.ofLp a - v0.ofLp a = -1 * (v0.ofLp a - tv.ofLp a); ring
    obtain ⟨neg, w, hw_ne, hw_gr, hw_eig⟩ := hex
    have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
    let u : EuclideanSpace ℂ (Fin X.n) := ((‖w‖ : ℂ)⁻¹) • w
    have hu_unit : dotProduct (star u.ofLp) u.ofLp = 1 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K]
      have : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hnw]
      simp [this]
    have hu_gr : ∀ a, u a ≠ 0 → X.grade a = sRep k := fun a ha =>
      hw_gr a fun h0 => ha (by simp [u, h0])
    have hu_eig : X.act ht ht *ᵥ u.ofLp = (if neg then (-1 : ℂ) else 1) • u.ofLp := by
      change X.act ht ht *ᵥ (((‖w‖ : ℂ)⁻¹) • w.ofLp) = (if neg then (-1 : ℂ) else 1) • (((‖w‖ : ℂ)⁻¹) • w.ofLp)
      rw [Matrix.mulVec_smul, hw_eig, smul_comm]
    have hex_j : ∃ j : Fin 18, sSmall j = true ∧ sRep j = sRep k ∧ sNeg j = neg := by
      have hchk : ∀ m : Fin 18, sSmall m = true → sNeg m = false → m = 0 ∨ m = 12 := by decide
      have := hchk k hs hkneg
      rcases this with rfl | rfl
      · cases neg
        · exact ⟨0, rfl, rfl, rfl⟩
        · exact ⟨1, rfl, rfl, rfl⟩
      · cases neg
        · exact ⟨12, rfl, rfl, rfl⟩
        · exact ⟨13, rfl, rfl, rfl⟩
    obtain ⟨j, hsj, hrepj, hnegj⟩ := hex_j
    let col : Fin 2 → Fin X.n → ℂ := ![u.ofLp, X.act ht 1 *ᵥ u.ofLp]
    have hcol1_gr : ∀ a, col 1 a ≠ 0 → X.grade a = tau * sRep k := fun a ha => by
      simpa [ht] using act_gr ht 1 u (sRep k) hu_gr a ha
    have h1t : X.act 1 ht *ᵥ u.ofLp = (if neg then (-1 : ℂ) else 1) • (X.act ht 1 *ᵥ u.ofLp) := by
      have : X.act 1 ht = X.act ht 1 * X.act ht ht := by rw [← X.act_mul, ht_mul, one_mul]
      rw [this, ← Matrix.mulVec_mulVec, hu_eig, Matrix.mulVec_smul]
    have htt1 : X.act ht 1 *ᵥ (X.act ht 1 *ᵥ u.ofLp) = u.ofLp := by
      rw [Matrix.mulVec_mulVec, ← X.act_mul, ht_mul, mul_one, X.act_one, Matrix.one_mulVec]
    have h1t1 : X.act 1 ht *ᵥ (X.act ht 1 *ᵥ u.ofLp) = (if neg then (-1 : ℂ) else 1) • u.ofLp := by
      rw [Matrix.mulVec_mulVec, ← X.act_mul, mul_one, one_mul, hu_eig]
    have htt_1 : X.act ht ht *ᵥ (X.act ht 1 *ᵥ u.ofLp) =
        (if neg then (-1 : ℂ) else 1) • (X.act ht 1 *ᵥ u.ofLp) := by
      rw [Matrix.mulVec_mulVec, ← X.act_mul, ht_mul, mul_one, h1t]
    have hne_gr : sRep k ≠ tau * sRep k := fun h =>
      tau_ne_one (mul_right_cancel (b := sRep k) (by simpa using h.symm))
    let S0 := mkSmall (sRep k) (sSmall_comm k hs) neg
    have htn : (⟨tau, Or.inr rfl⟩ : H2) ≠ 1 := ht_ne
    let ι0 : S0 ⟶ X :=
      { mat := fun a b => col b a
        grade_eq := fun a (b : Fin 2) hab => by
          fin_cases b
          · exact hu_gr a hab
          · exact hcol1_gr a hab
        comm := fun m₁ m₂ => by
          ext a (b : Fin 2)
          change (∑ c : Fin 2, col c a * S0.act m₁ m₂ c b) = (X.act m₁ m₂ *ᵥ col b) a
          rcases h2_cases m₁ with rfl | rfl <;> rcases h2_cases m₂ with rfl | rfl <;>
            fin_cases b <;> cases neg <;>
            simp [S0, mkSmall, col, ht, ht_ne, htn, Fin.sum_univ_two, X.act_one,
              h1t, htt1, h1t1, htt_1, hu_eig, Pi.smul_apply, smul_eq_mul] }
    have hι0 : ι0.matᴴ * ι0.mat = 1 := by
      have ho01 := orth_of_gr (col 0) (col 1) (sRep k) (tau * sRep k) hne_gr hu_gr hcol1_gr
      have ho10 := orth_of_gr (col 1) (col 0) (tau * sRep k) (sRep k) hne_gr.symm hcol1_gr hu_gr
      have h11 : dotProduct (star (col 1)) (col 1) = 1 := (act_unit ht 1 u).trans hu_unit
      ext (b₁ : Fin 2) (b₂ : Fin 2)
      fin_cases b₁ <;> fin_cases b₂
      · exact hu_unit
      · exact ho01
      · exact ho10
      · exact h11
    have heq : simpleObj j = S0 := by simp [simpleObj, dif_pos hsj, S0, hrepj, hnegj]
    have htr : ∀ A : CatA5, A = S0 → ∃ ι : A ⟶ X, ι.matᴴ * ι.mat = 1 := by
      rintro _ rfl; exact ⟨ι0, hι0⟩
    obtain ⟨ι, hι⟩ := htr _ heq; exact ⟨j, ι, hι⟩
  · -- Size-`4` free double coset `k`.
    let col : Fin 4 → Fin X.n → ℂ :=
      ![v0.ofLp, X.act ht 1 *ᵥ v0.ofLp, X.act 1 ht *ᵥ v0.ofLp, X.act ht ht *ᵥ v0.ofLp]
    let gr4 : Fin 4 → A5 := ![sRep k, tau * sRep k, sRep k * tau, tau * sRep k * tau]
    have hcol_gr : ∀ c a, col c a ≠ 0 → X.grade a = gr4 c := by
      intro c a ha; fin_cases c
      · exact hv0_gr a ha
      · simpa [gr4, ht] using act_gr ht 1 v0 (sRep k) hv0_gr a ha
      · simpa [gr4, ht, tau_inv] using act_gr 1 ht v0 (sRep k) hv0_gr a ha
      · simpa [gr4, ht, tau_inv] using act_gr ht ht v0 (sRep k) hv0_gr a ha
    have hgr4_inj : Function.Injective gr4 := by
      have hd := sLarge_distinct k (Bool.eq_false_iff.mpr hs)
      obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hd
      intro c₁ c₂ hc
      fin_cases c₁ <;> fin_cases c₂ <;> (first
        | rfl
        | exact absurd hc h01 | exact absurd hc.symm h01
        | exact absurd hc h02 | exact absurd hc.symm h02
        | exact absurd hc h03 | exact absurd hc.symm h03
        | exact absurd hc h12 | exact absurd hc.symm h12
        | exact absurd hc h13 | exact absurd hc.symm h13
        | exact absurd hc h23 | exact absurd hc.symm h23)
    have htn : (⟨tau, Or.inr rfl⟩ : H2) ≠ 1 := ht_ne
    let ι0 : mkLarge (sRep k) ⟶ X :=
      { mat := fun a b => col b a
        grade_eq := fun a (b : Fin 4) hab => hcol_gr b a hab
        comm := fun m₁ m₂ => by
          ext a (b : Fin 4)
          change (∑ c : Fin 4, col c a * (mkLarge (sRep k)).act m₁ m₂ c b) =
            (X.act m₁ m₂ *ᵥ col b) a
          rcases h2_cases m₁ with rfl | rfl <;> rcases h2_cases m₂ with rfl | rfl <;> fin_cases b <;>
            simp [mkLarge, col, ht, ht_ne, htn, Fin.sum_univ_four,
              Matrix.mulVec_mulVec, ← X.act_mul, ht_mul, X.act_one] }
    have hι0 : ι0.matᴴ * ι0.mat = 1 := by
      ext (b₁ : Fin 4) (b₂ : Fin 4)
      by_cases hb : b₁ = b₂
      · subst hb
        have hu : dotProduct (star (col b₁)) (col b₁) = 1 := by
          fin_cases b₁
          · exact hv0_norm
          · exact (act_unit ht 1 v0).trans hv0_norm
          · exact (act_unit 1 ht v0).trans hv0_norm
          · exact (act_unit ht ht v0).trans hv0_norm
        have h11 : (1 : Matrix (Fin 4) (Fin 4) ℂ) b₁ b₁ = 1 := Matrix.one_apply_eq b₁
        exact (show (ι0.matᴴ * ι0.mat) b₁ b₁ = 1 from hu).trans h11.symm
      · have ho := orth_of_gr (col b₁) (col b₂) (gr4 b₁) (gr4 b₂)
          (fun h => hb (hgr4_inj h)) (hcol_gr b₁) (hcol_gr b₂)
        exact (show (ι0.matᴴ * ι0.mat) b₁ b₂ = 0 from ho).trans (Matrix.one_apply_ne hb).symm
    have heq : simpleObj k = mkLarge (sRep k) := dif_neg (by simp [hs])
    have htr : ∀ A : CatA5, A = mkLarge (sRep k) → ∃ ι : A ⟶ X, ι.matᴴ * ι.mat = 1 := by
      rintro _ rfl; exact ⟨ι0, hι0⟩
    obtain ⟨ι, hι⟩ := htr _ heq; exact ⟨k, ι, hι⟩

/-- An isometry `ι : A ⟶ X` yields an orthogonal direct-sum decomposition `X ≅ A ⊞ Q`. -/
lemma isoOfIsometry {A X : CatA5} (ι : A ⟶ X) (hι : ι.matᴴ * ι.mat = 1) :
    ∃ Q : CatA5, Nonempty (X ≅ A ⊞ Q) ∧ A.n + Q.n = X.n := by
  obtain ⟨Q, κ, hκ, hrg, _⟩ := Bimod.subBimodOfInv X _ (Bimod.isInvSub_range_orth ι)
  have hικ : ι.matᴴ * κ.mat = 0 := by
    apply Matrix.toEuclideanLin.injective; ext u i
    have hu : Matrix.toEuclideanLin κ.mat u ∈
        LinearMap.ker (Matrix.toEuclideanLin ι.matᴴ) := by
      rw [← Bimod.range_orth_eq_ker_conjTranspose, ← hrg]
      exact ⟨u, rfl⟩
    simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using
      congrFun (congrArg WithLp.ofLp hu) i
  have hκι : κ.matᴴ * ι.mat = 0 := by
    simpa using congrArg Matrix.conjTranspose hικ
  have hproj : ι.mat * ι.matᴴ + κ.mat * κ.matᴴ = 1 := by
    apply Matrix.toEuclideanLin.injective; apply LinearMap.ext; intro v
    let W := LinearMap.range (Matrix.toEuclideanLin ι.mat)
    have hdecomp : v ∈ W ⊔ Wᗮ := by
      rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
    rw [Submodule.mem_sup] at hdecomp
    obtain ⟨w₁, ⟨u₁, rfl⟩, w₂, hw₂, rfl⟩ := hdecomp
    rw [← hrg] at hw₂
    obtain ⟨u₂, rfl⟩ := hw₂
    ext i; simp only [Matrix.toLpLin_apply, WithLp.ofLp_add, WithLp.equiv_symm_apply, Pi.add_apply, Matrix.one_mulVec]
    simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.add_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      hι, hκ, hικ, hκι, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mulVec, add_zero, zero_add, Pi.add_apply]
  let toBip : X ⟶ A ⊞ Q := biprod.lift (Bimod.dagger ι) (Bimod.dagger κ)
  let fromBip : A ⊞ Q ⟶ X := biprod.desc ι κ
  have h1 : toBip ≫ fromBip = 𝟙 X := by
    simp only [toBip, fromBip, biprod.lift_desc]
    exact Bimod.Hom.ext (by simpa using hproj)
  have hι' : ι ≫ Bimod.dagger ι = 𝟙 A := Bimod.Hom.ext hι
  have hκ' : κ ≫ Bimod.dagger κ = 𝟙 Q := Bimod.Hom.ext hκ
  have hικ' : κ ≫ Bimod.dagger ι = 0 := Bimod.Hom.ext hικ
  have hκι' : ι ≫ Bimod.dagger κ = 0 := Bimod.Hom.ext hκι
  have h2 : fromBip ≫ toBip = 𝟙 (A ⊞ Q) := by
    apply biprod.hom_ext <;> apply biprod.hom_ext' <;> simp [toBip, fromBip, hι', hκ', hικ', hκι']
  have hdim : A.n + Q.n = X.n := by
    have htr := congrArg Matrix.trace hproj
    rw [Matrix.trace_add, Matrix.trace_mul_comm ι.mat, Matrix.trace_mul_comm κ.mat,
      hι, hκ, Matrix.trace_one, Matrix.trace_one, Matrix.trace_one] at htr
    simp only [Fintype.card_fin] at htr; exact_mod_cast htr
  exact ⟨Q, ⟨⟨toBip, fromBip, h1, h2⟩⟩, hdim⟩

/-- Semisimplicity: every object of `CatA5` is a finite biproduct of `simpleObj i`. -/
lemma exhausts_catA5 : ∀ X : CatA5,
    ∃ (m : ℕ) (f : Fin m → Fin 18), Nonempty (X ≅ ⨁ fun k => simpleObj (f k)) := by
  suffices ∀ d : ℕ, ∀ X : CatA5, X.n ≤ d →
      ∃ (m : ℕ) (f : Fin m → Fin 18), Nonempty (X ≅ ⨁ fun k => simpleObj (f k)) from
    fun X => this X.n X le_rfl
  intro d; induction d with
  | zero =>
    intro X hX
    have hn0 : X.n = 0 := Nat.eq_zero_of_le_zero hX
    have hzeroX : IsZero X :=
      { unique_to := fun Y => ⟨⟨0⟩, fun f => Bimod.Hom.ext (Matrix.ext fun _ j =>
          (Fin.cast hn0 j).elim0)⟩
        unique_from := fun Y => ⟨⟨0⟩, fun f => Bimod.Hom.ext (Matrix.ext fun i _ =>
          (Fin.cast hn0 i).elim0)⟩ }
    have hzB : IsZero (⨁ fun k : Fin 0 => simpleObj (Fin.elim0 k)) :=
      { unique_to := fun _ => ⟨⟨0⟩, fun _ => biproduct.hom_ext' _ _ fun k => k.elim0⟩
        unique_from := fun _ => ⟨⟨0⟩, fun _ => biproduct.hom_ext _ _ fun k => k.elim0⟩ }
    refine ⟨0, Fin.elim0, ⟨hzeroX.iso hzB⟩⟩
  | succ d ih =>
    intro X hX
    by_cases h0 : X.n = 0
    · exact ih X (by omega)
    · obtain ⟨i, ι, hι⟩ := exists_simple_isometry X (Nat.pos_of_ne_zero h0)
      obtain ⟨Q, ⟨hiso⟩, hdim⟩ := isoOfIsometry ι hι
      have hpos : 0 < (simpleObj i).n := by unfold simpleObj; by_cases h : sSmall i = true <;> simp [h, mkSmall, mkLarge]
      obtain ⟨m, f, ⟨hQ⟩⟩ := ih Q (by omega)
      let g : Fin (m + 1) → Fin 18 := Fin.cons i f
      have hsplit : (simpleObj i ⊞ ⨁ fun k : Fin m => simpleObj (f k)) ≅
          ⨁ fun k : Fin (m + 1) => simpleObj (g k) := by
        let toSum : (simpleObj i ⊞ ⨁ fun k => simpleObj (f k)) ⟶
            ⨁ fun k => simpleObj (g k) :=
          biprod.desc (biproduct.ι (fun k => simpleObj (g k)) 0)
            (biproduct.desc fun k => biproduct.ι (fun r => simpleObj (g r)) k.succ)
        let fromSum : (⨁ fun k => simpleObj (g k)) ⟶
            (simpleObj i ⊞ ⨁ fun k => simpleObj (f k)) :=
          biproduct.desc (Fin.cases biprod.inl (fun k => biproduct.ι (fun r => simpleObj (f r)) k ≫ biprod.inr))
        refine ⟨toSum, fromSum, ?_, ?_⟩
        · apply biprod.hom_ext'
          · have h1 : biprod.inl ≫ toSum = biproduct.ι (fun k => simpleObj (g k)) 0 :=
              biprod.inl_desc _ _
            have h2 : biproduct.ι (fun k => simpleObj (g k)) 0 ≫ fromSum = biprod.inl :=
              biproduct.ι_desc _ _
            exact (Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ fromSum) h1).trans (h2.trans (Category.comp_id _).symm))
          · apply biproduct.hom_ext'; intro k
            have h1 : biprod.inr ≫ toSum =
                biproduct.desc (fun r : Fin m => biproduct.ι (fun s => simpleObj (g s)) r.succ) :=
              biprod.inr_desc _ _
            have h2 : biproduct.ι (fun r => simpleObj (f r)) k ≫ (biprod.inr ≫ toSum) =
                biproduct.ι (fun s => simpleObj (g s)) k.succ :=
              (congrArg (biproduct.ι _ k ≫ ·) h1).trans (biproduct.ι_desc _ k)
            have h3 : biproduct.ι (fun s => simpleObj (g s)) k.succ ≫ fromSum =
                biproduct.ι (fun r => simpleObj (f r)) k ≫ biprod.inr :=
              biproduct.ι_desc _ k.succ
            have hassoc : biproduct.ι (fun r => simpleObj (f r)) k ≫ biprod.inr ≫ toSum ≫ fromSum =
                (biproduct.ι (fun r => simpleObj (f r)) k ≫ (biprod.inr ≫ toSum)) ≫ fromSum := by
              simp only [Category.assoc]
            exact hassoc.trans ((congrArg (· ≫ fromSum) h2).trans
              (h3.trans (congrArg (biproduct.ι _ k ≫ ·) (Category.comp_id _).symm)))
        · apply biproduct.hom_ext'; intro k
          refine Fin.cases ?_ (fun k => ?_) k
          · have h1 : biproduct.ι (fun r => simpleObj (g r)) 0 ≫ fromSum = biprod.inl :=
              biproduct.ι_desc _ 0
            have h2 : biprod.inl ≫ toSum = biproduct.ι (fun r => simpleObj (g r)) 0 :=
              biprod.inl_desc _ _
            exact (Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ toSum) h1).trans (h2.trans (Category.comp_id _).symm))
          · have h1 : biproduct.ι (fun r => simpleObj (g r)) k.succ ≫ fromSum =
                biproduct.ι (fun r => simpleObj (f r)) k ≫ biprod.inr :=
              biproduct.ι_desc _ k.succ
            have h2 : biprod.inr ≫ toSum =
                biproduct.desc (fun r : Fin m => biproduct.ι (fun s => simpleObj (g s)) r.succ) :=
              biprod.inr_desc _ _
            have h3 : biproduct.ι (fun r => simpleObj (f r)) k ≫ (biprod.inr ≫ toSum) =
                biproduct.ι (fun r => simpleObj (g r)) k.succ :=
              (congrArg (biproduct.ι _ k ≫ ·) h2).trans (biproduct.ι_desc _ k)
            exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ toSum) h1).trans
              ((Category.assoc _ _ _).trans (h3.trans (Category.comp_id _).symm)))
      exact ⟨m + 1, g, ⟨hiso ≪≫ biprod.mapIso (Iso.refl _) hQ ≪≫ hsplit⟩⟩

lemma simpleObj_pos (i : Fin 18) : 0 < (simpleObj i).n := by
  unfold simpleObj; by_cases h : sSmall i = true <;> simp [h, mkSmall, mkLarge]

lemma simple_simpleObj (i : Fin 18) : Simple (simpleObj i) where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro _ h0
      have hid : 𝟙 (simpleObj i) = 0 :=
        (IsIso.inv_hom_id f).symm.trans ((congrArg (CategoryTheory.inv f ≫ ·) h0).trans Limits.comp_zero)
      have := congrFun (congrFun (congrArg Bimod.Hom.mat hid) ⟨0, simpleObj_pos i⟩)
        ⟨0, simpleObj_pos i⟩
      exact one_ne_zero this
    · intro hne
      have hYpos : 0 < Y.n := by
        by_contra h0
        have hn : Y.n = 0 := by omega
        exact hne (Bimod.Hom.ext (Matrix.ext fun _ b => (Fin.cast hn b).elim0))
      obtain ⟨j, ι, hι⟩ := exists_simple_isometry Y hYpos
      have hι_mono : Mono ι := ⟨fun g₁ g₂ h => Bimod.Hom.ext <| by
        have := congrArg (fun k => ι.matᴴ * k.mat) h
        simpa [← Matrix.mul_assoc, hι] using this⟩
      have hιf_ne : ι ≫ f ≠ 0 := fun h => by
        have h0 : ι = 0 := (cancel_mono f).mp (h.trans (Limits.zero_comp (f := f)).symm)
        have := congrFun (congrFun hι ⟨0, simpleObj_pos j⟩) ⟨0, simpleObj_pos j⟩
        simp [h0] at this
      have hji : j = i := by
        by_contra hne'; exact hιf_ne (hom_simple_eq_zero hne' (ι ≫ f))
      cases hji
      obtain ⟨c, hc⟩ := hom_simple_self i (ι ≫ f)
      have hc0 : c ≠ 0 := fun h => hιf_ne (by simp [hc, h])
      let g : simpleObj i ⟶ Y := c⁻¹ • ι
      have hgf : g ≫ f = 𝟙 (simpleObj i) := by
        simp [g, Linear.smul_comp, hc, smul_smul, inv_mul_cancel₀ hc0]
      have hret : f ≫ g = 𝟙 Y := by
        -- `Y` has `0 < Y.n`, and `g` is mono with `f ≫ g` idempotent; better: `Simple` only needs `Y.n ≤ (simpleObj i).n`!
        have hinj_f : Function.Injective (Matrix.toEuclideanLin f.mat) :=
          LinearMap.ker_eq_bot.mp (Bimod.ker_eq_bot_of_mono f)
        have hle : Y.n ≤ (simpleObj i).n := by
          simpa [finrank_euclideanSpace] using LinearMap.finrank_le_finrank_of_injective hinj_f
        have hge : (simpleObj i).n ≤ Y.n := by
          have hinj_g : Function.Injective (Matrix.toEuclideanLin g.mat) := fun u₁ u₂ hu => by
            have := congrArg (Matrix.toEuclideanLin f.mat) hu
            have h1 : ∀ u, Matrix.toEuclideanLin f.mat (Matrix.toEuclideanLin g.mat u) = u := fun u => by
              ext a; simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using
                congrFun (congrArg (fun k => k.mat *ᵥ u.ofLp) hgf) a
            rwa [h1, h1] at this
          simpa [finrank_euclideanSpace] using LinearMap.finrank_le_finrank_of_injective hinj_g
        have hbij : Function.Bijective (Matrix.toEuclideanLin f.mat) :=
          ⟨hinj_f, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
            (by simp [finrank_euclideanSpace]; omega)).mp hinj_f⟩
        apply Bimod.Hom.ext; apply Matrix.toEuclideanLin.injective; apply LinearMap.ext; intro v
        refine hinj_f ?_
        have hassoc : f.mat * (g.mat * f.mat) = f.mat := by
          simpa [Bimod.comp_mat, Matrix.mul_assoc] using
            congrArg Bimod.Hom.mat (show f ≫ (g ≫ f) = f by rw [hgf, Category.comp_id])
        ext a; simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc] using
          congrFun (congrArg (· *ᵥ v.ofLp) hassoc) a
      exact ⟨⟨g, hret, hgf⟩⟩

lemma simpleBasisA5_noniso (i j : Fin 18) (h : Nonempty (simpleObj i ≅ simpleObj j)) : i = j := by
  obtain ⟨e⟩ := h
  by_contra hij
  have h0 : e.hom = 0 := hom_simple_eq_zero hij e.hom
  have hid : 𝟙 (simpleObj i) = 0 := by rw [← e.hom_inv_id, h0, Limits.zero_comp]
  have := congrFun (congrFun (congrArg Bimod.Hom.mat hid) ⟨0, simpleObj_pos i⟩)
    ⟨0, simpleObj_pos i⟩
  exact one_ne_zero this

/-- Complete irredundant basis of the `18` simple objects of `CatA5`. -/
def basisA5 : OMA.S_mo_354079.SimpleBasis CatA5 (Fin 18) where
  obj := simpleObj
  simple := simple_simpleObj
  pairwise_noniso := simpleBasisA5_noniso
  exhausts := exhausts_catA5

/-- `𝟙_ CatA5 ≅ simpleObj 0`, hence the tensor unit is simple. -/
noncomputable def unitIsoSimple0Aux :
    Bimod.unitObj (G := A5) (H := H2) ≅ mkSmall 1 rfl false := by
  let ht : H2 := ⟨tau, Or.inr rfl⟩
  have ht_ne : ht ≠ 1 := Subtype.coe_ne_coe.mp tau_ne_one
  have htn : (⟨tau, Or.inr rfl⟩ : H2) ≠ 1 := ht_ne
  have htm : ht * ht = 1 := Subtype.ext tau_mul_tau
  have hti : ht⁻¹ = ht := Subtype.ext tau_inv
  let S0 : CatA5 := mkSmall 1 rfl false
  let toF : H2 → Fin 2 := fun h => if h = 1 then 0 else 1
  let frF : Fin 2 → H2 := ![1, ht]
  have htf : ∀ a, toF (frF a) = a := fun a => by fin_cases a <;> simp [toF, frF, ht_ne]
  have hft : ∀ h, frF (toF h) = h := fun h => by
    rcases h2_cases h with rfl | rfl <;> simp [toF, frF, ht, ht_ne, htn]
  let e : H2 ≃ Fin 2 := ⟨toF, frF, hft, htf⟩
  let uE : H2 ≃ Fin (Bimod.unitObj (G := A5) (H := H2)).n := Bimod.uEq
  let hf : Bimod.unitObj (G := A5) (H := H2) ⟶ S0 :=
    { mat := Bimod.rmat e uE fun k h => if h = k then 1 else 0
      grade_eq := fun (a : Fin 2) u hau => by
        obtain ⟨h, rfl⟩ := uE.surjective u
        obtain ⟨k, rfl⟩ := e.surjective a
        have hhk : h = k := by
          by_contra hne
          exact hau ((Bimod.rmat_apply e uE (fun k h => if h = k then (1 : ℂ) else 0) k h).trans
            (if_neg hne))
        subst hhk
        change S0.grade (e h) = (uE.symm (uE h)).1
        rw [Equiv.symm_apply_apply]
        rcases h2_cases h with rfl | rfl <;> simp [S0, mkSmall, e, toF, ht, ht_ne, htn]
      comm := fun h₁ h₂ => by
        ext (a : Fin 2) u
        obtain ⟨h, rfl⟩ := uE.surjective u
        obtain ⟨k, rfl⟩ := e.surjective a
        let A0 : Matrix (Fin 2) (Fin 2) ℂ := S0.act h₁ h₂
        change (Bimod.rmat e uE (fun k h => if h = k then (1 : ℂ) else 0) *
            (Bimod.unitObj (G := A5) (H := H2)).act h₁ h₂) (e k) (uE h) =
          (A0 * Bimod.rmat e uE (fun k h => if h = k then (1 : ℂ) else 0)) (e k) (uE h)
        rw [Bimod.unitObj_act, Bimod.rmat_mul, Matrix.mul_apply, Bimod.rmat_apply]
        have hL : (∑ x : H2, (if x = k then (1 : ℂ) else 0) *
            (if x = h₁ * h * h₂⁻¹ then 1 else 0)) =
            if k = h₁ * h * h₂⁻¹ then 1 else 0 := by
          rw [Finset.sum_eq_single k (fun x _ hx => by rw [if_neg hx, zero_mul])
            (fun h0 => absurd (Finset.mem_univ _) h0), if_pos rfl, one_mul]
        have hR : (∑ c : Fin 2, A0 (e k) c *
            Bimod.rmat e uE (fun x y => if y = x then (1 : ℂ) else 0) c (uE h)) =
            A0 (e k) (e h) := by
          rw [Finset.sum_eq_single (e h) (fun c _ hc => by
              obtain ⟨m, rfl⟩ := e.surjective c
              rw [Bimod.rmat_apply, if_neg (fun hm : h = m => hc (hm ▸ rfl)), mul_zero])
            (fun h0 => absurd (Finset.mem_univ _) h0), Bimod.rmat_apply, if_pos rfl, mul_one]
        rw [hL, hR]
        rcases h2_cases h₁ with rfl | rfl <;> rcases h2_cases h₂ with rfl | rfl <;>
          rcases h2_cases h with rfl | rfl <;> rcases h2_cases k with rfl | rfl <;>
          simp [A0, S0, mkSmall, e, toF, ht, ht_ne, ht_ne.symm, htn, htn.symm, htm, hti] }
  exact
    { hom := hf
      inv := Bimod.dagger hf
      hom_inv_id := Bimod.Hom.ext <| by
        ext u v
        obtain ⟨h₁, rfl⟩ := uE.surjective u
        obtain ⟨h₂, rfl⟩ := uE.surjective v
        change ((Bimod.rmat e uE fun k h => if h = k then (1 : ℂ) else 0)ᴴ *
          Bimod.rmat e uE fun k h => if h = k then (1 : ℂ) else 0) (uE h₁) (uE h₂) =
          (1 : Matrix _ _ ℂ) (uE h₁) (uE h₂)
        rw [Bimod.rmat_conj, Bimod.rmat_mul, Bimod.rmat_apply, Matrix.one_apply,
          Finset.sum_eq_single h₁ (fun k _ hk => by rw [if_neg hk.symm, star_zero, zero_mul])
            (fun h0 => absurd (Finset.mem_univ _) h0), if_pos rfl, star_one, one_mul]
        by_cases h12 : h₁ = h₂
        · subst h12; simp
        · rw [if_neg (Ne.symm h12), if_neg (fun h => h12 (uE.injective h))]
      inv_hom_id := Bimod.Hom.ext <| by
        ext (a : Fin 2) (b : Fin 2)
        obtain ⟨k₁, rfl⟩ := e.surjective a
        obtain ⟨k₂, rfl⟩ := e.surjective b
        change ((Bimod.rmat e uE fun k h => if h = k then (1 : ℂ) else 0) *
          (Bimod.rmat e uE fun k h => if h = k then (1 : ℂ) else 0)ᴴ) (e k₁) (e k₂) =
          (1 : Matrix (Fin 2) (Fin 2) ℂ) (e k₁) (e k₂)
        rw [Bimod.rmat_conj, Bimod.rmat_mul, Bimod.rmat_apply, Matrix.one_apply,
          Finset.sum_eq_single k₁ (fun h _ hh => by rw [if_neg hh, zero_mul])
            (fun h0 => absurd (Finset.mem_univ _) h0), if_pos rfl, one_mul]
        by_cases h12 : k₁ = k₂
        · subst h12; simp
        · rw [if_neg h12, star_zero, if_neg (fun h => h12 (e.injective h))] }

noncomputable def unitIsoSimple0 : (𝟙_ CatA5) ≅ simpleObj 0 := unitIsoSimple0Aux

noncomputable instance instUnitaryFusionCatA5 : OMA.S_mo_354079.UnitaryFusionCategory CatA5 where
  hom_finiteDimensional := Bimod.instFiniteDimensionalHom
  simple_tensorUnit := letI : Simple (simpleObj 0) := simple_simpleObj 0; Simple.of_iso unitIsoSimple0
  hasSimpleBasis := ⟨Fin 18, inferInstance, ⟨basisA5⟩⟩
  dagger := Bimod.dagger
  dagger_id _ := Bimod.Hom.ext Matrix.conjTranspose_one
  dagger_comp _ _ := Bimod.Hom.ext (Matrix.conjTranspose_mul _ _)
  dagger_dagger _ := Bimod.Hom.ext (Matrix.conjTranspose_conjTranspose _)
  dagger_add _ _ := Bimod.Hom.ext (Matrix.conjTranspose_add _ _)
  dagger_smul _ _ := Bimod.Hom.ext (Matrix.conjTranspose_smul _ _)
  homNorm f := ‖f.mat‖
  homNorm_nonneg f := norm_nonneg f.mat
  homNorm_eq_zero f := norm_eq_zero.trans ⟨fun h => Bimod.Hom.ext h, congrArg Bimod.Hom.mat⟩
  homNorm_add_le f g := norm_add_le f.mat g.mat
  homNorm_smul c f := norm_smul c f.mat
  homNorm_comp_le f g := (Matrix.l2_opNorm_mul g.mat f.mat).trans (mul_comm _ _).le
  homNorm_comp_dagger_self f := (Matrix.l2_opNorm_conjTranspose_mul_self f.mat).trans (sq _).symm
  comp_dagger_self_pos f := ⟨Bimod.posSqrt f, (Bimod.posSqrt_spec f).1, (Bimod.posSqrt_spec f).2⟩
  dagger_tensorHom f g := Bimod.dagger_tensorHom trA5 f g
  associator_unitary _ _ _ := rfl
  leftUnitor_unitary _ := rfl
  rightUnitor_unitary _ := rfl
  unitary_dual := Bimod.mkUnitaries trA5

/-- Exact multiplicity formula for every size-`4` simple object `simpleObj k`. -/
abbrev multSet (i j k : Fin 18) : Type :=
  { q : Bimod.TIdx trA5 (simpleObj i) (simpleObj j) //
    (simpleObj i).grade q.1.1 * (simpleObj j).grade q.1.2 = sRep k }

lemma fusionMult_eq_card (i j k : Fin 18) (hk : sSmall k = false) :
    OMA.S_mo_354079.fusionMultiplicity basisA5 i j k = Fintype.card (multSet i j k) := by
  let ht : H2 := ⟨tau, Or.inr rfl⟩
  have ht_ne : ht ≠ 1 := fun h => tau_ne_one (congrArg Subtype.val h)
  have ht_mul : ht * ht = 1 := Subtype.ext tau_mul_tau
  have hkn : ¬ sSmall k = true := by simp [hk]
  have hsk : simpleObj k = mkLarge (sRep k) := dif_neg hkn
  let T : CatA5 := simpleObj i ⊗ simpleObj j
  let h0 : Fin 4 → H2 × H2 := ![(1, 1), (ht, 1), (1, ht), (ht, ht)]
  let z0 : Fin 4 := 0
  let e := Bimod.tEq trA5 (simpleObj i) (simpleObj j)
  have hlin : Nonempty ((mkLarge (sRep k) ⟶ T) ≃ₗ[ℂ] (multSet i j k → ℂ)) := by
    refine ⟨{
      toFun := fun f r => f.mat (e r.1) z0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w =>
        let v : Fin T.n → ℂ := fun a =>
          if h : (simpleObj i).grade (e.symm a).1.1 * (simpleObj j).grade (e.symm a).1.2 = sRep k
          then w ⟨e.symm a, h⟩ else 0
        { mat := fun a b => (T.act (h0 b).1 (h0 b).2 *ᵥ v) a
          grade_eq := fun a (b : Fin 4) hab => by
            dsimp only [Matrix.mulVec, dotProduct] at hab
            obtain ⟨a', _, ha'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hab
            have hT := T.act_grade _ _ _ _ (left_ne_zero_of_mul ha')
            have hv := right_ne_zero_of_mul ha'
            have hgr' : T.grade a' = sRep k := by
              by_cases h : (simpleObj i).grade (e.symm a').1.1 *
                  (simpleObj j).grade (e.symm a').1.2 = sRep k
              · exact h
              · exact absurd (dif_neg h) hv
            rw [hT, hgr']
            fin_cases b <;> simp [h0, mkLarge, ht, tau_inv]
          comm := fun m₁ m₂ => by
            ext a (b : Fin 4)
            have hcol : (∑ c : Fin 4, (T.act (h0 c).1 (h0 c).2 *ᵥ v) a *
                (mkLarge (sRep k)).act m₁ m₂ c b) =
                (T.act (m₁ * (h0 b).1) (m₂ * (h0 b).2) *ᵥ v) a := by
              have htn : (⟨tau, Or.inr rfl⟩ : H2) ≠ 1 := ht_ne
              rcases h2_cases m₁ with rfl | rfl <;> rcases h2_cases m₂ with rfl | rfl <;>
                fin_cases b <;> simp [mkLarge, h0, ht, ht_ne, htn, ht_mul, Fin.sum_univ_four]
            change (∑ c : Fin 4, (T.act (h0 c).1 (h0 c).2 *ᵥ v) a *
              (mkLarge (sRep k)).act m₁ m₂ c b) = (T.act m₁ m₂ *ᵥ (T.act (h0 b).1 (h0 b).2 *ᵥ v)) a
            rw [hcol, T.act_mul, Matrix.mulVec_mulVec] }
      left_inv := fun f => Bimod.Hom.ext <| by
        ext a (b : Fin 4)
        have hv : (fun a' : Fin T.n =>
            if h : (simpleObj i).grade (e.symm a').1.1 * (simpleObj j).grade (e.symm a').1.2 = sRep k
            then f.mat (e (e.symm a')) z0 else 0) = fun a' => f.mat a' z0 := by
          ext a'
          by_cases h : (simpleObj i).grade (e.symm a').1.1 *
              (simpleObj j).grade (e.symm a').1.2 = sRep k
          · rw [dif_pos h]; have he : e (e.symm a') = a' := e.apply_symm_apply a'; rw [he]
          · rw [dif_neg h]; symm; by_contra hf0
            exact h (f.grade_eq a' z0 hf0)
        dsimp only; simp only [hv]
        have hcomm := congrFun (congrFun (f.comm (h0 b).1 (h0 b).2) a) z0
        have hact : (f.mat * (mkLarge (sRep k)).act (h0 b).1 (h0 b).2) a z0 = f.mat a b := by
          have htn : (⟨tau, Or.inr rfl⟩ : H2) ≠ 1 := ht_ne
          change (∑ c : Fin 4, f.mat a c * (mkLarge (sRep k)).act (h0 b).1 (h0 b).2 c z0) = f.mat a b
          fin_cases b <;> simp [z0, h0, mkLarge, ht, ht_ne, htn, Fin.sum_univ_four]
        change (T.act (h0 b).1 (h0 b).2 * f.mat) a z0 = f.mat a b
        rw [← hcomm, hact]
      right_inv := fun w => by
        ext r; change (T.act 1 1 *ᵥ _) (e r.1) = w r
        rw [T.act_one, Matrix.one_mulVec]
        have h1 : e.symm (e r.1) = r.1 := e.symm_apply_apply r.1
        have h2 : (simpleObj i).grade (e.symm (e r.1)).1.1 *
            (simpleObj j).grade (e.symm (e r.1)).1.2 = sRep k := by rw [h1]; exact r.2
        rw [dif_pos h2]; congr 1; exact Subtype.ext h1 }⟩
  obtain ⟨lin⟩ := hlin
  change Module.finrank ℂ (simpleObj k ⟶ T) = Fintype.card (multSet i j k)
  rw [hsk]
  exact lin.finrank_eq.trans (Module.finrank_pi (R := ℂ))

/-- Decidable combinatorial count equal to `Fintype.card (multSet i j k)`. -/
def dcList (i : Fin 18) : List A5 :=
  let g := sRep i
  if sSmall i then [g, tau * g] else [g, tau * g, g * tau, tau * g * tau]

def multCount (i j k : Fin 18) : ℕ :=
  ((dcList i).filter isRepA5).countP fun a => a⁻¹ * sRep k ∈ dcList j

lemma card_multSet_eq (i j k : Fin 18) : Fintype.card (multSet i j k) = multCount i j k := by
  have hmem_dc : ∀ m : Fin 18, ∀ x : A5,
      x ∈ dcList m ↔ ∃ c : Fin (simpleObj m).n, (simpleObj m).grade c = x := by
    intro m x
    by_cases hm : sSmall m = true
    · have hs : simpleObj m = mkSmall (sRep m) (sSmall_comm m hm) (sNeg m) := dif_pos hm
      have hl : dcList m = [sRep m, tau * sRep m] := if_pos hm
      rw [hs, hl]; simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨fun h => by rcases h with rfl | rfl; exacts [⟨(0 : Fin 2), rfl⟩, ⟨(1 : Fin 2), rfl⟩],
             fun ⟨(c : Fin 2), hc⟩ => by subst hc; fin_cases c <;> simp [mkSmall]⟩
    · have hs : simpleObj m = mkLarge (sRep m) := dif_neg hm
      have hl : dcList m = [sRep m, tau * sRep m, sRep m * tau, tau * sRep m * tau] := if_neg hm
      rw [hs, hl]; simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl; exacts
               [⟨(0 : Fin 4), rfl⟩, ⟨(1 : Fin 4), rfl⟩, ⟨(2 : Fin 4), rfl⟩, ⟨(3 : Fin 4), rfl⟩],
             fun ⟨(c : Fin 4), hc⟩ => by subst hc; fin_cases c <;> simp [mkLarge]⟩
  have hnd : (dcList i).Nodup := by
    unfold dcList
    by_cases hi : sSmall i = true
    · simp only [hi, ↓reduceIte, List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true,
        List.not_mem_nil, not_false_eq_true]
      exact fun h => tau_ne_one (mul_right_cancel (b := sRep i) (by simpa using h.symm))
    · have hd := sLarge_distinct i (Bool.eq_false_iff.mpr hi)
      simp [hi, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2]
  let S : Finset A5 := ((dcList i).toFinset).filter fun a =>
    isRepA5 a ∧ a⁻¹ * sRep k ∈ dcList j
  have hcardS : S.card = multCount i j k := by
    unfold multCount
    rw [List.countP_eq_length_filter, List.filter_filter]
    have hnd' := (hnd.filter fun a => a⁻¹ * sRep k ∈ dcList j && decide (isRepA5 a))
    rw [← List.toFinset_card_of_nodup hnd']
    congr 1; ext a
    simp [S, and_comm]
  rw [← hcardS, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun r => ⟨(simpleObj i).grade r.1.1.1, Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr ((hmem_dc i _).mpr ⟨r.1.1.1, rfl⟩), r.1.2,
          (hmem_dc j _).mpr ⟨r.1.1.2, eq_inv_mul_of_mul_eq r.2⟩⟩⟩
      invFun := fun a =>
        have ha1 : a.1 ∈ dcList i := List.mem_toFinset.mp (Finset.mem_filter.mp a.2).1
        have ha2 : isRepA5 a.1 := (Finset.mem_filter.mp a.2).2.1
        have ha3 : a.1⁻¹ * sRep k ∈ dcList j := (Finset.mem_filter.mp a.2).2.2
        let ci := ((hmem_dc i a.1).mp ha1).choose
        let cj := ((hmem_dc j (a.1⁻¹ * sRep k)).mp ha3).choose
        have hci : (simpleObj i).grade ci = a.1 := ((hmem_dc i a.1).mp ha1).choose_spec
        have hcj : (simpleObj j).grade cj = a.1⁻¹ * sRep k :=
          ((hmem_dc j (a.1⁻¹ * sRep k)).mp ha3).choose_spec
        ⟨⟨(ci, cj), by change isRepA5 ((simpleObj i).grade ci); rwa [hci]⟩,
          by change (simpleObj i).grade ci * (simpleObj j).grade cj = sRep k
             rw [hci, hcj, mul_inv_cancel_left]⟩
      left_inv := fun r => by
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · exact simpleObj_grade_inj i ((hmem_dc i _).mp ((hmem_dc i _).mpr ⟨r.1.1.1, rfl⟩)).choose_spec
        · apply simpleObj_grade_inj j
          have hreq : (simpleObj j).grade r.1.1.2 = ((simpleObj i).grade r.1.1.1)⁻¹ * sRep k :=
            eq_inv_mul_of_mul_eq r.2
          have hmemj : ((simpleObj i).grade r.1.1.1)⁻¹ * sRep k ∈ dcList j :=
            (hmem_dc j _).mpr ⟨r.1.1.2, hreq⟩
          exact ((hmem_dc j _).mp hmemj).choose_spec.trans hreq.symm
      right_inv := fun a => Subtype.ext ((hmem_dc i a.1).mp
        (List.mem_toFinset.mp (Finset.mem_filter.mp a.2).1)).choose_spec }

/-- The Grothendieck ring of `CatA5` is noncommutative (`N_{2, 3}^4 = 0 ≠ 1 = N_{3, 2}^4`). -/
lemma noncomm_basisA5 : OMA.S_mo_354079.HasNoncommutativeGrothendieckRing basisA5 := by
  refine ⟨2, 3, 4, ?_⟩
  rw [fusionMult_eq_card 2 3 4 rfl, fusionMult_eq_card 3 2 4 rfl,
    card_multSet_eq, card_multSet_eq]
  decide

/-- The cyclic kernel witness `v₀ = e₆ - e₄` and its iterates `v₁, v₂, v₃` under `M₅`. -/
def v0 : Fin 18 → ℤ := ![0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def v1 : Fin 18 → ℤ := ![0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, -1, 0]
def v2 : Fin 18 → ℤ := ![0, 0, 0, 1, 0, 0, 0, 1, -1, 1, -1, -1, 0, 0, -1, 1, 0, 0]
def v3 : Fin 18 → ℤ := ![0, 0, 1, -1, -2, 0, 2, -1, 0, -1, 0, 1, 0, 0, 1, -1, 1, 0]

lemma mulVec_fusion5 {u w : Fin 18 → ℤ}
    (hsmall : ∀ k : Fin 18, sSmall k = true → u k = 0)
    (hstep : ∀ j : Fin 18, (∑ k : Fin 18, (multCount 5 j k : ℤ) * u k) = w j) :
    (OMA.S_mo_354079.fusionMatrix ℚ basisA5 5).mulVec (fun k => (u k : ℚ)) =
      fun j => (w j : ℚ) := by
  ext j
  have : (∑ k : Fin 18, (OMA.S_mo_354079.fusionMultiplicity basisA5 5 j k : ℚ) * (u k : ℚ)) =
      ∑ k : Fin 18, ((multCount 5 j k : ℤ) * u k : ℚ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : sSmall k = true
    · simp [hsmall k hk]
    · rw [fusionMult_eq_card 5 j k (Bool.eq_false_iff.mpr hk), card_multSet_eq]; push_cast; rfl
  change (∑ k, (OMA.S_mo_354079.fusionMultiplicity basisA5 5 j k : ℚ) * (u k : ℚ)) = (w j : ℚ)
  rw [this, ← hstep j]; push_cast; rfl

lemma step01 : (OMA.S_mo_354079.fusionMatrix ℚ basisA5 5).mulVec (fun k => (v0 k : ℚ)) =
    fun j => (v1 j : ℚ) := mulVec_fusion5 (by decide) (by decide)

lemma step12 : (OMA.S_mo_354079.fusionMatrix ℚ basisA5 5).mulVec (fun k => (v1 k : ℚ)) =
    fun j => (v2 j : ℚ) := mulVec_fusion5 (by decide) (by decide)

lemma step23 : (OMA.S_mo_354079.fusionMatrix ℚ basisA5 5).mulVec (fun k => (v2 k : ℚ)) =
    fun j => (v3 j : ℚ) := mulVec_fusion5 (by decide) (by decide)

lemma v_relation : ∀ j : Fin 18, (v3 j : ℚ) + v2 j + v1 j - 2 * v0 j = 0 := by
  intro j
  have h : v3 j + v2 j + v1 j - 2 * v0 j = 0 := by revert j; decide
  exact_mod_cast h

/-! ## Section 5: Non-cyclotomic real cubic eigenvalue and main disproof -/

/-- The irreducible non-abelian (`S₃`) cubic factor `X³ + X² + X - 2 ∈ ℚ[X]`. -/
noncomputable def cubicF : ℚ[X] := X ^ 3 + X ^ 2 + X - C 2

lemma cubicF_monic : cubicF.Monic := by
  unfold cubicF
  have hd : ((X : ℚ[X]) ^ 2 + X - C 2).degree < ((X : ℚ[X]) ^ 3).degree := by
    rw [degree_X_pow]
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ (degree_C_le.trans_lt (by decide)))
    refine (degree_add_le _ _).trans_lt (max_lt ?_ (degree_X_le.trans_lt (by decide)))
    rw [degree_X_pow]; decide
  simpa [add_assoc, add_sub_assoc] using (monic_X_pow (R := ℚ) 3).add_of_left hd

lemma cubicF_natDegree : cubicF.natDegree = 3 := by
  have hd : cubicF.degree = 3 := by
    unfold cubicF
    have hlt : ((X : ℚ[X]) ^ 2 + X - C 2).degree < ((X : ℚ[X]) ^ 3).degree := by
      rw [degree_X_pow]
      refine (degree_sub_le _ _).trans_lt (max_lt ?_ (degree_C_le.trans_lt (by decide)))
      refine (degree_add_le _ _).trans_lt (max_lt ?_ (degree_X_le.trans_lt (by decide)))
      rw [degree_X_pow]; decide
    rw [add_assoc, add_sub_assoc, degree_add_eq_left_of_degree_lt hlt, degree_X_pow]; rfl
  exact natDegree_eq_of_degree_eq_some hd

lemma cubicF_no_rat_root (q : ℚ) : cubicF.eval q ≠ 0 := by
  intro h
  have hq : q ^ 3 + q ^ 2 + q - 2 = 0 := by simpa [cubicF] using h
  let p : ℤ := q.num
  let d : ℕ := q.den
  have hd_pos : (0 : ℤ) < d := Int.natCast_pos.mpr q.pos
  have hcop : IsCoprime p (d : ℤ) := Rat.isCoprime_num_den q
  have heq : p ^ 3 + p ^ 2 * (d : ℤ) + p * (d : ℤ) ^ 2 - 2 * (d : ℤ) ^ 3 = 0 := by
    have hd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have h1 : (q * q.den) ^ 3 + (q * q.den) ^ 2 * q.den + (q * q.den) * (q.den : ℚ) ^ 2 -
        2 * (q.den : ℚ) ^ 3 = 0 := by linear_combination (q.den : ℚ) ^ 3 * hq
    rw [Rat.mul_den_eq_num] at h1
    exact_mod_cast h1
  have hd_dvd : (d : ℤ) ∣ p ^ 3 := ⟨2 * (d : ℤ) ^ 2 - p ^ 2 - p * d, by linarith⟩
  have hd1 : (d : ℤ) = 1 :=
    Int.eq_one_of_dvd_one hd_pos.le (hcop.symm.pow_right.dvd_of_dvd_mul_right (by simpa using hd_dvd))
  rw [hd1] at heq
  have hp : p ^ 3 + p ^ 2 + p = 2 := by linarith
  have hle : p ≤ 1 := by nlinarith [sq_nonneg p]
  have hge : -1 ≤ p := by nlinarith [sq_nonneg (p + 1)]
  interval_cases p <;> norm_num at hp

lemma cubicF_irreducible : Irreducible cubicF := by
  refine ⟨fun hu => by have h1 := natDegree_eq_zero_of_isUnit hu; rw [cubicF_natDegree] at h1; omega, ?_⟩
  intro a b hab
  by_contra hnu
  push_neg at hnu
  have hpos_deg : ∀ c : ℚ[X], c ≠ 0 → ¬ IsUnit c → 0 < c.natDegree := fun c hc hcu =>
    Nat.pos_of_ne_zero fun h0 => hcu <| by
      have hc' : c = C (c.coeff 0) := eq_C_of_natDegree_eq_zero h0
      have hc0 : c.coeff 0 ≠ 0 := fun h => hc (by rw [hc', h, map_zero])
      rw [hc']; exact IsUnit.map C (Ne.isUnit hc0)
  have hf0 : cubicF ≠ 0 := fun h => cubicF_no_rat_root 0 (by simp [h])
  have ha0 : a ≠ 0 := fun h => hf0 (by simp [hab, h])
  have hb0 : b ≠ 0 := fun h => hf0 (by simp [hab, h])
  have hda : 0 < a.natDegree := hpos_deg a ha0 hnu.1
  have hdb : 0 < b.natDegree := hpos_deg b hb0 hnu.2
  have hsum : a.natDegree + b.natDegree = 3 := by
    have ha0 : a ≠ 0 := fun h => by simp [h] at hda
    have hb0 : b ≠ 0 := fun h => by simp [h] at hdb
    rw [← natDegree_mul ha0 hb0, ← hab, cubicF_natDegree]
  have h1 : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
  rcases h1 with ha1 | hb1
  · obtain ⟨r, hr⟩ := exists_root_of_degree_eq_one (degree_eq_iff_natDegree_eq_of_pos one_pos |>.mpr ha1)
    exact cubicF_no_rat_root r (by rw [hab, eval_mul, hr, zero_mul])
  · obtain ⟨r, hr⟩ := exists_root_of_degree_eq_one (degree_eq_iff_natDegree_eq_of_pos one_pos |>.mpr hb1)
    exact cubicF_no_rat_root r (by rw [hab, eval_mul, hr, mul_zero])

lemma cubicF_dvd_charpoly :
    cubicF ∣ (OMA.S_mo_354079.fusionMatrix ℚ basisA5 5).charpoly := by
  let M := OMA.S_mo_354079.fusionMatrix ℚ basisA5 5
  let u : Fin 18 → ℚ := fun k => (v0 k : ℚ)
  have hu_ne : u ≠ 0 := fun h => by have h6 : ((v0 6 : ℤ) : ℚ) = 0 := congrFun h 6; have : v0 6 = 1 := rfl; rw [this] at h6; norm_num at h6
  have hann : (Polynomial.aeval M cubicF).mulVec u = 0 := by
    have hM1 : M.mulVec u = fun k => (v1 k : ℚ) := step01
    have hM2 : (M ^ 2).mulVec u = fun k => (v2 k : ℚ) := by
      rw [sq, ← Matrix.mulVec_mulVec, hM1, step12]
    have hM3 : (M ^ 3).mulVec u = fun k => (v3 k : ℚ) := by
      rw [pow_succ', ← Matrix.mulVec_mulVec, hM2, step23]
    have hev : Polynomial.aeval M cubicF = M ^ 3 + M ^ 2 + M - (2 : ℚ) • (1 : Matrix _ _ ℚ) := by
      simp [cubicF, Algebra.algebraMap_eq_smul_one]
    rw [hev, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, hM3, hM2, hM1,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    ext j; simpa [u] using v_relation j
  by_contra hndvd
  obtain ⟨a, b, hab⟩ := (cubicF_irreducible.coprime_iff_not_dvd.mpr hndvd)
  have h1 := congrArg (fun p : ℚ[X] => (Polynomial.aeval M p).mulVec u) hab
  have h2 : (Polynomial.aeval M a * Polynomial.aeval M cubicF +
      Polynomial.aeval M b * Polynomial.aeval M M.charpoly).mulVec u = u := by
    simpa only [map_add, map_mul, map_one, Matrix.one_mulVec] using h1
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hann, Matrix.mulVec_zero,
    Matrix.aeval_self_charpoly M, mul_zero, Matrix.zero_mulVec, add_zero] at h2
  exact hu_ne h2.symm

lemma exists_unique_real_root :
    ∃ r : ℝ, r ^ 3 + r ^ 2 + r - 2 = 0 ∧
      ∀ s : ℝ, s ^ 3 + s ^ 2 + s - 2 = 0 → s = r := by
  let g : ℝ → ℝ := fun x => x ^ 3 + x ^ 2 + x - 2
  have hcont : ContinuousOn g (Set.uIcc 0 1) := by fun_prop
  have h0 : (0 : ℝ) ∈ Set.uIcc (g 0) (g 1) := Set.mem_uIcc.mpr (Or.inl ⟨by norm_num [g],
    by norm_num [g]⟩)
  obtain ⟨r, _, hr⟩ := intermediate_value_uIcc hcont h0
  refine ⟨r, hr, fun s hs => ?_⟩
  have hdiff : (s - r) * ((s + r / 2 + 1 / 2) ^ 2 + 3 / 4 * (r + 1 / 3) ^ 2 + 2 / 3) = 0 := by
    linear_combination hs - hr
  rcases mul_eq_zero.mp hdiff with hsr | hpos
  · linarith
  · exfalso; nlinarith [sq_nonneg (s + r / 2 + 1 / 2), sq_nonneg (r + 1 / 3)]

/-- The `n`-th cyclotomic intermediate field `ℚ({ζ ∈ ℂ : ζ^n = 1})` is an `IsCyclotomicExtension`. -/
lemma cyclotomic_adjoin_galois_comm (n : ℕ) (hn : 0 < n) :
    let K := IntermediateField.adjoin ℚ {ζ : ℂ | ζ ^ n = 1}
    FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧ ∀ σ τ : Gal(K/ℚ), σ * τ = τ * σ := by
  intro K
  let S : Set ℂ := {ζ : ℂ | ζ ^ n = 1}
  haveI : NeZero n := ⟨hn.ne'⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hprim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hζK : ζ ∈ K := IntermediateField.subset_adjoin ℚ S hprim.pow_eq_one
  have hS_pow : ∀ z ∈ S, ∃ k < n, ζ ^ k = z := fun z hz => hprim.eq_pow_of_pow_eq_one hz
  have hK_eq : K = ℚ⟮ζ⟯ := le_antisymm
    (IntermediateField.adjoin_le_iff.mpr fun z hz => by
      obtain ⟨k, _, rfl⟩ := hS_pow z hz
      exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ) k)
    (IntermediateField.adjoin_simple_le_iff.mpr hζK)
  have hζ_int : IsIntegral ℚ ζ :=
    ⟨X ^ n - 1, monic_X_pow_sub_C 1 hn.ne', by simp [hprim.pow_eq_one]⟩
  haveI hfin : FiniteDimensional ℚ K := by
    haveI : FiniteDimensional ℚ ℚ⟮ζ⟯ := IntermediateField.adjoin.finiteDimensional hζ_int
    exact (IntermediateField.equivOfEq hK_eq).symm.toLinearEquiv.finiteDimensional
  let ζK : K := ⟨ζ, hζK⟩
  have hζK_pow : ζK ^ n = 1 := Subtype.ext hprim.pow_eq_one
  have haut_pow : ∀ σ : Gal(K/ℚ), ∃ k < n, ζK ^ k = σ ζK := fun σ => by
    have h1 : (σ ζK : ℂ) ^ n = 1 := by
      simpa using congrArg Subtype.val (show (σ ζK) ^ n = 1 by rw [← map_pow, hζK_pow, map_one])
    obtain ⟨k, hk, hzk⟩ := hS_pow _ h1
    exact ⟨k, hk, Subtype.ext (by simpa [ζK] using hzk)⟩
  have hcyc : IsCyclotomicExtension {n} ℚ K := by
    refine ⟨fun {m} hm _ => ?_, fun x => ?_⟩
    · cases Set.mem_singleton_iff.mp hm
      exact ⟨ζK, hζK_pow, fun l hl =>
        hprim.dvd_of_pow_eq_one l (by simpa [ζK] using congrArg (fun t : K => (t : ℂ)) hl)⟩
    · have halg : ℚ⟮ζ⟯.toSubalgebra = Algebra.adjoin ℚ {ζ} :=
        IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζ_int.isAlgebraic
      have hx : (x : ℂ) ∈ Algebra.adjoin ℚ {ζ} := halg ▸ (show (x : ℂ) ∈ ℚ⟮ζ⟯ from hK_eq ▸ x.2)
      obtain ⟨q, hq⟩ := Algebra.adjoin_singleton_eq_range_aeval ℚ ζ ▸ hx
      have hqK : Polynomial.aeval ζK q = x := Subtype.ext <| by
        have hmap : ∀ r : ℚ[X], (Polynomial.aeval ζK r : ℂ) = Polynomial.aeval ζ r := fun r => by
          induction r using Polynomial.induction_on' with
          | add q₁ q₂ h₁ h₂ =>
            rw [map_add, map_add, AddMemClass.coe_add, h₁, h₂]
          | monomial m c => simp [ζK, Algebra.smul_def]
        exact (hmap q).trans hq
      rw [← hqK]
      have hmem_rt : ζK ∈ {b : K | ∃ m : ℕ, m ∈ ({n} : Set ℕ) ∧ m ≠ 0 ∧ b ^ m = 1} :=
        ⟨n, rfl, hn.ne', hζK_pow⟩
      exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hmem_rt)
        (Polynomial.aeval_mem_adjoin_singleton ℚ ζK)
  haveI : IsCyclotomicExtension {n} ℚ K := hcyc
  haveI hgal : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  refine ⟨hfin, hgal, fun σ τ => ?_⟩
  obtain ⟨a, _, ha⟩ := haut_pow σ
  obtain ⟨b, _, hb⟩ := haut_pow τ
  have hζ_comm : σ (τ ζK) = τ (σ ζK) := by
    rw [← hb, map_pow, ← ha, map_pow, ← hb, ← pow_mul, ← pow_mul, mul_comm]
  let E : IntermediateField ℚ ℂ :=
    { carrier := { z : ℂ | ∃ hz : z ∈ K, (σ * τ) ⟨z, hz⟩ = (τ * σ) ⟨z, hz⟩ }
      add_mem' := fun {u v} ⟨ha₁, ha₂⟩ ⟨hb₁, hb₂⟩ =>
        ⟨K.add_mem ha₁ hb₁, (map_add (σ * τ) ⟨u, ha₁⟩ ⟨v, hb₁⟩).trans
          (by rw [ha₂, hb₂, ← map_add]; rfl)⟩
      mul_mem' := fun {u v} ⟨ha₁, ha₂⟩ ⟨hb₁, hb₂⟩ =>
        ⟨K.mul_mem ha₁ hb₁, (map_mul (σ * τ) ⟨u, ha₁⟩ ⟨v, hb₁⟩).trans
          (by rw [ha₂, hb₂, ← map_mul]; rfl)⟩
      zero_mem' := ⟨K.zero_mem, (map_zero (σ * τ)).trans (map_zero (τ * σ)).symm⟩
      one_mem' := ⟨K.one_mem, (map_one (σ * τ)).trans (map_one (τ * σ)).symm⟩
      algebraMap_mem' := fun q =>
        ⟨K.algebraMap_mem q, ((σ * τ).commutes q).trans ((τ * σ).commutes q).symm⟩
      inv_mem' := fun {u} ⟨ha₁, ha₂⟩ =>
        ⟨K.inv_mem ha₁, (map_inv₀ (σ * τ) ⟨u, ha₁⟩).trans (by rw [ha₂, ← map_inv₀]; rfl)⟩ }
  have hle : K ≤ E := by
    rw [hK_eq, IntermediateField.adjoin_simple_le_iff]; exact ⟨hζK, hζ_comm⟩
  ext x; obtain ⟨_, hx⟩ := hle x.2; exact congrArg Subtype.val hx

/-- The real root `r` of `X³ + X² + X - 2` does not belong to any cyclotomic field `ℚ(ζ_n)`. -/
lemma real_root_not_cyclotomic (r : ℝ) (hr : r ^ 3 + r ^ 2 + r - 2 = 0)
    (huniq : ∀ s : ℝ, s ^ 3 + s ^ 2 + s - 2 = 0 → s = r) :
    ¬ OMA.S_mo_354079.IsCyclotomicInteger (r : ℂ) := by
  rintro ⟨_, n, hn, hmem⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  let S : Set ℂ := {ζ : ℂ | ζ ^ n = 1}
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ S
  obtain ⟨hfin, hgal, hcomm⟩ := cyclotomic_adjoin_galois_comm n hn
  haveI : FiniteDimensional ℚ K := hfin
  haveI : IsGalois ℚ K := hgal
  -- Restrict complex conjugation to an element `conjK : Gal(K/ℚ)`.
  have hconj_mem : ∀ z ∈ K, star z ∈ K := by
    let K' : IntermediateField ℚ ℂ :=
      { carrier := { z | star z ∈ K }
        add_mem' := fun {a b} ha hb => by change star (a + b) ∈ K; rw [star_add]; exact K.add_mem ha hb
        mul_mem' := fun {a b} ha hb => by change star (a * b) ∈ K; rw [star_mul]; exact K.mul_mem hb ha
        zero_mem' := by change star (0 : ℂ) ∈ K; simp [K.zero_mem]
        one_mem' := by change star (1 : ℂ) ∈ K; simp [K.one_mem]
        algebraMap_mem' := fun q => by change star (algebraMap ℚ ℂ q) ∈ K; simp [K.algebraMap_mem q]
        inv_mem' := fun {a} ha => by change star a⁻¹ ∈ K; rw [star_inv₀]; exact K.inv_mem ha }
    have hle : K ≤ K' := IntermediateField.adjoin_le_iff.mpr fun ζ hζ =>
      IntermediateField.subset_adjoin ℚ S (by change (star ζ) ^ n = 1; rw [← star_pow, hζ, star_one])
    exact fun z hz => hle hz
  let conjK : Gal(K/ℚ) :=
    { toFun := fun x => ⟨star x.1, hconj_mem x.1 x.2⟩
      invFun := fun x => ⟨star x.1, hconj_mem x.1 x.2⟩
      left_inv := fun x => Subtype.ext (star_star x.1)
      right_inv := fun x => Subtype.ext (star_star x.1)
      map_mul' := fun x y => Subtype.ext (by simp [mul_comm])
      map_add' := fun x y => Subtype.ext (star_add x.1 y.1)
      commutes' := fun q => Subtype.ext (by change star (algebraMap ℚ ℂ q) = algebraMap ℚ ℂ q; simp [Rat.cast_def]) }
  let α : K := ⟨(r : ℂ), hmem⟩
  have hconj_α : conjK α = α := Subtype.ext (by simp [conjK, α])
  -- Since `K/ℚ` is normal and `cubicF` is irreducible with root `α ∈ K`, `cubicF` splits in `K`.
  have haeval_α : Polynomial.aeval α cubicF = 0 := Subtype.ext <| by
    have h1 : (r : ℂ) ^ 3 + (r : ℂ) ^ 2 + (r : ℂ) - 2 = 0 := by exact_mod_cast hr
    have h2 : (Polynomial.aeval α cubicF : ℂ) = (r : ℂ) ^ 3 + (r : ℂ) ^ 2 + (r : ℂ) - 2 := by
      simp [cubicF, α]; rfl
    simpa [h2] using h1
  have hmin : minpoly ℚ α = cubicF :=
    (minpoly.eq_of_irreducible_of_monic cubicF_irreducible haeval_α cubicF_monic).symm
  have hsplitsK : (cubicF.map (algebraMap ℚ K)).Splits := by
    rw [← hmin]; exact IsGalois.to_normal.splits α
  -- Every root `β : K` of `cubicF` is a Galois conjugate `σ α`, hence fixed by `conjK` (real!).
  have hroot_real : ∀ β : K, (cubicF.map (algebraMap ℚ K)).IsRoot β → (β : ℂ).im = 0 := by
    intro β hβ
    have haeval_β : Polynomial.aeval β cubicF = 0 := by simpa [aeval_def] using hβ
    obtain ⟨σ, hσ⟩ : ∃ σ : Gal(K/ℚ), σ α = β :=
      minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic α) (by rwa [hmin])
    have hfix : conjK β = β := by
      rw [← hσ]
      change (conjK * σ) α = σ α
      rw [hcomm conjK σ]
      change σ (conjK α) = σ α
      rw [hconj_α]
    have hstar : star (β : ℂ) = (β : ℂ) := congrArg Subtype.val hfix
    exact Complex.conj_eq_iff_im.mp hstar
  -- All 3 roots of `cubicF` in `K` equal `α`, so `cubicF.map = (X - C α) ^ 3`, contradiction!
  have hdeg : (cubicF.map (algebraMap ℚ K)).natDegree = 3 := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ K).injective, cubicF_natDegree]
  have hcard : (cubicF.map (algebraMap ℚ K)).roots.card = 3 :=
    hsplitsK.natDegree_eq_card_roots.symm.trans hdeg
  have hall_eq : ∀ β ∈ (cubicF.map (algebraMap ℚ K)).roots, β = α := by
    intro β hβ
    have hrt : (cubicF.map (algebraMap ℚ K)).IsRoot β := (mem_roots (map_monic_ne_zero cubicF_monic)).mp hβ
    have him : (β : ℂ).im = 0 := hroot_real β hrt
    have hre_eq : ((β : ℂ).re : ℂ) = (β : ℂ) := Complex.ext rfl him.symm
    have hrtC : (β : ℂ) ^ 3 + (β : ℂ) ^ 2 + (β : ℂ) - 2 = 0 := by
      have h0 := congrArg (fun x : K => (x : ℂ)) (show Polynomial.aeval β cubicF = 0 by
        simpa [aeval_def] using hrt)
      have h1 : (aeval β cubicF : ℂ) = (β : ℂ) ^ 3 + (β : ℂ) ^ 2 + (β : ℂ) - 2 := by
        simp [cubicF]; rfl
      rw [h1] at h0; exact h0
    rw [← hre_eq] at hrtC
    have hrtR : (β : ℂ).re ^ 3 + (β : ℂ).re ^ 2 + (β : ℂ).re - 2 = 0 := by exact_mod_cast hrtC
    exact Subtype.ext (hre_eq.symm.trans (by rw [huniq _ hrtR]))
  have hroots : (cubicF.map (algebraMap ℚ K)).roots = Multiset.replicate 3 α :=
    Multiset.eq_replicate.mpr ⟨hcard, hall_eq⟩
  have hfac : cubicF.map (algebraMap ℚ K) = (X - C α) ^ 3 := by
    have h1 := hsplitsK.eq_prod_roots_of_monic (cubicF_monic.map (algebraMap ℚ K))
    rw [hroots, Multiset.map_replicate, Multiset.prod_replicate] at h1
    exact h1
  have hc2 : (cubicF.map (algebraMap ℚ K)).coeff 2 = 1 := by
    simp [cubicF, coeff_map, coeff_X_pow, coeff_X]
  have hc1 : (cubicF.map (algebraMap ℚ K)).coeff 1 = 1 := by
    simp [cubicF, coeff_map, coeff_X_pow]
  have hpow : (X - C α) ^ 3 = X ^ 3 - C (3 * α) * X ^ 2 + C (3 * α ^ 2) * X - C (α ^ 3) := by
    simp only [map_mul, map_pow, map_ofNat]; ring
  rw [hfac, hpow] at hc2 hc1
  simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, mul_one, mul_zero,
    coeff_C] at hc2 hc1
  have h2r : -3 * r = 1 := by
    have : -((3 : ℂ) * (r : ℂ)) = 1 := by
      have h3 : ((3 : K) : ℂ) = 3 := rfl
      simpa [α, h3] using congrArg (fun x : K => (x : ℂ)) hc2
    have : (-3 : ℂ) * (r : ℂ) = 1 := by linear_combination this
    exact_mod_cast this
  have h1r : 3 * r ^ 2 = 1 := by
    have : (3 : ℂ) * (r : ℂ) ^ 2 = 1 := by
      have h0 := congrArg (fun x : K => (x : ℂ)) hc1
      have h3 : ((3 : K) : ℂ) = 3 := rfl
      simpa [α, h3] using h0
    exact_mod_cast this
  nlinarith

lemma real_root_is_eigenvalue (r : ℝ) (hr : r ^ 3 + r ^ 2 + r - 2 = 0) :
    Module.End.HasEigenvalue
      (Matrix.toLin' (OMA.S_mo_354079.fusionMatrix ℂ basisA5 5)) (r : ℂ) := by
  let Mℚ := OMA.S_mo_354079.fusionMatrix ℚ basisA5 5
  let Mℂ := OMA.S_mo_354079.fusionMatrix ℂ basisA5 5
  have hmapM : Mℚ.map (algebraMap ℚ ℂ) = Mℂ := by
    ext j k; simp [Mℚ, Mℂ, OMA.S_mo_354079.fusionMatrix]
  have hdvdC : cubicF.map (algebraMap ℚ ℂ) ∣ Mℂ.charpoly := by
    rw [← hmapM, Mℚ.charpoly_map (algebraMap ℚ ℂ)]
    exact Polynomial.map_dvd (algebraMap ℚ ℂ) cubicF_dvd_charpoly
  obtain ⟨q, hq⟩ := hdvdC
  have hrootF : (cubicF.map (algebraMap ℚ ℂ)).eval (r : ℂ) = 0 := by
    have : ((r : ℂ)) ^ 3 + (r : ℂ) ^ 2 + (r : ℂ) - 2 = 0 := by exact_mod_cast hr
    simpa [cubicF, eval_map, eval₂_eq_eval_map] using this
  have hrootM : Mℂ.charpoly.IsRoot (r : ℂ) := by
    change Mℂ.charpoly.eval (r : ℂ) = 0
    rw [hq, eval_mul, hrootF, zero_mul]
  have hspecM : (r : ℂ) ∈ spectrum ℂ Mℂ :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hrootM
  rw [Module.End.hasEigenvalue_iff_mem_spectrum]
  exact AlgEquiv.spectrum_eq (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin 18)) Mℂ ▸ hspecM

end MO354079

/-- Disproof of MathOverflow 354079: the complex unitary fusion category `Bimod A₅ C₂` has
noncommutative Grothendieck ring and a fusion matrix whose characteristic polynomial is divisible
by `X³ + X² + X - 2`, yielding a real eigenvalue that is not a cyclotomic integer. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_354079.main) := by
  intro hmain
  obtain ⟨r, hr, huniq⟩ := MO354079.exists_unique_real_root
  exact MO354079.real_root_not_cyclotomic r hr huniq
    (hmain MO354079.CatA5 (Fin 18) MO354079.basisA5 MO354079.noncomm_basisA5 5 (r : ℂ)
      (MO354079.real_root_is_eigenvalue r hr))
