import OMAStatements.S_mo_306032
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Defs.Basic

namespace Mathoverflow306032

open scoped Matrix.Norms.Elementwise

/-- Real `2n × 2n` matrix space `M_{2n}(ℝ)`. -/
abbrev MatrixSpace (n : ℕ) : Type :=
  Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ

/-- Differential `2`-forms on `M_{2n}(ℝ)`, represented as basepoint-dependent real bilinear
forms on the tangent space `M_{2n}(ℝ)`. -/
abbrev TwoForm (n : ℕ) : Type :=
  MatrixSpace n → MatrixSpace n →ₗ[ℝ] MatrixSpace n →ₗ[ℝ] ℝ

/-- Differential `1`-forms on `M_{2n}(ℝ)`, represented as basepoint-dependent real linear
functionals on `M_{2n}(ℝ)`. -/
abbrev OneForm (n : ℕ) : Type :=
  MatrixSpace n → MatrixSpace n →ₗ[ℝ] ℝ

/-- A smooth (`C^∞`) symplectic structure on `M_{2n}(ℝ)`: smooth in the basepoint, alternating,
pointwise nondegenerate, and closed (`dω = 0` in the cyclic Cartan form). -/
def IsSymplecticStructure (n : ℕ) (ω : TwoForm n) : Prop :=
  (∀ U V : MatrixSpace n, ContDiff ℝ (⊤ : ℕ∞) (fun X => ω X U V)) ∧
    (∀ X U : MatrixSpace n, ω X U U = 0) ∧
    (∀ X U : MatrixSpace n, (∀ V : MatrixSpace n, ω X U V = 0) → U = 0) ∧
    (∀ X U V W : MatrixSpace n,
      fderiv ℝ (fun Y => ω Y V W) X U +
        fderiv ℝ (fun Y => ω Y W U) X V +
        fderiv ℝ (fun Y => ω Y U V) X W = 0)

/-- Global exactness `ω = dα` of a differential `2`-form on `M_{2n}(ℝ)`. -/
def IsExactTwoForm (n : ℕ) (ω : TwoForm n) : Prop :=
  ∃ α : OneForm n,
    (∀ U : MatrixSpace n, ContDiff ℝ (⊤ : ℕ∞) (fun X => α X U)) ∧
      ∀ X U V : MatrixSpace n,
        ω X U V = fderiv ℝ (fun Y => α Y V) X U - fderiv ℝ (fun Y => α Y U) X V

/-- A differential `2`-form on `M_{2n}(ℝ)` has constant coefficients if `ω X` is independent
of the basepoint `X`. -/
def IsConstantTwoForm (n : ℕ) (ω : TwoForm n) : Prop :=
  ∀ X Y : MatrixSpace n, ω X = ω Y

/-- Global Poisson commutativity `{f, g}_ω = ω(X_f, X_g) = 0` on `M_{2n}(ℝ)`. -/
def PoissonCommute (n : ℕ) (ω : TwoForm n) (f g : MatrixSpace n → ℝ) : Prop :=
  ∀ X U V : MatrixSpace n,
    (∀ W : MatrixSpace n, ω X U W = fderiv ℝ f X W) →
    (∀ W : MatrixSpace n, ω X V W = fderiv ℝ g X W) →
    ω X U V = 0

/-- Local Poisson commutativity `{f, g}_ω = 0` on a subset `S ⊆ M_{2n}(ℝ)`. -/
def PoissonCommuteOn (n : ℕ) (ω : TwoForm n) (f g : MatrixSpace n → ℝ)
    (S : Set (MatrixSpace n)) : Prop :=
  ∀ X ∈ S, ∀ U V : MatrixSpace n,
    (∀ W : MatrixSpace n, ω X U W = fderiv ℝ f X W) →
    (∀ W : MatrixSpace n, ω X V W = fderiv ℝ g X W) →
    ω X U V = 0

/-- Liouville complete integrability of a Hamiltonian `H : M_{2n}(ℝ) → ℝ` with respect to `ω`:
existence of `2n² = (1/2) dim_ℝ M_{2n}(ℝ)` smooth functions including `H` that pairwise
Poisson-commute and have linearly independent differentials on a dense subset of `M_{2n}(ℝ)`. -/
def IsCompletelyIntegrable (n : ℕ) (ω : TwoForm n) (H : MatrixSpace n → ℝ) : Prop :=
  ∃ f : Fin (2 * n ^ 2) → MatrixSpace n → ℝ,
    (∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i)) ∧
      (∃ i₀, f i₀ = H) ∧
      (∀ i j, PoissonCommute n ω (f i) (f j)) ∧
      Dense {X : MatrixSpace n | LinearIndependent ℝ (fun i => fderiv ℝ (f i) X)}

/-- Polynomiality of a function `f : M_{2n}(ℝ) → ℝ` in the `4n²` matrix entries. -/
def IsPolynomialFunction (n : ℕ) (f : MatrixSpace n → ℝ) : Prop :=
  ∃ P : MvPolynomial (Fin (2 * n) × Fin (2 * n)) ℝ,
    ∀ X : MatrixSpace n, f X = MvPolynomial.eval (fun ij => X ij.1 ij.2) P

/-- Polynomial complete integrability of `H : M_{2n}(ℝ) → ℝ` with respect to `ω`, with
linearly independent differentials on an open dense subset of `M_{2n}(ℝ)`. -/
def IsPolynomiallyIntegrable (n : ℕ) (ω : TwoForm n) (H : MatrixSpace n → ℝ) : Prop :=
  ∃ f : Fin (2 * n ^ 2) → MatrixSpace n → ℝ,
    (∀ i, IsPolynomialFunction n (f i)) ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i)) ∧
      (∃ i₀, f i₀ = H) ∧
      (∀ i j, PoissonCommute n ω (f i) (f j)) ∧
      IsOpen {X : MatrixSpace n | LinearIndependent ℝ (fun i => fderiv ℝ (f i) X)} ∧
      Dense {X : MatrixSpace n | LinearIndependent ℝ (fun i => fderiv ℝ (f i) X)}

/-- Weak `C^1` complete integrability of `H` with respect to `ω` (requiring only `C^1`
integrals that commute with `H` and with each other, with densely independent differentials). -/
def IsC1CompletelyIntegrable (n : ℕ) (ω : TwoForm n) (H : MatrixSpace n → ℝ) : Prop :=
  ∃ f : Fin (2 * n ^ 2) → MatrixSpace n → ℝ,
    (∀ i, ContDiff ℝ 1 (f i)) ∧
      (∀ i, PoissonCommute n ω H (f i)) ∧
      (∀ i j, PoissonCommute n ω (f i) (f j)) ∧
      Dense {X : MatrixSpace n | LinearIndependent ℝ (fun i => fderiv ℝ (f i) X)}

/-- Block-diagonal standard symplectic matrix `J_{2n} = diag(J₂, …, J₂)` on `ℝ^{2n}`, where
`J₂ = [[0, 1], [-1, 0]]`. -/
def stdSympJ (n : ℕ) : MatrixSpace n :=
  Matrix.of fun i j =>
    if i.1 % 2 = 0 ∧ j.1 = i.1 + 1 then 1
    else if i.1 % 2 = 1 ∧ i.1 = j.1 + 1 then -1
    else 0

/-- Factorized constant `2`-form `ω_{B, Ω}(U, V) = tr(B U Ω Vᵀ)` on `M_{2n}(ℝ)`. -/
def factorizedTwoForm (n : ℕ) (B Ω : MatrixSpace n) : TwoForm n :=
  fun _ =>
    { toFun := fun U =>
        { toFun := fun V => (B * U * Ω * V.transpose).trace
          map_add' := fun V₁ V₂ =>
            (congrArg Matrix.trace
              ((congrArg (B * U * Ω * ·) (Matrix.transpose_add V₁ V₂)).trans
                (mul_add (B * U * Ω) V₁.transpose V₂.transpose))).trans
              (Matrix.trace_add _ _)
          map_smul' := fun c V =>
            (congrArg Matrix.trace
              ((congrArg (B * U * Ω * ·) (Matrix.transpose_smul c V)).trans
                (Matrix.mul_smul (B * U * Ω) c V.transpose))).trans
              (Matrix.trace_smul c _) }
      map_add' := fun U₁ U₂ => LinearMap.ext fun V =>
        (congrArg Matrix.trace
          ((congrArg (· * V.transpose)
            ((congrArg (· * Ω) (mul_add B U₁ U₂)).trans (add_mul _ _ Ω))).trans
            (add_mul _ _ V.transpose))).trans
          (Matrix.trace_add _ _)
      map_smul' := fun c U => LinearMap.ext fun V =>
        (congrArg Matrix.trace
          ((congrArg (· * V.transpose)
            ((congrArg (· * Ω) (Matrix.mul_smul B c U)).trans (Matrix.smul_mul c _ Ω))).trans
            (Matrix.smul_mul c _ V.transpose))).trans
          (Matrix.trace_smul c _) }

/-- Canonical Howe dual-pair constant symplectic structure `ω₁(U, V) = tr(U J_{2n} Vᵀ)`. -/
def canonicalSympForm (n : ℕ) : TwoForm n :=
  factorizedTwoForm n 1 (stdSympJ n)

/-- A differentiable trajectory `γ : ℝ → M_{2n}(ℝ)` satisfies Hamilton's equation
`ι_{γ'(t)} ω_{γ(t)} = dH_{γ(t)}` for all `t ∈ ℝ`. -/
def IsHamiltonianTrajectory (n : ℕ) (ω : TwoForm n) (H : MatrixSpace n → ℝ)
    (γ : ℝ → MatrixSpace n) : Prop :=
  Differentiable ℝ γ ∧ ∀ t : ℝ, ∀ V : MatrixSpace n,
    ω (γ t) (deriv γ t) V = fderiv ℝ H (γ t) V

/-- Pfaffian of a `2`-form `ω` at basepoint `0` on `M₂(ℝ)` with respect to the ordered basis
`(E₀₀, E₀₁, E₁₀, E₁₁)` (`det = x w - y z`). -/
def pfaffian2 (ω : TwoForm 1) : ℝ :=
  let e00 : MatrixSpace 1 := Matrix.single 0 0 1
  let e01 : MatrixSpace 1 := Matrix.single 0 1 1
  let e10 : MatrixSpace 1 := Matrix.single 1 0 1
  let e11 : MatrixSpace 1 := Matrix.single 1 1 1
  ω 0 e00 e01 * ω 0 e10 e11 - ω 0 e00 e10 * ω 0 e01 e11 + ω 0 e00 e11 * ω 0 e01 e10

/-- Linear Hamiltonian generator predicate `ω(L X, V) = dH_X(V)` on `M₂(ℝ)`. -/
def IsLinearHamiltonianGen (ω : TwoForm 1) (H : MatrixSpace 1 → ℝ)
    (L : MatrixSpace 1 →ₗ[ℝ] MatrixSpace 1) : Prop :=
  ∀ X V : MatrixSpace 1, ω X (L X) V = fderiv ℝ H X V

/-- Elliptic-elliptic spectral regime on `M₂(ℝ)`: `charpoly L = (X² + a²)(X² + b²)` with
`0 < a ≤ b` (four purely imaginary eigenvalues `± i a, ± i b`). -/
def IsEllipticElliptic (L : MatrixSpace 1 →ₗ[ℝ] MatrixSpace 1) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
    L.charpoly = (Polynomial.X ^ 2 + Polynomial.C (a ^ 2)) *
      (Polynomial.X ^ 2 + Polynomial.C (b ^ 2))

/-- Hyperbolic-hyperbolic spectral regime on `M₂(ℝ)`: `charpoly L = (X² - a²)(X² - b²)` with
`0 < a ≤ b` (four nonzero real eigenvalues `± a, ± b`). -/
def IsHyperbolicHyperbolic (L : MatrixSpace 1 →ₗ[ℝ] MatrixSpace 1) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
    L.charpoly = (Polynomial.X ^ 2 - Polynomial.C (a ^ 2)) *
      (Polynomial.X ^ 2 - Polynomial.C (b ^ 2))

/-- Focus-focus (loxodromic) spectral regime on `M₂(ℝ)`:
`charpoly L = ((X - α)² + β²)((X + α)² + β²)` with `α > 0, β > 0` (complex quartet `± α ± i β`). -/
def IsFocusFocus (L : MatrixSpace 1 →ₗ[ℝ] MatrixSpace 1) : Prop :=
  ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
    L.charpoly = ((Polynomial.X - Polynomial.C α) ^ 2 + Polynomial.C (β ^ 2)) *
      ((Polynomial.X + Polynomial.C α) ^ 2 + Polynomial.C (β ^ 2))

/-- Elliptic-hyperbolic (center-saddle) spectral regime on `M₂(ℝ)`:
`charpoly L = (X² + a²)(X² - b²)` with `a > 0, b > 0`. -/
def IsEllipticHyperbolic (L : MatrixSpace 1 →ₗ[ℝ] MatrixSpace 1) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    L.charpoly = (Polynomial.X ^ 2 + Polynomial.C (a ^ 2)) *
      (Polynomial.X ^ 2 - Polynomial.C (b ^ 2))

private lemma twoForm_skew {n : ℕ} {ω : TwoForm n}
    (halt : ∀ X U : MatrixSpace n, ω X U U = 0) (X U V : MatrixSpace n) :
    ω X U V = -ω X V U := by
  have h := halt X (U + V)
  simp only [map_add, LinearMap.add_apply, halt X U, halt X V, zero_add, add_zero] at h; linarith
private lemma exact_isClosed {n : ℕ} {α : OneForm n}
    (hsm : ∀ U : MatrixSpace n, ContDiff ℝ (⊤ : ℕ∞) (fun X => α X U))
    {ω : TwoForm n}
    (hω : ∀ X U V : MatrixSpace n,
      ω X U V = fderiv ℝ (fun Y => α Y V) X U - fderiv ℝ (fun Y => α Y U) X V) :
    (∀ U V : MatrixSpace n, ContDiff ℝ (⊤ : ℕ∞) (fun X => ω X U V)) ∧
      (∀ X U : MatrixSpace n, ω X U U = 0) ∧
      (∀ X U V W : MatrixSpace n,
        fderiv ℝ (fun Y => ω Y V W) X U +
          fderiv ℝ (fun Y => ω Y W U) X V +
          fderiv ℝ (fun Y => ω Y U V) X W = 0) := by
  have hfd_sm (V U : MatrixSpace n) :
      ContDiff ℝ (⊤ : ℕ∞) (fun X => fderiv ℝ (fun Y => α Y V) X U) :=
    ((hsm V).fderiv_right (by simp)).clm_apply contDiff_const
  have hsym (A U V X : MatrixSpace n) :
      fderiv ℝ (fun Y => fderiv ℝ (fun Z => α Z A) Y V) X U =
        fderiv ℝ (fun Y => fderiv ℝ (fun Z => α Z A) Y U) X V := by
    have hg := (hsm A).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    have h2 : IsSymmSndFDerivAt ℝ (fun Z => α Z A) X :=
      ((hsm A).contDiffAt).isSymmSndFDerivAt
        (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
    have happ (B C : MatrixSpace n) :
        fderiv ℝ (fun Y => fderiv ℝ (fun Z => α Z A) Y B) X C =
          fderiv ℝ (fderiv ℝ (fun Z => α Z A)) X C B := by
      have hd : HasFDerivAt (fun Y => fderiv ℝ (fun Z => α Z A) Y B)
          ((ContinuousLinearMap.apply ℝ ℝ B).comp (fderiv ℝ (fderiv ℝ (fun Z => α Z A)) X)) X :=
        (ContinuousLinearMap.apply ℝ ℝ B).hasFDerivAt.comp X
          (hg.differentiable (by simp) X).hasFDerivAt
      exact congrArg (fun L => L C) hd.fderiv
    rw [happ V U, happ U V]; exact h2.eq U V
  refine ⟨fun U V => by
      simp_rw [hω]; exact (hfd_sm V U).sub (hfd_sm U V),
    fun X U => by rw [hω, sub_self],
    fun X U V W => ?_⟩
  have hsub (A B C : MatrixSpace n) :
      fderiv ℝ (fun Y => ω Y A B) X C =
        fderiv ℝ (fun Y => fderiv ℝ (fun Z => α Z B) Y A) X C -
          fderiv ℝ (fun Y => fderiv ℝ (fun Z => α Z A) Y B) X C := by
    have heq : (fun Y => ω Y A B) =
        fun Y => fderiv ℝ (fun Z => α Z B) Y A - fderiv ℝ (fun Z => α Z A) Y B :=
      funext fun Y => hω Y A B
    rw [heq]
    exact congrArg (fun L => L C)
      (((hfd_sm B A).differentiable (by simp) X).hasFDerivAt.sub
        ((hfd_sm A B).differentiable (by simp) X).hasFDerivAt).fderiv
  rw [hsub V W U, hsub W U V, hsub U V W, hsym W U V, hsym U V W, hsym V W U]
  ring
private noncomputable def constLiouvilleOneForm (n : ℕ)
    (ω₀ : MatrixSpace n →ₗ[ℝ] MatrixSpace n →ₗ[ℝ] ℝ) : OneForm n :=
  fun X => ((1 / 2 : ℝ) • ω₀ X)
private lemma constant_isExact_and_closed {n : ℕ}
    (ω₀ : MatrixSpace n →ₗ[ℝ] MatrixSpace n →ₗ[ℝ] ℝ)
    (halt : ∀ U, ω₀ U U = 0)
    (hnd : ∀ U, (∀ V, ω₀ U V = 0) → U = 0) :
    IsSymplecticStructure n (fun _ => ω₀) ∧ IsExactTwoForm n (fun _ => ω₀) ∧
      IsConstantTwoForm n (fun _ => ω₀) := by
  have hsk (U V : MatrixSpace n) : ω₀ U V = -ω₀ V U :=
    twoForm_skew (ω := fun _ => ω₀) (fun _ => halt) 0 U V
  have hex : IsExactTwoForm n (fun _ => ω₀) := by
    refine ⟨constLiouvilleOneForm n ω₀, fun U => ?_, fun X U V => ?_⟩
    · change ContDiff ℝ (⊤ : ℕ∞) (fun X => ((1 / 2 : ℝ) • (ω₀.flip U).toContinuousLinearMap) X)
      exact ContinuousLinearMap.contDiff _
    · have h1 : fderiv ℝ (fun Y => constLiouvilleOneForm n ω₀ Y V) X U = (1 / 2 : ℝ) * ω₀ U V :=
        congrArg (fun L => L U)
          (((1 / 2 : ℝ) • (ω₀.flip V).toContinuousLinearMap).hasFDerivAt (x := X)).fderiv
      have h2 : fderiv ℝ (fun Y => constLiouvilleOneForm n ω₀ Y U) X V = (1 / 2 : ℝ) * ω₀ V U :=
        congrArg (fun L => L V)
          (((1 / 2 : ℝ) • (ω₀.flip U).toContinuousLinearMap).hasFDerivAt (x := X)).fderiv
      rw [h1, h2, hsk V U]; ring
  obtain ⟨hsm, ha, hcl⟩ := exact_isClosed hex.choose_spec.1 hex.choose_spec.2
  exact ⟨⟨hsm, ha, fun _ => hnd, hcl⟩, hex, fun _ _ => rfl⟩
private lemma isotropic_two_mul_finrank_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (β : LinearMap.BilinForm ℝ E)
    (_halt : ∀ u, β u u = 0) (hnd : ∀ u, (∀ v, β u v = 0) → u = 0)
    (W : Submodule ℝ E) (hiso : ∀ u ∈ W, ∀ v ∈ W, β u v = 0) :
    2 * Module.finrank ℝ W ≤ Module.finrank ℝ E := by
  let res : E →ₗ[ℝ] Module.Dual ℝ W :=
    { toFun := fun x => (β x).comp W.subtype
      map_add' := fun x y => by ext w; simp
      map_smul' := fun c x => by ext w; simp }
  have hsurj : Function.Surjective res := by
    have hinj : Function.Injective β := fun u₁ u₂ h => sub_eq_zero.mp
      (hnd (u₁ - u₂) fun v => by simp [map_sub, LinearMap.congr_fun h v])
    have hbij : Function.Bijective β :=
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm).mp hinj⟩
    intro φ
    obtain ⟨f, hf⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
    obtain ⟨x, hx⟩ := hbij.2 (φ.comp f)
    refine ⟨x, LinearMap.ext fun w => ?_⟩
    have hw : f w = w := LinearMap.congr_fun hf w
    simp [res, hx, hw]
  have hle : W ≤ LinearMap.ker res := fun u hu =>
    LinearMap.ext fun ⟨v, hv⟩ => hiso u hu v hv
  have hdim := LinearMap.finrank_range_add_finrank_ker res
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq] at hdim
  have hk : Module.finrank ℝ W ≤ Module.finrank ℝ (LinearMap.ker res) :=
    Submodule.finrank_mono hle
  omega
private lemma trace_mul_transpose_eq_zero_iff {m : Type*} [Fintype m]
    {A : Matrix m m ℝ} : (∀ V : Matrix m m ℝ, (A * V.transpose).trace = 0) ↔ A = 0 := by
  classical
  refine ⟨fun h => Matrix.ext fun i j => ?_, fun h V => by simp [h]⟩
  have h1 := h (Matrix.single i j 1)
  have hsum : (∑ r : m, ∑ c : m, if i = r ∧ j = c then A r c else 0) = A i j := by
    have hi (r : m) : (∑ c : m, if i = r ∧ j = c then A r c else 0) =
        if i = r then A r j else 0 := by by_cases hr : i = r <;> simp [hr]
    simp [hi]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.single_apply, mul_ite, mul_one, mul_zero] at h1
  exact hsum.symm.trans h1
private lemma trace_mul_eq_zero_of_symm_skew {m : Type*} [Fintype m]
    {S K : Matrix m m ℝ} (hS : S.transpose = S) (hK : K.transpose = -K) :
    (S * K).trace = 0 := by
  have h : (S * K).trace = -(S * K).trace := by
    calc (S * K).trace = (S * K).transpose.trace := (Matrix.trace_transpose _).symm
      _ = (K.transpose * S.transpose).trace := by rw [Matrix.transpose_mul]
      _ = (-K * S).trace := by rw [hK, hS]
      _ = -(K * S).trace := by rw [Matrix.neg_mul, Matrix.trace_neg]
      _ = -(S * K).trace := by rw [Matrix.trace_mul_comm]
  linarith
private lemma stdSympJ_props (n : ℕ) :
    (stdSympJ n).transpose = -stdSympJ n ∧
      stdSympJ n * stdSympJ n = -1 ∧
      (stdSympJ n).transpose * stdSympJ n = 1 ∧
      stdSympJ n * (stdSympJ n).transpose = 1 ∧
      IsUnit (stdSympJ n).det := by
  have hJe {a b : Fin (2 * n)} (ha : a.1 % 2 = 0) :
      stdSympJ n a b = if b.1 = a.1 + 1 then 1 else 0 := by
    simp [stdSympJ, ha]
  have hJo {a b : Fin (2 * n)} (ha : ¬ a.1 % 2 = 0) :
      stdSympJ n a b = if a.1 = b.1 + 1 then -1 else 0 := by
    have h1 : a.1 % 2 = 1 := by omega
    simp [stdSympJ, h1]
  have htr : (stdSympJ n).transpose = -stdSympJ n := Matrix.ext fun i j => by
    rw [Matrix.transpose_apply, Matrix.neg_apply]
    by_cases hj : j.1 % 2 = 0 <;> by_cases hi : i.1 % 2 = 0
    · rw [hJe hj, hJe hi, if_neg (by omega), if_neg (by omega), neg_zero]
    · rw [hJe hj, hJo hi]
      by_cases e : i.1 = j.1 + 1
      · rw [if_pos e, if_pos e, neg_neg]
      · rw [if_neg e, if_neg e, neg_zero]
    · rw [hJo hj, hJe hi]
      by_cases e : j.1 = i.1 + 1
      · rw [if_pos e, if_pos e]
      · rw [if_neg e, if_neg e, neg_zero]
    · rw [hJo hj, hJo hi, if_neg (by omega), if_neg (by omega), neg_zero]
  have hsq : stdSympJ n * stdSympJ n = -1 := Matrix.ext fun i j => by
    rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply]
    by_cases he : i.1 % 2 = 0
    · have h1 : i.1 + 1 < 2 * n := by have := i.2; omega
      let m : Fin (2 * n) := ⟨i.1 + 1, h1⟩
      rw [Finset.sum_eq_single m
        (fun k _ hk => by
          rw [hJe he, if_neg (show k.1 ≠ i.1 + 1 from fun e => hk (Fin.ext e)), zero_mul])
        (fun hc => (hc (Finset.mem_univ _)).elim),
        hJe he, if_pos rfl, one_mul, hJo (show ¬ m.1 % 2 = 0 by dsimp [m]; omega)]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl]
      · rw [if_neg hij, if_neg (show m.1 ≠ j.1 + 1 by
          have : i.1 ≠ j.1 := fun e => hij (Fin.ext e); dsimp [m]; omega), neg_zero]
    · have h1 : i.1 - 1 < 2 * n := by have := i.2; omega
      let m : Fin (2 * n) := ⟨i.1 - 1, h1⟩
      rw [Finset.sum_eq_single m
        (fun k _ hk => by
          rw [hJo he, if_neg (show i.1 ≠ k.1 + 1 from fun e => hk (Fin.ext (by dsimp [m]; omega))),
            zero_mul])
        (fun hc => (hc (Finset.mem_univ _)).elim),
        hJo he, if_pos (by dsimp [m]; omega), hJe (show m.1 % 2 = 0 by dsimp [m]; omega)]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos (by dsimp [m]; omega), mul_one]
      · rw [if_neg hij, if_neg (show j.1 ≠ m.1 + 1 by
          have : i.1 ≠ j.1 := fun e => hij (Fin.ext e); dsimp [m]; omega), mul_zero, neg_zero]
  have h1 : (stdSympJ n).transpose * stdSympJ n = 1 := by
    rw [htr, Matrix.neg_mul, hsq, neg_neg]
  have h2 : stdSympJ n * (stdSympJ n).transpose = 1 := by
    rw [htr, Matrix.mul_neg, hsq, neg_neg]
  have hu : IsUnit (stdSympJ n).det := isUnit_iff_ne_zero.mpr fun h0 => by
    have := congrArg Matrix.det h1
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  exact ⟨htr, hsq, h1, h2, hu⟩
private lemma factorizedTwoForm_isSymplectic {n : ℕ} {B Ω : MatrixSpace n}
    (hBs : B.transpose = B) (hBu : IsUnit B.det)
    (hΩs : Ω.transpose = -Ω) (hΩu : IsUnit Ω.det) :
    IsSymplecticStructure n (factorizedTwoForm n B Ω) ∧
      IsExactTwoForm n (factorizedTwoForm n B Ω) ∧
      IsConstantTwoForm n (factorizedTwoForm n B Ω) := by
  refine constant_isExact_and_closed ((factorizedTwoForm n B Ω) 0) (fun U => ?_) (fun U h => ?_)
  · change (B * U * Ω * U.transpose).trace = 0
    rw [show B * U * Ω * U.transpose = B * (U * Ω * U.transpose) by simp [Matrix.mul_assoc]]
    refine trace_mul_eq_zero_of_symm_skew hBs ?_
    simp [Matrix.transpose_mul, hΩs, Matrix.mul_assoc]
  · have h0 : B * U * Ω = 0 := trace_mul_transpose_eq_zero_iff.mp h
    have h1 : U * Ω = 0 := by
      simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul B hBu] using congrArg (B⁻¹ * ·) h0
    simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv Ω hΩu] using congrArg (· * Ω⁻¹) h1
private lemma factorizedTwoForm_poissonCommute {n : ℕ} {B Ω : MatrixSpace n}
    (hBs : B.transpose = B) (hBu : IsUnit B.det)
    (hΩs : Ω.transpose = -Ω) (hΩu : IsUnit Ω.det)
    {f g : MatrixSpace n → ℝ} {Gf Gg : MatrixSpace n → MatrixSpace n}
    (hf : ∀ X W, fderiv ℝ f X W = (Gf X * W.transpose).trace)
    (hg : ∀ X W, fderiv ℝ g X W = (Gg X * W.transpose).trace)
    (hcomm : ∀ X, (B⁻¹ * Gf X * Ω⁻¹ * (Gg X).transpose).trace = 0) :
    PoissonCommute n (factorizedTwoForm n B Ω) f g := by
  have hnd := (factorizedTwoForm_isSymplectic hBs hBu hΩs hΩu).1.2.2.1
  have hΩi : Ω⁻¹.transpose = -Ω⁻¹ := by
    have h1 : Ω.transpose * Ω⁻¹.transpose = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul Ω hΩu, Matrix.transpose_one]
    rw [hΩs, Matrix.neg_mul] at h1
    have h2 := congrArg (Ω⁻¹ * ·) (neg_eq_iff_eq_neg.mp h1)
    simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul Ω hΩu] using h2
  intro X U V hU hV
  have hUe : U = B⁻¹ * Gf X * Ω⁻¹ := sub_eq_zero.mp (hnd X (U - B⁻¹ * Gf X * Ω⁻¹) fun W => by
    simp only [map_sub, LinearMap.sub_apply, hU W, hf X W]
    change (Gf X * W.transpose).trace - (B * (B⁻¹ * Gf X * Ω⁻¹) * Ω * W.transpose).trace = 0
    have hb : B * (B⁻¹ * Gf X * Ω⁻¹) * Ω = Gf X := by
      calc B * (B⁻¹ * Gf X * Ω⁻¹) * Ω = (B * B⁻¹) * Gf X * (Ω⁻¹ * Ω) := by simp [Matrix.mul_assoc]
        _ = Gf X := by rw [Matrix.mul_nonsing_inv B hBu, Matrix.nonsing_inv_mul Ω hΩu]; simp
    rw [hb, sub_self])
  have hVe : V = B⁻¹ * Gg X * Ω⁻¹ := sub_eq_zero.mp (hnd X (V - B⁻¹ * Gg X * Ω⁻¹) fun W => by
    simp only [map_sub, LinearMap.sub_apply, hV W, hg X W]
    change (Gg X * W.transpose).trace - (B * (B⁻¹ * Gg X * Ω⁻¹) * Ω * W.transpose).trace = 0
    have hb : B * (B⁻¹ * Gg X * Ω⁻¹) * Ω = Gg X := by
      calc B * (B⁻¹ * Gg X * Ω⁻¹) * Ω = (B * B⁻¹) * Gg X * (Ω⁻¹ * Ω) := by simp [Matrix.mul_assoc]
        _ = Gg X := by rw [Matrix.mul_nonsing_inv B hBu, Matrix.nonsing_inv_mul Ω hΩu]; simp
    rw [hb, sub_self])
  have hBi : B⁻¹.transpose = B⁻¹ := by
    have h1 : B.transpose * B⁻¹.transpose = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul B hBu, Matrix.transpose_one]
    rw [hBs] at h1
    simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul B hBu] using congrArg (B⁻¹ * ·) h1
  rw [hUe, hVe]
  change (B * (B⁻¹ * Gf X * Ω⁻¹) * Ω * (B⁻¹ * Gg X * Ω⁻¹).transpose).trace = 0
  have hsimp : B * (B⁻¹ * Gf X * Ω⁻¹) * Ω * (B⁻¹ * Gg X * Ω⁻¹).transpose =
      -((Gf X * Ω⁻¹ * (Gg X).transpose) * B⁻¹) := by
    have hb : B * (B⁻¹ * Gf X * Ω⁻¹) * Ω = Gf X := by
      calc B * (B⁻¹ * Gf X * Ω⁻¹) * Ω = (B * B⁻¹) * Gf X * (Ω⁻¹ * Ω) := by simp [Matrix.mul_assoc]
        _ = Gf X := by rw [Matrix.mul_nonsing_inv B hBu, Matrix.nonsing_inv_mul Ω hΩu]; simp
    rw [hb]; simp [Matrix.transpose_mul, hΩi, hBi, Matrix.mul_assoc]
  rw [hsimp, Matrix.trace_neg, neg_eq_zero, Matrix.trace_mul_comm]
  simpa [Matrix.mul_assoc] using hcomm X
private lemma contDiff_mvPolynomial_eval {m : Type*} [Fintype m]
    (P : MvPolynomial (m × m) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun X : Matrix m m ℝ => MvPolynomial.eval (fun ij => X ij.1 ij.2) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Matrix m m ℝ => a))
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p ij hp =>
    have hcoord : ContDiff ℝ (⊤ : ℕ∞) (fun X : Matrix m m ℝ => X ij.1 ij.2) := by
      let l : Matrix m m ℝ →L[ℝ] ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun X => X ij.1 ij.2
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
      exact l.contDiff
    simpa only [map_mul, MvPolynomial.eval_X] using hp.mul hcoord
private lemma hasFDerivAt_matrix_det {k : ℕ} (X : Matrix (Fin k) (Fin k) ℝ) :
    ∀ U : Matrix (Fin k) (Fin k) ℝ,
      fderiv ℝ (Matrix.det : Matrix (Fin k) (Fin k) ℝ → ℝ) X U =
        ((Matrix.adjugate X).transpose * U.transpose).trace := by
  have hdet_poly : ∃ P : MvPolynomial (Fin k × Fin k) ℝ,
      ∀ Y : Matrix (Fin k) (Fin k) ℝ,
        Y.det = MvPolynomial.eval (fun ij => Y ij.1 ij.2) P :=
    ⟨∑ σ : Equiv.Perm (Fin k),
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin k, MvPolynomial.X (σ i, i),
     fun Y => by simp [Matrix.det_apply, map_sum, map_prod, Units.smul_def, zsmul_eq_mul]⟩
  obtain ⟨P, hP⟩ := hdet_poly
  have hdiff : DifferentiableAt ℝ (Matrix.det : Matrix (Fin k) (Fin k) ℝ → ℝ) X := by
    have heq : (Matrix.det : Matrix (Fin k) (Fin k) ℝ → ℝ) =
        fun Y => MvPolynomial.eval (fun ij => Y ij.1 ij.2) P := funext hP
    rw [heq]; exact (contDiff_mvPolynomial_eval P).differentiable (by simp) X
  have hsingle (i j : Fin k) :
      fderiv ℝ (Matrix.det : Matrix (Fin k) (Fin k) ℝ → ℝ) X (Matrix.single i j 1) =
        Matrix.adjugate X j i := by
    cases k with
    | zero => exact Fin.elim0 i
    | succ m =>
      have hline (t : ℝ) : (X + t • Matrix.single i j 1).det =
          X.det + t * Matrix.adjugate X j i := by
        have h1 := Matrix.det_updateRow_add X i (fun c => if c = j then t else 0)
        have hupd : X.updateRow i (X i + fun c => if c = j then t else 0) =
            X + t • Matrix.single i j 1 := Matrix.ext fun r c => by
          by_cases hr : r = i
          · subst hr; by_cases hc : c = j <;>
              simp [Matrix.updateRow_self, Matrix.single_apply, hc, eq_comm]
          · have hir : i ≠ r := Ne.symm hr
            by_cases hc : c = j <;> simp [Matrix.updateRow_ne hr, hir, hc]
        have hself : X.updateRow i (X i) = X := Matrix.updateRow_eq_self X i
        rw [← hupd, add_comm (X i), h1, hself, add_comm]; congr 1
        have h2 := Matrix.det_updateRow_smul X i t (Pi.single j (1 : ℝ))
        have heq2 : (fun c => if c = j then t else (0 : ℝ)) = t • Pi.single j (1 : ℝ) := by
          ext c; by_cases hc : c = j <;> simp [hc]
        rw [heq2, h2, Matrix.adjugate_apply]
      have hd1 : HasDerivAt (fun t : ℝ => (X + t • Matrix.single i j 1).det)
          (fderiv ℝ (Matrix.det : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ → ℝ) X
            (Matrix.single i j 1)) 0 := by
        have hcurve : HasDerivAt (fun t : ℝ => X + t • Matrix.single i j 1)
            (Matrix.single i j 1) 0 :=
          hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun b => by
            simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, id_eq, one_mul,
              zero_add] using ((hasDerivAt_id (0 : ℝ)).mul_const
                (Matrix.single i j (1 : ℝ) a b)).const_add (X a b)
        have hdf : HasFDerivAt (Matrix.det : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ → ℝ)
            (fderiv ℝ (Matrix.det : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ → ℝ) X)
            (X + (0 : ℝ) • Matrix.single i j 1) := by
          simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
        exact hdf.comp_hasDerivAt (0 : ℝ) hcurve
      have hd2 : HasDerivAt (fun t : ℝ => X.det + t * Matrix.adjugate X j i)
          (Matrix.adjugate X j i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Matrix.adjugate X j i)).const_add X.det
      simp_rw [hline] at hd1
      exact hd1.unique hd2
  intro U
  have hU : U = ∑ i : Fin k, ∑ j : Fin k, U i j • Matrix.single i j 1 := Matrix.ext fun r c => by
    have hs : (∑ i : Fin k, ∑ j : Fin k, if i = r ∧ j = c then U i j else 0) = U r c := by
      have hi (i : Fin k) : (∑ j : Fin k, if i = r ∧ j = c then U i j else 0) =
          if i = r then U i c else 0 := by by_cases hr : i = r <;> simp [hr]
      simp [hi]
    rw [← hs]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
  conv_lhs => rw [hU]
  simp only [map_sum, map_smul, smul_eq_mul, hsingle, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
private lemma isOpen_and_dense_of_poly_ne_zero {m : Type*}
    {f : Matrix m m ℝ → ℝ}
    (hpoly : ∃ P : MvPolynomial (m × m) ℝ,
      ∀ X, f X = MvPolynomial.eval (fun ij => X ij.1 ij.2) P)
    {X₀ : Matrix m m ℝ} (hne : f X₀ ≠ 0) :
    IsOpen {X : Matrix m m ℝ | f X ≠ 0} ∧ Dense {X : Matrix m m ℝ | f X ≠ 0} := by
  obtain ⟨P, hP⟩ := hpoly
  have hcont : Continuous f := by
    have hpc (R : MvPolynomial (m × m) ℝ) :
        Continuous (fun X : Matrix m m ℝ => MvPolynomial.eval (fun ij => X ij.1 ij.2) R) := by
      induction R using MvPolynomial.induction_on with
      | C a => simpa using (continuous_const : Continuous fun _ : Matrix m m ℝ => a)
      | add p q hp hq =>
        have he : (fun X : Matrix m m ℝ => MvPolynomial.eval (fun ij => X ij.1 ij.2) (p + q)) =
            fun X => MvPolynomial.eval (fun ij => X ij.1 ij.2) p +
              MvPolynomial.eval (fun ij => X ij.1 ij.2) q := funext fun _ => map_add _ _ _
        rw [he]; exact hp.add hq
      | mul_X p ij hp =>
        have he : (fun X : Matrix m m ℝ =>
            MvPolynomial.eval (fun ij => X ij.1 ij.2) (p * MvPolynomial.X ij)) =
            fun X => MvPolynomial.eval (fun ij => X ij.1 ij.2) p * X ij.1 ij.2 :=
          funext fun _ => by simp
        rw [he]; exact hp.mul ((continuous_apply ij.2).comp (continuous_apply ij.1))
    exact (funext hP) ▸ hpc P
  refine ⟨isOpen_ne.preimage hcont, fun X => mem_closure_iff_nhds.mpr fun U hU => ?_⟩
  let q : Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C
      (fun ij : m × m => Polynomial.C (X ij.1 ij.2) +
        Polynomial.C (X₀ ij.1 ij.2 - X ij.1 ij.2) * Polynomial.X) P
  have hq_eval (t : ℝ) : q.eval t = f (X + t • (X₀ - X)) := by
    rw [hP]
    have hind : ∀ R : MvPolynomial (m × m) ℝ,
        (MvPolynomial.eval₂Hom Polynomial.C
          (fun ij : m × m => Polynomial.C (X ij.1 ij.2) +
            Polynomial.C (X₀ ij.1 ij.2 - X ij.1 ij.2) * Polynomial.X) R).eval t =
          MvPolynomial.eval (fun ij => (X + t • (X₀ - X)) ij.1 ij.2) R := fun R => by
      induction R using MvPolynomial.induction_on with
      | C a => simp
      | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, Polynomial.eval_add, h₁, h₂]
      | mul_X p₁ ij h₁ =>
        rw [map_mul, map_mul, Polynomial.eval_mul, h₁, MvPolynomial.eval₂Hom_X',
          MvPolynomial.eval_X]
        simp [smul_eq_mul, mul_comm t]
    exact hind P
  have hq_ne : q ≠ 0 := fun h0 => hne (by
    have h1 := hq_eval 1; rw [one_smul, add_sub_cancel, h0, Polynomial.eval_zero] at h1
    exact h1.symm)
  have hfin : {t : ℝ | q.eval t = 0}.Finite :=
    q.roots.toFinset.finite_toSet.subset fun t ht =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr ht)
  have hγ : Continuous (fun t : ℝ => X + t • (X₀ - X)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hmem : (fun t : ℝ => X + t • (X₀ - X)) ⁻¹' U ∈ nhds (0 : ℝ) :=
    hγ.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hmem
  obtain ⟨t, ⟨ht0, htδ⟩, htnz⟩ := ((Set.Ioo_infinite hδ).sdiff hfin).nonempty
  have hbt : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htδ
  exact ⟨X + t • (X₀ - X), hsub hbt, fun h0 => htnz (by rw [Set.mem_ofPred_eq, hq_eval, h0])⟩
private lemma contDiff_matrix_entry {m k : Type*} [Fintype m] [Fintype k] (r : m) (c : k) :
    ContDiff ℝ (⊤ : ℕ∞) (fun M : Matrix m k ℝ => M r c) :=
  (contDiff_apply ℝ ℝ c).comp (contDiff_apply ℝ (k → ℝ) r)
private lemma contDiff_det_matrix {m : Type*} [Fintype m] [DecidableEq m] :
    ContDiff ℝ (⊤ : ℕ∞) (Matrix.det : Matrix m m ℝ → ℝ) := by
  have heq : (Matrix.det : Matrix m m ℝ → ℝ) = fun M =>
      ∑ σ : Equiv.Perm m, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M (σ i) i :=
    funext fun M => by
      rw [Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ => ?_
      simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact ContDiff.sum fun σ _ => contDiff_const.mul
    (contDiff_prod fun i _ => contDiff_matrix_entry (σ i) i)
private lemma contDiff_adjugate_apply {m : Type*} [Fintype m] [DecidableEq m] (i j : m) :
    ContDiff ℝ (⊤ : ℕ∞) (fun M : Matrix m m ℝ => M.adjugate i j) := by
  have heq : (fun M : Matrix m m ℝ => M.adjugate i j) =
      fun M => (Matrix.updateRow M j (Pi.single i 1)).det :=
    funext fun M => by simp [Matrix.adjugate_apply]
  rw [heq]
  refine contDiff_det_matrix.comp (contDiff_pi.mpr fun r => contDiff_pi.mpr fun c => ?_)
  by_cases hr : r = j
  · subst hr; simpa [Matrix.updateRow_self] using contDiff_const
  · simpa [Matrix.updateRow_ne hr] using contDiff_matrix_entry r c
private lemma isOpen_linearIndependent_fderiv {n k : ℕ} {f : Fin k → MatrixSpace n → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (f i)) :
    IsOpen {X : MatrixSpace n | LinearIndependent ℝ (fun i => fderiv ℝ (f i) X)} := by
  let toVec : (MatrixSpace n →L[ℝ] ℝ) →ₗ[ℝ] (Fin (2 * n) × Fin (2 * n) → ℝ) :=
    { toFun := fun L ij => L (Matrix.single ij.1 ij.2 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective toVec := fun L₁ L₂ h => ContinuousLinearMap.ext fun U => by
    have hU : U = ∑ i, ∑ j, U i j • Matrix.single i j 1 := Matrix.ext fun r c => by
      have hs : (∑ i : Fin (2 * n), ∑ j : Fin (2 * n),
          if i = r ∧ j = c then U i j else 0) = U r c := by
        have hi (i : Fin (2 * n)) : (∑ j : Fin (2 * n), if i = r ∧ j = c then U i j else 0) =
            if i = r then U i c else 0 := by by_cases hr : i = r <;> simp [hr]
        simp [hi]
      rw [← hs]
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
    rw [hU]; simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (U i j • ·) (congrFun h (i, j))
  have hiff (X : MatrixSpace n) :
      LinearIndependent ℝ (fun i => fderiv ℝ (f i) X) ↔
        LinearIndependent ℝ (fun i => toVec (fderiv ℝ (f i) X)) :=
    ⟨fun h => h.map' toVec (LinearMap.ker_eq_bot.mpr hinj), fun h => h.of_comp toVec⟩
  have hg : Continuous (fun X (i : Fin k) => toVec (fderiv ℝ (f i) X)) :=
    continuous_pi fun i => continuous_pi fun ij =>
      ((hf i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ho : IsOpen {v : Fin k → (Fin (2 * n) × Fin (2 * n) → ℝ) | LinearIndependent ℝ v} :=
    isOpen_setOfPred_linearIndependent
  have hpre : {X : MatrixSpace n | LinearIndependent ℝ (fun i => fderiv ℝ (f i) X)} =
      (fun X (i : Fin k) => toVec (fderiv ℝ (f i) X)) ⁻¹'
        {v | LinearIndependent ℝ v} := Set.ext hiff
  rw [hpre]; exact ho.preimage hg
private def projMat (n r : ℕ) : MatrixSpace n :=
  Matrix.diagonal fun i => if i.1 < r then 1 else 0
private def blockSympE (n k : ℕ) : MatrixSpace n :=
  Matrix.of fun i j =>
    if i.1 = 2 * k - 2 ∧ j.1 = 2 * k - 1 then 1
    else if i.1 = 2 * k - 1 ∧ j.1 = 2 * k - 2 then -1
    else 0
private def leftMomTrunc (n : ℕ) (ε : Fin (2 * n) → ℝ) (r : ℕ) (X : MatrixSpace n) :
    MatrixSpace n :=
  projMat n r * (X * stdSympJ n * X.transpose) * projMat n r * Matrix.diagonal ε
private def rightMomTrunc (n : ℕ) (ε : Fin (2 * n) → ℝ) (k : ℕ) (X : MatrixSpace n) :
    MatrixSpace n :=
  projMat n (2 * k) * (X.transpose * Matrix.diagonal ε * X) * projMat n (2 * k) * stdSympJ n
private def soCasimir (n : ℕ) (ε : Fin (2 * n) → ℝ) (r d : ℕ) (X : MatrixSpace n) : ℝ :=
  (leftMomTrunc n ε r X ^ (2 * d)).trace
private def spCasimir (n : ℕ) (ε : Fin (2 * n) → ℝ) (k d : ℕ) (X : MatrixSpace n) : ℝ :=
  (rightMomTrunc n ε k X ^ (2 * d)).trace
private def spShift (n : ℕ) (ε : Fin (2 * n) → ℝ) (k d : ℕ) (X : MatrixSpace n) : ℝ :=
  (rightMomTrunc n ε k X ^ (2 * d - 1) * blockSympE n k).trace
private abbrev IntLabel (n : ℕ) : Type :=
  Unit ⊕
    (Σ r : {r : Fin (2 * n) // 2 ≤ r.1}, Fin (r.1.1 / 2)) ⊕
    Fin (n - 1) ⊕
    (Σ k : Fin (n - 1), Fin (k.1 + 1)) ⊕
    (Σ k : Fin n, Fin (k.1 + 1))
private lemma card_intLabel {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (IntLabel n) = 2 * n ^ 2 := by
  have hso : ∑ r : Fin (2 * n), (if 2 ≤ r.1 then r.1 / 2 else 0) = n * (n - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun r => if 2 ≤ r then r / 2 else 0) (2 * n)]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction m with
    | zero => simp [Finset.sum_range_succ]
    | succ k ih =>
      have heq : 2 * (1 + (k + 1)) = 2 * (1 + k) + 2 := by omega
      rw [heq, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have h1 : 2 ≤ 2 * (1 + k) := by omega
      have h2 : 2 ≤ 2 * (1 + k) + 1 := by omega
      have d1 : (2 * (1 + k)) / 2 = 1 + k := by omega
      have d2 : (2 * (1 + k) + 1) / 2 = 1 + k := by omega
      simp only [h1, h2, ↓reduceIte, d1, d2]
      rw [show 1 + (k + 1) - 1 = 1 + k by omega, show 1 + k - 1 = k by omega]
      ring
  have hsub_so : Fintype.card (Σ r : {r : Fin (2 * n) // 2 ≤ r.1}, Fin (r.1.1 / 2)) =
      n * (n - 1) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [← hso]
    have hfilt : (∑ r : Fin (2 * n), if 2 ≤ r.1 then r.1 / 2 else 0) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin (2 * n) => 2 ≤ r.1), r.1 / 2 := by
      rw [Finset.sum_filter]
    rw [hfilt]
    exact Finset.sum_bij (fun r _ => r.1)
      (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun r hr => ⟨⟨r, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have htri (m : ℕ) : Fintype.card (Σ k : Fin m, Fin (k.1 + 1)) = m * (m + 1) / 2 := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun k => k + 1) m]
    induction m with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, ih]
      rcases Nat.even_mul_succ_self t with ⟨a, ha⟩
      rw [ha, show (a + a) / 2 = a by omega,
        show (t + 1) * (t + 1 + 1) = 2 * (a + t + 1) by linarith]
      omega
  dsimp only [IntLabel]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, hsub_so, htri]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : 1 + m - 1 = m := by omega
  rw [h1]
  have hsum : m * (m + 1) / 2 + (1 + m) * (1 + m + 1) / 2 = (m + 1) ^ 2 := by
    rcases Nat.even_mul_succ_self m with ⟨a, ha⟩
    rcases Nat.even_mul_succ_self (m + 1) with ⟨b, hb⟩
    rw [show 1 + m = m + 1 by omega, ha, hb, show (a + a) / 2 = a by omega,
      show (b + b) / 2 = b by omega]
    linarith [show m * (m + 1) + (m + 1) * (m + 2) = 2 * (m + 1) ^ 2 by ring]
  linarith [show (1 + m) * m = m * (m + 1) by ring,
    show 2 * (1 + m) ^ 2 = 1 + m * (m + 1) + m + (m + 1) ^ 2 by ring]
private def signedIntegral (n : ℕ) (ε : Fin (2 * n) → ℝ) :
    IntLabel n → MatrixSpace n → ℝ
  | Sum.inl () => Matrix.det
  | Sum.inr (Sum.inl ⟨r, d⟩) => soCasimir n ε r.1.1 (d.1 + 1)
  | Sum.inr (Sum.inr (Sum.inl d)) => soCasimir n ε (2 * n) (d.1 + 1)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨k, d⟩))) => spCasimir n ε (k.1 + 1) (d.1 + 1)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨k, d⟩))) => spShift n ε (k.1 + 1) (d.1 + 1)
private lemma isPoly_matrix_entries {n : ℕ} {F : MatrixSpace n → MatrixSpace n}
    (hF : ∀ i j, IsPolynomialFunction n (fun X => F X i j)) :
    IsPolynomialFunction n (fun X => (F X).trace) := by
  choose P hP using hF
  exact ⟨∑ i : Fin (2 * n), P i i, fun X => by simp [Matrix.trace, map_sum, hP]⟩
private lemma isPoly_mat_mul {n : ℕ} {F G : MatrixSpace n → MatrixSpace n}
    (hF : ∀ i j, IsPolynomialFunction n (fun X => F X i j))
    (hG : ∀ i j, IsPolynomialFunction n (fun X => G X i j)) :
    ∀ i j, IsPolynomialFunction n (fun X => (F X * G X) i j) := by
  choose PF hPF using hF; choose PG hPG using hG
  exact fun i j => ⟨∑ k, PF i k * PG k j, fun X => by
    simp [Matrix.mul_apply, map_sum, map_mul, hPF, hPG]⟩
private lemma isPoly_mat_pow {n : ℕ} {F : MatrixSpace n → MatrixSpace n}
    (hF : ∀ i j, IsPolynomialFunction n (fun X => F X i j)) (m : ℕ) :
    ∀ i j, IsPolynomialFunction n (fun X => (F X ^ m) i j) := by
  induction m with
  | zero => exact fun i j => ⟨MvPolynomial.C ((1 : MatrixSpace n) i j), fun _ => by simp⟩
  | succ t ih =>
    intro i j; simpa only [pow_succ] using isPoly_mat_mul ih hF i j
private lemma signedIntegral_isPoly_and_smooth {n : ℕ} (ε : Fin (2 * n) → ℝ) (idx : IntLabel n) :
    IsPolynomialFunction n (signedIntegral n ε idx) ∧
      ContDiff ℝ (⊤ : ℕ∞) (signedIntegral n ε idx) := by
  have hc (C : MatrixSpace n) : ∀ i j, IsPolynomialFunction n (fun _ => C i j) :=
    fun i j => ⟨MvPolynomial.C (C i j), fun _ => by simp⟩
  have hid : ∀ i j, IsPolynomialFunction n (fun X => X i j) :=
    fun i j => ⟨MvPolynomial.X (i, j), fun _ => by simp⟩
  have htr : ∀ i j, IsPolynomialFunction n (fun X => X.transpose i j) :=
    fun i j => ⟨MvPolynomial.X (j, i), fun _ => by simp⟩
  have hM (r : ℕ) : ∀ i j, IsPolynomialFunction n (fun X => leftMomTrunc n ε r X i j) :=
    isPoly_mat_mul (isPoly_mat_mul (isPoly_mat_mul (hc (projMat n r))
      (isPoly_mat_mul (isPoly_mat_mul hid (hc (stdSympJ n))) htr)) (hc (projMat n r)))
      (hc (Matrix.diagonal ε))
  have hA (k : ℕ) : ∀ i j, IsPolynomialFunction n (fun X => rightMomTrunc n ε k X i j) :=
    isPoly_mat_mul (isPoly_mat_mul (isPoly_mat_mul (hc (projMat n (2 * k)))
      (isPoly_mat_mul (isPoly_mat_mul htr (hc (Matrix.diagonal ε))) hid))
      (hc (projMat n (2 * k)))) (hc (stdSympJ n))
  have hp : IsPolynomialFunction n (signedIntegral n ε idx) := by
    rcases idx with ⟨⟩ | ⟨r, d⟩ | d | ⟨k, d⟩ | ⟨k, d⟩
    · exact ⟨∑ σ : Equiv.Perm (Fin (2 * n)),
        MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, MvPolynomial.X (σ i, i),
        fun X => by simp [signedIntegral, Matrix.det_apply, map_sum, map_prod,
          Units.smul_def, zsmul_eq_mul]⟩
    · exact isPoly_matrix_entries (isPoly_mat_pow (hM r.1.1) _)
    · exact isPoly_matrix_entries (isPoly_mat_pow (hM (2 * n)) _)
    · exact isPoly_matrix_entries (isPoly_mat_pow (hA (k.1 + 1)) _)
    · exact isPoly_matrix_entries (isPoly_mat_mul (isPoly_mat_pow (hA (k.1 + 1)) _) (hc _))
  refine ⟨hp, ?_⟩
  obtain ⟨P, hP⟩ := hp
  have heq : signedIntegral n ε idx = fun X => MvPolynomial.eval (fun ij => X ij.1 ij.2) P :=
    funext hP
  rw [heq]; exact contDiff_mvPolynomial_eval P
private lemma projMat_props (n r : ℕ) (ε : Fin (2 * n) → ℝ) :
    (projMat n r).transpose = projMat n r ∧
      projMat n r * projMat n r = projMat n r ∧
      projMat n r * Matrix.diagonal ε = Matrix.diagonal ε * projMat n r ∧
      (∀ s, r ≤ s → projMat n r * projMat n s = projMat n r ∧
        projMat n s * projMat n r = projMat n r) := by
  refine ⟨Matrix.diagonal_transpose _, ?_, ?_, fun s hrs => ⟨?_, ?_⟩⟩
  · ext i j; simp only [projMat, Matrix.diagonal_mul_diagonal]
    by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply_eq]; split_ifs <;> norm_num
    · simp [h]
  · simp [projMat, Matrix.diagonal_mul_diagonal, mul_comm]
  · ext i j; simp only [projMat, Matrix.diagonal_mul_diagonal]
    by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply_eq]
      split_ifs <;> first | (exfalso; omega) | norm_num
    · simp [h]
  · ext i j; simp only [projMat, Matrix.diagonal_mul_diagonal]
    by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply_eq]
      split_ifs <;> first | (exfalso; omega) | norm_num
    · simp [h]
private lemma s1_pJ (n k : ℕ) :
    projMat n (2 * k) * stdSympJ n = stdSympJ n * projMat n (2 * k) := by
  ext i j
  simp only [projMat, Matrix.diagonal_mul, Matrix.mul_diagonal, stdSympJ, Matrix.of_apply]
  split_ifs <;> first | (exfalso; omega) | norm_num
private lemma blockSympE_props (n k : ℕ) (hk1 : 1 ≤ k) :
    (blockSympE n k).transpose = -blockSympE n k ∧
      stdSympJ n * blockSympE n k = (stdSympJ n * blockSympE n k).transpose ∧
      projMat n (2 * k) * blockSympE n k = blockSympE n k ∧
      blockSympE n k * projMat n (2 * k) = blockSympE n k ∧
      (∀ j, j < k → projMat n (2 * j) * blockSympE n k = 0 ∧
        blockSympE n k * projMat n (2 * j) = 0) := by
  have htr : (blockSympE n k).transpose = -blockSympE n k := Matrix.ext fun i j => by
    simp only [Matrix.transpose_apply, Matrix.neg_apply, blockSympE, Matrix.of_apply]
    split_ifs <;> first | (exfalso; omega) | norm_num
  have hJE : stdSympJ n * blockSympE n k =
      Matrix.diagonal fun i => if i.1 = 2 * k - 2 ∨ i.1 = 2 * k - 1 then -1 else 0 := by
    have hJe {a b : Fin (2 * n)} (ha : a.1 % 2 = 0) :
        stdSympJ n a b = if b.1 = a.1 + 1 then 1 else 0 := by
      simp [stdSympJ, ha]
    have hJo {a b : Fin (2 * n)} (ha : ¬ a.1 % 2 = 0) :
        stdSympJ n a b = if a.1 = b.1 + 1 then -1 else 0 := by
      have h1 : a.1 % 2 = 1 := by omega
      simp [stdSympJ, h1]
    ext i j; rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases he : i.1 % 2 = 0
    · have h1 : i.1 + 1 < 2 * n := by have := i.2; omega
      let m : Fin (2 * n) := ⟨i.1 + 1, h1⟩
      rw [Finset.sum_eq_single m
        (fun c _ hc => by
          rw [hJe he, if_neg (show c.1 ≠ i.1 + 1 from fun e => hc (Fin.ext e)), zero_mul])
        (fun hc => (hc (Finset.mem_univ _)).elim),
        hJe he, if_pos rfl, one_mul, blockSympE, Matrix.of_apply,
        if_neg (show ¬ (m.1 = 2 * k - 2 ∧ j.1 = 2 * k - 1) by dsimp [m]; omega)]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl]
        by_cases hk : i.1 = 2 * k - 2
        · rw [if_pos ⟨by dsimp [m]; omega, hk⟩, if_pos (Or.inl hk)]
        · rw [if_neg (by dsimp [m]; omega), if_neg (by omega)]
      · have hne : i.1 ≠ j.1 := fun e => hij (Fin.ext e)
        rw [if_neg hij, if_neg (by dsimp [m]; omega)]
    · have h1 : i.1 - 1 < 2 * n := by have := i.2; omega
      let m : Fin (2 * n) := ⟨i.1 - 1, h1⟩
      rw [Finset.sum_eq_single m
        (fun c _ hc => by
          rw [hJo he, if_neg (show i.1 ≠ c.1 + 1 from fun e => hc (Fin.ext (by dsimp [m]; omega))),
            zero_mul])
        (fun hc => (hc (Finset.mem_univ _)).elim),
        hJo he, if_pos (by dsimp [m]; omega), blockSympE, Matrix.of_apply,
        if_neg (show ¬ (m.1 = 2 * k - 1 ∧ j.1 = 2 * k - 2) by dsimp [m]; omega)]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl]
        by_cases hk : i.1 = 2 * k - 1
        · rw [if_pos ⟨by dsimp [m]; omega, hk⟩, if_pos (Or.inr hk), mul_one]
        · rw [if_neg (by dsimp [m]; omega), if_neg (by omega), mul_zero]
      · have hne : i.1 ≠ j.1 := fun e => hij (Fin.ext e)
        rw [if_neg hij, if_neg (by dsimp [m]; omega), mul_zero]
  refine ⟨htr, by rw [hJE, Matrix.diagonal_transpose], ?_, ?_, fun j hjk => ⟨?_, ?_⟩⟩
  · ext i j; simp only [projMat, Matrix.diagonal_mul, blockSympE, Matrix.of_apply]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · ext i j; simp only [projMat, Matrix.mul_diagonal, blockSympE, Matrix.of_apply]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · ext i j
    simp only [projMat, Matrix.diagonal_mul, blockSympE, Matrix.of_apply, Matrix.zero_apply]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · ext i j
    simp only [projMat, Matrix.mul_diagonal, blockSympE, Matrix.of_apply, Matrix.zero_apply]
    split_ifs <;> first | (exfalso; omega) | norm_num
private lemma s1_ko {m : Type*} [Fintype m] [DecidableEq m]
    {K B : Matrix m m ℝ} (hK : K.transpose = -K) (hB : B.transpose = B)
    (hB2 : B * B = 1) (d : ℕ) (hd : 1 ≤ d) :
    ((K * B) ^ (2 * d - 1) * B).transpose = -((K * B) ^ (2 * d - 1) * B) := by
  have h1 : ∀ u : ℕ, B * (B * K) ^ (u + 1) = (K * B) ^ (u + 1) * B := fun u => by
    induction u with
    | zero =>
      simp only [zero_add, pow_one]
      rw [← Matrix.mul_assoc, hB2, Matrix.one_mul, Matrix.mul_assoc, hB2, Matrix.mul_one]
    | succ v hv =>
      rw [pow_succ (B * K) (v + 1), ← Matrix.mul_assoc, hv, pow_succ (K * B) (v + 1)]
      calc (K * B) ^ (v + 1) * B * (B * K)
          = (K * B) ^ (v + 1) * ((B * B) * K) := by simp only [Matrix.mul_assoc]
        _ = (K * B) ^ (v + 1) * (K * (B * B)) := by rw [hB2, Matrix.one_mul, Matrix.mul_one]
        _ = (K * B) ^ (v + 1) * (K * B) * B := by simp only [Matrix.mul_assoc]
  have h2 : ∀ u : ℕ, ((K * B) ^ u).transpose = (-1 : ℝ) ^ u • (B * K) ^ u := fun u => by
    induction u with
    | zero => simp
    | succ v hv =>
      rw [pow_succ, Matrix.transpose_mul, hv, Matrix.transpose_mul, hB, hK, Matrix.mul_neg,
        Matrix.neg_mul, Matrix.mul_smul, pow_succ (-1 : ℝ) v, mul_neg_one, neg_smul, ← pow_succ']
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [show 2 * (1 + t) - 1 = 2 * t + 1 by omega, Matrix.transpose_mul, hB, h2 (2 * t + 1),
    Odd.neg_one_pow ⟨t, rfl⟩, neg_one_smul, Matrix.mul_neg, h1 (2 * t)]
private lemma sym_skew_odd_pow {m : Type*} [Fintype m] [DecidableEq m]
    {S J : Matrix m m ℝ} (hS : S.transpose = S) (hJ : J.transpose = -J) (t : ℕ) :
    (J * (S * J) ^ (2 * t + 1)).transpose = J * (S * J) ^ (2 * t + 1) := by
  induction t with
  | zero => simp [Matrix.transpose_mul, hS, hJ, Matrix.mul_assoc]
  | succ s ih =>
    have h : J * (S * J) ^ (2 * (s + 1) + 1) =
        J * S * (J * (S * J) ^ (2 * s + 1)) * S * J := by
      rw [show 2 * (s + 1) + 1 = 1 + (2 * s + 1) + 1 by omega, pow_add, pow_add, pow_one]
      simp only [Matrix.mul_assoc]
    calc (J * (S * J) ^ (2 * (s + 1) + 1)).transpose
        = J.transpose * S.transpose * (J * (S * J) ^ (2 * s + 1)).transpose *
            S.transpose * J.transpose := by
          rw [h]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = J * (S * J) ^ (2 * (s + 1) + 1) := by
          rw [ih, hS, hJ, h]
          simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
private lemma sym_skew_shift_grad_sym {m : Type*} [Fintype m] [DecidableEq m]
    {S J E : Matrix m m ℝ} (hS : S.transpose = S) (hJ : J.transpose = -J)
    (hJE : (J * E).transpose = J * E) (t : ℕ) :
    (J * ∑ a ∈ Finset.range (2 * t + 1),
      (S * J) ^ a * E * (S * J) ^ (2 * t - a)).transpose =
      J * ∑ a ∈ Finset.range (2 * t + 1),
        (S * J) ^ a * E * (S * J) ^ (2 * t - a) := by
  have hterm (a : ℕ) (hle : a ≤ 2 * t) :
      (J * ((S * J) ^ a * E * (S * J) ^ (2 * t - a))).transpose =
        J * ((S * J) ^ (2 * t - a) * E * (S * J) ^ a) := by
    have hstep (u : ℕ) : (J * S) ^ u * J = J * (S * J) ^ u := by
      induction u with
      | zero => simp
      | succ v hv =>
        rw [pow_succ, show (J * S) ^ v * (J * S) * J = ((J * S) ^ v * J) * (S * J) by
          simp only [Matrix.mul_assoc], hv, Matrix.mul_assoc, ← pow_succ]
    have htrA (u : ℕ) : ((S * J) ^ u).transpose = (-1 : ℝ) ^ u • (J * S) ^ u := by
      induction u with
      | zero => simp
      | succ v hv =>
        calc ((S * J) ^ (v + 1)).transpose
            = (S * J).transpose * ((S * J) ^ v).transpose := by rw [pow_succ, Matrix.transpose_mul]
          _ = (-(J * S)) * ((-1 : ℝ) ^ v • (J * S) ^ v) := by
              rw [hv, Matrix.transpose_mul, hS, hJ, Matrix.neg_mul]
          _ = (-1 : ℝ) ^ (v + 1) • (J * S) ^ (v + 1) := by
              rw [Matrix.mul_smul, Matrix.neg_mul, smul_neg, pow_succ (-1 : ℝ) v, mul_neg_one,
                neg_smul, pow_succ']
    have hEJ : E.transpose * J.transpose = J * E := by
      simpa [Matrix.transpose_mul] using hJE
    calc (J * ((S * J) ^ a * E * (S * J) ^ (2 * t - a))).transpose
        = ((S * J) ^ (2 * t - a)).transpose * E.transpose * ((S * J) ^ a).transpose *
            J.transpose := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ((-1 : ℝ) ^ (2 * t - a) * (-1 : ℝ) ^ a) •
            ((J * S) ^ (2 * t - a) * (E.transpose * ((J * S) ^ a * J.transpose))) := by
          rw [htrA (2 * t - a), htrA a]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, mul_comm]
      _ = (J * S) ^ (2 * t - a) * (E.transpose * J.transpose * (S * J) ^ a) := by
          rw [← pow_add, show 2 * t - a + a = 2 * t by omega, Even.neg_one_pow ⟨t, by omega⟩,
            one_smul]
          have h1 : (J * S) ^ a * J.transpose = J.transpose * (S * J) ^ a := by
            rw [hJ, Matrix.mul_neg, hstep, Matrix.neg_mul]
          rw [h1]; simp only [Matrix.mul_assoc]
      _ = J * ((S * J) ^ (2 * t - a) * E * (S * J) ^ a) := by
          rw [hEJ, show (J * S) ^ (2 * t - a) * (J * E * (S * J) ^ a) =
            ((J * S) ^ (2 * t - a) * J) * E * (S * J) ^ a by simp only [Matrix.mul_assoc], hstep]
          simp only [Matrix.mul_assoc]
  rw [Finset.mul_sum, Matrix.transpose_sum]
  have h1 : (∑ i ∈ Finset.range (2 * t + 1),
      (J * ((S * J) ^ i * E * (S * J) ^ (2 * t - i))).transpose) =
      ∑ i ∈ Finset.range (2 * t + 1), J * ((S * J) ^ (2 * t - i) * E * (S * J) ^ i) :=
    Finset.sum_congr rfl fun a ha => hterm a (by have := Finset.mem_range.mp ha; omega)
  rw [h1, ← Finset.sum_range_reflect
    (fun a => J * ((S * J) ^ a * E * (S * J) ^ (2 * t - a))) (2 * t + 1)]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hlt := Finset.mem_range.mp ha
  simp only [show 2 * t + 1 - 1 - a = 2 * t - a by omega, show 2 * t - (2 * t - a) = a by omega]
private lemma hasFDerivAt_mat_mul {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : E → MatrixSpace n} {x : E} {DF DG : E →L[ℝ] MatrixSpace n}
    (hF : HasFDerivAt F DF x) (hG : HasFDerivAt G DG x) :
    HasFDerivAt (fun y => F y * G y)
      (((LinearMap.mulRight ℝ (G x)).toContinuousLinearMap).comp DF +
        ((LinearMap.mulLeft ℝ (F x)).toContinuousLinearMap).comp DG) x := by
  let B : MatrixSpace n →L[ℝ] MatrixSpace n →L[ℝ] MatrixSpace n :=
    LinearMap.toContinuousLinearMap
      { toFun := fun U => (LinearMap.mulLeft ℝ U).toContinuousLinearMap
        map_add' := fun U₁ U₂ => ContinuousLinearMap.ext fun V => add_mul U₁ U₂ V
        map_smul' := fun c U => ContinuousLinearMap.ext fun V => Matrix.smul_mul c U V }
  have h1 := (B.isBoundedBilinearMap.hasFDerivAt (F x, G x)).comp x (hF.prodMk hG)
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
  simp only [ContinuousLinearMap.comp_apply, IsBoundedBilinearMap.deriv,
    ContinuousLinearMap.coe_deriv₂]
  exact add_comm (F x * DG u) (DF u * G x)
private lemma s1_fpt {n : ℕ} {F : MatrixSpace n → MatrixSpace n}
    {X : MatrixSpace n} {DF : MatrixSpace n →L[ℝ] MatrixSpace n}
    (hF : HasFDerivAt F DF X) (E : MatrixSpace n) (m : ℕ) :
    ∀ U : MatrixSpace n,
      fderiv ℝ (fun Y => (F Y ^ m * E).trace) X U =
        ((∑ a ∈ Finset.range m, F X ^ (m - 1 - a) * E * F X ^ a) * DF U).trace := by
  let mlr (A C : MatrixSpace n) : MatrixSpace n →L[ℝ] MatrixSpace n :=
    ((LinearMap.mulLeft ℝ A).comp (LinearMap.mulRight ℝ C)).toContinuousLinearMap
  have hpow : ∀ r : ℕ, HasFDerivAt (fun Y => F Y ^ r)
      (∑ a ∈ Finset.range r, (mlr (F X ^ a) (F X ^ (r - 1 - a))).comp DF) X := fun r => by
    induction r with
    | zero => simpa using (hasFDerivAt_const (1 : MatrixSpace n) X)
    | succ s ih =>
      have hmul : HasFDerivAt (fun Y => F Y ^ s * F Y) _ X := hasFDerivAt_mat_mul ih hF
      simp_rw [← pow_succ] at hmul
      refine hmul.congr_fderiv (ContinuousLinearMap.ext fun U => ?_)
      have hmlr (A C V : MatrixSpace n) : mlr A C V = A * (V * C) := rfl
      have hsum_ap (t : ℕ) :
          (∑ a ∈ Finset.range s, (mlr (F X ^ a) (F X ^ (t - a))).comp DF) U =
            ∑ a ∈ Finset.range s, F X ^ a * (DF U * F X ^ (t - a)) := by
        simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply, hmlr]
      rw [Finset.sum_range_succ, Nat.add_sub_cancel]
      change (∑ a ∈ Finset.range s, (mlr (F X ^ a) (F X ^ (s - 1 - a))).comp DF) U * F X +
          F X ^ s * DF U =
        (∑ a ∈ Finset.range s, (mlr (F X ^ a) (F X ^ (s - a))).comp DF) U +
          F X ^ s * (DF U * F X ^ (s - s))
      rw [hsum_ap, hsum_ap, Finset.sum_mul, Nat.sub_self, pow_zero, Matrix.mul_one]
      congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      have hlt : a < s := Finset.mem_range.mp ha
      rw [show s - a = s - 1 - a + 1 by omega, pow_succ]; simp only [Matrix.mul_assoc]
  let trL : MatrixSpace n →L[ℝ] ℝ :=
    (Matrix.traceLinearMap (Fin (2 * n)) ℝ ℝ).toContinuousLinearMap
  have htot : HasFDerivAt (fun Y => (F Y ^ m * E).trace)
      (trL.comp (((LinearMap.mulRight ℝ E).toContinuousLinearMap).comp
        (∑ a ∈ Finset.range m, (mlr (F X ^ a) (F X ^ (m - 1 - a))).comp DF) +
        ((LinearMap.mulLeft ℝ (F X ^ m)).toContinuousLinearMap).comp 0)) X :=
    trL.hasFDerivAt.comp X (hasFDerivAt_mat_mul (hpow m) (hasFDerivAt_const E X))
  intro U; rw [htot.fderiv]
  change trL ((∑ a ∈ Finset.range m, (mlr (F X ^ a) (F X ^ (m - 1 - a))).comp DF) U * E +
    F X ^ m * (0 : MatrixSpace n)) = _
  have hsp : (∑ a ∈ Finset.range m, (mlr (F X ^ a) (F X ^ (m - 1 - a))).comp DF) U =
      ∑ a ∈ Finset.range m, F X ^ a * (DF U * F X ^ (m - 1 - a)) := by
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]; rfl
  rw [hsp, Matrix.mul_zero, add_zero, Finset.sum_mul, Finset.sum_mul, map_sum trL,
    Matrix.trace_sum]
  exact Finset.sum_congr rfl fun a _ => by
    change (F X ^ a * (DF U * F X ^ (m - 1 - a)) * E).trace =
      (F X ^ (m - 1 - a) * E * F X ^ a * DF U).trace
    rw [show F X ^ a * (DF U * F X ^ (m - 1 - a)) * E =
        F X ^ a * (DF U * (F X ^ (m - 1 - a) * E)) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm (F X ^ a),
      show DF U * (F X ^ (m - 1 - a) * E) * F X ^ a =
        DF U * (F X ^ (m - 1 - a) * E * F X ^ a) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm (DF U)]
private lemma fderiv_soCasimir {n : ℕ} {ε : Fin (2 * n) → ℝ} (hε : ∀ i, ε i ^ 2 = 1)
    (r d : ℕ) (hd : 1 ≤ d) (X U : MatrixSpace n) :
    fderiv ℝ (soCasimir n ε r d) X U =
      (((4 * d : ℝ) •
        (Matrix.diagonal ε * projMat n r * (leftMomTrunc n ε r X ^ (2 * d - 1)) *
          projMat n r * X * stdSympJ n)) * U.transpose).trace := by
  let B := Matrix.diagonal ε
  let P := projMat n r
  let J := stdSympJ n
  have hB : B.transpose = B := Matrix.diagonal_transpose ε
  have hB2 : B * B = 1 := by
    ext i j; by_cases h : i = j
    · subst h; simp [B, ← sq, hε i]
    · simp [B, h]
  have hP := projMat_props n r ε
  have hJ := (stdSympJ_props n).1
  let trCLM : MatrixSpace n →L[ℝ] MatrixSpace n :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose
        map_add' := Matrix.transpose_add
        map_smul' := Matrix.transpose_smul }
  let dM : MatrixSpace n →L[ℝ] MatrixSpace n :=
    LinearMap.toContinuousLinearMap
      { toFun := fun W => P * (W * J * X.transpose + X * J * W.transpose) * P * B
        map_add' := fun W₁ W₂ => by
          simp only [Matrix.transpose_add, mul_add, add_mul]; abel
        map_smul' := fun c W => by
          simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
            RingHom.id_apply] }
  have hDF : HasFDerivAt (leftMomTrunc n ε r) dM X := by
    have h1 : HasFDerivAt (fun Y : MatrixSpace n => Y) (ContinuousLinearMap.id ℝ _) X :=
      hasFDerivAt_id X
    have h2 : HasFDerivAt (fun Y : MatrixSpace n => Y.transpose) trCLM X := trCLM.hasFDerivAt
    have h3 := hasFDerivAt_mat_mul (hasFDerivAt_mat_mul h1 (hasFDerivAt_const J X)) h2
    have h4 := hasFDerivAt_mat_mul
      (hasFDerivAt_mat_mul (hasFDerivAt_mat_mul (hasFDerivAt_const P X) h3)
        (hasFDerivAt_const P X))
      (hasFDerivAt_const B X)
    refine h4.congr_fderiv (ContinuousLinearMap.ext fun W => ?_)
    change ((0 * (X * J * X.transpose) +
        P * ((W * J + X * 0) * X.transpose + X * J * W.transpose)) * P +
        P * (X * J * X.transpose) * 0) * B +
        P * (X * J * X.transpose) * P * 0 =
        P * (W * J * X.transpose + X * J * W.transpose) * P * B
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hraw := s1_fpt hDF 1 (2 * d) U
  have heq : soCasimir n ε r d = fun Y => (leftMomTrunc n ε r Y ^ (2 * d) * 1).trace := by
    ext Y; simp [soCasimir]
  rw [heq, hraw]
  set M := leftMomTrunc n ε r X
  have hsum : (∑ a ∈ Finset.range (2 * d), M ^ (2 * d - 1 - a) * 1 * M ^ a) =
      ((2 * d : ℝ)) • M ^ (2 * d - 1) := by
    have ht (a : ℕ) (ha : a ∈ Finset.range (2 * d)) :
        M ^ (2 * d - 1 - a) * 1 * M ^ a = M ^ (2 * d - 1) := by
      rw [Matrix.mul_one, ← pow_add,
        show 2 * d - 1 - a + a = 2 * d - 1 by have := Finset.mem_range.mp ha; omega]
    rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ]
    push_cast; rfl
  rw [hsum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]
  change (2 * (d : ℝ)) * (M ^ (2 * d - 1) *
    (P * (U * J * X.transpose + X * J * U.transpose) * P * B)).trace = _
  have hPt : P.transpose = P := hP.1
  have hJt : J.transpose = -J := hJ
  let K := P * (X * J * X.transpose) * P
  have hK : K.transpose = -K := by
    simp [K, Matrix.transpose_mul, hPt, hJt, Matrix.mul_assoc]
  have hodd : (M ^ (2 * d - 1) * B).transpose = -(M ^ (2 * d - 1) * B) :=
    s1_ko hK hB hB2 d hd
  have hMt : (M ^ (2 * d - 1)).transpose = -(B * M ^ (2 * d - 1) * B) := by
    have := congrArg (B * ·) hodd
    simpa [Matrix.transpose_mul, hB, ← Matrix.mul_assoc, hB2] using this
  have ht1 : (M ^ (2 * d - 1) * (P * (U * J * X.transpose) * P * B)).trace =
      (B * P * M ^ (2 * d - 1) * P * X * J * U.transpose).trace := by
    have hc1 : (M ^ (2 * d - 1) * (P * (U * J * X.transpose) * P * B)).trace =
        ((J * X.transpose * P * B * M ^ (2 * d - 1) * P) * U).trace := by
      rw [show M ^ (2 * d - 1) * (P * (U * J * X.transpose) * P * B) =
          (M ^ (2 * d - 1) * P * U) * (J * X.transpose * P * B) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    rw [hc1, ← Matrix.trace_transpose]
    have htr1 : ((J * X.transpose * P * B * M ^ (2 * d - 1) * P) * U).transpose =
        U.transpose * (B * P * M ^ (2 * d - 1) * P * X * J) := by
      have hPB : P * B = B * P := hP.2.2.1
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hPt, hB, hJt, hMt,
        Matrix.mul_neg, Matrix.neg_mul, neg_neg]
      simp only [← Matrix.mul_assoc]
      have h1 : B * (B * (P * (X * J))) = P * (X * J) := by
        rw [← Matrix.mul_assoc B B, hB2, Matrix.one_mul]
      simp only [Matrix.mul_assoc, h1, hPB]
    rw [htr1, Matrix.trace_mul_comm]
  have ht2 : (M ^ (2 * d - 1) * (P * (X * J * U.transpose) * P * B)).trace =
      (B * P * M ^ (2 * d - 1) * P * X * J * U.transpose).trace := by
    have hPB : P * B = B * P := hP.2.2.1
    calc (M ^ (2 * d - 1) * (P * (X * J * U.transpose) * P * B)).trace
        = (P * B * M ^ (2 * d - 1) * P * X * J * U.transpose).trace := by
          rw [show M ^ (2 * d - 1) * (P * (X * J * U.transpose) * P * B) =
              (M ^ (2 * d - 1) * P * X * J * U.transpose) * (P * B) by simp [Matrix.mul_assoc],
            Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
      _ = (B * P * M ^ (2 * d - 1) * P * X * J * U.transpose).trace := by rw [hPB]
  rw [show P * (U * J * X.transpose + X * J * U.transpose) * P * B =
      P * (U * J * X.transpose) * P * B + P * (X * J * U.transpose) * P * B by
      simp [mul_add, add_mul],
    mul_add, Matrix.trace_add, ht1, ht2]
  ring
private lemma fderiv_rightTrace {n : ℕ} {ε : Fin (2 * n) → ℝ} (hε : ∀ i, ε i ^ 2 = 1)
    (k m : ℕ) (E : MatrixSpace n) (X U : MatrixSpace n)
    (hSsym : (projMat n (2 * k) * stdSympJ n *
      (∑ a ∈ Finset.range m, rightMomTrunc n ε k X ^ (m - 1 - a) * E *
        rightMomTrunc n ε k X ^ a) * projMat n (2 * k)).transpose =
      projMat n (2 * k) * stdSympJ n *
      (∑ a ∈ Finset.range m, rightMomTrunc n ε k X ^ (m - 1 - a) * E *
        rightMomTrunc n ε k X ^ a) * projMat n (2 * k)) :
    fderiv ℝ (fun Y => (rightMomTrunc n ε k Y ^ m * E).trace) X U =
      (((2 : ℝ) • (Matrix.diagonal ε * X *
        (projMat n (2 * k) * stdSympJ n *
          (∑ a ∈ Finset.range m, rightMomTrunc n ε k X ^ (m - 1 - a) * E *
            rightMomTrunc n ε k X ^ a) * projMat n (2 * k)))) * U.transpose).trace := by
  let _ := hε
  let B := Matrix.diagonal ε
  let P := projMat n (2 * k)
  let J := stdSympJ n
  have hB : B.transpose = B := Matrix.diagonal_transpose ε
  let trCLM : MatrixSpace n →L[ℝ] MatrixSpace n :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose
        map_add' := Matrix.transpose_add
        map_smul' := Matrix.transpose_smul }
  let dA : MatrixSpace n →L[ℝ] MatrixSpace n :=
    LinearMap.toContinuousLinearMap
      { toFun := fun W => P * (W.transpose * B * X + X.transpose * B * W) * P * J
        map_add' := fun W₁ W₂ => by
          simp only [Matrix.transpose_add, mul_add, add_mul]; abel
        map_smul' := fun c W => by
          simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
            RingHom.id_apply] }
  have hDF : HasFDerivAt (rightMomTrunc n ε k) dA X := by
    have h1 : HasFDerivAt (fun Y : MatrixSpace n => Y) (ContinuousLinearMap.id ℝ _) X :=
      hasFDerivAt_id X
    have h2 : HasFDerivAt (fun Y : MatrixSpace n => Y.transpose) trCLM X := trCLM.hasFDerivAt
    have h3 := hasFDerivAt_mat_mul (hasFDerivAt_mat_mul h2 (hasFDerivAt_const B X)) h1
    have h4 := hasFDerivAt_mat_mul
      (hasFDerivAt_mat_mul (hasFDerivAt_mat_mul (hasFDerivAt_const P X) h3)
        (hasFDerivAt_const P X))
      (hasFDerivAt_const J X)
    refine h4.congr_fderiv (ContinuousLinearMap.ext fun W => ?_)
    change ((0 * (X.transpose * B * X) +
        P * ((W.transpose * B + X.transpose * 0) * X + X.transpose * B * W)) * P +
        P * (X.transpose * B * X) * 0) * J +
        P * (X.transpose * B * X) * P * 0 =
        P * (W.transpose * B * X + X.transpose * B * W) * P * J
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [s1_fpt hDF E m U]
  set C := ∑ a ∈ Finset.range m,
    rightMomTrunc n ε k X ^ (m - 1 - a) * E * rightMomTrunc n ε k X ^ a
  set S := P * J * C * P
  have ht1 : (C * (P * (U.transpose * B * X) * P * J)).trace =
      (B * X * S * U.transpose).trace := by
    rw [show C * (P * (U.transpose * B * X) * P * J) = (C * P) * (U.transpose * B * X * P * J) by
        simp [Matrix.mul_assoc], Matrix.trace_mul_comm]
    have : U.transpose * B * X * P * J * (C * P) = U.transpose * (B * X * S) := by
      simp [S, Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm]
  have ht2 : (C * (P * (X.transpose * B * U) * P * J)).trace =
      (B * X * S * U.transpose).trace := by
    have h1 : (C * (P * (X.transpose * B * U) * P * J)).trace =
        (S * X.transpose * B * U).trace := by
      rw [show C * (P * (X.transpose * B * U) * P * J) = (C * P * X.transpose * B * U) * (P * J) by
          simp [Matrix.mul_assoc], Matrix.trace_mul_comm]
      simp [S, Matrix.mul_assoc]
    rw [h1, ← Matrix.trace_transpose]
    have hst : (S * X.transpose * B * U).transpose = U.transpose * (B * X * S) := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hB]
      rw [hSsym]; simp [Matrix.mul_assoc]
    rw [hst, Matrix.trace_mul_comm]
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  change (C * (P * (U.transpose * B * X + X.transpose * B * U) * P * J)).trace =
    2 * (B * X * S * U.transpose).trace
  rw [show P * (U.transpose * B * X + X.transpose * B * U) * P * J =
      P * (U.transpose * B * X) * P * J + P * (X.transpose * B * U) * P * J by
      simp [mul_add, add_mul],
    mul_add, Matrix.trace_add, ht1, ht2]
  ring
private def rightShiftSum (n : ℕ) (ε : Fin (2 * n) → ℝ) (k d : ℕ) (X : MatrixSpace n) :
    MatrixSpace n :=
  ∑ a ∈ Finset.range (2 * d - 1),
    rightMomTrunc n ε k X ^ (2 * d - 2 - a) * blockSympE n k * rightMomTrunc n ε k X ^ a
private lemma diag_sign_props {n : ℕ} {ε : Fin (2 * n) → ℝ} (hε : ∀ i, ε i ^ 2 = 1) :
    (Matrix.diagonal ε).transpose = Matrix.diagonal ε ∧
      Matrix.diagonal ε * Matrix.diagonal ε = 1 ∧
      IsUnit (Matrix.diagonal ε).det ∧
      (Matrix.diagonal ε)⁻¹ = Matrix.diagonal ε ∧
      (stdSympJ n)⁻¹ = -stdSympJ n := by
  have hB2 : Matrix.diagonal ε * Matrix.diagonal ε = 1 := by
    ext i j; by_cases h : i = j
    · subst h; simp [← sq, hε i]
    · simp [h]
  have hBu : IsUnit (Matrix.diagonal ε).det := isUnit_iff_ne_zero.mpr fun h0 =>
    (zero_ne_one' ℝ) (by
      have hd := congrArg Matrix.det hB2; rwa [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd)
  obtain ⟨_, hJ2, _, _, hJu⟩ := stdSympJ_props n
  have hJi : (stdSympJ n)⁻¹ = -stdSympJ n := by
    have := congrArg ((stdSympJ n)⁻¹ * ·) hJ2
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hJu, Matrix.one_mul, Matrix.mul_neg,
      Matrix.mul_one] at this
    exact neg_eq_iff_eq_neg.mp this.symm
  exact ⟨Matrix.diagonal_transpose ε, hB2, hBu, Matrix.inv_eq_right_inv hB2, hJi⟩
private lemma s1_cgs {n : ℕ} (ε : Fin (2 * n) → ℝ) (k d : ℕ) (hd : 1 ≤ d)
    (X : MatrixSpace n) :
    (projMat n (2 * k) * stdSympJ n * (rightMomTrunc n ε k X ^ (2 * d - 1)) *
      projMat n (2 * k)).transpose =
      projMat n (2 * k) * stdSympJ n * (rightMomTrunc n ε k X ^ (2 * d - 1)) *
        projMat n (2 * k) := by
  let P := projMat n (2 * k)
  let S := P * (X.transpose * Matrix.diagonal ε * X) * P
  have hP : P.transpose = P := (projMat_props n (2 * k) ε).1
  have hB : (Matrix.diagonal ε).transpose = Matrix.diagonal ε := Matrix.diagonal_transpose ε
  have hS : S.transpose = S := by simp [S, Matrix.transpose_mul, hP, hB, Matrix.mul_assoc]
  have hJ : (stdSympJ n).transpose = -stdSympJ n := (stdSympJ_props n).1
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hd
  have he : 2 * (1 + t) - 1 = 2 * t + 1 := by omega
  have hs := sym_skew_odd_pow hS hJ t
  change (P * stdSympJ n * (S * stdSympJ n) ^ (2 * (1 + t) - 1) * P).transpose =
    P * stdSympJ n * (S * stdSympJ n) ^ (2 * (1 + t) - 1) * P
  rw [he]
  calc (P * stdSympJ n * (S * stdSympJ n) ^ (2 * t + 1) * P).transpose
      = P.transpose * (stdSympJ n * (S * stdSympJ n) ^ (2 * t + 1)).transpose * P.transpose := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = P * stdSympJ n * (S * stdSympJ n) ^ (2 * t + 1) * P := by
        rw [hP, hs]; simp only [Matrix.mul_assoc]
private lemma s1_sgs {n : ℕ} (ε : Fin (2 * n) → ℝ) (k d : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (X : MatrixSpace n) :
    (projMat n (2 * k) * stdSympJ n * rightShiftSum n ε k d X *
      projMat n (2 * k)).transpose =
      projMat n (2 * k) * stdSympJ n * rightShiftSum n ε k d X * projMat n (2 * k) := by
  let P := projMat n (2 * k)
  let S := P * (X.transpose * Matrix.diagonal ε * X) * P
  have hP : P.transpose = P := (projMat_props n (2 * k) ε).1
  have hB : (Matrix.diagonal ε).transpose = Matrix.diagonal ε := Matrix.diagonal_transpose ε
  have hS : S.transpose = S := by simp [S, Matrix.transpose_mul, hP, hB, Matrix.mul_assoc]
  have hJ : (stdSympJ n).transpose = -stdSympJ n := (stdSympJ_props n).1
  have hE : (stdSympJ n * blockSympE n k).transpose = stdSympJ n * blockSympE n k :=
    (blockSympE_props n k hk).2.1.symm
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hd
  have href : rightShiftSum n ε k (1 + t) X =
      ∑ a ∈ Finset.range (2 * t + 1),
        (S * stdSympJ n) ^ a * blockSympE n k * (S * stdSympJ n) ^ (2 * t - a) := by
    dsimp only [rightShiftSum]
    rw [show 2 * (1 + t) - 1 = 2 * t + 1 by omega, show 2 * (1 + t) - 2 = 2 * t by omega]
    conv_rhs => rw [← Finset.sum_range_reflect
      (fun a => (S * stdSympJ n) ^ a * blockSympE n k * (S * stdSympJ n) ^ (2 * t - a))
      (2 * t + 1)]
    refine Finset.sum_congr rfl fun a ha => ?_
    have := Finset.mem_range.mp ha
    simp only [show 2 * t + 1 - 1 - a = 2 * t - a by omega,
      show 2 * t - (2 * t - a) = a by omega]; rfl
  have hs := sym_skew_shift_grad_sym hS hJ hE t
  change (P * stdSympJ n * rightShiftSum n ε k (1 + t) X * P).transpose =
    P * stdSympJ n * rightShiftSum n ε k (1 + t) X * P
  rw [href]
  calc (P * stdSympJ n * (∑ a ∈ Finset.range (2 * t + 1),
          (S * stdSympJ n) ^ a * blockSympE n k * (S * stdSympJ n) ^ (2 * t - a)) * P).transpose
      = P.transpose * (stdSympJ n * ∑ a ∈ Finset.range (2 * t + 1),
          (S * stdSympJ n) ^ a * blockSympE n k * (S * stdSympJ n) ^ (2 * t - a)).transpose *
          P.transpose := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = P * stdSympJ n * (∑ a ∈ Finset.range (2 * t + 1),
          (S * stdSympJ n) ^ a * blockSympE n k * (S * stdSympJ n) ^ (2 * t - a)) * P := by
        rw [hP, hs]; simp only [Matrix.mul_assoc]
private lemma fderiv_spCas {n : ℕ} {ε : Fin (2 * n) → ℝ} (hε : ∀ i, ε i ^ 2 = 1)
    (k d : ℕ) (hd : 1 ≤ d) (X U : MatrixSpace n) :
    fderiv ℝ (spCasimir n ε k d) X U =
      (((4 * d : ℝ) • (Matrix.diagonal ε * X * (projMat n (2 * k) * stdSympJ n *
        (rightMomTrunc n ε k X ^ (2 * d - 1)) * projMat n (2 * k)))) * U.transpose).trace := by
  have heq : spCasimir n ε k d = fun Y => (rightMomTrunc n ε k Y ^ (2 * d) * 1).trace := by
    ext Y; simp [spCasimir]
  have hsum (Y : MatrixSpace n) :
      (∑ a ∈ Finset.range (2 * d),
        rightMomTrunc n ε k Y ^ (2 * d - 1 - a) * 1 * rightMomTrunc n ε k Y ^ a) =
        ((2 * d : ℝ)) • rightMomTrunc n ε k Y ^ (2 * d - 1) := by
    have ht (a : ℕ) (ha : a ∈ Finset.range (2 * d)) :
        rightMomTrunc n ε k Y ^ (2 * d - 1 - a) * 1 * rightMomTrunc n ε k Y ^ a =
          rightMomTrunc n ε k Y ^ (2 * d - 1) := by
      rw [Matrix.mul_one, ← pow_add,
        show 2 * d - 1 - a + a = 2 * d - 1 by have := Finset.mem_range.mp ha; omega]
    rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ]
    push_cast; rfl
  rw [heq, fderiv_rightTrace hε k (2 * d) 1 X U
    (by simp only [hsum X, Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_smul]
        exact congrArg _ (s1_cgs ε k d hd X))]
  simp only [hsum X, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [show (2 : ℝ) * (2 * (d : ℝ)) = 4 * (d : ℝ) by ring]
private lemma fderiv_spShf {n : ℕ} {ε : Fin (2 * n) → ℝ} (hε : ∀ i, ε i ^ 2 = 1)
    (k d : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d) (X U : MatrixSpace n) :
    fderiv ℝ (spShift n ε k d) X U =
      (((2 : ℝ) • (Matrix.diagonal ε * X * (projMat n (2 * k) * stdSympJ n *
        rightShiftSum n ε k d X * projMat n (2 * k)))) * U.transpose).trace :=
  fderiv_rightTrace hε k (2 * d - 1) (blockSympE n k) X U (s1_sgs ε k d hk hd X)
private lemma s1_tel {n : ℕ} (ε : Fin (2 * n) → ℝ) (k m : ℕ) (hm : 1 ≤ m)
    (X : MatrixSpace n) :
    rightMomTrunc n ε k X * rightShiftSum n ε k m X -
      rightShiftSum n ε k m X * rightMomTrunc n ε k X =
      rightMomTrunc n ε k X ^ (2 * m - 1) * blockSympE n k -
        blockSympE n k * rightMomTrunc n ε k X ^ (2 * m - 1) := by
  let Ak := rightMomTrunc n ε k X
  let Ek := blockSympE n k
  have h1 : ∀ u : ℕ, (∑ a ∈ Finset.range (u + 1), Ak * (Ak ^ (u - a) * Ek * Ak ^ a)) -
      (∑ a ∈ Finset.range (u + 1), Ak ^ (u - a) * Ek * Ak ^ a * Ak) =
      Ak ^ (u + 1) * Ek - Ek * Ak ^ (u + 1) := fun u => by
    induction u with
    | zero => simp [Matrix.mul_assoc]
    | succ v hv =>
      rw [Finset.sum_range_succ' (fun a => Ak * (Ak ^ (v + 1 - a) * Ek * Ak ^ a)),
        Finset.sum_range_succ' (fun a => Ak ^ (v + 1 - a) * Ek * Ak ^ a * Ak)]
      simp only [show ∀ a, v + 1 - (a + 1) = v - a from fun _ => by omega,
        Nat.sub_zero, pow_zero, Matrix.mul_one]
      have hmul := congrArg (· * Ak) hv
      simp only [sub_mul, Finset.sum_mul] at hmul
      have hls : (∑ x ∈ Finset.range (v + 1), Ak * (Ak ^ (v - x) * Ek * Ak ^ (x + 1))) =
          ∑ x ∈ Finset.range (v + 1), Ak * (Ak ^ (v - x) * Ek * Ak ^ x) * Ak :=
        Finset.sum_congr rfl fun x _ => by rw [pow_succ]; simp only [Matrix.mul_assoc]
      have hrs : (∑ x ∈ Finset.range (v + 1), Ak ^ (v - x) * Ek * Ak ^ (x + 1) * Ak) =
          ∑ x ∈ Finset.range (v + 1), Ak ^ (v - x) * Ek * Ak ^ x * Ak * Ak :=
        Finset.sum_congr rfl fun x _ => by rw [pow_succ]; simp only [Matrix.mul_assoc]
      have ha1 : Ak * (Ak ^ (v + 1) * Ek) = Ak ^ (v + 1 + 1) * Ek := by
        rw [pow_succ' Ak (v + 1), Matrix.mul_assoc]
      have ha2 : Ek * Ak ^ (v + 1) * Ak = Ek * Ak ^ (v + 1 + 1) := by
        rw [Matrix.mul_assoc, ← pow_succ Ak (v + 1)]
      rw [hls, hrs, ← sub_add_sub_comm, hmul, ha1, ha2]; abel
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  change Ak * rightShiftSum n ε k (1 + t) X - rightShiftSum n ε k (1 + t) X * Ak =
    Ak ^ (2 * (1 + t) - 1) * Ek - Ek * Ak ^ (2 * (1 + t) - 1)
  dsimp only [rightShiftSum]
  rw [show 2 * (1 + t) - 1 = 2 * t + 1 by omega, show 2 * (1 + t) - 2 = 2 * t by omega,
    Finset.mul_sum, Finset.sum_mul]
  exact h1 (2 * t)
private lemma s1_p1 {n : ℕ} {ε : Fin (2 * n) → ℝ} (hε : ∀ i, ε i ^ 2 = 1)
    (r d : ℕ) (hd : 1 ≤ d) :
    PoissonCommute n (factorizedTwoForm n (Matrix.diagonal ε) (stdSympJ n))
      Matrix.det (soCasimir n ε r d) := by
  obtain ⟨hB, hB2, hBu, hBi, hJi⟩ := diag_sign_props hε
  obtain ⟨hJ, hJ2, _, _, hJu⟩ := stdSympJ_props n
  refine factorizedTwoForm_poissonCommute hB hBu hJ hJu hasFDerivAt_matrix_det
    (fderiv_soCasimir hε r d hd) fun X => ?_
  let B := Matrix.diagonal ε; let J := stdSympJ n
  let P := projMat n r; let M := leftMomTrunc n ε r X
  have hP := projMat_props n r ε
  have hPt : P.transpose = P := hP.1
  have hBt : B.transpose = B := hB; have hJt : J.transpose = -J := hJ
  have hK : (P * (X * J * X.transpose) * P).transpose = -(P * (X * J * X.transpose) * P) := by
    simp [Matrix.transpose_mul, hPt, hJt, Matrix.mul_assoc]
  have hodd : (M ^ (2 * d - 1) * B).transpose = -(M ^ (2 * d - 1) * B) :=
    s1_ko hK hBt hB2 d hd
  rw [hBi, hJi]
  change (B * (Matrix.adjugate X).transpose * (-J) *
    ((4 * (d : ℝ)) • (B * P * M ^ (2 * d - 1) * P * X * J)).transpose).trace = 0
  simp only [Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  refine mul_eq_zero_of_right _ ?_
  simp only [Matrix.transpose_mul, hPt, hBt, hJt, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  have hadj : (Matrix.adjugate X).transpose * X.transpose = X.det • 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_adjugate, Matrix.transpose_smul, Matrix.transpose_one]
  have h1 : B * (Matrix.adjugate X).transpose * J *
      (J * (X.transpose * (P * ((M ^ (2 * d - 1)).transpose * (P * B))))) =
      -(X.det • (B * P * (M ^ (2 * d - 1)).transpose * P * B)) := by
    calc B * (Matrix.adjugate X).transpose * J *
          (J * (X.transpose * (P * ((M ^ (2 * d - 1)).transpose * (P * B)))))
        = B * ((Matrix.adjugate X).transpose * (J * J) * X.transpose) *
            (P * (M ^ (2 * d - 1)).transpose * P * B) := by simp only [Matrix.mul_assoc]
      _ = -(X.det • (B * P * (M ^ (2 * d - 1)).transpose * P * B)) := by
          change B * ((Matrix.adjugate X).transpose * (stdSympJ n * stdSympJ n) * X.transpose) *
            (P * (M ^ (2 * d - 1)).transpose * P * B) = _
          rw [hJ2, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hadj]
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg,
            Matrix.one_mul, Matrix.mul_assoc]
  rw [show B * (Matrix.adjugate X).transpose * J *
        (J * (X.transpose * (P * ((M ^ (2 * d - 1)).transpose * (P * B))))) =
      -(X.det • (B * P * (M ^ (2 * d - 1)).transpose * P * B)) from h1,
    Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul, neg_eq_zero]
  refine mul_eq_zero_of_right _ ?_
  have hBB : B * B = 1 := hB2
  rw [Matrix.trace_mul_comm _ B,
    show B * (B * P * (M ^ (2 * d - 1)).transpose * P) =
      (B * B) * P * (M ^ (2 * d - 1)).transpose * P by simp only [Matrix.mul_assoc],
    hBB, Matrix.one_mul, ← Matrix.trace_transpose]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hPt]
  have hPB : P * B = B * P := hP.2.2.1
  have hP2 : P * P = P := hP.2.1
  have htr : (P * (M ^ (2 * d - 1) * P)).trace =
      ((P * B * P) * (M ^ (2 * d - 1) * B)).trace := by
    calc (P * (M ^ (2 * d - 1) * P)).trace
        = (M ^ (2 * d - 1) * (P * P)).trace := by
          rw [Matrix.trace_mul_comm P, Matrix.mul_assoc]
      _ = (M ^ (2 * d - 1) * (P * (B * B))).trace := by rw [hP2, hBB, Matrix.mul_one]
      _ = (M ^ (2 * d - 1) * B * (P * B)).trace := by
          rw [← Matrix.mul_assoc P B B, hPB, ← Matrix.mul_assoc (M ^ (2 * d - 1)) (B * P) B,
            ← Matrix.mul_assoc (M ^ (2 * d - 1)) B P, Matrix.mul_assoc (M ^ (2 * d - 1) * B) P B,
            hPB]
      _ = ((P * B * P) * (M ^ (2 * d - 1) * B)).trace := by
          rw [Matrix.trace_mul_comm, Matrix.mul_assoc P B P, ← hPB, ← Matrix.mul_assoc P P B, hP2]
  rw [htr]
  exact trace_mul_eq_zero_of_symm_skew
    (by simp [Matrix.transpose_mul, hPt, hBt, Matrix.mul_assoc]) hodd
private lemma s1_p2 {n : ℕ} {ε : Fin (2 * n) → ℝ} (hε : ∀ i, ε i ^ 2 = 1)
    {g : MatrixSpace n → ℝ} {S : MatrixSpace n → MatrixSpace n} (c : ℝ)
    (hS : ∀ X, (S X).transpose = S X)
    (hg : ∀ X U, fderiv ℝ g X U = ((c • (Matrix.diagonal ε * X * S X)) * U.transpose).trace) :
    PoissonCommute n (factorizedTwoForm n (Matrix.diagonal ε) (stdSympJ n)) Matrix.det g := by
  obtain ⟨hB, hB2, hBu, hBi, hJi⟩ := diag_sign_props hε
  obtain ⟨hJ, _, _, _, hJu⟩ := stdSympJ_props n
  refine factorizedTwoForm_poissonCommute hB hBu hJ hJu hasFDerivAt_matrix_det hg fun X => ?_
  rw [hBi, hJi]
  simp only [Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  refine mul_eq_zero_of_right _ ?_
  simp only [Matrix.transpose_mul, hS X, hB, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg,
    neg_eq_zero]
  have hadj : X.transpose * Matrix.diagonal ε * Matrix.diagonal ε * (Matrix.adjugate X).transpose =
      X.det • 1 := by
    rw [Matrix.mul_assoc X.transpose, hB2, Matrix.mul_one, ← Matrix.transpose_mul,
      Matrix.adjugate_mul, Matrix.transpose_smul, Matrix.transpose_one]
  rw [show Matrix.diagonal ε * (Matrix.adjugate X).transpose * stdSympJ n *
        (S X * (X.transpose * Matrix.diagonal ε)) =
      (Matrix.diagonal ε * (Matrix.adjugate X).transpose * (stdSympJ n * S X)) *
        (X.transpose * Matrix.diagonal ε) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm,
    show X.transpose * Matrix.diagonal ε *
        (Matrix.diagonal ε * (Matrix.adjugate X).transpose * (stdSympJ n * S X)) =
      (X.transpose * Matrix.diagonal ε * Matrix.diagonal ε * (Matrix.adjugate X).transpose) *
        (stdSympJ n * S X) by simp only [Matrix.mul_assoc],
    hadj, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_mul_comm (stdSympJ n) (S X), trace_mul_eq_zero_of_symm_skew (hS X) hJ, mul_zero]
private lemma s1_p3 {n : ℕ} {ε : Fin (2 * n) → ℝ} (hε : ∀ i, ε i ^ 2 = 1)
    (r d : ℕ) (hd : 1 ≤ d) {g : MatrixSpace n → ℝ} {S : MatrixSpace n → MatrixSpace n} (c : ℝ)
    (hS : ∀ X, (S X).transpose = S X)
    (hg : ∀ X U, fderiv ℝ g X U = ((c • (Matrix.diagonal ε * X * S X)) * U.transpose).trace) :
    PoissonCommute n (factorizedTwoForm n (Matrix.diagonal ε) (stdSympJ n))
      (soCasimir n ε r d) g := by
  obtain ⟨hB, hB2, hBu, hBi, hJi⟩ := diag_sign_props hε
  obtain ⟨hJ, hJ2, _, _, hJu⟩ := stdSympJ_props n
  refine factorizedTwoForm_poissonCommute hB hBu hJ hJu (fderiv_soCasimir hε r d hd) hg fun X => ?_
  let B := Matrix.diagonal ε; let J := stdSympJ n
  let P := projMat n r; let M := leftMomTrunc n ε r X
  have hP := projMat_props n r ε
  have hPt : P.transpose = P := hP.1; have hPB : P * B = B * P := hP.2.2.1
  have hBt : B.transpose = B := hB; have hBB : B * B = 1 := hB2
  have hJt : J.transpose = -J := hJ; have hJJ : J * J = -1 := hJ2
  have hK : (P * (X * J * X.transpose) * P).transpose = -(P * (X * J * X.transpose) * P) := by
    simp [Matrix.transpose_mul, hPt, hJt, Matrix.mul_assoc]
  have hodd : (M ^ (2 * d - 1) * B).transpose = -(M ^ (2 * d - 1) * B) :=
    s1_ko hK hBt hBB d hd
  rw [hBi, hJi]
  change (B * ((4 * (d : ℝ)) • (B * P * M ^ (2 * d - 1) * P * X * J)) * (-J) *
    (c • (B * X * S X)).transpose).trace = 0
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]
  refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
  simp only [Matrix.transpose_mul, hS X, hBt, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg,
    neg_eq_zero]
  have h1 : B * (B * P * M ^ (2 * d - 1) * P * X * J) * J * (S X * (X.transpose * B)) =
      -(P * (M ^ (2 * d - 1) * B) * P * (B * X * S X * X.transpose * B)) := by
    calc B * (B * P * M ^ (2 * d - 1) * P * X * J) * J * (S X * (X.transpose * B))
        = (B * B) * P * M ^ (2 * d - 1) * P * X * (J * J) * S X * X.transpose * B := by
          simp only [Matrix.mul_assoc]
      _ = -(P * M ^ (2 * d - 1) * (P * (B * B)) * (X * S X * X.transpose * B)) := by
          rw [hBB, hJJ]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]
      _ = -(P * (M ^ (2 * d - 1) * B) * P * (B * X * S X * X.transpose * B)) := by
          rw [← Matrix.mul_assoc P B B, hPB]; simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_neg, neg_eq_zero, Matrix.trace_mul_comm]
  refine trace_mul_eq_zero_of_symm_skew
    (by simp [Matrix.transpose_mul, hS X, hBt, Matrix.mul_assoc]) ?_
  calc (P * (M ^ (2 * d - 1) * B) * P).transpose
      = P.transpose * (M ^ (2 * d - 1) * B).transpose * P.transpose := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = -(P * (M ^ (2 * d - 1) * B) * P) := by
        rw [hPt, hodd]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
private lemma s1_p4 {n : ℕ} {ε : Fin (2 * n) → ℝ} (hε : ∀ i, ε i ^ 2 = 1)
    (r s d e : ℕ) (hd : 1 ≤ d) (he : 1 ≤ e) (hrs : r ≤ s) :
    PoissonCommute n (factorizedTwoForm n (Matrix.diagonal ε) (stdSympJ n))
      (soCasimir n ε r d) (soCasimir n ε s e) := by
  obtain ⟨hB, hB2, hBu, hBi, hJi⟩ := diag_sign_props hε
  obtain ⟨hJ, hJ2, _, _, hJu⟩ := stdSympJ_props n
  refine factorizedTwoForm_poissonCommute hB hBu hJ hJu
    (fderiv_soCasimir hε r d hd) (fderiv_soCasimir hε s e he) fun X => ?_
  let B := Matrix.diagonal ε; let J := stdSympJ n
  let Pr := projMat n r; let Ps := projMat n s
  let Mr := leftMomTrunc n ε r X; let Ms := leftMomTrunc n ε s X
  let K := X * J * X.transpose
  have hPr := projMat_props n r ε; have hPs := projMat_props n s ε
  have hPrt : Pr.transpose = Pr := hPr.1; have hPst : Ps.transpose = Ps := hPs.1
  have hBt : B.transpose = B := hB; have hBB : B * B = 1 := hB2
  have hJt : J.transpose = -J := hJ; have hJJ : J * J = -1 := hJ2
  have hK : K.transpose = -K := by simp [K, Matrix.transpose_mul, hJt, Matrix.mul_assoc]
  have hodd_r : (Mr ^ (2 * d - 1) * B).transpose = -(Mr ^ (2 * d - 1) * B) :=
    s1_ko (show (Pr * K * Pr).transpose = -(Pr * K * Pr) by
      simp [Matrix.transpose_mul, hPrt, hK, Matrix.mul_assoc]) hBt hBB d hd
  have hodd_s : (Ms ^ (2 * e - 1) * B).transpose = -(Ms ^ (2 * e - 1) * B) :=
    s1_ko (show (Ps * K * Ps).transpose = -(Ps * K * Ps) by
      simp [Matrix.transpose_mul, hPst, hK, Matrix.mul_assoc]) hBt hBB e he
  have hMs_t : (Ms ^ (2 * e - 1)).transpose = -(B * Ms ^ (2 * e - 1) * B) := by
    have := congrArg (B * ·) hodd_s
    rw [Matrix.transpose_mul, hBt, Matrix.mul_neg, ← Matrix.mul_assoc B B, hBB,
      Matrix.one_mul] at this
    simpa only [Matrix.mul_assoc] using this
  rw [hBi, hJi]
  change (B * ((4 * (d : ℝ)) • (B * Pr * Mr ^ (2 * d - 1) * Pr * X * J)) * (-J) *
    ((4 * (e : ℝ)) • (B * Ps * Ms ^ (2 * e - 1) * Ps * X * J)).transpose).trace = 0
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]
  refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
  have htr_rhs : (B * Ps * Ms ^ (2 * e - 1) * Ps * X * J).transpose =
      J * X.transpose * Ps * B * Ms ^ (2 * e - 1) * B * Ps * B := by
    simp only [Matrix.transpose_mul, hPst, hBt, hJt, hMs_t, Matrix.mul_neg, Matrix.neg_mul,
      neg_neg, Matrix.mul_assoc]
  rw [htr_rhs]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, neg_eq_zero]
  have hPrPs : Pr * Ps = Pr := (hPr.2.2.2 s hrs).1
  have hPsB : Ps * B = B * Ps := hPs.2.2.1
  have hPrB : Pr * B = B * Pr := hPr.2.2.1
  have h1 : B * Ps * B = Ps := by rw [← hPsB, Matrix.mul_assoc, hBB, Matrix.mul_one]
  have h2 : B * Pr * B = Pr := by rw [← hPrB, Matrix.mul_assoc, hBB, Matrix.mul_one]
  have hJJJ : J * (J * J) = -J := by rw [hJJ, Matrix.mul_neg, Matrix.mul_one]
  have hred : B * (B * Pr * Mr ^ (2 * d - 1) * Pr * X * J) * J *
      (J * X.transpose * Ps * B * Ms ^ (2 * e - 1) * B * Ps * B) =
      -(Pr * (Mr ^ (2 * d - 1) * B) * Pr *
        (B * Ps * (Ms * Ms ^ (2 * e - 1) * B) * Ps * B)) := by
    have hl : B * (B * Pr * Mr ^ (2 * d - 1) * Pr * X * J) * J *
        (J * X.transpose * Ps * B * Ms ^ (2 * e - 1) * B * Ps * B) =
        -(Pr * Mr ^ (2 * d - 1) * Pr * Ms * Ms ^ (2 * e - 1) * Ps) := by
      have ha : B * (B * Pr * Mr ^ (2 * d - 1) * Pr * X * J) * J *
          (J * X.transpose * Ps * B * Ms ^ (2 * e - 1) * B * Ps * B) =
          (B * B) * Pr * Mr ^ (2 * d - 1) * Pr * (X * (J * (J * J)) * X.transpose) *
            Ps * B * Ms ^ (2 * e - 1) * (B * Ps * B) := by simp only [Matrix.mul_assoc]
      rw [ha, hBB, Matrix.one_mul, hJJJ, h1]
      simp only [Matrix.mul_neg, Matrix.neg_mul, neg_inj]
      have hb : Pr * Mr ^ (2 * d - 1) * Pr * (X * J * X.transpose) * Ps * B =
          Pr * Mr ^ (2 * d - 1) * Pr * Ms := by
        calc Pr * Mr ^ (2 * d - 1) * Pr * (X * J * X.transpose) * Ps * B
            = Pr * Mr ^ (2 * d - 1) * (Pr * Ps) * K * Ps * B := by rw [hPrPs]
          _ = Pr * Mr ^ (2 * d - 1) * Pr * (Ps * K * Ps * B) := by simp only [Matrix.mul_assoc]
      rw [hb]
    have hr : Pr * (Mr ^ (2 * d - 1) * B) * Pr *
        (B * Ps * (Ms * Ms ^ (2 * e - 1) * B) * Ps * B) =
        Pr * Mr ^ (2 * d - 1) * Pr * Ms * Ms ^ (2 * e - 1) * Ps := by
      calc Pr * (Mr ^ (2 * d - 1) * B) * Pr * (B * Ps * (Ms * Ms ^ (2 * e - 1) * B) * Ps * B)
          = Pr * Mr ^ (2 * d - 1) * ((B * Pr * B) * Ps) * Ms * Ms ^ (2 * e - 1) * (B * Ps * B) := by
            simp only [Matrix.mul_assoc]
        _ = Pr * Mr ^ (2 * d - 1) * Pr * Ms * Ms ^ (2 * e - 1) * Ps := by rw [h2, hPrPs, h1]
    rw [hl, hr]
  rw [hred, Matrix.trace_neg, neg_eq_zero, Matrix.trace_mul_comm]
  have heven : (Ms * Ms ^ (2 * e - 1) * B).transpose = Ms * Ms ^ (2 * e - 1) * B := by
    have hKs : (Ps * K * Ps).transpose = -(Ps * K * Ps) := by
      simp [Matrix.transpose_mul, hPst, hK, Matrix.mul_assoc]
    calc (Ms * Ms ^ (2 * e - 1) * B).transpose
        = (Ms ^ (2 * e - 1) * B).transpose * (Ps * K * Ps * B).transpose := by
          rw [Matrix.mul_assoc Ms]; exact Matrix.transpose_mul Ms _
      _ = -(Ms ^ (2 * e - 1) * B) * (B * -(Ps * K * Ps)) := by
          rw [hodd_s]; simp [Matrix.transpose_mul, hKs, hBt]
      _ = Ms ^ (2 * e - 1) * (Ps * K * Ps) := by
          simp [Matrix.mul_assoc, ← Matrix.mul_assoc B B, hBB]
      _ = Ms ^ (2 * e - 1) * Ms * B := by
          change Ms ^ (2 * e - 1) * (Ps * K * Ps) = Ms ^ (2 * e - 1) * (Ps * K * Ps * B) * B
          simp [Matrix.mul_assoc, hBB]
      _ = Ms * Ms ^ (2 * e - 1) * B := by rw [← pow_succ, ← pow_succ']
  refine trace_mul_eq_zero_of_symm_skew ?_ ?_
  · calc (B * Ps * (Ms * Ms ^ (2 * e - 1) * B) * Ps * B).transpose
        = B.transpose * Ps.transpose * (Ms * Ms ^ (2 * e - 1) * B).transpose *
            Ps.transpose * B.transpose := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = B * Ps * (Ms * Ms ^ (2 * e - 1) * B) * Ps * B := by rw [hBt, hPst, heven]
  · calc (Pr * (Mr ^ (2 * d - 1) * B) * Pr).transpose
        = Pr.transpose * (Mr ^ (2 * d - 1) * B).transpose * Pr.transpose := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = -(Pr * (Mr ^ (2 * d - 1) * B) * Pr) := by
          rw [hPrt, hodd_r]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
private lemma s1_p5 {n : ℕ} {ε : Fin (2 * n) → ℝ} (hε : ∀ i, ε i ^ 2 = 1)
    {f g : MatrixSpace n → ℝ} {S₁ S₂ : MatrixSpace n → MatrixSpace n}
    (c₁ c₂ : ℝ) (hS₂ : ∀ X, (S₂ X).transpose = S₂ X)
    (hf : ∀ X U, fderiv ℝ f X U = ((c₁ • (Matrix.diagonal ε * X * S₁ X)) * U.transpose).trace)
    (hg : ∀ X U, fderiv ℝ g X U = ((c₂ • (Matrix.diagonal ε * X * S₂ X)) * U.transpose).trace)
    (hvan : ∀ X, ((X.transpose * Matrix.diagonal ε * X) * S₁ X * stdSympJ n * S₂ X).trace = 0) :
    PoissonCommute n (factorizedTwoForm n (Matrix.diagonal ε) (stdSympJ n)) f g := by
  obtain ⟨hB, hB2, hBu, hBi, hJi⟩ := diag_sign_props hε
  obtain ⟨hJ, _, _, _, hJu⟩ := stdSympJ_props n
  refine factorizedTwoForm_poissonCommute hB hBu hJ hJu hf hg fun X => ?_
  rw [hBi, hJi]
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]
  refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
  simp only [Matrix.transpose_mul, hS₂ X, hB, Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg,
    neg_eq_zero]
  rw [show Matrix.diagonal ε * (Matrix.diagonal ε * X * S₁ X) * stdSympJ n *
        (S₂ X * (X.transpose * Matrix.diagonal ε)) =
      (X * S₁ X * stdSympJ n * S₂ X) * (X.transpose * Matrix.diagonal ε) by
      simp only [← Matrix.mul_assoc, hB2, Matrix.one_mul],
    Matrix.trace_mul_comm]
  simpa only [Matrix.mul_assoc] using hvan X
private lemma s1_p6 {n : ℕ} {ε : Fin (2 * n) → ℝ} (hε : ∀ i, ε i ^ 2 = 1)
    (j k e : ℕ) (he : 1 ≤ e) (hjk : j ≤ k) {f : MatrixSpace n → ℝ}
    {C₁ : MatrixSpace n → MatrixSpace n} (c₁ : ℝ)
    (hS₁ : ∀ X, (projMat n (2 * j) * stdSympJ n * C₁ X * projMat n (2 * j)).transpose =
      projMat n (2 * j) * stdSympJ n * C₁ X * projMat n (2 * j))
    (hf : ∀ X U, fderiv ℝ f X U = ((c₁ • (Matrix.diagonal ε * X *
      (projMat n (2 * j) * stdSympJ n * C₁ X * projMat n (2 * j)))) * U.transpose).trace) :
    PoissonCommute n (factorizedTwoForm n (Matrix.diagonal ε) (stdSympJ n))
      f (spCasimir n ε k e) := by
  refine s1_p5 hε c₁ (4 * e) (s1_cgs ε k e he) hf (fderiv_spCas hε k e he)
    fun X => ?_
  let J := stdSympJ n; let Pj := projMat n (2 * j); let Pk := projMat n (2 * k)
  let G := X.transpose * Matrix.diagonal ε * X; let Sk := Pk * G * Pk
  let Ak := rightMomTrunc n ε k X; let S₁ := Pj * J * C₁ X * Pj
  obtain ⟨hJ, hJ2, _, _, _⟩ := stdSympJ_props n
  have hJt : J.transpose = -J := hJ; have hJJ : J * J = -1 := hJ2
  have hPj := projMat_props n (2 * j) ε
  have hPjPk : Pj * Pk = Pj := (hPj.2.2.2 (2 * k) (by omega)).1
  have hPkPj : Pk * Pj = Pj := (hPj.2.2.2 (2 * k) (by omega)).2
  have hPkJ : Pk * J = J * Pk := s1_pJ n k
  have hPkS₁ : Pk * S₁ = S₁ := by simp only [S₁, ← Matrix.mul_assoc, hPkPj]
  have hS₁Pk : S₁ * Pk = S₁ := by simp only [S₁, Matrix.mul_assoc, hPjPk]
  have hJPk : S₁ * J * Pk * J = -S₁ := by
    rw [Matrix.mul_assoc S₁ J Pk, ← hPkJ, ← Matrix.mul_assoc S₁ Pk, hS₁Pk,
      Matrix.mul_assoc S₁ J J, hJJ, Matrix.mul_neg, Matrix.mul_one]
  have htr1 : (G * S₁ * J * (Pk * J * Ak ^ (2 * e - 1) * Pk)).trace =
      -(S₁ * (Ak ^ (2 * e - 1) * Sk)).trace := by
    have h0 : G * S₁ * J * (Pk * J * Ak ^ (2 * e - 1) * Pk) =
        G * Pk * (S₁ * J * Pk * J) * Ak ^ (2 * e - 1) * Pk := by
      conv_lhs => rw [← hPkS₁]
      simp only [Matrix.mul_assoc]
    rw [h0, hJPk]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, neg_inj]
    rw [show G * Pk * S₁ * Ak ^ (2 * e - 1) * Pk = (G * Pk) * (S₁ * Ak ^ (2 * e - 1) * Pk) by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Sk, Matrix.mul_assoc]
  have hPkt : Pk.transpose = Pk := (projMat_props n (2 * k) ε).1
  have hSk : Sk.transpose = Sk := by
    simp [Sk, G, Matrix.transpose_mul, hPkt, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hskew : ∀ t : ℕ, ((Sk * J) ^ (2 * t + 1) * Sk).transpose = -((Sk * J) ^ (2 * t + 1) * Sk) :=
    fun t => by
      induction t with
      | zero => simp [Matrix.transpose_mul, hSk, hJt, Matrix.mul_assoc]
      | succ u hu =>
        have hsp : (Sk * J) ^ (2 * (u + 1) + 1) * Sk =
            Sk * J * ((Sk * J) ^ (2 * u + 1) * Sk) * J * Sk := by
          rw [show 2 * (u + 1) + 1 = 1 + (2 * u + 1) + 1 by omega, pow_add, pow_add, pow_one]
          simp only [Matrix.mul_assoc]
        calc ((Sk * J) ^ (2 * (u + 1) + 1) * Sk).transpose
            = Sk.transpose * J.transpose * ((Sk * J) ^ (2 * u + 1) * Sk).transpose *
                J.transpose * Sk.transpose := by
              rw [hsp]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = -((Sk * J) ^ (2 * (u + 1) + 1) * Sk) := by
              rw [hu, hSk, hJt, hsp]
              simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  have hAk_skew : (Ak ^ (2 * e - 1) * Sk).transpose = -(Ak ^ (2 * e - 1) * Sk) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le he
    change ((Sk * J) ^ (2 * (1 + t) - 1) * Sk).transpose = -((Sk * J) ^ (2 * (1 + t) - 1) * Sk)
    rw [show 2 * (1 + t) - 1 = 2 * t + 1 by omega]; exact hskew t
  rw [htr1, trace_mul_eq_zero_of_symm_skew (hS₁ X) hAk_skew, neg_zero]
private lemma s1_p7 {n : ℕ} {ε : Fin (2 * n) → ℝ} (hε : ∀ i, ε i ^ 2 = 1)
    (j k e : ℕ) (hk : 1 ≤ k) (he : 1 ≤ e) (hjk : j < k)
    {f : MatrixSpace n → ℝ} {C₁ : MatrixSpace n → MatrixSpace n} (c₁ : ℝ)
    (hS₁ : ∀ X, (projMat n (2 * j) * stdSympJ n * C₁ X * projMat n (2 * j)).transpose =
      projMat n (2 * j) * stdSympJ n * C₁ X * projMat n (2 * j))
    (hf : ∀ X U, fderiv ℝ f X U = ((c₁ • (Matrix.diagonal ε * X *
      (projMat n (2 * j) * stdSympJ n * C₁ X * projMat n (2 * j)))) * U.transpose).trace) :
    PoissonCommute n (factorizedTwoForm n (Matrix.diagonal ε) (stdSympJ n))
      f (spShift n ε k e) := by
  refine s1_p5 hε c₁ 2 (s1_sgs ε k e hk he) hf (fderiv_spShf hε k e hk he)
    fun X => ?_
  let J := stdSympJ n; let Pj := projMat n (2 * j); let Pk := projMat n (2 * k)
  let G := X.transpose * Matrix.diagonal ε * X; let Sk := Pk * G * Pk
  let Ak := rightMomTrunc n ε k X; let Ek := blockSympE n k
  let Re := rightShiftSum n ε k e X; let S₁ := Pj * J * C₁ X * Pj
  obtain ⟨hJ, hJ2, _, _, _⟩ := stdSympJ_props n
  have hJt : J.transpose = -J := hJ; have hJJ : J * J = -1 := hJ2
  have hPj := projMat_props n (2 * j) ε; have hPk := projMat_props n (2 * k) ε
  have hPkt : Pk.transpose = Pk := hPk.1; have hPki : Pk * Pk = Pk := hPk.2.1
  have hPjPk : Pj * Pk = Pj := (hPj.2.2.2 (2 * k) (by omega)).1
  have hPkPj : Pk * Pj = Pj := (hPj.2.2.2 (2 * k) (by omega)).2
  have hPkJ : Pk * J = J * Pk := s1_pJ n k
  have hE := blockSympE_props n k hk
  have hS₁Pk : S₁ * Pk = S₁ := by simp only [S₁, Matrix.mul_assoc, hPjPk]
  have hPkS₁ : Pk * S₁ = S₁ := by simp only [S₁, ← Matrix.mul_assoc, hPkPj]
  have hS₁Ek : S₁ * Ek = 0 := by
    dsimp only [S₁]; rw [Matrix.mul_assoc _ Pj Ek, (hE.2.2.2.2 j hjk).1, Matrix.mul_zero]
  have hJPk : S₁ * J * Pk * J = -S₁ := by
    rw [Matrix.mul_assoc S₁ J Pk, ← hPkJ, ← Matrix.mul_assoc S₁ Pk, hS₁Pk,
      Matrix.mul_assoc S₁ J J, hJJ, Matrix.mul_neg, Matrix.mul_one]
  have htr1 : (G * S₁ * J * (Pk * J * Re * Pk)).trace = -(S₁ * (Re * Sk)).trace := by
    have h0 : G * S₁ * J * (Pk * J * Re * Pk) = G * Pk * (S₁ * J * Pk * J) * Re * Pk := by
      conv_lhs => rw [← hPkS₁]
      simp only [Matrix.mul_assoc]
    rw [h0, hJPk]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, neg_inj]
    rw [show G * Pk * S₁ * Re * Pk = (G * Pk) * (S₁ * Re * Pk) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Sk, Matrix.mul_assoc]
  have hcomm0 : (J * S₁ * (Ak * Re - Re * Ak)).trace = 0 := by
    rw [s1_tel ε k e he X, mul_sub, Matrix.trace_sub, sub_eq_zero]
    have hEJ : Ek * J * Pj = 0 := by
      rw [Matrix.mul_assoc, ← s1_pJ n j, ← Matrix.mul_assoc,
        (hE.2.2.2.2 j hjk).2, Matrix.zero_mul]
    have h1 : (J * S₁ * (Ak ^ (2 * e - 1) * Ek)).trace = 0 := by
      rw [Matrix.trace_mul_comm,
        show Ak ^ (2 * e - 1) * Ek * (J * S₁) =
          Ak ^ (2 * e - 1) * (Ek * J * Pj) * (J * C₁ X * Pj) by simp only [S₁, Matrix.mul_assoc],
        hEJ, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero]
    have h2 : (J * S₁ * (Ek * Ak ^ (2 * e - 1))).trace = 0 := by
      rw [← Matrix.mul_assoc (J * S₁) Ek, Matrix.mul_assoc J S₁ Ek, hS₁Ek, Matrix.mul_zero,
        Matrix.zero_mul, Matrix.trace_zero]
    rw [h1, h2]
  have hSk : Sk.transpose = Sk := by
    simp [Sk, G, Matrix.transpose_mul, hPkt, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hSkP : Sk * Pk = Sk := by simp only [Sk, Matrix.mul_assoc, hPki]
  have hrt : Pk * Re.transpose * Pk = Pk * J * Re * Pk * J := by
    have h1 : -(Pk * Re.transpose * J * Pk) = Pk * J * Re * Pk := by
      have h0 : (Pk * J * Re * Pk).transpose = Pk * J * Re * Pk := s1_sgs ε k e hk he X
      simpa only [Matrix.transpose_mul, hPkt, hJt, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.mul_assoc] using h0
    have h2 := congrArg (· * J) h1
    have hJPKJ : Pk * Re.transpose * J * Pk * J = -(Pk * Re.transpose * Pk) := by
      rw [Matrix.mul_assoc (Pk * Re.transpose) J Pk, ← hPkJ,
        ← Matrix.mul_assoc (Pk * Re.transpose) Pk J, Matrix.mul_assoc _ J J, hJJ,
        Matrix.mul_neg, Matrix.mul_one]
    rw [Matrix.neg_mul, hJPKJ, neg_neg] at h2
    exact h2
  have hp1 : (J * S₁ * (Ak * Re)).trace = (S₁ * (Re * Sk)).trace := by
    have hs1t : S₁.transpose = S₁ := hS₁ X
    have ha : (S₁ * (Re * Sk)).trace = (S₁ * (Sk * (Pk * Re.transpose * Pk))).trace := by
      calc (S₁ * (Re * Sk)).trace
          = ((Re * Sk).transpose * S₁.transpose).trace := by
            rw [← Matrix.trace_transpose, Matrix.transpose_mul]
        _ = (S₁ * (Sk * Re.transpose)).trace := by
            rw [hs1t, Matrix.transpose_mul, hSk, Matrix.trace_mul_comm]
        _ = (Pk * S₁ * ((Sk * Pk) * Re.transpose)).trace := by rw [hPkS₁, hSkP]
        _ = (S₁ * (Sk * (Pk * Re.transpose * Pk))).trace := by
            rw [Matrix.mul_assoc Pk S₁, Matrix.trace_mul_comm Pk]; simp only [Matrix.mul_assoc]
    symm
    rw [ha, hrt,
      show S₁ * (Sk * (Pk * J * Re * Pk * J)) = (S₁ * ((Sk * Pk) * J * Re)) * (Pk * J) by
        simp only [Matrix.mul_assoc],
      hSkP, hPkJ, Matrix.trace_mul_comm _ (J * Pk),
      show J * Pk * (S₁ * (Sk * J * Re)) = J * (Pk * S₁) * (Sk * J * Re) by
        simp only [Matrix.mul_assoc],
      hPkS₁]; rfl
  have hp2 : (J * S₁ * (Re * Ak)).trace = -(S₁ * (Re * Sk)).trace := by
    change (J * S₁ * (Re * (Sk * J))).trace = _
    rw [show J * S₁ * (Re * (Sk * J)) = (J * S₁ * (Re * Sk)) * J by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm,
      show J * (J * S₁ * (Re * Sk)) = (J * J) * (S₁ * (Re * Sk)) by simp only [Matrix.mul_assoc],
      hJJ, Matrix.neg_mul, Matrix.one_mul, Matrix.trace_neg]
  rw [mul_sub, Matrix.trace_sub, hp1, hp2] at hcomm0
  rw [htr1]; linarith
private lemma s1_p8 {n : ℕ} {ε : Fin (2 * n) → ℝ} (hε : ∀ i, ε i ^ 2 = 1)
    (k d e : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d) (he : 1 ≤ e) :
    PoissonCommute n (factorizedTwoForm n (Matrix.diagonal ε) (stdSympJ n))
      (spShift n ε k d) (spShift n ε k e) := by
  refine s1_p5 hε 2 2 (s1_sgs ε k e hk he)
    (fderiv_spShf hε k d hk hd) (fderiv_spShf hε k e hk he) fun X => ?_
  let J := stdSympJ n; let Pk := projMat n (2 * k)
  let G := X.transpose * Matrix.diagonal ε * X; let Sk := Pk * G * Pk
  let Ak := rightMomTrunc n ε k X; let Ek := blockSympE n k
  let Cd := rightShiftSum n ε k d X; let Ce := rightShiftSum n ε k e X
  obtain ⟨hJ, hJ2, _, _, _⟩ := stdSympJ_props n
  have hJt : J.transpose = -J := hJ; have hJJ : J * J = -1 := hJ2
  have hPk := projMat_props n (2 * k) ε
  have hPki : Pk * Pk = Pk := hPk.2.1
  have hPkJ : Pk * J = J * Pk := s1_pJ n k
  have hE := blockSympE_props n k hk
  have hEP1 : Pk * Ek = Ek := hE.2.2.1
  have hEP2 : Ek * Pk = Ek := hE.2.2.2.1
  have hPkA : Pk * Ak = Ak := by
    change Pk * (Pk * G * Pk * J) = Pk * G * Pk * J; simp only [← Matrix.mul_assoc, hPki]
  have hAPk : Ak * Pk = Ak := by
    change Pk * G * Pk * J * Pk = Pk * G * Pk * J
    rw [Matrix.mul_assoc _ J Pk, ← hPkJ, ← Matrix.mul_assoc _ Pk J,
      Matrix.mul_assoc (Pk * G) Pk Pk, hPki]
  have hPkr (m : ℕ) : Pk * rightShiftSum n ε k m X = rightShiftSum n ε k m X ∧
      rightShiftSum n ε k m X * Pk = rightShiftSum n ε k m X := by
    refine ⟨?_, ?_⟩
    · dsimp only [rightShiftSum]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      cases 2 * m - 2 - a with
      | zero => rw [pow_zero, Matrix.one_mul, ← Matrix.mul_assoc, hEP1]
      | succ v =>
        rw [pow_succ', ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPkA,
          Matrix.mul_assoc]
    · dsimp only [rightShiftSum]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      cases a with
      | zero => rw [pow_zero, Matrix.mul_one, Matrix.mul_assoc, hEP2]
      | succ v =>
        change rightMomTrunc n ε k X ^ _ * blockSympE n k * Ak ^ (v + 1) * Pk =
          rightMomTrunc n ε k X ^ _ * blockSympE n k * Ak ^ (v + 1)
        rw [pow_succ, ← Matrix.mul_assoc _ (Ak ^ v) Ak, Matrix.mul_assoc _ Ak Pk, hAPk,
          Matrix.mul_assoc _ (Ak ^ v) Ak]
  have hJPJ : Pk * J * Pk * J = -Pk := by
    rw [Matrix.mul_assoc Pk J Pk, ← hPkJ, ← Matrix.mul_assoc Pk Pk, hPki,
      Matrix.mul_assoc Pk J J, hJJ, Matrix.mul_neg, Matrix.mul_one]
  have hlhs : (G * (Pk * J * Cd * Pk) * J * (Pk * J * Ce * Pk)).trace = -(Ak * Cd * Ce).trace := by
    rw [show G * (Pk * J * Cd * Pk) * J * (Pk * J * Ce * Pk) =
        (G * Pk * J * Cd * (Pk * J * Pk * J) * Ce) * Pk by simp only [Matrix.mul_assoc],
      hJPJ, Matrix.trace_mul_comm _ Pk]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, neg_inj]
    have h0 : Pk * (G * Pk * J * Cd * Pk * Ce) = (Pk * G * Pk * J) * Cd * (Pk * Ce) := by
      simp only [Matrix.mul_assoc]
    rw [h0, (hPkr e).1]; rfl
  have hskew_ce : (Ak * Cd * Ce).trace = (Cd * Ak * Ce).trace := by
    have h1 : (Cd * Ak * Ce).trace - (Ak * Cd * Ce).trace =
        (Cd * (Ak * Ce - Ce * Ak)).trace := by
      rw [mul_sub, Matrix.trace_sub,
        show Cd * (Ce * Ak) = (Cd * Ce) * Ak by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm (Cd * Ce) Ak]; simp only [Matrix.mul_assoc]
    have h2 : (Cd * (Ak * Ce - Ce * Ak)).trace = 0 := by
      rw [s1_tel ε k e he X, mul_sub, Matrix.trace_sub, sub_eq_zero]
      dsimp only [Cd, rightShiftSum]
      rw [Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
      conv_rhs => rw [← Finset.sum_range_reflect
        (fun a => (Ak ^ (2 * d - 2 - a) * Ek * Ak ^ a * (Ek * Ak ^ (2 * e - 1))).trace)
        (2 * d - 1)]
      refine Finset.sum_congr rfl fun a ha => ?_
      have := Finset.mem_range.mp ha
      rw [show 2 * d - 1 - 1 - a = 2 * d - 2 - a by omega,
        show 2 * d - 2 - (2 * d - 2 - a) = a by omega]
      calc (Ak ^ (2 * d - 2 - a) * Ek * Ak ^ a * (Ak ^ (2 * e - 1) * Ek)).trace
          = (Ek * (Ak ^ a * Ak ^ (2 * e - 1)) * (Ek * Ak ^ (2 * d - 2 - a))).trace := by
            rw [show Ak ^ (2 * d - 2 - a) * Ek * Ak ^ a * (Ak ^ (2 * e - 1) * Ek) =
                Ak ^ (2 * d - 2 - a) * (Ek * (Ak ^ a * Ak ^ (2 * e - 1)) * Ek) by
                simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
        _ = (Ak ^ a * Ek * Ak ^ (2 * d - 2 - a) * (Ek * Ak ^ (2 * e - 1))).trace := by
            rw [← pow_add, add_comm a, pow_add,
              show Ek * (Ak ^ (2 * e - 1) * Ak ^ a) * (Ek * Ak ^ (2 * d - 2 - a)) =
                (Ek * Ak ^ (2 * e - 1)) * (Ak ^ a * Ek * Ak ^ (2 * d - 2 - a)) by
                simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    linarith
  have hrt (m : ℕ) (hm : 1 ≤ m) :
      (rightShiftSum n ε k m X).transpose = J * rightShiftSum n ε k m X * J := by
    have h0 : (Pk * J * rightShiftSum n ε k m X * Pk).transpose =
        Pk * J * rightShiftSum n ε k m X * Pk := s1_sgs ε k m hk hm X
    have h1 : Pk * J * rightShiftSum n ε k m X * Pk = J * rightShiftSum n ε k m X := by
      rw [hPkJ, Matrix.mul_assoc J Pk, (hPkr m).1, Matrix.mul_assoc, (hPkr m).2]
    rw [h1, Matrix.transpose_mul, hJt, Matrix.mul_neg] at h0
    have h2 := congrArg (· * J) h0
    rw [Matrix.neg_mul, Matrix.mul_assoc _ J J, hJJ, Matrix.mul_neg, Matrix.mul_one, neg_neg] at h2
    exact h2
  have hPkt : Pk.transpose = Pk := hPk.1
  have hSk : Sk.transpose = Sk := by
    simp [Sk, G, Matrix.transpose_mul, hPkt, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hanti : (Ak * Cd * Ce).trace = -(Cd * Ak * Ce).trace := by
    calc (Ak * Cd * Ce).trace
        = (Ce.transpose * Cd.transpose * (J.transpose * Sk.transpose)).trace := by
          rw [← Matrix.trace_transpose]; change (Sk * J * Cd * Ce).transpose.trace = _
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ((J * Ce * J) * (J * Cd * J) * (-J * Sk)).trace := by
          rw [hrt e he, hrt d hd, hJt, hSk]
      _ = -(Ce * Cd * Ak).trace := by
          rw [show (J * Ce * J) * (J * Cd * J) * (-J * Sk) =
              -(J * (Ce * (J * J) * Cd * (J * J) * Sk)) by
              simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc],
            hJJ, Matrix.trace_neg, neg_inj, Matrix.trace_mul_comm J]
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, neg_neg, Matrix.mul_assoc]; rfl
      _ = -(Cd * Ak * Ce).trace := by
          rw [Matrix.mul_assoc Ce Cd Ak, Matrix.trace_mul_comm Ce, Matrix.mul_assoc]
  rw [hlhs]; linarith
private lemma signedIntegral_poissonCommute {n : ℕ} {ε : Fin (2 * n) → ℝ}
    (hε : ∀ i, ε i ^ 2 = 1) (idx₁ idx₂ : IntLabel n) :
    PoissonCommute n (factorizedTwoForm n (Matrix.diagonal ε) (stdSympJ n))
      (signedIntegral n ε idx₁) (signedIntegral n ε idx₂) := by
  obtain ⟨hB, _, hBu, _, _⟩ := diag_sign_props hε
  obtain ⟨hJ, _, _, _, hJu⟩ := stdSympJ_props n
  have hsymp := factorizedTwoForm_isSymplectic hB hBu hJ hJu
  have hsym {f g : MatrixSpace n → ℝ}
      (h : PoissonCommute n (factorizedTwoForm n (Matrix.diagonal ε) (stdSympJ n)) f g) :
      PoissonCommute n (factorizedTwoForm n (Matrix.diagonal ε) (stdSympJ n)) g f :=
    fun X U V hU hV => by rw [twoForm_skew hsymp.1.2.1 X U V, h X V U hV hU, neg_zero]
  have hp (m : ℕ) : 1 ≤ m + 1 := Nat.succ_pos m
  rcases idx₁ with ⟨⟩ | ⟨r₁, d₁⟩ | d₁ | ⟨k₁, d₁⟩ | ⟨k₁, d₁⟩ <;>
    rcases idx₂ with ⟨⟩ | ⟨r₂, d₂⟩ | d₂ | ⟨k₂, d₂⟩ | ⟨k₂, d₂⟩
  · exact fun X U V hU hV => by
      have : U = V := sub_eq_zero.mp (hsymp.1.2.2.1 X (U - V) fun W => by
        rw [map_sub, LinearMap.sub_apply, hU W, hV W, sub_self])
      rw [this]; exact hsymp.1.2.1 X V
  · exact s1_p1 hε _ _ (hp _)
  · exact s1_p1 hε _ _ (hp _)
  · exact s1_p2 hε _ (s1_cgs ε _ _ (hp _)) (fderiv_spCas hε _ _ (hp _))
  · exact s1_p2 hε _ (s1_sgs ε _ _ (hp _) (hp _))
      (fderiv_spShf hε _ _ (hp _) (hp _))
  · exact hsym (s1_p1 hε _ _ (hp _))
  · rcases le_total r₁.1.1 r₂.1.1 with h | h
    · exact s1_p4 hε _ _ _ _ (hp _) (hp _) h
    · exact hsym (s1_p4 hε _ _ _ _ (hp _) (hp _) h)
  · exact s1_p4 hε _ _ _ _ (hp _) (hp _) r₁.1.2.le
  · exact s1_p3 hε _ _ (hp _) _ (s1_cgs ε _ _ (hp _)) (fderiv_spCas hε _ _ (hp _))
  · exact s1_p3 hε _ _ (hp _) _ (s1_sgs ε _ _ (hp _) (hp _))
      (fderiv_spShf hε _ _ (hp _) (hp _))
  · exact hsym (s1_p1 hε _ _ (hp _))
  · exact hsym (s1_p4 hε _ _ _ _ (hp _) (hp _) r₂.1.2.le)
  · exact s1_p4 hε _ _ _ _ (hp _) (hp _) le_rfl
  · exact s1_p3 hε _ _ (hp _) _ (s1_cgs ε _ _ (hp _)) (fderiv_spCas hε _ _ (hp _))
  · exact s1_p3 hε _ _ (hp _) _ (s1_sgs ε _ _ (hp _) (hp _))
      (fderiv_spShf hε _ _ (hp _) (hp _))
  · exact hsym (s1_p2 hε _ (s1_cgs ε _ _ (hp _)) (fderiv_spCas hε _ _ (hp _)))
  · exact hsym (s1_p3 hε _ _ (hp _) _ (s1_cgs ε _ _ (hp _))
      (fderiv_spCas hε _ _ (hp _)))
  · exact hsym (s1_p3 hε _ _ (hp _) _ (s1_cgs ε _ _ (hp _))
      (fderiv_spCas hε _ _ (hp _)))
  · rcases le_total (k₁.1 + 1) (k₂.1 + 1) with h | h
    · exact s1_p6 hε _ _ _ (hp _) h _ (s1_cgs ε _ _ (hp _))
        (fderiv_spCas hε _ _ (hp _))
    · exact hsym (s1_p6 hε _ _ _ (hp _) h _ (s1_cgs ε _ _ (hp _))
        (fderiv_spCas hε _ _ (hp _)))
  · rcases lt_or_ge (k₁.1 + 1) (k₂.1 + 1) with h | h
    · exact s1_p7 hε _ _ _ (hp _) (hp _) h _ (s1_cgs ε _ _ (hp _))
        (fderiv_spCas hε _ _ (hp _))
    · exact hsym (s1_p6 hε _ _ _ (hp _) h _ (s1_sgs ε _ _ (hp _) (hp _))
        (fderiv_spShf hε _ _ (hp _) (hp _)))
  · exact hsym (s1_p2 hε _ (s1_sgs ε _ _ (hp _) (hp _))
      (fderiv_spShf hε _ _ (hp _) (hp _)))
  · exact hsym (s1_p3 hε _ _ (hp _) _ (s1_sgs ε _ _ (hp _) (hp _))
      (fderiv_spShf hε _ _ (hp _) (hp _)))
  · exact hsym (s1_p3 hε _ _ (hp _) _ (s1_sgs ε _ _ (hp _) (hp _))
      (fderiv_spShf hε _ _ (hp _) (hp _)))
  · rcases lt_or_ge (k₂.1 + 1) (k₁.1 + 1) with h | h
    · exact hsym (s1_p7 hε _ _ _ (hp _) (hp _) h _ (s1_cgs ε _ _ (hp _))
        (fderiv_spCas hε _ _ (hp _)))
    · exact s1_p6 hε _ _ _ (hp _) h _ (s1_sgs ε _ _ (hp _) (hp _))
        (fderiv_spShf hε _ _ (hp _) (hp _))
  · rcases lt_trichotomy (k₁.1 + 1) (k₂.1 + 1) with h | heq | h
    · exact s1_p7 hε _ _ _ (hp _) (hp _) h _ (s1_sgs ε _ _ (hp _) (hp _))
        (fderiv_spShf hε _ _ (hp _) (hp _))
    · obtain rfl : k₁ = k₂ := Fin.ext (by omega)
      exact s1_p8 hε _ _ _ (hp _) (hp _) (hp _)
    · exact hsym (s1_p7 hε _ _ _ (hp _) (hp _) h _ (s1_sgs ε _ _ (hp _) (hp _))
        (fderiv_spShf hε _ _ (hp _) (hp _)))
private lemma soCasimir_top_eq_spCasimir_top (n : ℕ) (ε : Fin (2 * n) → ℝ) (d : ℕ)
    (hd : 1 ≤ d) (X : MatrixSpace n) :
    soCasimir n ε (2 * n) d X = spCasimir n ε n d X := by
  have hP : projMat n (2 * n) = 1 := by
    ext i j; by_cases h : i = j
    · subst h; simp [projMat]
    · simp [projMat, h]
  have hpow_cycle (A C : MatrixSpace n) (m : ℕ) (hm : 1 ≤ m) :
      ((A * C) ^ m).trace = ((C * A) ^ m).trace := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hsh : ∀ u : ℕ, (A * C) ^ (1 + u) = A * ((C * A) ^ u * C) := fun u => by
      induction u with
      | zero => simp
      | succ v hv =>
        rw [show 1 + (v + 1) = (1 + v) + 1 by omega, pow_succ, hv, pow_succ]
        simp [Matrix.mul_assoc]
    rw [hsh t, Matrix.trace_mul_comm, show 1 + t = t + 1 by omega, pow_succ]
    simp [Matrix.mul_assoc]
  dsimp only [soCasimir, spCasimir, leftMomTrunc, rightMomTrunc]
  simp only [hP, Matrix.one_mul, Matrix.mul_one]
  simpa [Matrix.mul_assoc] using
    hpow_cycle (X * stdSympJ n) (X.transpose * Matrix.diagonal ε) (2 * d) (by omega)
private lemma isOpen_and_dense_iInter {α ι : Type*} [TopologicalSpace α] [Finite ι]
    {U : ι → Set α} (ho : ∀ i, IsOpen (U i)) (hd : ∀ i, Dense (U i)) :
    IsOpen (⋂ i, U i) ∧ Dense (⋂ i, U i) := by
  refine ⟨isOpen_iInter_of_finite ho, ?_⟩
  cases nonempty_fintype ι
  suffices h : ∀ s : Finset ι, IsOpen (⋂ i ∈ s, U i) ∧ Dense (⋂ i ∈ s, U i) by
    simpa using (h Finset.univ).2
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simp [dense_univ]
  | @insert a s _ ih =>
    simp only [Finset.mem_insert, Set.iInter_iInter_eq_or_left]
    refine ⟨(ho a).inter ih.1, ?_⟩
    rw [dense_iff_inter_open]
    intro V hVo hVne
    obtain ⟨x, hxV, hxa⟩ := (hd a).inter_open_nonempty V hVo hVne
    obtain ⟨y, ⟨hyV, hya⟩, hys⟩ :=
      ih.2.inter_open_nonempty (V ∩ U a) (hVo.inter (ho a)) ⟨x, hxV, hxa⟩
    exact ⟨y, hyV, hya, hys⟩
private lemma isPoly_det_of_entries {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : MatrixSpace n → Matrix ι ι ℝ}
    (hM : ∀ i j, IsPolynomialFunction n (fun X => M X i j)) :
    IsPolynomialFunction n (fun X => (M X).det) := by
  choose P hP using hM
  exact ⟨∑ σ : Equiv.Perm ι,
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : ι, P (σ i) i,
    fun X => by simp [Matrix.det_apply, map_sum, map_prod, hP, Units.smul_def, zsmul_eq_mul]⟩
private lemma isPoly_adjugate_entries (n : ℕ) (i j : Fin (2 * n)) :
    IsPolynomialFunction n (fun X => Matrix.adjugate X i j) := by
  obtain ⟨P, hP⟩ := isPoly_det_of_entries (n := n)
    (M := fun X : MatrixSpace n => X.updateRow j (Pi.single i 1)) fun r c => by
      by_cases hr : r = j
      · exact ⟨MvPolynomial.C (if c = i then 1 else 0), fun X => by
          subst hr; by_cases hc : c = i <;> simp [Matrix.updateRow_self, hc]⟩
      · exact ⟨MvPolynomial.X (r, c), fun X => by simp [Matrix.updateRow_ne hr]⟩
  exact ⟨P, fun X => (Matrix.adjugate_apply X i j).trans (hP X)⟩
private abbrev LeftLabel (n : ℕ) : Type :=
  Σ r : {r : Fin (2 * n) // 2 ≤ r.1}, Fin (r.1.1 / 2)
private def leftSkewBasis (n : ℕ) (α : LeftLabel n) : MatrixSpace n :=
  let u : Fin (2 * n) := ⟨α.1.1.1 - 2 * (α.2.1 + 1), by have := α.1.1.2; omega⟩
  Matrix.single u α.1.1 1 - Matrix.single α.1.1 u 1
private lemma leftSkewBasis_transpose (n : ℕ) (α : LeftLabel n) :
    (leftSkewBasis n α).transpose = -leftSkewBasis n α := by
  ext i j
  simp [leftSkewBasis, Matrix.single_apply, and_comm]
private noncomputable def leftPairingMat (n : ℕ) (ε : Fin (2 * n) → ℝ) (X : MatrixSpace n) :
    Matrix (LeftLabel n) (LeftLabel n) ℝ :=
  fun α₁ α₂ =>
    fderiv ℝ (soCasimir n ε α₁.1.1.1 (α₁.2.1 + 1)) X
      (Matrix.diagonal ε * leftSkewBasis n α₂ * X)
private lemma leftPairingMat_exists_det_ne_zero (n : ℕ) {ε : Fin (2 * n) → ℝ}
    (hε : ∀ i, ε i ^ 2 = 1) :
    (∀ α₁ α₂, IsPolynomialFunction n (fun X => leftPairingMat n ε X α₁ α₂)) ∧
      ∃ X₀ : MatrixSpace n, (leftPairingMat n ε X₀).det ≠ 0 := by
  have hε_ne (i : Fin (2 * n)) : ε i ≠ 0 := fun h0 => by simpa [h0] using hε i
  let B := Matrix.diagonal ε
  have hB2 : B * B = 1 := by
    ext i j; by_cases h : i = j
    · subst h; simp [B, ← sq, hε i]
    · simp [B, h]
  have hentry (X : MatrixSpace n) (α₁ α₂ : LeftLabel n) :
      leftPairingMat n ε X α₁ α₂ =
        -(4 * ((α₁.2.1 + 1 : ℕ) : ℝ)) *
          (projMat n α₁.1.1.1 * leftMomTrunc n ε α₁.1.1.1 X ^ (2 * (α₁.2.1 + 1) - 1) *
            projMat n α₁.1.1.1 * (X * stdSympJ n * X.transpose) * leftSkewBasis n α₂).trace := by
    dsimp only [leftPairingMat]
    rw [fderiv_soCasimir hε α₁.1.1.1 (α₁.2.1 + 1) (Nat.succ_pos _) X _]
    simp only [Matrix.transpose_mul, leftSkewBasis_transpose, Matrix.diagonal_transpose,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.trace_neg]
    have htr : (B * projMat n α₁.1.1.1 *
        leftMomTrunc n ε α₁.1.1.1 X ^ (2 * (α₁.2.1 + 1) - 1) * projMat n α₁.1.1.1 *
        X * stdSympJ n * (X.transpose * (leftSkewBasis n α₂ * B))).trace =
        (projMat n α₁.1.1.1 * leftMomTrunc n ε α₁.1.1.1 X ^ (2 * (α₁.2.1 + 1) - 1) *
          projMat n α₁.1.1.1 * (X * stdSympJ n * X.transpose) * leftSkewBasis n α₂).trace := by
      rw [show B * projMat n α₁.1.1.1 *
          leftMomTrunc n ε α₁.1.1.1 X ^ (2 * (α₁.2.1 + 1) - 1) * projMat n α₁.1.1.1 *
          X * stdSympJ n * (X.transpose * (leftSkewBasis n α₂ * B)) =
          (B * (projMat n α₁.1.1.1 * leftMomTrunc n ε α₁.1.1.1 X ^ (2 * (α₁.2.1 + 1) - 1) *
            projMat n α₁.1.1.1 * (X * stdSympJ n * X.transpose) * leftSkewBasis n α₂)) * B by
          simp [Matrix.mul_assoc],
        Matrix.trace_mul_comm, ← Matrix.mul_assoc B B, hB2, Matrix.one_mul]
    rw [htr]; ring
  have hpoly (α₁ α₂ : LeftLabel n) :
      IsPolynomialFunction n (fun X => leftPairingMat n ε X α₁ α₂) := by
    have hc (C : MatrixSpace n) : ∀ i j, IsPolynomialFunction n (fun _ => C i j) :=
      fun i j => ⟨MvPolynomial.C (C i j), fun _ => by simp⟩
    have hid : ∀ i j, IsPolynomialFunction n (fun X => X i j) :=
      fun i j => ⟨MvPolynomial.X (i, j), fun _ => by simp⟩
    have htr : ∀ i j, IsPolynomialFunction n (fun X => X.transpose i j) :=
      fun i j => ⟨MvPolynomial.X (j, i), fun _ => by simp⟩
    have hK := isPoly_mat_mul (isPoly_mat_mul hid (hc (stdSympJ n))) htr
    have hM := isPoly_mat_mul (isPoly_mat_mul (isPoly_mat_mul (hc (projMat n α₁.1.1.1)) hK)
      (hc (projMat n α₁.1.1.1))) (hc B)
    obtain ⟨P, hP⟩ := isPoly_matrix_entries (isPoly_mat_mul (isPoly_mat_mul
      (isPoly_mat_mul (isPoly_mat_mul (hc (projMat n α₁.1.1.1))
        (isPoly_mat_pow hM (2 * (α₁.2.1 + 1) - 1))) (hc (projMat n α₁.1.1.1))) hK)
      (hc (leftSkewBasis n α₂)))
    exact ⟨MvPolynomial.C (-(4 * ((α₁.2.1 + 1 : ℕ) : ℝ))) * P,
      fun X => by
        dsimp only; rw [hentry, map_mul, MvPolynomial.eval_C, ← hP]
        rfl⟩
  let X_L : MatrixSpace n := Matrix.of fun i j =>
    if i.1 = j.1 then 1
    else if i.1 % 2 = 0 ∧ i.1 = j.1 + 2 then -1
    else 0
  let K₀ : MatrixSpace n := Matrix.of fun i j =>
    if j.1 = i.1 + 1 then 1
    else if i.1 = j.1 + 1 then -1
    else 0
  have hXJ (i k : Fin (2 * n)) : (X_L * stdSympJ n) i k =
      if i.1 % 2 = 0 then
        (if k.1 = i.1 + 1 then 1 else if i.1 = k.1 + 1 then -1 else 0)
      else (if i.1 = k.1 + 1 then -1 else 0) := by
    have hJe {a b : Fin (2 * n)} (ha : a.1 % 2 = 0) :
        stdSympJ n a b = if b.1 = a.1 + 1 then 1 else 0 := by
      simp [stdSympJ, ha]
    have hJo {a b : Fin (2 * n)} (ha : ¬ a.1 % 2 = 0) :
        stdSympJ n a b = if a.1 = b.1 + 1 then -1 else 0 := by
      have h1 : a.1 % 2 = 1 := by omega
      simp [stdSympJ, h1]
    rw [Matrix.mul_apply]
    by_cases hk : k.1 % 2 = 0
    · have h1 : k.1 + 1 < 2 * n := by have := k.2; omega
      let m : Fin (2 * n) := ⟨k.1 + 1, h1⟩
      rw [Finset.sum_eq_single m (fun a _ ha => by
          by_cases hae : a.1 % 2 = 0
          · rw [hJe hae, if_neg (by omega), mul_zero]
          · rw [hJo hae, if_neg (show a.1 ≠ k.1 + 1 from fun e => ha (Fin.ext e)), mul_zero])
        (fun hc => (hc (Finset.mem_univ _)).elim),
        hJo (show ¬ m.1 % 2 = 0 by dsimp [m]; omega), if_pos rfl]
      dsimp only [X_L]; rw [Matrix.of_apply]
      by_cases hi : i.1 % 2 = 0
      · rw [if_pos hi, if_neg (show i.1 ≠ m.1 by dsimp [m]; omega), if_neg (by dsimp [m]; omega),
          if_neg (by omega), if_neg (by omega), zero_mul]
      · rw [if_neg hi]
        by_cases e : i.1 = k.1 + 1
        · rw [if_pos e, if_pos e, one_mul]
        · rw [if_neg e, if_neg (by omega), if_neg e, zero_mul]
    · have h1 : k.1 - 1 < 2 * n := by have := k.2; omega
      let m : Fin (2 * n) := ⟨k.1 - 1, h1⟩
      rw [Finset.sum_eq_single m (fun a _ ha => by
          by_cases hae : a.1 % 2 = 0
          · rw [hJe hae,
              if_neg (show k.1 ≠ a.1 + 1 from fun e => ha (Fin.ext (by dsimp [m]; omega))),
              mul_zero]
          · rw [hJo hae, if_neg (by omega), mul_zero])
        (fun hc => (hc (Finset.mem_univ _)).elim),
        hJe (show m.1 % 2 = 0 by dsimp [m]; omega),
        if_pos (by dsimp [m]; omega), mul_one]
      dsimp only [X_L]; rw [Matrix.of_apply]
      by_cases hi : i.1 % 2 = 0
      · rw [if_pos hi]
        by_cases e1 : k.1 = i.1 + 1
        · rw [if_pos (show i.1 = m.1 by dsimp [m]; omega), if_pos e1]
        · rw [if_neg (show i.1 ≠ m.1 by dsimp [m]; omega), if_neg e1]
          by_cases e2 : i.1 = k.1 + 1
          · rw [if_pos ⟨hi, by dsimp [m]; omega⟩, if_pos e2]
          · rw [if_neg (by dsimp [m]; omega), if_neg e2]
      · rw [if_neg hi, if_neg (show i.1 ≠ m.1 by dsimp [m]; omega),
          if_neg (fun h => hi h.1), if_neg (by omega)]
  have hK₀ : X_L * stdSympJ n * X_L.transpose = K₀ := Matrix.ext fun i j => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hXJ, K₀, Matrix.of_apply]
    by_cases hi : i.1 % 2 = 0
    · simp only [hi, ↓reduceIte]
      by_cases hj : j.1 % 2 = 0
      · have h0 : ∀ k : Fin (2 * n),
            (if k.1 = i.1 + 1 then (1 : ℝ) else if i.1 = k.1 + 1 then -1 else 0) * X_L j k = 0 :=
          fun k => by
            simp only [X_L, Matrix.of_apply]; split_ifs <;> first | (exfalso; omega) | norm_num
        simp only [h0, Finset.sum_const_zero]; split_ifs <;> first | (exfalso; omega) | norm_num
      · rw [Finset.sum_eq_single j
          (fun k _ hk => by
            have : k.1 ≠ j.1 := fun e => hk (Fin.ext e)
            simp only [X_L, Matrix.of_apply]; split_ifs <;> first | (exfalso; omega) | norm_num)
          (fun hc => (hc (Finset.mem_univ _)).elim)]
        simp only [X_L, Matrix.of_apply]; split_ifs <;> norm_num
    · simp only [hi, ↓reduceIte]
      have h1 : i.1 - 1 < 2 * n := by have := i.2; omega
      rw [Finset.sum_eq_single (⟨i.1 - 1, h1⟩ : Fin (2 * n))
        (fun k _ hk => by
          have : k.1 ≠ i.1 - 1 := fun e => hk (Fin.ext e)
          split_ifs <;> first | (exfalso; omega) | norm_num)
        (fun hc => (hc (Finset.mem_univ _)).elim)]
      simp only [X_L, Matrix.of_apply]; split_ifs <;> first | (exfalso; omega) | norm_num
  have hM_entry (r : ℕ) (i j : Fin (2 * n)) :
      leftMomTrunc n ε r X_L i j =
        if i.1 < r ∧ j.1 < r then
          (if j.1 = i.1 + 1 then ε j else if i.1 = j.1 + 1 then -ε j else 0)
        else 0 := by
    dsimp only [leftMomTrunc]; rw [hK₀]
    simp only [projMat, Matrix.diagonal_mul, Matrix.mul_diagonal, K₀, Matrix.of_apply]
    split_ifs <;> first | (exfalso; omega) | ring
  have hM_pow (r : ℕ) : ∀ m : ℕ, ∀ i j : Fin (2 * n),
      (i.1 + m < j.1 → (leftMomTrunc n ε r X_L ^ m) i j = 0) ∧
        (j.1 = i.1 + m → j.1 < r → (leftMomTrunc n ε r X_L ^ m) i j ≠ 0) := fun m => by
    induction m with
    | zero =>
      intro i j; refine ⟨fun h => ?_, fun h _ => ?_⟩
      · have hne : i ≠ j := fun e => by subst e; omega
        simp [hne]
      · have heq : i = j := Fin.ext (by omega)
        subst heq; simp
    | succ t ih =>
      intro i j; refine ⟨fun hlt => ?_, fun heq hjr => ?_⟩
      · rw [pow_succ, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases h1 : i.1 + t < k.1
        · rw [(ih i k).1 h1, zero_mul]
        · have : k.1 + 1 < j.1 := by omega
          rw [hM_entry]; split_ifs <;> first | (exfalso; omega) | ring
      · rw [pow_succ, Matrix.mul_apply]
        have hklt : i.1 + t < 2 * n := by have := j.2; omega
        let k₀ : Fin (2 * n) := ⟨i.1 + t, hklt⟩
        rw [Finset.sum_eq_single k₀
          (fun k _ hk => by
            have hne : k.1 ≠ i.1 + t := fun e => hk (Fin.ext e)
            by_cases h1 : i.1 + t < k.1
            · rw [(ih i k).1 h1, zero_mul]
            · rw [hM_entry]; split_ifs <;> first | (exfalso; omega) | ring)
          (fun hc => (hc (Finset.mem_univ _)).elim)]
        have hnz1 : (leftMomTrunc n ε r X_L ^ t) i k₀ ≠ 0 :=
          (ih i k₀).2 rfl (by dsimp [k₀]; omega)
        have hnz2 : leftMomTrunc n ε r X_L k₀ j = ε j := by
          rw [hM_entry]; dsimp only [k₀]; split_ifs <;> first | (exfalso; omega) | rfl
        rw [hnz2]; exact mul_ne_zero hnz1 (hε_ne j)
  let rk (α : LeftLabel n) : ℕ := α.1.1.1 * (2 * n) + α.2.1
  have hrk_inj : Function.Injective rk := fun α₁ α₂ h => by
    have hd1 : α₁.2.1 < 2 * n := by have := α₁.1.1.2; have := α₁.2.2; omega
    have hd2 : α₂.2.1 < 2 * n := by have := α₂.1.1.2; have := α₂.2.2; omega
    have hrv : α₁.1.1.1 = α₂.1.1.1 := by
      by_contra hne; dsimp only [rk] at h
      rcases lt_or_gt_of_ne hne with h1 | h1
      · have : (α₁.1.1.1 + 1) * (2 * n) ≤ α₂.1.1.1 * (2 * n) := Nat.mul_le_mul_right _ h1
        linarith
      · have : (α₂.1.1.1 + 1) * (2 * n) ≤ α₁.1.1.1 * (2 * n) := Nat.mul_le_mul_right _ h1
        linarith
    have hr : α₁.1 = α₂.1 := Subtype.ext (Fin.ext hrv)
    cases α₁ with | mk r1 d1 => cases α₂ with | mk r2 d2 =>
      dsimp only at hr; subst hr; exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel h)))
  refine ⟨hpoly, X_L, ?_⟩
  have htri (α₁ α₂ : LeftLabel n) :
      (rk α₁ < rk α₂ → leftPairingMat n ε X_L α₁ α₂ = 0) ∧
        (α₁ = α₂ → leftPairingMat n ε X_L α₁ α₂ ≠ 0) := by
    set r₁ := α₁.1.1.1; set d₁ := α₁.2.1 + 1
    set r₂ := α₂.1.1.1; set d₂ := α₂.2.1 + 1
    let u₂ : Fin (2 * n) := ⟨r₂ - 2 * d₂, by have := α₂.1.1.2; omega⟩
    let v₂ : Fin (2 * n) := α₂.1.1
    let Q : MatrixSpace n :=
      projMat n r₁ * leftMomTrunc n ε r₁ X_L ^ (2 * d₁ - 1) * projMat n r₁
    have hQ (a b : Fin (2 * n)) :
        Q a b = if a.1 < r₁ ∧ b.1 < r₁ then
          (leftMomTrunc n ε r₁ X_L ^ (2 * d₁ - 1)) a b else 0 := by
      simp only [Q, projMat, Matrix.diagonal_mul, Matrix.mul_diagonal]
      split_ifs <;> first | (exfalso; omega) | ring
    have htr_eval : (Q * K₀ * leftSkewBasis n α₂).trace = (Q * K₀) v₂ u₂ - (Q * K₀) u₂ v₂ := by
      have hsingle (a b : Fin (2 * n)) :
          (Q * K₀ * Matrix.single a b 1).trace = (Q * K₀) b a := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply,
          mul_ite, mul_one, mul_zero]
        rw [Fintype.sum_eq_single b
          (fun i hi => Fintype.sum_eq_zero _ fun c => if_neg fun ⟨_, hcb⟩ => hi hcb.symm),
          Fintype.sum_eq_single a (fun c hc => if_neg fun ⟨hca, _⟩ => hc hca.symm),
          if_pos ⟨rfl, rfl⟩]
      change (Q * K₀ * (Matrix.single u₂ v₂ 1 - Matrix.single v₂ u₂ 1)).trace = _
      rw [mul_sub, Matrix.trace_sub, hsingle, hsingle]
    have hval : leftPairingMat n ε X_L α₁ α₂ =
        -(4 * (d₁ : ℝ)) * ((Q * K₀) v₂ u₂ - (Q * K₀) u₂ v₂) := by
      rw [hentry, hK₀]; exact congrArg _ htr_eval
    have hvu (hr : r₁ ≤ r₂) : (Q * K₀) v₂ u₂ = 0 := by
      rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun c _ => ?_
      rw [hQ]; have : ¬ v₂.1 < r₁ := by change ¬ r₂ < r₁; omega
      simp [this]
    refine ⟨fun hlt => ?_, fun heq => ?_⟩
    · have hd1_lt : α₁.2.1 < 2 * n := by have := α₁.1.1.2; have := α₁.2.2; omega
      have hle : r₁ ≤ r₂ := by
        by_contra hgt; push Not at hgt; dsimp only [rk] at hlt
        have hmul : (r₂ + 1) * (2 * n) ≤ r₁ * (2 * n) := Nat.mul_le_mul_right _ hgt
        change r₁ * (2 * n) + α₁.2.1 < r₂ * (2 * n) + α₂.2.1 at hlt
        have hd2_lt : α₂.2.1 < 2 * n := by have := α₂.1.1.2; have := α₂.2.2; omega
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      rw [hval, hvu hle, zero_sub, mul_neg, neg_eq_zero, mul_eq_zero]; refine Or.inr ?_
      rcases lt_or_eq_of_le hle with hrl | hre
      · rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun c _ => ?_
        rw [hQ]; dsimp only [K₀, Matrix.of_apply]
        have : v₂.1 = r₂ := rfl
        split_ifs <;> first | (exfalso; omega) | ring
      · have hdl : d₁ < d₂ := by
          have hlt' : r₁ * (2 * n) + α₁.2.1 < r₂ * (2 * n) + α₂.2.1 := hlt
          rw [hre] at hlt'; omega
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases hc : c.1 = r₂ - 1
        · rw [hQ]; split_ifs
          · rw [(hM_pow r₁ (2 * d₁ - 1) u₂ c).1 (by
              have : 2 * d₂ ≤ r₂ := by have := α₂.2.2; omega
              change r₂ - 2 * d₂ + (2 * d₁ - 1) < c.1; omega), zero_mul]
          · exact zero_mul _
        · rw [hQ]; dsimp only [K₀, Matrix.of_apply]
          have : v₂.1 = r₂ := rfl
          have : 2 ≤ r₂ := α₂.1.2
          split_ifs <;> first | (exfalso; omega) | ring
    · subst heq
      have hpos' : -(4 * (d₁ : ℝ)) * (0 - (Q * K₀) u₂ v₂) = 4 * (d₁ : ℝ) * (Q * K₀) u₂ v₂ := by
        ring
      rw [hval, hvu le_rfl, hpos']
      have hd1_pos : (0 : ℝ) < 4 * (d₁ : ℝ) := by dsimp [d₁]; positivity
      refine mul_ne_zero (ne_of_gt hd1_pos) ?_
      rw [Matrix.mul_apply]
      have h2r : 2 * d₁ ≤ r₁ := by have := α₁.2.2; omega
      have hc0 : r₁ - 1 < 2 * n := by have := α₁.1.1.2; omega
      let c₁ : Fin (2 * n) := ⟨r₁ - 1, hc0⟩
      rw [Finset.sum_eq_single c₁
        (fun c _ hc => by
          have hne : c.1 ≠ r₁ - 1 := fun e => hc (Fin.ext e)
          rw [hQ]; dsimp only [K₀, Matrix.of_apply]
          have : v₂.1 = r₁ := rfl
          split_ifs <;> first | (exfalso; omega) | ring)
        (fun hc => (hc (Finset.mem_univ _)).elim)]
      have hK1 : K₀ c₁ v₂ = 1 := by
        dsimp only [K₀, Matrix.of_apply, c₁]; have : v₂.1 = r₁ := rfl
        split_ifs <;> first | (exfalso; omega) | rfl
      rw [hK1, mul_one, hQ, if_pos ⟨by change r₁ - 2 * d₁ < r₁; omega, by dsimp [c₁]; omega⟩]
      exact (hM_pow r₁ (2 * d₁ - 1) u₂ c₁).2
        (by change r₁ - 1 = r₁ - 2 * d₁ + (2 * d₁ - 1); omega) (by dsimp [c₁]; omega)
  intro hdet0
  have htr0 : (leftPairingMat n ε X_L).transpose.det = 0 := by rwa [Matrix.det_transpose]
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr htr0
  have hsupp : (Finset.univ.filter fun α => v α ≠ 0).Nonempty := by
    obtain ⟨α, hα⟩ := Function.ne_iff.mp hv_ne
    exact ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩⟩
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image _ rk hsupp
  have hrow := congrFun hv0 m
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hrow
  rw [Finset.sum_eq_single m
    (fun b _ hbm => by
      by_cases hvb : v b = 0
      · simp [hvb]
      · have hle := hm_max b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvb⟩)
        have hne : rk b ≠ rk m := fun e => hbm (hrk_inj e)
        rw [(htri b m).1 (by omega), zero_mul])
    (fun hc => (hc (Finset.mem_univ _)).elim)] at hrow
  exact mul_ne_zero ((htri m m).2 rfl) (Finset.mem_filter.mp hm_mem).2 hrow
section
open Filter NormedSpace Sum
open Real (sqrt sqrt_pos sq_sqrt mul_self_sqrt)
open MvPolynomial (eval eval₂Hom eval₂Hom_X' eval_X eval_C)
open Fin (isValue cases_zero cases_succ sum_univ_two sum_univ_succ sum_univ_succAbove ne_of_val_ne
 val_ne_of_ne exists_fin_two)
open Nat (succ_pos lt_succ_self lt_succ_of_lt exists_eq_add_of_le)
open Set (Ioi mem_Ioi mem_uIcc mem_iInter)
open Finset (univ range mem_range mem_univ mul_sum sum_mul smul_sum sum_smul sum_range_succ'
 sum_range_reflect sum_comm sum_le_sum card_compl card_pair mem_Ioi)
open scoped Matrix
open Matrix (single diagonal adjugate trace diag_apply det_apply det_one det_mul det_diagonal
 det_transpose det_fromBlocks_zero₂₁ det_eq_zero_of_row_eq_zero transpose_one transpose_add
 transpose_neg transpose_sum transpose_pow transpose_inj diagonal_transpose diagonal_apply_eq
 one_apply_ne mul_apply transpose_apply of_apply trace_add trace_neg trace_sum trace_zero
 mul_adjugate adjugate_mul inv_diagonal inv_eq_right_inv inv_eq_left_inv isUnit_iff_isUnit_det
 mulVec mulVec_add mulVec_sub neg_mulVec mulVec_sum transpose vandermonde det_vandermonde
 det_fin_two exp_transpose exp_conj exp_add_of_commute)
private abbrev s1c_S := MatrixSpace
private abbrev s1c_d n := Fin (2 * n) -> ℝ
private abbrev s1c_r := IsPolynomialFunction
private abbrev s1c_0 := factorizedTwoForm
private abbrev s1c_a := @mul_assoc
private abbrev s1c_f := @Matrix.transpose_mul
private abbrev s1c_j := @smul_mul_assoc
private abbrev s1c_e := @smul_eq_mul
private abbrev s1c_l := @mul_smul_comm
private abbrev s1c_U := @Matrix.transpose_transpose
private abbrev s1c_x := @Matrix.nonsing_inv_mul
private abbrev s1c_H := @Matrix.mul_nonsing_inv
private abbrev s1c_L := @nhdsWithin_le_nhds
private abbrev s1c_M := @Matrix.transpose_single
private abbrev s1c_5 := @Matrix.diagonal_apply_ne
private abbrev s1c_1 := @isUnit_iff_ne_zero
private abbrev s1c_N := @Finset.prod_ne_zero_iff
private abbrev s1c_O := @Finset.sum_const_zero
private abbrev s1c_V := @Matrix.trace_mul_comm
private abbrev s1c_P := @Matrix.single_apply
private abbrev s1c_b2 := @Matrix.diagonal_mul
private abbrev s1c_b9 := @Matrix.mul_diagonal
private abbrev s1c_I := @Finset.sum_eq_zero
private abbrev s1c_m := @Matrix.trace_smul
private abbrev s1c_6 := @Matrix.exists_mulVec_eq_zero_iff
private abbrev s1c_X := @continuous_const
private abbrev s1c_J := @Matrix.transpose_smul
private abbrev s1c_b3 := @Matrix.smul_apply
private abbrev s1c_h := @Finset.sum_congr
private abbrev s1c_a1 := leftSkewBasis_transpose
private abbrev s1c_a2 := @hasFDerivAt_matrix_det
private abbrev s1c_d3 := @Set.mem_compl_singleton_iff
private abbrev s1c_7 := @Finset.sum_add_distrib
private abbrev s1c_a3 := @inv_mul_cancel₀
private abbrev s1c_b4 := @inv_mul_cancel_left₀
private abbrev s1c_b5 := @mul_inv_cancel_right₀
private abbrev s1c_c0 := @isOpen_and_dense_of_poly_ne_zero
private abbrev s1c_a4 := @Matrix.diagonal_mul_diagonal
private abbrev s1c_2 := @sq_eq_one_iff
private abbrev s1c_a5 := @Matrix.mulVec_smul
private abbrev s1c_a6 := @dotProduct_smul
private abbrev s1c_a7 := @smul_dotProduct
private abbrev s1c_3 := @hasDerivAt_pi
private abbrev s1c_8 := @self_mem_nhdsWithin
private abbrev s1c_C (m : ℕ) := Fin 2 ⊕ Fin m ⊕ Fin m
private abbrev s1c_p {n} (k : Fin n) : Fin (2 * n) := ⟨2 * k.1, by omega⟩
private abbrev s1c_q {n} (k : Fin n) : Fin (2 * n) := ⟨2 * k.1 + 1, by omega⟩
private abbrev s1c_u {n} {k : Fin n} (j : Fin k.1) : Fin (2 * n) := ⟨2 * j.1, by omega⟩
private abbrev s1c_v {n} {k : Fin n} (j : Fin k.1) : Fin (2 * n) := ⟨2 * j.1 + 1, by omega⟩
private lemma s1c_Q {α β : Type*} [Fintype α] [AddCommMonoid β] (a : α) (f : α -> β) (h : ∀ b ≠ a, f
    b = 0) : ∑ b, f b = f a :=
 Finset.sum_eq_single a (fun b _ => h b) fun c => (c (mem_univ a)).elim
private lemma s1c_a8 {β : Type*} [AddCommMonoid β] {m} (a : ℕ) (ha : a < m) (f : ℕ -> β) (h : ∀ b <
    m, b ≠ a -> f b = 0) : ∑ b ∈ range m, f b = f a :=
 Finset.sum_eq_single a (fun b hb => h b (mem_range.1 hb)) fun c => (c (mem_range.2 ha)).elim
private lemma s1c_Y {x : ℝ} (h : x ^ 2 = 1) : x ≠ 0 ∧ |x| = 1 := by
 rcases s1c_2.1 h with rfl | rfl <;> norm_num
private lemma s1c_c1 {n} {X : s1c_S n} (h : IsUnit X.det) : adjugate X = X.det • X⁻¹ := by
 simpa [<- s1c_a, s1c_x X h, s1c_l] using congrArg (X⁻¹ * ·) (mul_adjugate X)
private lemma s1c_c2 {ι : Type*} [Fintype ι] [DecidableEq ι] {l : Filter ℝ} {F : ℝ -> Matrix ι ι ℝ}
    {L : Matrix ι ι ℝ} (h : ∀ r c, Tendsto (fun x => F x r c) l (nhds (L r c))) : Tendsto (fun x =>
    (F x).det) l (nhds L.det) := by
 simp only [det_apply]
 exact tendsto_finsetSum _ fun s _ => (tendsto_finsetProd _ fun i _ => h (s i) i).const_smul _
private lemma s1c_c3 {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.det ≠ 0) {v
    : ι -> ℝ} (hv : ∀ c, ∑ r, v r * M r c = 0) (r : ι) : v r = 0 := by
 suffices v = 0 from congrFun this r; by_contra h
 exact hM (det_transpose M ▸ s1c_6.1
  ⟨v, h, funext fun c => by simpa [mulVec, dotProduct, mul_comm] using hv c⟩)
private lemma s1c_c4 {m} (a b c d : Fin m) : single a b (1 : ℝ) * single c d 1 = if b = c then
    single a d 1 else 0 := by
 ext i j; simp only [mul_apply, s1c_P, ite_and, mul_ite, mul_one, mul_zero]; by_cases h : b = c
 · subst h; rw [if_pos rfl, s1c_Q b _ fun x hx => by simp [hx.symm]]
   by_cases hi : a = i <;> by_cases hj : d = j <;> simp [hi, hj]
 · rw [if_neg h]; exact s1c_I fun x _ =>
    if hx : b = x then by subst hx; simp [Ne.symm h] else by simp [hx]
private lemma s1c_4 {n} (M : s1c_S n) (a b) : (M * single a b 1).trace = M b a := by
 simp only [trace, diag_apply, mul_apply, s1c_P, ite_and, mul_ite, mul_one, mul_zero]
 rw [s1c_Q b _ fun i hi => by simp [hi.symm], s1c_Q a _ fun j hj => by simp [hj.symm]]; simp
private lemma s1c_K {n} (d : s1c_d n) (a b) : diagonal d * single a b 1 = d a • single a b 1 ∧
    single a b 1 * diagonal d = d b • single a b 1 :=
 ⟨Matrix.ext fun i j => by
   simp only [s1c_b2, s1c_b3, s1c_P, s1c_e, mul_ite, mul_zero]
   split_ifs with h <;> [rw [h.1]; rfl],
  Matrix.ext fun i j => by
   simp only [s1c_b9, s1c_b3, s1c_P, s1c_e, ite_mul, zero_mul]
   split_ifs with h <;> [rw [h.2, mul_comm]; simp]⟩
private lemma s1c_c5 {n} (r : ℕ) (a b : Fin (2 * n)) : projMat n r * single a b 1 = (if a.1 < r then
    single a b 1 else 0) ∧ single a b 1 * projMat n r = if b.1 < r then single a b 1 else 0 := by
 dsimp only [projMat]; rw [(s1c_K _ a b).1, (s1c_K _ a b).2]; constructor <;> split_ifs <;> simp
private lemma s1c_n {n} (a b : Fin (2 * n)) : (∀ _ : a.1 % 2 = 0, stdSympJ n * single a b 1 =
    -single ⟨a.1 + 1, by omega⟩ b 1) ∧ (∀ _ : a.1 % 2 = 1, stdSympJ n * single a b 1 = single ⟨a.1 -
    1, by omega⟩ b 1) ∧ (∀ _ : b.1 % 2 = 0, single a b 1 * stdSympJ n = single a ⟨b.1 + 1, by omega⟩
    1) ∧ ∀ _ : b.1 % 2 = 1, single a b 1 * stdSympJ n = -single a ⟨b.1 - 1, by omega⟩ 1 := by
 have hl (x y : Fin (2 * n)) : stdSympJ n * single x y 1 =
     if h : x.1 % 2 = 0 then -single ⟨x.1 + 1, by omega⟩ y 1
     else single ⟨x.1 - 1, by omega⟩ y 1 := by
  ext i j; simp only [mul_apply, s1c_P, ite_and, mul_ite, mul_one, mul_zero]
  rw [s1c_Q x _ fun z hz => by simp [hz.symm]]
  by_cases hj : y = j
  · subst hj; by_cases hx : x.1 % 2 = 0 <;>
     [rw [dif_pos hx, Matrix.neg_apply]; rw [dif_neg hx]] <;>
     simp only [s1c_P, and_true, stdSympJ, of_apply, Fin.ext_iff] <;>
     split_ifs <;> first | (exfalso; omega) | norm_num
  · by_cases hx : x.1 % 2 = 0 <;> simp [hx, hj]
 have hr (x y) : single x y 1 * stdSympJ n = -(stdSympJ n * single y x 1)ᵀ := by
  rw [s1c_f, (stdSympJ_props n).1, s1c_M, mul_neg, neg_neg]
 exact ⟨fun h => by rw [hl, dif_pos h], fun h => by rw [hl, dif_neg (by omega)],
  fun h => by rw [hr, hl, dif_pos h, transpose_neg, neg_neg, s1c_M],
  fun h => by rw [hr, hl, dif_neg (by omega), s1c_M]⟩
private lemma s1c_b6 {n} {a b c d : Fin (2 * n)} (h : a ≠ b) : ((single a b (1 : ℝ) + single b a 1)
    * (single c d 1 + single d c 1)).trace = if a = c ∧ b = d ∨ a = d ∧ b = c then 2 else 0 := by
 simp only [mul_add, add_mul, trace_add, s1c_4, s1c_P]; by_cases h1 : a = d ∧ b = c
 · rcases h1 with ⟨rfl, rfl⟩; simp [h, h.symm]; norm_num
 · by_cases h2 : a = c ∧ b = d
   · rcases h2 with ⟨rfl, rfl⟩; simp [h, h.symm]; norm_num
   · simp [h1, h2, show ¬(b = d ∧ a = c) from h2 ∘ And.symm,
      show ¬(b = c ∧ a = d) from h1 ∘ And.symm]
private def s1c_B {n} (k : Fin n) : s1c_C k.1 -> s1c_S n
 | inl 0 => single (s1c_p k) (s1c_p k) 1
 | inl 1 => single (s1c_q k) (s1c_q k) 1
 | inr (inl j) => single (s1c_u j) (s1c_p k) 1 + single (s1c_p k) (s1c_u j) 1
 | inr (inr j) => single (s1c_v j) (s1c_q k) 1 + single (s1c_q k) (s1c_v j) 1
private lemma s1c_y {n} (k : Fin n) (c : s1c_C k.1) : (s1c_B k c)ᵀ = s1c_B k c ∧ projMat n (2 * (k.1
    + 1)) * s1c_B k c * projMat n (2 * (k.1 + 1)) = s1c_B k c ∧ ∀ j < k.1 + 1, projMat n (2 * j) *
    s1c_B k c * projMat n (2 * j) = 0 := by
 have hP (r : ℕ) (a b) : projMat n r * single a b 1 * projMat n r =
     if a.1 < r ∧ b.1 < r then single a b 1 else 0 := by
  rw [(s1c_c5 r a b).1]; by_cases ha : a.1 < r
  · rw [if_pos ha, (s1c_c5 r a b).2]; by_cases hb : b.1 < r <;> simp [ha, hb]
  · simp [ha]
 rcases c with i | j | j
 · fin_cases i <;> exact ⟨by simp [s1c_B], by dsimp only [s1c_B]; rw [hP, if_pos (by dsimp; omega)],
    fun _ _ => by dsimp only [s1c_B]; rw [hP, if_neg (by dsimp; omega)]⟩
 all_goals exact ⟨by simp [s1c_B, add_comm], by
   simp only [s1c_B, mul_add, add_mul, hP]; rw [if_pos (by dsimp; omega), if_pos (by dsimp; omega)],
  fun _ _ => by
   simp only [s1c_B, mul_add, add_mul, hP]
   rw [if_neg (by omega), if_neg (by omega), add_zero]⟩
private def s1c_w {n} (m : ℕ) (a : ℝ) (M : s1c_S n) : s1c_S n :=
 a • (projMat n (2 * m) * stdSympJ n * M * projMat n (2 * m))
private lemma s1c_9 {n} (m : ℕ) (a : ℝ) (M S : s1c_S n) : (s1c_w m a M * S).trace = a * (stdSympJ n
    * M * (projMat n (2 * m) * S * projMat n (2 * m))).trace := by
 rw [s1c_w, s1c_j, s1c_m, s1c_e]; congr 1; simp only [s1c_a]; rw [s1c_V]; simp only [s1c_a]
private noncomputable def s1c_R {n} (o : s1c_d n) (k : Fin n) : s1c_C k.1 -> s1c_S n -> ℝ
 | inl 0 => spShift n o (k.1 + 1) 1
 | inl 1 => if k.1 + 1 = n then Matrix.det else spCasimir n o (k.1 + 1) 1
 | inr (inl s) => spCasimir n o (k.1 + 1) (if k.1 + 1 = n then s.1 + 1 else s.1 + 2)
 | inr (inr s) => spShift n o (k.1 + 1) (s.1 + 2)
private noncomputable def s1c_z {n} (o : s1c_d n) (k : Fin n) (X : s1c_S n) : Matrix (s1c_C k.1)
    (s1c_C k.1) ℝ := fun r c =>
 fderiv ℝ (s1c_R o k r) X (diagonal o * (adjugate X)ᵀ * s1c_B k c)
private lemma s1c_T {n} {o : s1c_d n} (J : ∀ i, o i ^ 2 = 1) (c : ℝ) (X Q S : s1c_S n) (hS : Sᵀ = S)
    : (c • (diagonal o * X * Q) * (diagonal o * (adjugate X)ᵀ * S)ᵀ).trace = X.det * (c • Q *
    S).trace := by
 simp only [s1c_f, s1c_U, hS, diagonal_transpose, s1c_j, s1c_m, s1c_e, <- s1c_a]; rw [s1c_V]
 simp only [<- s1c_a, (diag_sign_props J).2.1, one_mul]; rw [s1c_V]
 simp only [<- s1c_a, adjugate_mul, s1c_j, one_mul, s1c_m, s1c_e]; ring
private lemma s1c_d4 {n} {o : s1c_d n} (J : ∀ i, o i ^ 2 = 1) (k : Fin n) (r c : s1c_C k.1) : s1c_r
    n (fun X => s1c_z o k X r c) := by
 let m := k.1 + 1; let S := s1c_B k c; have hS := (s1c_y k c).1; let mm := @isPoly_mat_mul n
 have hc (C : s1c_S n) (i j) : s1c_r n (fun _ => C i j) :=
  ⟨MvPolynomial.C (C i j), fun _ => by simp⟩
 have hi (i j) : s1c_r n (fun X => X i j) := ⟨MvPolynomial.X (i, j), fun _ => by simp⟩
 let ad := isPoly_adjugate_entries n; let hP := hc (projMat n (2 * m))
 have hA := mm (mm (mm hP (mm (mm (fun i j => hi j i) (hc (diagonal o))) hi)) hP) (hc (stdSympJ n))
 have hm {f g} (hf : s1c_r n f) (hg : s1c_r n g) :
     s1c_r n (fun X => f X * g X) :=
  let ⟨p, hp⟩ := hf; let ⟨q, hq⟩ := hg; ⟨p * q, fun X => by simp [hp, hq]⟩
 have hw (a : ℝ) {F : s1c_S n -> s1c_S n} (hF : ∀ i j, s1c_r n (fun X => F X i j)) :
     s1c_r n (fun X => X.det * (s1c_w m a (F X) * S).trace) := by
  have ha : s1c_r n (fun _ => a) := ⟨MvPolynomial.C a, fun _ => by simp⟩
  obtain ⟨P, h⟩ := hm (isPoly_det_of_entries hi)
   (hm ha (isPoly_matrix_entries (mm (mm (mm (mm hP (hc (stdSympJ n))) hF) hP) (hc S))))
  exact ⟨P, fun X => by
   dsimp only at h ⊢; rw [<- h X]; simp only [s1c_w, s1c_j, s1c_m, s1c_e]⟩
 have b6 (d : ℕ) (hd : 1 ≤ d) : s1c_r n
     (fun X => fderiv ℝ (spCasimir n o m d) X (diagonal o * (adjugate X)ᵀ * S)) :=
  let ⟨P, h⟩ := hw (4 * d) (isPoly_mat_pow hA (2 * d - 1))
  ⟨P, fun X => by dsimp only; rw [fderiv_spCas J m d hd, s1c_T J _ X _ _ hS]; exact h X⟩
 have g8 (d : ℕ) (hd : 1 ≤ d) : s1c_r n
     (fun X => fderiv ℝ (spShift n o m d) X (diagonal o * (adjugate X)ᵀ * S)) := by
  have rs (i j) : s1c_r n (fun X => rightShiftSum n o m d X i j) := by
   choose P h using fun a => mm (mm (isPoly_mat_pow hA (2 * d - 2 - a)) (hc (blockSympE n m)))
    (isPoly_mat_pow hA a) i j
   exact ⟨∑ a ∈ range (2 * d - 1), P a, fun X => by
    simp only [rightShiftSum, Matrix.sum_apply, map_sum]; exact s1c_h rfl fun a _ => h a X⟩
  obtain ⟨P, h⟩ := hw 2 rs; exact ⟨P, fun X => by
   dsimp only; rw [fderiv_spShf J m d (succ_pos _) hd, s1c_T J _ X _ _ hS]; exact h X⟩
 rcases r with i | s | s
 · fin_cases i
   · exact g8 1 le_rfl
   · dsimp only [s1c_z, s1c_R, isValue]; split_ifs
     · obtain ⟨P, h⟩ := isPoly_matrix_entries
        (mm (mm (mm (fun i j => ad j i) (hc S)) ad) (hc (diagonal o)))
       exact ⟨P, fun X => by
        dsimp only [S] at h ⊢; rw [s1c_a2, <- h X]
        simp only [s1c_f, s1c_U, hS, diagonal_transpose, s1c_a]
        simp only [<- s1c_a]; rfl⟩
     · exact b6 1 le_rfl
 · exact b6 _ (by split_ifs <;> omega)
 · exact g8 (s.1 + 2) (by omega)
private noncomputable def s1c_i {n} (k : Fin n) (G : s1c_S n) : s1c_C k.1 -> s1c_S n
 | inl 0 => s1c_w (k.1 + 1) 2 (blockSympE n (k.1 + 1))
 | inl 1 => if k.1 + 1 = n then G⁻¹ else
    s1c_w (k.1 + 1) 4 (projMat n (2 * (k.1 + 1)) * G * projMat n (2 * (k.1 + 1)) * stdSympJ n)
 | inr (inl s) =>
    let d := if k.1 + 1 = n then s.1 + 1 else s.1 + 2; let m := k.1 + 1
    s1c_w m (4 * d) ((projMat n (2 * m) * G * projMat n (2 * m) * stdSympJ n) ^ (2 * d - 1))
 | inr (inr s) =>
    let d := s.1 + 2; let m := k.1 + 1
    let A := projMat n (2 * m) * G * projMat n (2 * m) * stdSympJ n
    s1c_w m 2 (∑ a ∈ range (2 * d - 1), A ^ (2 * d - 2 - a) * blockSympE n m * A ^ a)
private lemma s1c_d5 {n} {o : s1c_d n} (J : ∀ i, o i ^ 2 = 1) (k : Fin n) (X : s1c_S n) (hX : IsUnit
    X.det) (r c : s1c_C k.1) : s1c_z o k X r c = (if k.1 + 1 = n ∧ r = inl 1 then X.det ^ 2 else
    X.det) * (s1c_i k (Xᵀ * diagonal o * X) r * s1c_B k c).trace := by
 have hS := (s1c_y k c).1; obtain ⟨b2, c0, _⟩ := diag_sign_props J; rcases r with i | s | s
 · fin_cases i <;> dsimp only [s1c_z, s1c_R, s1c_i, isValue]
   · rw [if_neg (by simp), fderiv_spShf J _ 1 (succ_pos _) le_rfl, s1c_T J _ X _ _ hS]
     simp [rightShiftSum, s1c_w]
   · by_cases ht : k.1 + 1 = n
     · simp only [ht, ↓reduceIte]
       have o6 : (Xᵀ * diagonal o * X)⁻¹ = X⁻¹ * diagonal o * X⁻¹ᵀ := inv_eq_right_inv <| by
        simp only [s1c_a, <- s1c_a X X⁻¹, s1c_H X hX, one_mul, <- s1c_a (diagonal o) (diagonal o),
         c0, <- s1c_f, s1c_x X hX, transpose_one]
       rw [s1c_a2, o6, s1c_c1 hX]
       simp only [s1c_f, s1c_U, hS, b2, s1c_J, s1c_j, s1c_l, smul_smul, s1c_m, s1c_e, sq]
       congr 1; rw [<- s1c_a X⁻¹ᵀ, s1c_V]; simp only [s1c_a]
     · simp only [ht, false_and, ↓reduceIte]
       rw [fderiv_spCas J _ 1 le_rfl, s1c_T J _ X _ _ hS]; simp [s1c_w, rightMomTrunc]
 · rw [if_neg (fun h => nomatch h.2)]; dsimp only [s1c_z, s1c_R, s1c_i]
   rw [fderiv_spCas J _ _ (by split_ifs <;> omega), s1c_T J _ X _ _ hS]; rfl
 · rw [if_neg (fun h => nomatch h.2)]; dsimp only [s1c_z, s1c_R, s1c_i]
   rw [fderiv_spShf J _ _ (succ_pos _) (by omega), s1c_T J _ X _ _ hS]; rfl
private noncomputable def s1c_b {n} (o : s1c_d n) (k : Fin n) (H : ℝ) (i : Fin (2 * n)) : ℝ :=
 if i.1 < 2 * k.1 then o i * (3 : ℝ) ^ (i.1 / 2)
 else if i = s1c_p k then o (s1c_p k) * (2 * H)
 else if i = s1c_q k then o (s1c_q k) * H else o i
private def s1c_W {n} (k : Fin n) : s1c_S n :=
 ∑ j : Fin k.1, (single (s1c_u j) (s1c_p k) 1 + single (s1c_p k) (s1c_u j) 1)
private noncomputable def s1c_o {n} (o : s1c_d n) (k : Fin n) (H K : ℝ) : s1c_S n :=
 diagonal (s1c_b o k H) + K • s1c_W k
private lemma s1c_A {n} (o : s1c_d n) (k : Fin n) (H : ℝ) : s1c_b o k H (s1c_p k) = o (s1c_p k) * (2
    * H) ∧ s1c_b o k H (s1c_q k) = o (s1c_q k) * H ∧ ∀ j : Fin k.1, s1c_b o k H (s1c_u j) = o (s1c_u
    j) * (3 : ℝ) ^ j.1 ∧ s1c_b o k H (s1c_v j) = o (s1c_v j) * (3 : ℝ) ^ j.1 :=
 ⟨by dsimp [s1c_b, s1c_p]; rw [if_neg (by omega), if_pos rfl],
  by dsimp [s1c_b, s1c_q]; rw [if_neg (by omega),
      if_neg (ne_of_val_ne (by dsimp; omega)), if_pos rfl],
  fun j => ⟨by dsimp [s1c_b, s1c_u]; rw [if_pos (by omega)]; congr 2; omega,
   by dsimp [s1c_b, s1c_v]; rw [if_pos (by omega)]; congr 2; omega⟩⟩
private lemma s1c_d6 {n} {o : s1c_d n} (J : ∀ i, o i ^ 2 = 1) (k : Fin n) {H K : ℝ} (a1 : 0 < H) (f8
    : K ^ 2 * (k.1 : ℝ) < H) : ∃ X : s1c_S n, IsUnit X.det ∧ Xᵀ * diagonal o * X = s1c_o o k H K :=
    by
 let p := s1c_p k; let a0 := s1c_b o k H; obtain ⟨c6, _, d6⟩ := s1c_A o k H
 have m2 (j : Fin k.1) : a0 (s1c_u j) ≠ 0 := by
  dsimp only [a0]; rw [(d6 j).1]; exact mul_ne_zero (s1c_Y (J _)).1 (by positivity)
 have b4 (j : Fin k.1) : s1c_u j ≠ p := ne_of_val_ne (by dsimp [s1c_u, p, s1c_p]; omega)
 let N : s1c_S n := ∑ j : Fin k.1, (K / a0 (s1c_u j)) • single (s1c_u j) p 1
 have n9 : N * N = 0 := by simp [N, sum_mul, mul_sum, (b4 _).symm]
 have o0 : IsUnit (1 + N).det := isUnit_of_mul_isUnit_left (y := (1 - N).det) (by
  rw [<- det_mul, add_mul, one_mul, mul_sub, mul_one, n9, sub_zero, sub_add_cancel, det_one]
  exact isUnit_one)
 let c := ∑ j : Fin k.1, K ^ 2 / a0 (s1c_u j); let O (i) := if i = p then a0 p - c else a0 i
 have d2 : diagonal O * N = K • ∑ j : Fin k.1, single (s1c_u j) p 1 := by
  simp only [N, mul_sum, s1c_l, (s1c_K O _ _).1, smul_sum, smul_smul]
  exact s1c_h rfl fun j _ => by simp only [O, if_neg (b4 j), div_mul_cancel₀ _ (m2 j)]
 have j5 : Nᵀ * diagonal O = K • ∑ j : Fin k.1, single p (s1c_u j) 1 := by
  simpa only [s1c_f, diagonal_transpose, s1c_J, transpose_sum, s1c_M] using congrArg transpose d2
 have j4 : Nᵀ * diagonal O * N = c • single p p 1 := by
  rw [s1c_a, d2, s1c_l]; dsimp only [N, c]
  simp only [transpose_sum, s1c_J, s1c_M, sum_mul, mul_sum, s1c_j, s1c_c4, smul_sum, smul_smul,
   sum_smul]; refine s1c_h rfl fun i _ => ?_
  rw [s1c_Q i _ fun j hj => by rw [if_neg (ne_of_val_ne (by
   have := val_ne_of_ne hj; dsimp [s1c_u]; omega)), smul_zero], if_pos rfl]; congr 1; ring
 have k0 : diagonal O + c • single p p 1 = diagonal a0 := Matrix.ext fun a b => by
  by_cases h : a = b
  · subst h; by_cases hp : a = p <;> simp [O, hp, eq_comm]
  · simp [s1c_5 _ h, show ¬(p = a ∧ p = b) from fun ⟨x, y⟩ => h (x.symm.trans y)]
 have a9 : (1 + N)ᵀ * diagonal O * (1 + N) = s1c_o o k H K := by
  dsimp only [a0, p] at k0 d2 j5 j4
  simp only [transpose_add, transpose_one, add_mul, mul_add, one_mul, mul_one, s1c_o, s1c_W, s1c_7,
   smul_add]; rw [j4, d2, j5, <- k0]; abel
 have h4 (i) : 0 < o i * O i := by
  by_cases hi : i = p
  · subst hi; dsimp only [O]
    rw [if_pos rfl, mul_sub, show a0 p = _ from c6, <- s1c_a, <- sq, J p, one_mul]
    have hb : o p * c ≤ K ^ 2 * k.1 := by
     rw [mul_sum]; refine (sum_le_sum (g := fun _ => K ^ 2) fun j _ => ?_).trans
      (by simp [mul_comm])
     dsimp only [a0]; rw [(d6 j).1, show o p * (K ^ 2 / (o (s1c_u j) * (3 : ℝ) ^ j.1)) =
      K ^ 2 * (o p / o (s1c_u j) / (3 : ℝ) ^ j.1) by ring]
     have : (1 : ℝ) ≤ (3 : ℝ) ^ j.1 := one_le_pow₀ (by norm_num)
     refine mul_le_of_le_one_right (sq_nonneg K) ((div_le_one (by positivity)).2 ?_)
     rcases s1c_2.1 (J p) with g | g <;>
      rcases s1c_2.1 (J (s1c_u j)) with h | h <;> rw [g, h] <;> linarith
    linarith
  · dsimp only [O, a0, s1c_b]; rw [if_neg hi]; split_ifs with h1 h2
    · rw [<- s1c_a, <- sq, J i, one_mul]; positivity
    · subst h2; rw [<- s1c_a, <- sq, J _, one_mul]; exact a1
    · rw [<- sq, J i]; exact zero_lt_one
 let D : s1c_S n := diagonal fun i => sqrt (o i * O i)
 have b8 : IsUnit D.det := by
  rw [det_diagonal, s1c_1]; exact s1c_N.2 fun i _ => (sqrt_pos.2 (h4 i)).ne'
 have hD : Dᵀ * diagonal o * D = diagonal O := by
  simp only [D, diagonal_transpose, s1c_a4]; congr 1; ext i
  rw [mul_comm _ (o i), s1c_a, mul_self_sqrt (h4 i).le, <- s1c_a, <- sq, J i, one_mul]
 exact ⟨D * (1 + N), det_mul D _ ▸ b8.mul o0, by
  rw [s1c_f, <- a9]; simp only [<- hD, s1c_a]⟩
private noncomputable def s1c_c {n} (o : s1c_d n) (k : Fin n) (H : ℝ) : s1c_S n :=
 projMat n (2 * (k.1 + 1)) * diagonal (s1c_b o k H) * projMat n (2 * (k.1 + 1)) * stdSympJ n
private def s1c_E {n} (k : Fin n) : s1c_S n :=
 projMat n (2 * (k.1 + 1)) * s1c_W k * projMat n (2 * (k.1 + 1)) * stdSympJ n
private noncomputable def s1c_F {n} (o : s1c_d n) (k : Fin n) (H : ℝ) (m : ℕ) : s1c_S n := ∑ a ∈
    range m, s1c_c o k H ^ (m - 1 - a) * s1c_E k * s1c_c o k H ^ a
private lemma s1c_G {n} (o : s1c_d n) (k : Fin n) (H : ℝ) : (∀ K, projMat n (2 * (k.1 + 1)) * s1c_o
    o k H K * projMat n (2 * (k.1 + 1)) * stdSympJ n = s1c_c o k H + K • s1c_E k) ∧ projMat n (2 *
    (k.1 + 1)) * s1c_o o k H 0 * projMat n (2 * (k.1 + 1)) * stdSympJ n = s1c_c o k H :=
 ⟨fun _ => by simp [s1c_o, s1c_c, s1c_E, mul_add, add_mul], by simp [s1c_o, s1c_c]⟩
private lemma s1c_a9 {n} (o : s1c_d n) (k : Fin n) (H : ℝ) {b : ℕ}
    (hb : b < k.1 + 1) (c : Fin (2 * n)) (t : ℕ) :
    let u : Fin (2 * n) := ⟨2 * b, by omega⟩; let v : Fin (2 * n) := ⟨2 * b + 1, by omega⟩
    let d := s1c_b o k H; let z := -(d u * d v)
    s1c_c o k H ^ (2 * t) * single u c 1 = z ^ t • single u c 1 ∧
      s1c_c o k H ^ (2 * t) * single v c 1 = z ^ t • single v c 1 ∧
      s1c_c o k H ^ (2 * t + 1) * single u c 1 = (-d v * z ^ t) • single v c 1 ∧
      s1c_c o k H ^ (2 * t + 1) * single v c 1 = (d u * z ^ t) • single u c 1 ∧
      single c u 1 * s1c_c o k H ^ (2 * t) = z ^ t • single c u 1 ∧
      single c v 1 * s1c_c o k H ^ (2 * t) = z ^ t • single c v 1 ∧
      single c u 1 * s1c_c o k H ^ (2 * t + 1) = (d u * z ^ t) • single c v 1 ∧
      single c v 1 * s1c_c o k H ^ (2 * t + 1) = (-d v * z ^ t) • single c u 1 := by
 intro u v d z; let A := s1c_c o k H
 let f (i : Fin (2 * n)) := if i.1 < 2 * (k.1 + 1) then d i else 0
 have hA : A = diagonal f * stdSympJ n := by
  simp only [A, s1c_c, projMat, s1c_a4]; congr 2; ext i; dsimp [f]; split_ifs <;> ring
 have hu : u.1 < 2 * (k.1 + 1) := by dsimp [u]; omega
 have hv : v.1 < 2 * (k.1 + 1) := by dsimp [v]; omega
 have lu : A * single u c 1 = (-d v) • single v c 1 := by
  rw [hA, s1c_a, (s1c_n u c).1 (by dsimp [u]; omega), mul_neg, (s1c_K f v c).1, neg_smul]
  simp [f, hv]
 have lv : A * single v c 1 = d u • single u c 1 := by
  rw [hA, s1c_a, (s1c_n v c).2.1 (by dsimp [v]; omega), (s1c_K f _ c).1]
  simp [f, show (⟨v.1 - 1, by omega⟩ : Fin (2 * n)) = u from rfl, hu]
 have ru : single c u 1 * A = d u • single c v 1 := by
  rw [hA, <- s1c_a, (s1c_K f c u).2, s1c_j, (s1c_n c u).2.2.1 (by dsimp [u]; omega)]
  simp [f, hu]; rfl
 have rv : single c v 1 * A = (-d v) • single c u 1 := by
  rw [hA, <- s1c_a, (s1c_K f c v).2, s1c_j, (s1c_n c v).2.2.2 (by dsimp [v]; omega), smul_neg,
   neg_smul]; simp [f, hv]; rfl
 have pw {M : s1c_S n} {x y} (h : M * single x y 1 = z • single x y 1) :
     M ^ t * single x y 1 = z ^ t • single x y 1 := by
  induction t with
  | zero => simp
  | succ m ih => rw [pow_succ', s1c_a, ih, s1c_l, h, smul_smul, pow_succ]
 have gl {x} (h : A ^ 2 * single x c 1 = z • single x c 1) := pow_mul A 2 t ▸ pw h
 have g1 := gl (by rw [sq, s1c_a, lu, s1c_l, lv, smul_smul]; congr 1; dsimp [z]; ring)
 have g2 := gl (by rw [sq, s1c_a, lv, s1c_l, lu, smul_smul]; congr 1; dsimp [z]; ring)
 have pr {x} (h : single c x 1 * A ^ 2 = z • single c x 1) :
     single c x 1 * A ^ (2 * t) = z ^ t • single c x 1 := by
  rw [<- transpose_inj, s1c_f, s1c_M, s1c_J, s1c_M, transpose_pow, pow_mul]; exact pw (by
   simpa [transpose_pow, s1c_f, s1c_M, s1c_J] using congrArg transpose h)
 have g3 := pr (by
  rw [sq, <- s1c_a, ru, s1c_j, rv, smul_smul]; congr 1; dsimp [z]; ring)
 have g4 := pr (by
  rw [sq, <- s1c_a, rv, s1c_j, ru, smul_smul]; congr 1; dsimp [z]; ring)
 exact ⟨g1, g2, by rw [pow_succ, s1c_a, lu, s1c_l, g2, smul_smul],
  by rw [pow_succ, s1c_a, lv, s1c_l, g1, smul_smul], g3, g4,
  by rw [pow_succ, <- s1c_a, g3, s1c_j, ru, smul_smul, mul_comm (z ^ t)],
  by rw [pow_succ, <- s1c_a, g4, s1c_j, rv, smul_smul, mul_comm (z ^ t)]⟩
private lemma s1c_b7 {n} (k : Fin n) : blockSympE n (k.1 + 1) = single (s1c_p k) (s1c_q k) 1 -
    single (s1c_q k) (s1c_p k) 1 := by
 ext a b; simp only [blockSympE, of_apply, Matrix.sub_apply, s1c_P, Fin.ext_iff, s1c_p, s1c_q]
 split_ifs <;> first | (exfalso; omega) | norm_num
private def s1c_D {n} (F : ℝ -> s1c_S n) (F' : s1c_S n) : Prop :=
 ∀ i j, HasDerivAt (fun t => F t i j) (F' i j) 0
private lemma s1c_a0 {n} {F G : ℝ -> s1c_S n} {F' G' : s1c_S n} (hF : s1c_D F F') (hG : s1c_D G G')
    : s1c_D (fun t => F t * G t) (F' * G 0 + F 0 * G') :=
 fun i j => by
  simpa only [Pi.mul_apply, mul_apply, Matrix.add_apply, s1c_7] using
   HasDerivAt.fun_sum (u := univ) fun l _ => (hF i l).mul (hG l j)
private lemma s1c_b0 {n} (o : s1c_d n) (k : Fin n) (H : ℝ) (m : ℕ) : s1c_D (fun K => (s1c_c o k H +
    K • s1c_E k) ^ m) (s1c_F o k H m) := by
 have hb : s1c_D (fun K => s1c_c o k H + K • s1c_E k) (s1c_E k) := fun i j => by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (s1c_E k i j)).const_add (s1c_c o k H i j)
 induction m with
 | zero => exact fun i j => by simpa [s1c_F] using hasDerivAt_const (0 : ℝ) ((1 : s1c_S n) i j)
 | succ s ih =>
  have hm := s1c_a0 ih hb; simp_rw [<- pow_succ] at hm; convert hm using 1
  simp only [s1c_F, sum_range_succ', Nat.add_sub_cancel, Nat.sub_zero, pow_zero, mul_one, zero_smul,
   add_zero, sum_mul]; congr 1
  exact s1c_h rfl fun a _ => by
   rw [show s - (a + 1) = s - 1 - a by omega, pow_succ]; simp only [s1c_a]
private noncomputable def s1c_s {n} (o : s1c_d n) (k : Fin n) (H : ℝ) : s1c_C k.1 -> s1c_S n
 | inl 0 => 0
 | inl 1 =>
    if k.1 + 1 = n then -(diagonal (s1c_b o k H))⁻¹ * s1c_W k * (diagonal (s1c_b o k H))⁻¹
    else s1c_w (k.1 + 1) 4 (s1c_E k)
 | inr (inl s) =>
    let d := if k.1 + 1 = n then s.1 + 1 else s.1 + 2
    s1c_w (k.1 + 1) (4 * d) (s1c_F o k H (2 * d - 1))
 | inr (inr s) =>
    let d := s.1 + 2; let E := blockSympE n (k.1 + 1); let A := s1c_c o k H
    s1c_w (k.1 + 1) 2 (∑ a ∈ range (2 * d - 1),
      (s1c_F o k H (2 * d - 2 - a) * E * A ^ a + A ^ (2 * d - 2 - a) * E * s1c_F o k H a))
private noncomputable def s1c_k {n} (o : s1c_d n) (k : Fin n) (H : ℝ) : Matrix (s1c_C k.1) (s1c_C
    k.1) ℝ
 | r, inl i => (s1c_i k (s1c_o o k H 0) r * s1c_B k (inl i)).trace
 | r, inr c => (s1c_s o k H r * s1c_B k (inr c)).trace
private lemma s1c_d7 {n} {o : s1c_d n} (J : ∀ i, o i ^ 2 = 1) (k : Fin n) {H : ℝ} (a1 : 0 < H) (hM :
    (s1c_k o k H).det ≠ 0) : ∃ I : s1c_S n, (s1c_z o k I).det ≠ 0 := by
 let L0 := nhdsWithin (0 : ℝ) {0}ᶜ; let m := k.1 + 1; let Gf := s1c_o o k H
 let D := diagonal (s1c_b o k H)
 let bd (M : s1c_S n) := ∀ i j : Fin (2 * n), i.1 / 2 ≠ j.1 / 2 -> M i j = 0
 have a2 {P Q} (hP : bd P) (hQ : bd Q) : bd (P * Q) := fun i j h => by
  rw [mul_apply]; exact s1c_I fun a _ =>
   if g : i.1 / 2 = a.1 / 2 then by rw [hQ a j (g ▸ h), mul_zero] else by rw [hP i a g, zero_mul]
 have b0 (d : s1c_d n) : bd (diagonal d) := fun _ _ h => s1c_5 _ fun e => h (e ▸ rfl)
 have i9 : bd (stdSympJ n) := fun _ _ _ => by
  dsimp only [stdSympJ, of_apply]; split_ifs <;> first | (exfalso; omega) | rfl
 have j2 : bd (blockSympE n m) := fun _ _ _ => by
  dsimp only [blockSympE, of_apply]; split_ifs <;> first | (exfalso; omega) | rfl
 have c8 (t : ℕ) : bd (s1c_c o k H ^ t) := by
  induction t with
  | zero => exact fun _ _ h => one_apply_ne fun e => h (e ▸ rfl)
  | succ _ ih => exact a2 ih (a2 (a2 (a2 (b0 _) (b0 _)) (b0 _)) i9)
 have g6 {M} (h0 : bd M) (c) : (M * s1c_B k (inr c)).trace = 0 := by
  rcases c with j | j <;> (dsimp only [s1c_B]; rw [mul_add, trace_add, s1c_4, s1c_4,
   h0 _ _ (by dsimp; omega), h0 _ _ (by dsimp; omega), add_zero])
 have c5 (a) {M} (h0 : bd M) (c) : (s1c_w m a M * s1c_B k (inr c)).trace = 0 := by
  rw [s1c_w, s1c_j, s1c_m, s1c_e]; dsimp only [projMat]
  rw [g6 (a2 (a2 (a2 (b0 _) i9) h0) (b0 _)) c, mul_zero]
 have k8 (r c) : (s1c_i k (Gf 0) r * s1c_B k (inr c)).trace = 0 := by
  rcases r with i | s | s
  · fin_cases i
    · exact c5 2 j2 c
    · dsimp only [s1c_i]; split_ifs
      · dsimp only [Gf]; simp only [s1c_o, zero_smul, add_zero, inv_diagonal]; exact g6 (b0 _) c
      · rw [(s1c_G o k H).2]; exact c5 4 (pow_one (s1c_c o k H) ▸ c8 1) c
  · dsimp only [s1c_i]; rw [(s1c_G o k H).2]; exact c5 _ (c8 _) c
  · dsimp only [Gf, s1c_i]; simp_rw [(s1c_G o k H).2]; exact c5 2 (fun i j h => by
     rw [Matrix.sum_apply]; exact s1c_I fun _ _ => a2 (a2 (c8 _) j2) (c8 _) i j h) c
 have b8 : IsUnit D.det := by
  rw [det_diagonal, s1c_1]; refine s1c_N.2 fun i _ => ?_
  dsimp only [s1c_b]; split_ifs <;> simp [(s1c_Y (J _)).1, a1.ne']
 have j9 : Continuous (Gf) := by dsimp only [Gf]; unfold s1c_o; fun_prop
 have b5 : Continuous (fun K => (Gf K).det) := continuous_id.matrix_det.comp j9
 have d1 : Gf 0 = D := by simp [Gf, s1c_o, D]
 have l5 : s1c_D (fun K => (Gf K)⁻¹) (-D⁻¹ * s1c_W k * D⁻¹) := fun i j => by
  have hi : ContinuousAt (fun K => (Gf K)⁻¹) 0 := by
   simp_rw [Matrix.inv_def, Ring.inverse_eq_inv']
   exact (b5.continuousAt.inv₀ (d1 ▸ b8.ne_zero)).smul
    (continuous_id.matrix_adjugate.comp j9).continuousAt
  have c2 : Continuous (fun M : s1c_S n => -(M * s1c_W k * D⁻¹) i j) := by fun_prop
  refine hasDerivAt_iff_tendsto_slope_zero.2 ((Tendsto.mono_left
   (by simpa only [d1, neg_mul, Matrix.neg_apply, Function.comp_apply] using
    (c2.continuousAt.comp hi).tendsto) s1c_L).congr' ?_)
  filter_upwards [s1c_8, s1c_L ((isOpen_ne.preimage b5).mem_nhds (d1 ▸ b8.ne_zero))] with K f8 hd
  rw [zero_add, d1, <- Matrix.sub_apply, show (Gf K)⁻¹ - D⁻¹ = -(K • ((Gf K)⁻¹ * s1c_W k * D⁻¹))
   by rw [show (Gf K)⁻¹ - D⁻¹ = (Gf K)⁻¹ * (D - Gf K) * D⁻¹ by
       rw [mul_sub, sub_mul, s1c_a _ D, s1c_H D b8, mul_one,
        s1c_x _ (s1c_1.2 hd), one_mul]]; simp [Gf, s1c_o, D]]
  simp [s1c_b4 (s1c_d3.1 f8)]
 have hc (C : s1c_S n) : s1c_D (fun _ => C) 0 := fun i j => hasDerivAt_const 0 (C i j)
 have d8 (a) {F : ℝ -> s1c_S n} {F' : s1c_S n} (hF : s1c_D F F') :
     s1c_D (fun K => s1c_w m a (F K)) (s1c_w m a F') := by
  have h1 := s1c_a0 (s1c_a0 (hc (projMat n (2 * m) * stdSympJ n)) hF) (hc (projMat n (2 * m)))
  simp only [zero_mul, mul_zero, zero_add, add_zero] at h1; exact fun i j => (h1 i j).const_mul a
 have l7 (r) : s1c_D (fun K => s1c_i k (Gf K) r) (s1c_s o k H r) := by
  rcases r with i | s | s
  · fin_cases i
    · exact fun _ _ => hasDerivAt_const 0 _
    · dsimp only [s1c_i, s1c_s]; split_ifs
      · exact l5
      · dsimp only [Gf]; simp_rw [(s1c_G o k H).1]; simpa [s1c_F] using d8 4 (s1c_b0 o k H 1)
  · dsimp only [Gf, s1c_i, s1c_s]; simp_rw [(s1c_G o k H).1]; exact d8 _ (s1c_b0 o k H _)
  · dsimp only [Gf, s1c_i, s1c_s]; simp_rw [(s1c_G o k H).1]; refine d8 2 fun i j => ?_
    simp_rw [Matrix.sum_apply]; exact HasDerivAt.fun_sum fun a _ => by
     simpa using s1c_a0 (s1c_a0 (s1c_b0 o k H (2 * (s.1 + 2) - 2 - a))
      (hc (blockSympE n m))) (s1c_b0 o k H a) i j
 let gM (G) : Matrix (s1c_C k.1) (s1c_C k.1) ℝ := fun r c => (s1c_i k G r * s1c_B k c).trace
 let Ms (K : ℝ) := gM (Gf K) * diagonal (Sum.elim (fun _ => 1) fun _ => K⁻¹)
 have m0 (r c) : Tendsto (fun K => Ms K r c) (L0) (nhds (s1c_k o k H r c)) := by
  have hd : HasDerivAt (fun K => gM (Gf K) r c) (s1c_s o k H r * s1c_B k c).trace 0 :=
   by simp only [gM, trace, diag_apply, mul_apply]; exact HasDerivAt.fun_sum fun i _ =>
       HasDerivAt.fun_sum fun j _ => (l7 r i j).mul_const (s1c_B k c j i)
  rcases c with _ | c <;> simp only [Ms, s1c_b9, Sum.elim_inl, Sum.elim_inr, mul_one]
  · exact hd.continuousAt.tendsto.mono_left s1c_L
  · simpa only [gM, s1c_k, zero_add, k8 r c, sub_zero, s1c_e, mul_comm _ _⁻¹] using
     hasDerivAt_iff_tendsto_slope_zero.1 hd
 obtain ⟨K, e4, l3⟩ := (((s1c_c2 m0).eventually (isOpen_ne.mem_nhds hM)).and
  (s1c_L (((Continuous.tendsto (f := fun K : ℝ => K ^ 2 * k.1) (by fun_prop)
   0)).eventually (gt_mem_nhds (by simpa using a1))))).exists
 obtain ⟨I, f0, n0⟩ := s1c_d6 J k a1 l3
 refine ⟨I, ?_⟩
 rw [show s1c_z o k I = diagonal (fun r => if k.1 + 1 = n ∧ r = inl 1 then I.det ^ 2 else
   I.det) * gM (Gf K) from
   Matrix.ext fun r c => by rw [s1c_d5 J k I f0 r c, n0, s1c_b2], det_mul, det_diagonal]
 refine mul_ne_zero (s1c_N.2 fun _ _ => ?_) fun z => e4 (by simp only [Ms, det_mul, z, zero_mul])
 split_ifs <;> [exact pow_ne_zero 2 f0.ne_zero; exact f0.ne_zero]
private noncomputable def s1c_t {n} (o : s1c_d n) {k : Fin n} (j : Fin k.1) : ℝ :=
 -(o (s1c_u j) * o (s1c_v j)) * ((3 : ℝ) ^ j.1) ^ 2
private noncomputable def s1c_g {n} (o : s1c_d n) (k : Fin n) : Matrix (s1c_C k.1) (s1c_C k.1) ℝ
 | inl 0, inl _ => -2
 | inl 0, inr _ => 0
 | inl 1, inl 0 => if k.1 + 1 = n then (o (s1c_p k) * 2)⁻¹ else -4 * o (s1c_q k)
 | inl 1, inl 1 => if k.1 + 1 = n then (o (s1c_q k))⁻¹ else -8 * o (s1c_p k)
 | inl 1, inr c => s1c_k o k (if k.1 + 1 = n then 1 else 0) (inl 1) (inr c)
 | inr _, inl _ => 0
 | inr (inl _), inr (inl _) => 0
 | inr (inl s), inr (inr j) =>
    let d := if k.1 + 1 = n then s.1 + 1 else s.1 + 2; -(8 * (d : ℝ)) * s1c_t o j ^ (d - 1)
 | inr (inr _), inr (inr _) => 0
 | inr (inr s), inr (inl j) => 4 * (o (s1c_v j) * (3 : ℝ) ^ j.1) * s1c_t o j ^ s.1
private lemma s1c_d8 {n} (o : s1c_d n) (k : Fin n) (r c : Fin k.1 ⊕ Fin k.1) : s1c_k o k 0 (inr r)
    (inr c) = s1c_g o k (inr r) (inr c) := by
 let ap (j : Fin k.1) := s1c_a9 o k 0 (lt_succ_of_lt j.2); let A := s1c_c o k 0
 let E := blockSympE n (k.1 + 1)
 obtain ⟨c6, i8, du⟩ := s1c_A o k 0; simp only [mul_zero] at c6 i8
 have t0 {a b x y : Fin (2 * n)} (h1 : a.1 ≠ b.1) (h2 : a.1 ≠ x.1) (h3 : a.1 ≠ y.1) :
     ((single a b (1 : ℝ) + single b a 1) * (single x y 1 + single y x 1)).trace = 0 := by
  rw [s1c_b6 (ne_of_val_ne h1), if_neg (by simp [ne_of_val_ne h2, ne_of_val_ne h3])]
 have hz (t : ℕ) (ht : 1 ≤ t) (x) : A ^ t * single (s1c_p k) x 1 = 0 ∧
     A ^ t * single (s1c_q k) x 1 = 0 ∧ single x (s1c_p k) 1 * A ^ t = 0 ∧
     single x (s1c_q k) 1 * A ^ t = 0 := by
  obtain ⟨_, _, g1, g2, _, _, g3, g4⟩ := s1c_a9 o k 0 (lt_succ_self k.1) x 0
  simp only [mul_zero, zero_add, pow_one, c6, i8, neg_zero, zero_mul, zero_smul] at g1 g2 g3 g4
  obtain ⟨l, rfl⟩ := exists_eq_add_of_le ht
  exact ⟨by rw [add_comm, pow_succ, s1c_a, g1, mul_zero],
   by rw [add_comm, pow_succ, s1c_a, g2, mul_zero],
   by rw [add_comm, pow_succ', <- s1c_a, g3, zero_mul],
   by rw [add_comm, pow_succ', <- s1c_a, g4, zero_mul]⟩
 have p3 : s1c_E k = ∑ j : Fin k.1,
     (single (s1c_u j) (s1c_q k) 1 + single (s1c_p k) (s1c_v j) 1) := by
  rw [s1c_E, show projMat n _ * s1c_W k * projMat n _ = s1c_W k by
   simp only [s1c_W, mul_sum, sum_mul]; exact s1c_h rfl fun j _ => (s1c_y k (inr (inl j))).2.1]
  simp only [s1c_W, sum_mul, add_mul]; exact s1c_h rfl fun j _ => by
   rw [(s1c_n (s1c_u j) _).2.2.1 (by dsimp; omega), (s1c_n _ (s1c_u j)).2.2.1 (by dsimp; omega)]
 have a8 (t : ℕ) (ht : 1 ≤ t) : s1c_F o k 0 t = ∑ j : Fin k.1,
     (A ^ (t - 1) * single (s1c_u j) (s1c_q k) 1 + single (s1c_p k) (s1c_v j) 1 * A ^ (t - 1)) := by
  dsimp only [s1c_F]; simp_rw [p3, mul_sum, sum_mul, mul_add, add_mul]; rw [sum_comm]
  exact s1c_h rfl fun j _ => by
   rw [s1c_7, s1c_a8 0 ht _ fun a _ _ => by rw [s1c_a, (hz a (by omega) _).2.2.2, mul_zero],
    s1c_a8 (t - 1) (by omega) _ fun _ _ _ => by rw [(hz _ (by omega) _).1, zero_mul]]; simp [A]
 have xn (j : Fin k.1) : -(s1c_b o k 0 (s1c_u j) * s1c_b o k 0 (s1c_v j)) = s1c_t o j := by
  rw [(du j).1, (du j).2]; dsimp [s1c_t]; ring
 rcases r with s | s <;> (dsimp only [s1c_k, s1c_s]; rw [s1c_9, (s1c_y k (inr c)).2.1])
 · set d := if k.1 + 1 = n then s.1 + 1 else s.1 + 2
   have : 1 ≤ d := by dsimp [d]; split_ifs <;> omega
   rw [a8 _ (by omega), show 2 * d - 1 - 1 = 2 * (d - 1) by omega, mul_sum, sum_mul, trace_sum,
    show (∑ j : Fin k.1, _) = ∑ j : Fin k.1, -(s1c_t o j ^ (d - 1) *
     ((single (s1c_v j) (s1c_q k) 1 + single (s1c_q k) (s1c_v j) 1) * s1c_B k (inr c)).trace)
    from s1c_h rfl fun j _ => by
     rw [(ap j (s1c_q k) (d - 1)).1, (ap j (s1c_p k) (d - 1)).2.2.2.2.2.1, xn j, <- smul_add,
      s1c_l, mul_add, (s1c_n (s1c_u j) _).1 (by dsimp; omega),
      (s1c_n (s1c_p k) _).1 (by dsimp; omega), <- neg_add, smul_neg, neg_mul, s1c_j,
      trace_neg, s1c_m, s1c_e]]
   rcases c with i | i <;> dsimp only [s1c_g, s1c_B]
   · exact mul_eq_zero.2 (.inr (s1c_I fun _ _ => by
      rw [t0 (by dsimp; omega) (by dsimp; omega) (by dsimp; omega), mul_zero, neg_zero]))
   · rw [s1c_Q i _ fun j hj => by have := val_ne_of_ne hj; rw [t0 (by dsimp; omega)
      (by dsimp; omega) (by dsimp; omega), mul_zero, neg_zero],
      s1c_b6 (ne_of_val_ne (by dsimp; omega)),
      if_pos (Or.inl ⟨rfl, rfl⟩)]; change 4 * (d : ℝ) * -(s1c_t o i ^ (d - 1) * 2) = _; ring
 · have hE : E = single (s1c_p k) (s1c_q k) 1 - single (s1c_q k) (s1c_p k) 1 := s1c_b7 k
   have b7 (t) (ht : 1 ≤ t) : E * A ^ t = 0 ∧ A ^ t * E = 0 := by
    rw [hE, sub_mul, mul_sub, (hz t ht _).2.2.2, (hz t ht _).2.2.1, (hz t ht _).1, (hz t ht _).2.1,
     sub_self]; exact ⟨rfl, rfl⟩
   change 2 * (stdSympJ n * _ * s1c_B k (inr c)).trace = _
   rw [show 2 * (s.1 + 2) - 1 = 2 * s.1 + 3 by omega, show 2 * (s.1 + 2) - 2 = 2 * s.1 + 2 by omega,
    s1c_7, s1c_a8 0 (by omega) _ fun a _ _ => by rw [s1c_a, (b7 a (by omega)).1, mul_zero],
    s1c_a8 (2 * s.1 + 2) (by omega) _ fun _ _ _ => by rw [(b7 _ (by omega)).2, zero_mul]]
   simp only [Nat.sub_zero, Nat.sub_self, pow_zero, mul_one, one_mul, a8 (2 * s.1 + 2) (by omega),
    show 2 * s.1 + 2 - 1 = 2 * s.1 + 1 by omega, sum_mul, mul_sum, <- s1c_7, trace_sum]
   rw [<- mul_sum, show (∑ j : Fin k.1, _) =
    ∑ j : Fin k.1, o (s1c_v j) * (3 : ℝ) ^ j.1 * s1c_t o j ^ s.1 *
     ((single (s1c_u j) (s1c_p k) 1 + single (s1c_p k) (s1c_u j) 1) * s1c_B k (inr c)).trace
    from s1c_h rfl fun j _ => by
     dsimp only [E] at b7 hE
     rw [add_mul, mul_add (blockSympE n _), s1c_a (single _ _ 1), (b7 _ (by omega)).2, mul_zero,
      add_zero, <- s1c_a (blockSympE n _) (A ^ _), (b7 _ (by omega)).1, zero_mul, zero_add,
      s1c_a (A ^ _), <- s1c_a (blockSympE n _)]
     simp only [hE, mul_sub, sub_mul, s1c_c4,
      ne_of_val_ne (by dsimp; omega : (s1c_q k).1 ≠ (s1c_p k).1), ↓reduceIte, zero_sub, mul_neg,
      neg_mul]
     rw [(ap j (s1c_p k) s.1).2.2.1, (ap j (s1c_q k) s.1).2.2.2.2.2.2.2, xn j, (du j).2, neg_mul,
      neg_smul, neg_neg, neg_smul, neg_neg, <- smul_add, s1c_l, mul_add,
      (s1c_n (s1c_v j) _).2.1 (by dsimp; omega), (s1c_n (s1c_q k) _).2.1 (by dsimp; omega),
      s1c_j, s1c_m, s1c_e]; rfl]
   rcases c with i | i <;> dsimp only [s1c_g, s1c_B]
   · rw [s1c_Q i _ fun j hj => by have := val_ne_of_ne hj; rw [t0 (by dsimp; omega)
      (by dsimp; omega) (by dsimp; omega), mul_zero],
      s1c_b6 (ne_of_val_ne (by dsimp; omega)), if_pos (Or.inl ⟨rfl, rfl⟩)]; ring
   · rw [s1c_I fun _ _ => by
      rw [t0 (by dsimp; omega) (by dsimp; omega) (by dsimp; omega), mul_zero], mul_zero]
private lemma s1c_b1 {n} (o : s1c_d n) (k : Fin n) (H : ℝ) : (∀ d : ℕ, 1 ≤ d -> ∀ i : Fin 2, (s1c_w
    (k.1 + 1) (4 * d) (s1c_c o k H ^ (2 * d - 1)) * s1c_B k (inl i)).trace = (if i = 0 then -4 * o
    (s1c_q k) else -8 * o (s1c_p k)) * (d : ℝ) * (-2 * o (s1c_p k) * o (s1c_q k) * H ^ 2) ^ (d - 1)
    * H) ∧ ∀ s : Fin k.1, ∀ i : Fin 2, s1c_k o k H (inr (inr s)) (inl i) = H ^ (2 * s.1 + 2) * s1c_k
    o k 1 (inr (inr s)) (inl i) := by
 let A := s1c_c o k; have hk := lt_succ_self k.1; obtain ⟨dp, dq, _⟩ := s1c_A o k H
 refine ⟨fun d hd i => ?_, fun s i => ?_⟩
 · have hz : -(s1c_b o k H (s1c_p k) * s1c_b o k H (s1c_q k)) =
       -2 * o (s1c_p k) * o (s1c_q k) * H ^ 2 := by rw [dp, dq]; ring
   rw [s1c_9, (s1c_y k (inl i)).2.1, show 2 * d - 1 = 2 * (d - 1) + 1 by omega]
   rcases exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;> dsimp only [s1c_B]
   · rw [if_pos rfl, s1c_a (stdSympJ n), (s1c_a9 o k H hk _ (d - 1)).2.2.1, s1c_l,
      (s1c_n (s1c_q k) _).2.1 (by dsimp; omega), s1c_m, s1c_e, <- one_mul (single _ _ 1), s1c_4,
      Matrix.one_apply, hz, dq]
     split_ifs with h <;> [ring; exact (h rfl).elim]
   · rw [if_neg (by simp), s1c_a (stdSympJ n), (s1c_a9 o k H hk _ (d - 1)).2.2.2.1, s1c_l,
      (s1c_n (s1c_p k) _).1 (by dsimp; omega), smul_neg, trace_neg, s1c_m, s1c_e,
      <- one_mul (single _ _ 1), s1c_4, Matrix.one_apply, hz, dp]
     dsimp only [s1c_p, s1c_q]; rw [if_pos rfl]; ring
 · let sp (M : s1c_S n) := ∀ a b, a ≠ s1c_p k -> a ≠ s1c_q k -> M a b = 0
   have h1 {M} (h : sp M) : A H * M = H • (A 1 * M) ∧ sp (A 1 * M) := by
    have hj : sp (stdSympJ n * M) := fun a b gp gq => by
     rw [mul_apply]; refine s1c_I fun x _ => ?_
     by_cases gx : x = s1c_p k ∨ x = s1c_q k
     · suffices stdSympJ n a x = 0 by rw [this, zero_mul]
       have : a.1 ≠ 2 * k.1 := val_ne_of_ne gp; have : a.1 ≠ 2 * k.1 + 1 := val_ne_of_ne gq
       have : (s1c_p k).1 = 2 * k.1 := rfl; have : (s1c_q k).1 = 2 * k.1 + 1 := rfl
       rcases gx with rfl | rfl <;>
        (dsimp only [stdSympJ, of_apply]; split_ifs <;> first | (exfalso; omega) | rfl)
     · push Not at gx; rw [h x b gx.1 gx.2, mul_zero]
    have hd (y) (a b) : (A y * M) a b =
        (if a.1 < 2 * (k.1 + 1) then s1c_b o k y a else 0) * (stdSympJ n * M) a b := by
     simp only [A, s1c_c, projMat, s1c_a4, s1c_a, s1c_b2]; split_ifs <;> ring
    refine ⟨Matrix.ext fun a b => ?_, fun a b gp gq => by rw [hd, hj a b gp gq, mul_zero]⟩
    rw [s1c_b3, s1c_e, hd, hd]; by_cases ga : a = s1c_p k ∨ a = s1c_q k
    · rcases ga with rfl | rfl <;>
       simp only [dp, dq, (s1c_A o k 1).1, (s1c_A o k 1).2.1, mul_one] <;>
       split_ifs <;> ring
    · push Not at ga; simp [hj a b ga.1 ga.2]
   have hr (r) {M} (h : sp M) : A H ^ r * M = H ^ r • (A 1 ^ r * M) ∧ sp (A 1 ^ r * M) := by
    induction r generalizing M with
    | zero => simpa using h
    | succ r ih => exact ⟨by rw [pow_succ', s1c_a, (ih h).1, s1c_l, (h1 (ih h).2).1,
       smul_smul, <- pow_succ, <- s1c_a, <- pow_succ'],
      by rw [pow_succ', s1c_a]; exact (h1 (ih h).2).2⟩
   have hE (M) : sp (blockSympE n (k.1 + 1) * M) := fun a b gp gq => by
    simp [s1c_b7, mul_apply, gp.symm, gq.symm]
   have hB : sp (s1c_B k (inl i)) := fun a b gp gq => by
    fin_cases i <;> simp [s1c_B, gp.symm, gq.symm]
   dsimp only [s1c_k, s1c_i]; simp_rw [(s1c_G o k _).2, s1c_9, (s1c_y k (inl i)).2.1]
   rw [mul_left_comm]; congr 1; simp only [mul_sum, sum_mul, trace_sum]
   refine s1c_h rfl fun a ha => ?_; have := mem_range.1 ha
   rw [s1c_a (stdSympJ n), s1c_a _ (A H ^ a), s1c_a (A H ^ _), (hr a hB).1, s1c_l, s1c_l,
    (hr _ (hE _)).1, smul_smul, <- pow_add, show a + (2 * (s.1 + 2) - 2 - a) = 2 * s.1 + 2 by omega,
    s1c_l, s1c_m, s1c_e]
   simp only [A, s1c_a]
private lemma s1c_d9 {n} {o : s1c_d n} (J : ∀ i, o i ^ 2 = 1) (k : Fin n) : (s1c_g o k).det ≠ 0 :=
    by
 let M := s1c_g o k; change M.det ≠ 0
 rw [show M.det = (Matrix.det fun i j => M (inl i) (inl j)) *
    Matrix.det fun r c => M (inr r) (inr c) by
  rw [<- det_fromBlocks_zero₂₁ (fun i j => M (inl i) (inl j)) (fun i c => M (inl i) (inr c))
   (fun r c => M (inr r) (inr c))]
  exact congrArg Matrix.det (Matrix.ext fun r c => by
   rcases r with _ | _ <;> rcases c with _ | _ <;> rfl)]
 have m5 : (Matrix.det fun i j : Fin 2 => M (inl i) (inl j)) ≠ 0 := by
  rw [det_fin_two (fun i j => M (inl i) (inl j))]; rcases s1c_2.1 (J (s1c_p k)) with hp | hp <;>
   rcases s1c_2.1 (J (s1c_q k)) with hq | hq <;>
   by_cases ht : k.1 + 1 = n <;> simp [M, s1c_g, ht, hp, hq] <;> norm_num
 have d7 (j : Fin k.1) : |s1c_t o j| = (9 : ℝ) ^ j.1 := by
  dsimp only [s1c_t]; rw [abs_mul, abs_neg, abs_mul, (s1c_Y (J _)).2, (s1c_Y (J _)).2,
   one_mul, one_mul, abs_of_nonneg (sq_nonneg _), <- pow_mul, mul_comm j.1, pow_mul]; norm_num
 have vd (a b : Fin k.1 -> ℝ) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) :
     (diagonal a * (vandermonde (s1c_t o))ᵀ * diagonal b).det ≠ 0 := by
  rw [det_mul, det_mul, det_diagonal, det_transpose, det_diagonal, det_vandermonde]
  exact mul_ne_zero (mul_ne_zero (s1c_N.2 fun i _ => ha i)
   (s1c_N.2 fun i _ => s1c_N.2 fun j hj => sub_ne_zero.2 fun e =>
    (mem_Ioi.1 hj).ne' (Fin.ext ((pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 9)).injective
     ((d7 j).symm.trans ((congrArg abs e).trans (d7 i))))))) (s1c_N.2 fun i _ => hb i)
 have p0 : (Matrix.det fun s j => M (inr (inl s)) (inr (inr j))) ≠ 0 := by
  convert vd (fun s => -(8 * ((if k.1 + 1 = n then s.1 + 1 else s.1 + 2 : ℕ) : ℝ)))
   (fun j => if k.1 + 1 = n then 1 else s1c_t o j)
   (fun _ => by split_ifs <;> exact neg_ne_zero.2 (by positivity))
   (fun j => by
    split_ifs; · exact one_ne_zero
    exact fun z => by have := d7 j; rw [z, abs_zero] at this; linarith [
     show (0 : ℝ) < 9 ^ j.1 by positivity]) using 1
  congr 1; ext s j; by_cases ht : k.1 + 1 = n <;> simp [M, s1c_g, ht, pow_succ, s1c_a]
 have c0 : (Matrix.det fun s j => M (inr (inr s)) (inr (inl j))) ≠ 0 := by
  convert vd (fun _ => 1) (fun j => 4 * (o (s1c_v j) * (3 : ℝ) ^ j.1)) (fun _ => one_ne_zero)
   (fun _ => mul_ne_zero (by norm_num) (mul_ne_zero (s1c_Y (J _)).1 (by positivity))) using 1
  congr 1; ext; simp [M, s1c_g, mul_comm]
 refine mul_ne_zero m5 fun z => ?_
 let N : Matrix (Fin k.1 ⊕ Fin k.1) (Fin k.1 ⊕ Fin k.1) ℝ := fun r c => M (inr r) (inr c)
 have hs : (N.submatrix id (Equiv.sumComm _ _)).det =
     (Matrix.det fun s j => M (inr (inl s)) (inr (inr j))) *
      Matrix.det fun s j => M (inr (inr s)) (inr (inl j)) := by
  rw [<- det_fromBlocks_zero₂₁ (fun s j => M (inr (inl s)) (inr (inr j))) 0
   (fun s j => M (inr (inr s)) (inr (inl j)))]
  exact congrArg Matrix.det (Matrix.ext fun r c => by
   rcases r with _ | _ <;> rcases c with _ | _ <;> rfl)
 exact mul_ne_zero p0 c0 (by rw [<- hs, Matrix.det_permute', z, mul_zero])
private lemma s1c_e0 {n} {o : s1c_d n} (J : ∀ i, o i ^ 2 = 1) (k : Fin n) : ∃ I : s1c_S n, (s1c_z o
    k I).det ≠ 0 := by
 let A0 := s1c_c o k; let M1 := s1c_k o k; let L := nhdsWithin (0 : ℝ) (Ioi 0)
 let F (H : ℝ) := diagonal (fun r => if r = inl (if k.1 + 1 = n then 1 else 0) then H else 1) *
  M1 H * diagonal (Sum.elim (fun _ => if k.1 + 1 = n then 1 else H⁻¹) fun _ => 1)
 have g9 (H) (i : Fin 2) : M1 H (inl 0) (inl i) = -2 := by
  have pq : s1c_p k ≠ s1c_q k := ne_of_val_ne (by dsimp; omega)
  have hJ : stdSympJ n * blockSympE n (k.1 + 1) =
      -(single (s1c_q k) (s1c_q k) 1 + single (s1c_p k) (s1c_p k) 1) := by
   rw [s1c_b7, mul_sub, (s1c_n (s1c_p k) _).1 (by dsimp; omega),
    (s1c_n (s1c_q k) _).2.1 (by dsimp; omega), sub_eq_add_neg, <- neg_add]; rfl
  dsimp only [M1, s1c_k, s1c_i]; rw [s1c_9, (s1c_y k (inl i)).2.1, hJ, neg_mul, trace_neg]
  fin_cases i <;> simp [s1c_B, add_mul, pq, pq.symm]
 have e8 {H} (h0 : H ≠ 0) : (diagonal (s1c_b o k H))⁻¹ = diagonal (fun i => (s1c_b o k H i)⁻¹) :=
  inv_eq_right_inv <| by
   rw [s1c_a4, <- Matrix.diagonal_one]; congr 1; ext i; refine mul_inv_cancel₀ ?_
   dsimp only [s1c_b]; split_ifs <;> simp [(s1c_Y (J _)).1, h0]
 have d4 : Continuous (A0) := by
  have : Continuous (fun H => diagonal (s1c_b o k H)) := continuous_pi fun a =>
   continuous_pi fun b => if h : a = b then by
    subst h; simp only [diagonal_apply_eq, s1c_b]; split_ifs <;> fun_prop
   else by simp only [s1c_5 _ h]; exact s1c_X
  exact ((s1c_X.mul this).mul s1c_X).mul s1c_X
 have a8 (r) : Continuous (fun H => s1c_F o k H r) :=
  continuous_finsetSum _ fun _ _ => ((d4.pow _).mul s1c_X).mul (d4.pow _)
 have h5 (r : ℕ) (hr : 1 ≤ r) (a : ℝ) : Tendsto (fun H : ℝ => H ^ r * a) (L) (nhds 0) := by
  simpa [zero_pow (by omega : r ≠ 0)] using
   (Continuous.tendsto (f := fun H : ℝ => H ^ r * a) (by fun_prop) 0).mono_left s1c_L
 have l6 (r c) : Tendsto (fun H => M1 H (inr r) (inr c)) (L)
     (nhds (s1c_g o k (inr r) (inr c))) :=
  have cw (a) {f : ℝ -> s1c_S n} (hf : Continuous f) :
      Continuous (fun H => (s1c_w (k.1 + 1) a (f H) * s1c_B k (inr c)).trace) :=
   ((((s1c_X.mul hf).mul s1c_X).const_smul a).mul s1c_X).matrix_trace
  s1c_d8 o k r c ▸ (Continuous.tendsto (by
   rcases r with _ | _
   · exact cw _ (a8 _)
   · exact cw _ (continuous_finsetSum _ fun _ _ => (((a8 _).mul s1c_X).mul
      (d4.pow _)).add (((d4.pow _).mul s1c_X).mul (a8 _)))) 0).mono_left
   s1c_L
 let cf (i : Fin 2) := if i = 0 then -4 * o (s1c_q k) else -8 * o (s1c_p k)
 have i4 (d : ℕ) (hd : 1 ≤ d) (i) : Tendsto (fun H : ℝ =>
     cf i * d * (-2 * o (s1c_p k) * o (s1c_q k) * H ^ 2) ^ (d - 1))
     (L) (nhds (if d = 1 then cf i else 0)) := by
  have fc : Continuous (fun H : ℝ =>
   cf i * d * (-2 * o (s1c_p k) * o (s1c_q k) * H ^ 2) ^ (d - 1)) := by fun_prop
  convert (fc.tendsto 0).mono_left s1c_L using 2
  by_cases h1 : d = 1 <;> [simp [h1]; simp [h1, zero_pow (by omega : d - 1 ≠ 0)]]
 have a9 {f : ℝ -> ℝ} {a} (h : ∀ H : ℝ, H ≠ 0 -> f H = a) : Tendsto f (L) (nhds a) :=
  tendsto_const_nhds.congr' (by
   filter_upwards [s1c_8] with H a1; exact (h H (mem_Ioi.1 a1).ne').symm)
 have l1 : Tendsto (fun H => (F H).det) (L) (nhds (s1c_g o k).det) := s1c_c2 fun r c => by
   have b5 (d : ℕ) (hd : 1 ≤ d) (i : Fin 2) : Tendsto (fun H : ℝ =>
       (s1c_w (k.1 + 1) (4 * d) (A0 H ^ (2 * d - 1)) * s1c_B k (inl i)).trace * H⁻¹)
       (L) (nhds (if d = 1 then cf i else 0)) :=
    (i4 d hd i).congr' (by
     filter_upwards [s1c_8] with H a1
     rw [(s1c_b1 o k H).1 d hd i, s1c_b5 (mem_Ioi.1 a1).ne'])
   have f1 (ht : k.1 + 1 = n) (H r c) : F H r c = (if r = inl 1 then H else 1) * M1 H r c :=
    by simp [F, ht]
   have f2 (ht : k.1 + 1 ≠ n) (H r c) : F H r c = (if r = inl 0 then H else 1) * M1 H r c *
       Sum.elim (fun _ => H⁻¹) (fun _ => 1) c := by simp [F, ht]
   rcases c with i | c
   · rcases r with j | s | s
     · rcases exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl
       · exact a9 fun H h0 => by
          by_cases ht : k.1 + 1 = n <;> [simp [f1 ht, g9, s1c_g];
           simp [f2 ht, g9, s1c_g, mul_comm H, s1c_b5 h0]]
       · by_cases ht : k.1 + 1 = n
         · simp only [f1 ht, s1c_g, ht, ↓reduceIte]; refine a9 fun H h0 => ?_
           obtain ⟨dp, dq, _⟩ := s1c_A o k H
           dsimp only [M1, s1c_k, s1c_i, s1c_o]; rw [if_pos ht, zero_smul, add_zero, e8 h0]
           fin_cases i
           all_goals simp only [s1c_B, s1c_4, diagonal_apply_eq, dp, dq]
           all_goals field_simp [h0]
         · have h := b5 1 le_rfl i
           simp only [Nat.cast_one, mul_one, show 2 * 1 - 1 = 1 from rfl, pow_one, ↓reduceIte] at h
           simp only [f2 ht, M1, s1c_g, s1c_k, s1c_i, ht, Sum.elim_inl, inl.injEq, one_ne_zero,
            ↓reduceIte, one_mul, (s1c_G o k _).2]
           rcases exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;> exact h
     · by_cases ht : k.1 + 1 = n
       · have h := (i4 (s.1 + 1) (succ_pos _) i).mul (tendsto_id.mono_left s1c_L)
         rw [mul_zero] at h; simp only [s1c_g]; refine h.congr fun H => ?_
         rw [f1 ht, if_neg (by simp), one_mul]; dsimp only [M1, s1c_k, s1c_i]
         rw [if_pos ht, (s1c_G o k H).2, (s1c_b1 o k H).1 (s.1 + 1) (succ_pos _) i]; rfl
       · simpa only [f2 ht, M1, s1c_g, s1c_k, s1c_i, ht, Sum.elim_inl, reduceCtorEq, ↓reduceIte,
          one_mul, (s1c_G o k _).2, show s.1 + 2 ≠ 1 by omega] using b5 (s.1 + 2) (by omega) i
     · by_cases ht : k.1 + 1 = n
       · simp only [f1 ht, s1c_g, reduceCtorEq, ↓reduceIte, one_mul]
         exact (h5 (2 * s.1 + 2) (by omega) _).congr fun H => ((s1c_b1 o k H).2 s i).symm
       · simp only [f2 ht, s1c_g, Sum.elim_inl, reduceCtorEq, ↓reduceIte, one_mul]
         refine (h5 (2 * s.1 + 1) (by omega) (M1 1 (inr (inr s)) (inl i))).congr' ?_
         filter_upwards [s1c_8] with H a1
         dsimp only [M1]; rw [(s1c_b1 o k H).2 s i, show 2 * s.1 + 2 = 2 * s.1 + 1 + 1 by omega,
          pow_succ _ (2 * s.1 + 1), mul_right_comm _ H, s1c_b5 (mem_Ioi.1 a1).ne']
   · rcases r with j | r
     · rcases exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl
       · exact a9 fun _ _ => by
          by_cases ht : k.1 + 1 = n <;>
           [simp [f1 ht, M1, s1c_k, s1c_s, s1c_g]; simp [f2 ht, M1, s1c_k, s1c_s, s1c_g]]
       · by_cases ht : k.1 + 1 = n
         · simp only [f1 ht, s1c_g, ht, ↓reduceIte]; refine a9 fun H h0 => ?_
           have ep : (s1c_b o k H (s1c_p k))⁻¹ = H⁻¹ * (s1c_b o k 1 (s1c_p k))⁻¹ := by
            rw [(s1c_A o k H).1, (s1c_A o k 1).1, mul_one]; field_simp
           have eu (j : Fin k.1) : s1c_b o k H (s1c_u j) = s1c_b o k 1 (s1c_u j) := by
            rw [((s1c_A o k H).2.2 j).1, ((s1c_A o k 1).2.2 j).1]
           dsimp only [M1, s1c_k, s1c_s]; rw [if_pos ht, if_pos ht, <- s1c_e, <- s1c_m,
            <- s1c_j]; congr 2
           simp only [neg_mul, smul_neg, e8 h0, e8 one_ne_zero, s1c_W, mul_sum, sum_mul, mul_add,
            add_mul, (s1c_K _ _ _).1, (s1c_K _ _ _).2, s1c_j, smul_add, smul_sum, smul_smul, ep, eu]
           exact s1c_h rfl fun _ _ => by
            congr 2 <;> [rw [mul_left_comm H, mul_inv_cancel_left₀ h0];
             rw [<- s1c_a H, <- s1c_a H, mul_inv_cancel₀ h0, one_mul]]
         · simp only [f2 ht, M1, s1c_g, s1c_k, s1c_s, ht, Sum.elim_inr, inl.injEq, one_ne_zero,
            ↓reduceIte, one_mul, mul_one]; exact tendsto_const_nhds
     · exact (l6 r c).congr fun _ => by
        by_cases ht : k.1 + 1 = n <;> [simp [f1 ht]; simp [f2 ht]]
 have h0 : ∀ᶠ H in L, H ∈ Ioi (0 : ℝ) := s1c_8
 obtain ⟨H, a1, h2⟩ := (h0.and (l1.eventually (isOpen_ne.mem_nhds (s1c_d9 J k)))).exists
 exact s1c_d7 J k a1 fun z => h2 (by simp [F, M1, det_mul, z])
private lemma s1c_e1 {n} {o : s1c_d n} (J : ∀ i, o i ^ 2 = 1) {X : s1c_S n} (f3 : (leftPairingMat n
    o X).det ≠ 0) {g : IntLabel n -> ℝ} (c9 : ∀ U, ∑ i, g i * fderiv ℝ (signedIntegral n o i) X U =
    0) (α : LeftLabel n) : g (inr (inl α)) = 0 := by
 let V (β) := diagonal o * leftSkewBasis n β * X; obtain ⟨b2, c0, _⟩ := diag_sign_props J
 have hJ := (stdSympJ_props n).1
 have h9 (c : ℝ) (m : ℕ) {M : s1c_S n} (hM : (stdSympJ n * M)ᵀ = stdSympJ n * M) (β) :
     (c • (diagonal o * X * (projMat n (2 * m) * stdSympJ n * M * projMat n (2 * m))) *
       (V β)ᵀ).trace = 0 := by
  set P := projMat n (2 * m); set Q := P * stdSympJ n * M * P; have hQ : Qᵀ = Q := by
   rw [show Q = P * (stdSympJ n * M) * P by simp [Q, s1c_a], s1c_f, s1c_f, hM,
    show Pᵀ = P from (projMat_props n (2 * m) o).1]; simp only [s1c_a]
  simp only [V, s1c_f, s1c_a1, b2, s1c_j, s1c_m, s1c_e, mul_neg, neg_mul, trace_neg, mul_eq_zero,
   neg_eq_zero]; right
  rw [s1c_a (diagonal o * X) Q, s1c_V, show Q * (Xᵀ * (leftSkewBasis n β * diagonal o)) *
    (diagonal o * X) = Q * (Xᵀ * leftSkewBasis n β * X) by
   simp only [s1c_a, <- s1c_a (diagonal o) (diagonal o), c0, one_mul]]
  exact trace_mul_eq_zero_of_symm_skew hQ (by simp [s1c_a1, s1c_a])
 have m4 (β) : fderiv ℝ (Matrix.det : s1c_S n -> ℝ) X (V β) = 0 := by
  rw [s1c_a2]; simp only [V, s1c_f, s1c_a1, b2, mul_neg, neg_mul, trace_neg, neg_eq_zero]
  rw [<- s1c_a, <- s1c_f, mul_adjugate, s1c_J, transpose_one, s1c_j, one_mul, s1c_m, s1c_e, s1c_V,
   trace_mul_eq_zero_of_symm_skew b2 (s1c_a1 n β), mul_zero]
 have hS (m) : (projMat n (2 * m) * (Xᵀ * diagonal o * X) * projMat n (2 * m))ᵀ =
     projMat n (2 * m) * (Xᵀ * diagonal o * X) * projMat n (2 * m) := by
  simp [(projMat_props n (2 * m) o).1, b2, s1c_a]
 have c7 (m d : ℕ) (hd : 1 ≤ d) (β) : fderiv ℝ (spCasimir n o m d) X (V β) = 0 := by
  obtain ⟨t, rfl⟩ := exists_eq_add_of_le hd
  rw [fderiv_spCas J m (1 + t) (by omega), show 2 * (1 + t) - 1 = 2 * t + 1 by omega]
  exact h9 _ m (sym_skew_odd_pow (hS m) hJ t) β
 have e3 (m d : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d) (β) : fderiv ℝ (spShift n o m d) X (V β) = 0 := by
  obtain ⟨t, rfl⟩ := exists_eq_add_of_le hd; rw [fderiv_spShf J m (1 + t) hm (by omega)]
  have hr : rightShiftSum n o m (1 + t) X = ∑ a ∈ range (2 * t + 1),
      rightMomTrunc n o m X ^ a * blockSympE n m * rightMomTrunc n o m X ^ (2 * t - a) := by
   dsimp only [rightShiftSum]
   rw [show 2 * (1 + t) - 1 = 2 * t + 1 by omega, show 2 * (1 + t) - 2 = 2 * t by omega,
    <- sum_range_reflect _ (2 * t + 1)]
   exact s1c_h rfl fun a ha => by
    have := mem_range.1 ha
    rw [show 2 * t + 1 - 1 - a = 2 * t - a by omega, show 2 * t - (2 * t - a) = a by omega]
  rw [hr]; exact h9 _ m (sym_skew_shift_grad_sym (hS m) hJ (blockSympE_props n m hm).2.1.symm t) β
 refine s1c_c3 f3 (v := fun a => g (inr (inl a))) (fun β => ?_) α
 have l2 (d : Fin (n - 1)) : soCasimir n o (2 * n) (d.1 + 1) = spCasimir n o n (d.1 + 1) :=
  funext (soCasimir_top_eq_spCasimir_top n o _ (succ_pos _))
 simpa only [IntLabel, Fintype.sum_sum_type, Fintype.sum_unique, signedIntegral, m4 β, l2,
  c7 _ _ (succ_pos _) β, e3 _ _ (succ_pos _) (succ_pos _) β, mul_zero, zero_add, add_zero, s1c_O,
  leftPairingMat] using c9 (V β)
private lemma s1c_c6 {n} (hn : 1 ≤ n) {o : s1c_d n} (J : ∀ i, o i ^ 2 = 1) :
    IsPolynomiallyIntegrable n (s1c_0 n (diagonal o) (stdSympJ n)) Matrix.det := by
 let e : Fin (2 * n ^ 2) ≃ IntLabel n := (Fintype.equivFinOfCardEq (card_intLabel hn)).symm
 have hp (i) := signedIntegral_isPoly_and_smooth o (e i)
 obtain ⟨o1, _, f3⟩ := leftPairingMat_exists_det_ne_zero n J
 have j6 := s1c_c0 (isPoly_det_of_entries o1) f3
 have j3 (k : Fin n) := s1c_c0 (isPoly_det_of_entries (s1c_d4 J k)) (s1c_e0 J k).choose_spec
 have n6 := isOpen_and_dense_iInter (fun k => (j3 k).1) fun k => (j3 k).2
 refine ⟨fun i => signedIntegral n o (e i), fun i => (hp i).1, fun i => (hp i).2,
  ⟨e.symm (inl ()), congrArg (signedIntegral n o) (e.apply_symm_apply _)⟩,
  fun i j => signedIntegral_poissonCommute J (e i) (e j),
  isOpen_linearIndependent_fderiv fun i => (hp i).2.of_le (by simp),
  (j6.2.inter_of_isOpen_left n6.2 j6.1).mono fun X hX => ?_⟩
 rcases hX with ⟨k4, m9⟩
 suffices LinearIndependent ℝ (fun i => fderiv ℝ (signedIntegral n o i) X) from
  this.comp e e.injective
 rw [Fintype.linearIndependent_iff]; intro g hg k6
 have c9 (U) : ∑ i, g i * fderiv ℝ (signedIntegral n o i) X U = 0 := by
  simpa only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
   FunLike.coe_zero, Pi.zero_apply] using congrArg (· U) hg
 let r4 x : IntLabel n := inr (inr (inr (inl x))); let r5 x : IntLabel n := inr (inr (inr (inr x)))
 let Ub (k : Fin n) (c) := diagonal o * (adjugate X)ᵀ * s1c_B k c; have i2 := s1c_e1 J k4 c9
 have h8 {j} {k : Fin n} (hj : j < k.1 + 1) (a M c) : X.det * (s1c_w j a M * s1c_B k c).trace =
  0 := by
  rw [s1c_9, (s1c_y k c).2.2 j hj, mul_zero, trace_zero, mul_zero, mul_zero]
 have c7 {j} {k : Fin n} (hj : j < k.1 + 1) (d c) :
     fderiv ℝ (spCasimir n o j (d + 1)) X (Ub k c) = 0 := by
  rw [fderiv_spCas J j _ (succ_pos _), s1c_T J _ X _ _ (s1c_y k c).1]; exact h8 hj _ _ c
 have e3 {j} {k : Fin n} (hj : j + 1 < k.1 + 1) (d c) :
     fderiv ℝ (spShift n o (j + 1) (d + 1)) X (Ub k c) = 0 := by
  rw [fderiv_spShf J _ _ (succ_pos _) (succ_pos _), s1c_T J _ X _ _ (s1c_y k c).1]
  exact h8 hj _ _ c
 let li (k : Fin n) : s1c_C k.1 -> IntLabel n
  | inl 0 => r5  ⟨k, 0⟩
  | inl 1 => if _ : k.1 + 1 = n then inl () else r4  ⟨⟨k.1, by omega⟩, 0⟩
  | inr (inl s) => if _ : k.1 + 1 = n then inr (inr (inl ⟨s.1, by omega⟩))
                   else r4  ⟨⟨k.1, by omega⟩, s.succ⟩
  | inr (inr s) => r5  ⟨k, s.succ⟩
 have e5 (k : Fin n) (r) : signedIntegral n o (li k r) = s1c_R o k r := by
  rcases r with i | s | s
  · fin_cases i <;> [rfl; (dsimp only [li, s1c_R]; split_ifs <;> rfl)]
  · dsimp only [li, s1c_R]; split_ifs with hk
    · rw [hk]; exact funext (soCasimir_top_eq_spCasimir_top n o _ (succ_pos _))
    · rfl
  · rfl
 let lv : IntLabel n -> ℕ
  | inl () => n | inr (inl _) => 0 | inr (inr (inl _)) => n
  | inr (inr (inr (inl ⟨k, _⟩))) => k.1 + 1 | inr (inr (inr (inr ⟨k, _⟩))) => k.1 + 1
 have m3 (t : ℕ) : t ≤ n -> ∀ i, n - t < lv i -> g i = 0 := by
  induction t with
  | zero => intro _ i hi; rcases i with ⟨⟩ | _ | _ | ⟨_, _⟩ | ⟨_, _⟩ <;> dsimp [lv] at hi <;> omega
  | succ u k5 =>
   intro hu i hi; have ih := k5 (by omega); let k : Fin n := ⟨n - 1 - u, by omega⟩
   have hk : k.1 + 1 = n - u := by dsimp [k]; omega
   have hv (r) : g (li k r) = 0 := s1c_c3 (mem_iInter.1 m9 k) (v := fun r => g (li k r))
    (fun c => by
    let U := Ub k c; rw [<- c9 U]
    have sm {m} (q : Fin m) (F : ∀ x : Fin m, Fin (x.1 + 1) -> ℝ)
        (h0 : ∀ x : Fin m, x.1 < q.1 -> ∀ y, F x y = 0)
        (h1 : ∀ x : Fin m, q.1 < x.1 -> ∀ y, F x y = 0) :
        (∑ x, ∑ y, F x y) = F q 0 + ∑ s : Fin q.1, F q s.succ := by
     rw [s1c_Q q _ fun x hx => s1c_I fun y _ =>
      (lt_or_gt_of_ne (val_ne_of_ne hx)).elim (fun h => h0 x h y) fun h => h1 x h y,
      sum_univ_succ]
    have sp := sm k (fun x y => g (r5  ⟨x, y⟩) * fderiv ℝ (spShift n o (x.1 + 1) (y.1 + 1)) X U)
     (fun x h y => by rw [e3 (by omega) y.1 c, mul_zero])
     fun x h _ => by rw [ih _ (by dsimp [lv, r5]; omega), zero_mul]
    simp only [IntLabel, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma, i2, zero_mul,
     s1c_O, zero_add, signedIntegral, s1c_C, sum_univ_two, s1c_z, <- e5]
    by_cases ht : k.1 + 1 = n
    · have b6 : (∑ x : Fin (n - 1), ∑ y : Fin (x.1 + 1), g (r4  ⟨x, y⟩) *
          fderiv ℝ (spCasimir n o (x.1 + 1) (y.1 + 1)) X U) = 0 :=
       s1c_I fun _ _ => s1c_I fun _ _ => by rw [c7 (by omega) _ c, mul_zero]
      have l0 : (∑ s : Fin k.1, g (inr (inr (inl ⟨s.1, by omega⟩))) *
          fderiv ℝ (soCasimir n o (2 * n) (s.1 + 1)) X U) =
          ∑ d : Fin (n - 1), g (inr (inr (inl d))) *
            fderiv ℝ (soCasimir n o (2 * n) (d.1 + 1)) X U :=
       Fintype.sum_equiv (finCongr (by omega : k.1 = n - 1)) _ _ fun _ => rfl
      dsimp only [r4, r5] at b6 sp ⊢; simp only [sp, li, r5, ht, ↓reduceDIte, b6, zero_add]
      rw [show (∑ s : Fin k.1, _) = _ from l0]; dsimp only [U, Ub]; ring
    · let k' : Fin (n - 1) := ⟨k.1, by omega⟩
      have cs := sm k' (fun x y => g (r4  ⟨x, y⟩) *
        fderiv ℝ (spCasimir n o (x.1 + 1) (y.1 + 1)) X U)
       (fun x h y => by rw [c7 (by dsimp [k'] at h; omega) y.1 c, mul_zero])
       fun x h _ => by rw [ih _ (by dsimp [k'] at h; dsimp [lv, r4]; omega), zero_mul]
      dsimp only [r4, r5] at cs sp ⊢
      simp only [ih (inl ()) (by dsimp [lv]; omega),
       fun d => ih (inr (inr (inl d))) (by dsimp [lv]; omega), zero_mul, s1c_O, zero_add,
       sp, cs, li, r4, r5, ht, ↓reduceDIte]; dsimp only [U, Ub, k']; ring) r
   rcases lt_or_eq_of_le (show n - u ≤ lv i by omega) with h | h
   · exact ih i h
   · have sg {m} {a b : Fin m} {x : Fin (a.1 + 1)} {y : Fin (b.1 + 1)} (e1 : a.1 = b.1)
         (e2 : x.1 = y.1) : (⟨a, x⟩ : Σ q : Fin m, Fin (q.1 + 1)) = ⟨b, y⟩ := by
      cases a; cases b; cases e1; exact congrArg _ (Fin.ext e2)
     rcases i with ⟨⟩ | _ | d | ⟨c1, ⟨_ | s, _⟩⟩ | ⟨c1, ⟨_ | s, _⟩⟩ <;> dsimp only [lv] at h
     · simpa only [li, dif_pos (hk.trans h)] using hv (inl 1)
     · omega
     · simpa only [li, dif_pos (hk.trans h)] using hv (inr (inl ⟨d.1, by omega⟩))
     · rw [<- hv (inl 1)]; simp only [li, dif_neg (by omega : k.1 + 1 ≠ n)]
       exact congrArg (g ∘ r4) (sg (show c1.1 = k.1 by omega) rfl)
     · rw [<- hv (inr (inl ⟨s, by omega⟩))]; simp only [li, dif_neg (by omega : k.1 + 1 ≠ n)]
       exact congrArg (g ∘ r4) (sg (show c1.1 = k.1 by omega) rfl)
     · exact hv (inl 0) ▸ congrArg (g ∘ r5) (sg (by omega) rfl)
     · exact hv (inr (inr ⟨s, by omega⟩)) ▸ congrArg (g ∘ r5) (sg (by omega) rfl)
 rcases k6 with ⟨⟩ | α | _ | ⟨_, _⟩ | ⟨_, _⟩ <;>
  first | exact i2 α | exact m3 n le_rfl _ (by dsimp [lv]; omega)
private lemma s1c_c7 {m} {M D : Matrix (Fin m) (Fin m) ℝ} (hD : IsUnit D.det) (w : Matrix (Fin m)
    (Fin m) ℝ) (hw : ∀ i j, dotProduct (w i) (M.mulVec (w j)) = D i j) : ∃ C, IsUnit C.det ∧ M = Cᵀ
    * D * C := by
 have hW : w * M * wᵀ = D := Matrix.ext fun i j => by
  rw [<- hw i j]; simp only [dotProduct, mulVec, mul_apply, transpose_apply, mul_sum, sum_mul]
  rw [sum_comm]; exact s1c_h rfl fun _ _ => s1c_h rfl fun _ _ => by ring
 have hu : IsUnit w.det := by
  have := hW ▸ hD; rw [det_mul, det_mul] at this
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left this)
 exact ⟨w⁻¹ᵀ, isUnit_of_mul_isUnit_right
  (by rw [det_transpose, <- det_mul, s1c_H w hu, det_one]; exact isUnit_one), by
  rw [<- hW, s1c_U, <- s1c_a, <- s1c_a, s1c_x w hu, one_mul, s1c_a,
   <- s1c_f, s1c_x w hu, transpose_one, mul_one]⟩
private lemma s1c_Z {m q} (M : Matrix (Fin m) (Fin m) ℝ) (x : Fin m -> ℝ) (c : Fin q -> ℝ) (z : Fin
    q -> Fin m -> ℝ) : dotProduct x (M.mulVec (∑ a, c a • z a)) = ∑ a, c a * dotProduct x (M.mulVec
    (z a)) := by
 simp only [mulVec_sum, s1c_a5, dotProduct_sum, s1c_a6, s1c_e]
private lemma s1c_c8 {m q} (M : Matrix (Fin m) (Fin m) ℝ) (z : Fin q -> Fin m -> ℝ) {D R : Matrix
    (Fin q) (Fin q) ℝ} (hR : IsUnit R.det) (h : (fun a b => dotProduct (z a) (M.mulVec (z b))) = Rᵀ
    * D * R) : (∀ x, (∀ b, dotProduct x (M.mulVec (z b)) = 0) → ∀ l, dotProduct x (M.mulVec (∑ b,
    R⁻¹ b l • z b)) = 0) ∧ ∀ i j, dotProduct (∑ a, R⁻¹ a i • z a) (M.mulVec (∑ b, R⁻¹ b j • z b)) =
    D i j :=
 ⟨fun x hx l => by simp only [s1c_Z, hx, mul_zero, s1c_O], fun i j => by
  let S : Matrix (Fin q) (Fin q) ℝ := fun a b => dotProduct (z a) (M.mulVec (z b))
  have h1 : (R⁻¹ᵀ * S * R⁻¹) i j = D i j := by
   rw [show S = _ from h, <- s1c_a, <- s1c_a, <- s1c_f, s1c_H R hR, transpose_one, one_mul, s1c_a,
    s1c_H R hR, mul_one]
  rw [<- h1]; simp only [s1c_Z, mul_apply, transpose_apply, sum_dotProduct, s1c_a7,
   s1c_e, sum_mul, mul_sum]
  rw [sum_comm]; exact s1c_h rfl fun _ _ => s1c_h rfl fun _ _ => by dsimp [S]; ring⟩
private lemma s1c_b8 {m} (M : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m -> ℝ) : dotProduct y (M.mulVec
    x) = dotProduct x (Mᵀ.mulVec y) := by
 simp only [dotProduct, mulVec, transpose_apply, mul_sum]; rw [sum_comm]
 exact s1c_h rfl fun _ _ => s1c_h rfl fun _ _ => by ring
private lemma s1c_c9 : ∀ m, ∀ B : Matrix (Fin m) (Fin m) ℝ, Bᵀ = B -> IsUnit B.det → ∃ (o : Fin m ->
    ℝ) (R : Matrix (Fin m) (Fin m) ℝ), (∀ i, o i ^ 2 = 1) ∧ IsUnit R.det ∧ B = Rᵀ * diagonal o * R
 | 0, _, _, _ => ⟨Fin.elim0, 1, fun i => i.elim0, by simp, Matrix.ext fun i => i.elim0⟩
 | k + 1, B, b9, d3 => by
  let bl (x y) := dotProduct x (B.mulVec y)
  have bs (x y) : bl y x = bl x y := (s1c_b8 B x y).trans (by rw [b9])
  obtain ⟨u, p, b4, ha⟩ : ∃ (u : Fin (k + 1) -> ℝ) (p : _), u p ≠ 0 ∧ bl u u ≠ 0 := by
   by_cases hd : ∃ i, B i i ≠ 0
   · obtain ⟨i, hi⟩ := hd; exact ⟨Pi.single i 1, i, by simp, by simpa [bl, mulVec] using hi⟩
   · push Not at hd; obtain ⟨j, hj, o9⟩ : ∃ j : Fin (k + 1), j ≠ 0 ∧ B 0 j ≠ 0 := by
      by_contra h; push Not at h; exact d3.ne_zero (det_eq_zero_of_row_eq_zero 0 fun j =>
       if e : j = 0 then e ▸ hd 0 else h j e)
     refine ⟨Pi.single 0 1 + Pi.single j 1, 0, by simp [hj.symm], fun z => o9 ?_⟩
     simp [bl, mulVec_add, dotProduct_add, add_dotProduct, hd,
      show B j 0 = B 0 j from congrFun (congrArg (· 0) b9) j] at z; linarith
  let e0 : ℝ := if 0 < bl u u then 1 else -1
  have i7 : e0 ^ 2 = 1 := by dsimp [e0]; split_ifs <;> norm_num
  have hp : 0 < e0 * bl u u := by
   dsimp [e0]; split_ifs with h <;> [linarith; linarith [lt_of_le_of_ne (le_of_not_gt h) ha]]
  let u0 := (sqrt (e0 * bl u u))⁻¹ • u; have k9 : bl u0 u0 = e0 := by
   simp only [u0, bl, s1c_a5, s1c_a6, s1c_a7, s1c_e]
   rw [<- s1c_a, <- sq, inv_pow, sq_sqrt hp.le, mul_inv_rev, mul_right_comm,
    s1c_a3 ha, one_mul]; rcases s1c_2.1 i7 with h | h <;> simp [h]
  let r (i : Fin k) := (bl u u)⁻¹ * bl u (Pi.single (p.succAbove i) 1)
  let z (i) := Pi.single (p.succAbove i) 1 - r i • u; have a4 (i) : bl u (z i) = 0 := by
   simp only [z, r, bl, mulVec_sub, s1c_a5, dotProduct_sub, s1c_a6, s1c_e]
   rw [mul_right_comm, s1c_a3 ha, one_mul, sub_self]
  have n3 : IsUnit (Matrix.det fun i j => bl (z i) (z j)) := s1c_1.2 fun h0 => by
   obtain ⟨c, hc, n5⟩ := s1c_6.2 h0; let y := ∑ i, c i • z i
   have b3 : bl u y = 0 := by simp only [y, bl, s1c_Z, show ∀ i, bl u _ = 0 from a4, mul_zero,
    s1c_O]
   have g0 (i) : B.mulVec y (p.succAbove i) = 0 := by
    have h1 : bl (z i) y = 0 := by
     have : ∑ j, bl (z i) (z j) * c j = 0 := congrFun n5 i
     simpa only [y, bl, s1c_Z, mul_comm] using this
    simpa [z, bl, sub_dotProduct, s1c_a7, show bl u y = 0 from b3] using h1
   have k7 : B.mulVec y p = 0 := (mul_eq_zero.1 (by
    simpa only [bl, dotProduct, sum_univ_succAbove _ p, g0, mul_zero, s1c_O,
     add_zero] using b3)).resolve_left b4
   have c4 : y = 0 := by
    by_contra hn; exact d3.ne_zero (s1c_6.1 ⟨y, hn, funext (p.forall_iff_succAbove.2 ⟨k7, g0⟩)⟩)
   have ht : ∑ i, c i * r i = 0 := (mul_eq_zero.1 (by
    simpa [y, z, (p.succAbove_ne _).symm, <- s1c_a, <- sum_mul] using
     congrFun c4 p)).resolve_right b4
   exact hc (funext fun i => by
    simpa [y, z, mul_sub, <- s1c_a, <- sum_mul, ht, Pi.single_apply,
     Fin.succAbove_right_injective.eq_iff] using congrFun c4 (p.succAbove i))
  obtain ⟨e', R', m1, n7, n4⟩ := s1c_c9 k _ (Matrix.ext fun _ _ => bs _ _) n3
  obtain ⟨ho, hC⟩ := s1c_c8 B z n7 n4
  have h7 := ho u0 fun b => by simp [u0, bl, show bl u (z b) = 0 from a4 b]
  let ef : Fin (k + 1) -> ℝ := Fin.cases e0 e'; have i5 (i) : ef i ^ 2 = 1 := Fin.cases i7 m1 i
  obtain ⟨C, b1, o7⟩ := s1c_c7 (M := B) (D := diagonal ef) (by
   rw [det_diagonal, s1c_1]; exact s1c_N.2 fun i _ => (s1c_Y (i5 i)).1)
   (Fin.cases u0 fun i => ∑ a, R'⁻¹ a i • z a) (Fin.cases (Fin.cases k9 fun j => by
    dsimp only [cases_zero, cases_succ]; rw [h7, s1c_5 _ j.succ_ne_zero.symm])
    fun i => Fin.cases (by
     dsimp only [cases_zero, cases_succ]
     rw [s1c_b8 B, b9, h7, s1c_5 _ i.succ_ne_zero]) fun j => by
     dsimp only [cases_succ]; rw [hC i j]; by_cases h : i = j <;> simp [ef, h])
  exact ⟨ef, C, i5, b1, o7⟩
private lemma s1c_d0 : ∀ n, ∀ Ω : s1c_S n, Ωᵀ = -Ω -> IsUnit Ω.det → ∃ C : s1c_S n, IsUnit C.det ∧ Ω
    = Cᵀ * stdSympJ n * C
 | 0, _, _, _ => ⟨1, by simp, Matrix.ext fun i => i.elim0⟩
 | k + 1, Ω, c3, a6 => by
  let bl (x y) := dotProduct x (Ω.mulVec y)
  have ba (x y) : bl y x = -bl x y := (s1c_b8 Ω x y).trans (by simp [bl, c3, neg_mulVec])
  have bd (x) : bl x x = 0 := by linarith [ba x x]
  let p : Fin (2 * (k + 1)) := ⟨0, by omega⟩
  obtain ⟨q, l4, d5⟩ : ∃ q, q ≠ p ∧ Ω p q ≠ 0 := by
   by_contra h; push Not at h; exact a6.ne_zero (det_eq_zero_of_row_eq_zero p fun j =>
    if e : j = p then by subst e; simpa [bl, mulVec] using bd (Pi.single p 1) else h j e)
  let u : Fin (2 * (k + 1)) -> ℝ := Pi.single p 1; let v := (Ω p q)⁻¹ • Pi.single q (1 : ℝ)
  have d9 : bl u v = 1 := by simp [u, v, bl, mulVec, s1c_a3 d5]
  have g5 : bl v u = -1 := by rw [ba, d9]
  let T : Finset (Fin (2 * (k + 1))) := ({p, q} : Finset _)ᶜ; have n2 : Fintype.card T = 2 * k := by
   rw [Fintype.card_coe, card_compl, Fintype.card_fin, card_pair l4.symm]; omega
  let ec := Fintype.equivFinOfCardEq n2; let f (a) := (ec.symm a).1
  have hf (a) : f a ≠ p ∧ f a ≠ q := by simpa [T, f, not_or] using (ec.symm a).2
  let sp (a) : Fin (2 * (k + 1)) -> ℝ := Pi.single (f a) 1
  let z (a) := sp a - bl (sp a) v • u + bl (sp a) u • v
  have a4 (a) : bl u (z a) = 0 ∧ bl v (z a) = 0 := by
   have lp (w) : bl w (z a) = bl w (sp a) - bl (sp a) v * bl w u + bl (sp a) u * bl w v := by
    simp only [z, bl, mulVec_add, mulVec_sub, s1c_a5, dotProduct_add, dotProduct_sub, s1c_a6, s1c_e]
   exact ⟨by rw [lp, bd, d9, ba u]; ring, by rw [lp, bd, g5, ba v]; ring⟩
  have o2 : IsUnit (Matrix.det fun a b => bl (z a) (z b)) := s1c_1.2 fun h0 => by
   obtain ⟨c, hc, o4⟩ := s1c_6.2 h0; let y := ∑ a, c a • z a; have b3 : bl u y = 0 := by
    simp only [y, bl, s1c_Z, show ∀ a, bl u _ = 0 from fun a => (a4 a).1, mul_zero, s1c_O]
   have f9 : bl v y = 0 := by
    simp only [y, bl, s1c_Z, show ∀ a, bl v _ = 0 from fun a => (a4 a).2, mul_zero, s1c_O]
   have c4 : y = 0 := by
    by_contra hn; refine a6.ne_zero (s1c_6.1 ⟨y, hn, funext fun r => ?_⟩)
    by_cases hp : r = p; · subst hp; simpa [u, bl] using b3
    by_cases hq : r = q; · subst hq; simpa [v, bl, inv_ne_zero d5] using f9
    let a := ec ⟨r, by simp [T, hp, hq]⟩
    have h1 : bl (z a) y = 0 := by
     have : ∑ b, bl (z a) (z b) * c b = 0 := congrFun o4 a
     simpa only [y, bl, s1c_Z, mul_comm] using this
    simpa [z, sp, bl, add_dotProduct, sub_dotProduct, s1c_a7, show bl u y = 0 from b3,
     show bl v y = 0 from f9, show f a = r from congrArg Subtype.val (ec.symm_apply_apply _)]
     using h1
   have fi : Function.Injective f := fun _ _ h => ec.symm.injective (Subtype.ext h)
   exact hc (funext fun a => by
    simpa [y, z, sp, u, v, Pi.single_apply, (hf a).1, (hf a).2, fi.eq_iff] using congrFun c4 (f a))
  obtain ⟨C', o8, o3⟩ := s1c_d0 k _ (Matrix.ext fun _ _ => ba _ _) o2
  obtain ⟨ho, hC⟩ := s1c_c8 Ω z o8 o3
  have hu := ho u fun b => (a4 b).1; have hv := ho v fun b => (a4 b).2
  exact s1c_c7 (stdSympJ_props (k + 1)).2.2.2.2
   (fun i => if _ : i.1 = 0 then u else if _ : i.1 = 1 then v
     else ∑ b, C'⁻¹ b ⟨i.1 - 2, by omega⟩ • z b)
   fun i j => by
    have t {a : ℝ} (h1 : i.1 % 2 = 0 ∧ j.1 = i.1 + 1 -> a = 1)
        (h2 : i.1 % 2 = 1 ∧ i.1 = j.1 + 1 -> a = -1)
        (h3 : ¬(i.1 % 2 = 0 ∧ j.1 = i.1 + 1) -> ¬(i.1 % 2 = 1 ∧ i.1 = j.1 + 1) -> a = 0) :
        a = stdSympJ (k + 1) i j := by
     dsimp only [stdSympJ, of_apply]; split_ifs with g1 g2; exacts [h1 g1, h2 g2, h3 g1 g2]
    have k1 (x y) : dotProduct y (Ω.mulVec x) = 0 -> dotProduct x (Ω.mulVec y) = 0 := fun e =>
     by linarith [ba x y]
    by_cases i0 : i.1 = 0 <;> by_cases j0 : j.1 = 0 <;> simp only [i0, j0, ↓reduceDIte]
    · exact t (by omega) (by omega) fun _ _ => bd u
    · by_cases j1 : j.1 = 1 <;> simp only [j1, ↓reduceDIte]
      · exact t (fun _ => d9) (by omega) (by omega)
      · exact t (by omega) (by omega) fun _ _ => hu _
    · by_cases i1 : i.1 = 1 <;> simp only [i1, ↓reduceDIte]
      · exact t (by omega) (fun _ => g5) (by omega)
      · exact t (by omega) (by omega) fun _ _ => k1 _ _ (hu _)
    · by_cases i1 : i.1 = 1 <;> by_cases j1 : j.1 = 1 <;> simp only [i1, j1, ↓reduceDIte]
      · exact t (by omega) (by omega) fun _ _ => bd v
      · exact t (by omega) (by omega) fun _ _ => hv _
      · exact t (by omega) (by omega) fun _ _ => k1 _ _ (hv _)
      · rw [hC]; dsimp only [stdSympJ, of_apply]
        exact t (fun _ => if_pos (by omega))
         (fun _ => (if_neg (by omega)).trans (if_pos (by omega)))
         fun _ _ => (if_neg (by omega)).trans (if_neg (by omega))
private lemma s1c_e2 {n} (hn : 1 ≤ n) {B Ω : s1c_S n} (b9 : Bᵀ = B) (d3 : IsUnit B.det) (c3 : Ωᵀ =
    -Ω) (a6 : IsUnit Ω.det) : IsPolynomiallyIntegrable n (s1c_0 n B Ω) Matrix.det := by
 obtain ⟨o, R, J, d0, rfl⟩ := s1c_c9 (2 * n) B b9 d3; obtain ⟨C, b1, rfl⟩ := s1c_d0 n Ω c3 a6
 obtain ⟨f, l8, i3, ⟨a5, f7⟩, k2, k3, l9⟩ := s1c_c6 hn J
 let mL (P Q : s1c_S n) : s1c_S n →L[ℝ] s1c_S n :=
  { toFun := fun X => P * X * Q, map_add' := fun _ _ => by simp [mul_add, add_mul]
    map_smul' := fun _ _ => by simp, cont := by fun_prop }
 let Φ := mL R Cᵀ; let Ψ := mL R⁻¹ C⁻¹ᵀ; have a3 (Y) : Φ (Ψ Y) = Y := by
  simp [Φ, Ψ, mL, <- s1c_a, s1c_H R d0, s1c_a _ C⁻¹ᵀ, <- s1c_f, s1c_H C b1]
 have f6 (X) : Ψ (Φ X) = X := by
  simp [Φ, Ψ, mL, <- s1c_a, s1c_x R d0, s1c_a _ Cᵀ, <- s1c_f, s1c_x C b1]
 have h6 (X U V) : s1c_0 n (diagonal o) (stdSympJ n) (Φ X) (Φ U) (Φ V) =
     s1c_0 n (Rᵀ * diagonal o * R) (Cᵀ * stdSympJ n * C) X U V := by
  change (diagonal o * (R * U * Cᵀ) * stdSympJ n * (R * V * Cᵀ)ᵀ).trace =
   (Rᵀ * diagonal o * R * U * (Cᵀ * stdSympJ n * C) * Vᵀ).trace
  rw [show diagonal o * (R * U * Cᵀ) * stdSympJ n * (R * V * Cᵀ)ᵀ =
   diagonal o * R * U * (Cᵀ * stdSympJ n * C) * Vᵀ * Rᵀ by simp [s1c_a],
   s1c_V]; simp only [s1c_a]
 let sc (i) : ℝ := if i = a5 then (R.det * C.det)⁻¹ else 1; have a7 (i) : sc i ≠ 0 := by
  dsimp [sc]; split_ifs <;> [exact inv_ne_zero (mul_ne_zero d0.ne_zero b1.ne_zero);
   exact one_ne_zero]
 let g (i) (X : s1c_S n) := sc i * f i (Φ X)
 have e9 (i X) : fderiv ℝ (g i) X = sc i • (fderiv ℝ (f i) (Φ X)).comp Φ :=
  ((((i3 i).differentiable (by simp) (Φ X)).hasFDerivAt.comp X Φ.hasFDerivAt).const_mul _).fderiv
 refine ⟨g, fun i => ?_, fun i => contDiff_const.mul ((i3 i).comp Φ.contDiff), ⟨a5,
  funext fun X => by
   change sc a5 * f a5 (R * X * Cᵀ) = X.det; simp only [sc, ↓reduceIte, f7, det_mul, det_transpose]
   rw [mul_right_comm R.det, s1c_b4 (mul_ne_zero d0.ne_zero b1.ne_zero)]⟩,
  fun i j X U V hU hV => ?_, ?_⟩
 · obtain ⟨Pi, n8⟩ := l8 i
   let le (p : Fin (2 * n) × Fin (2 * n)) :=
    ∑ a, ∑ b, MvPolynomial.C (R p.1 a * C p.2 b) * MvPolynomial.X (a, b)
   refine ⟨MvPolynomial.C (sc i) * eval₂Hom MvPolynomial.C le Pi, fun X => ?_⟩
   have ev (P) : eval (fun p => Φ X p.1 p.2) P =
    eval (fun p => X p.1 p.2) (eval₂Hom MvPolynomial.C le P) := by
    induction P using MvPolynomial.induction_on with
    | C => simp
    | add _ _ a b => simp [a, b]
    | mul_X _ p a =>
     simp only [map_mul, eval₂Hom_X', eval_X, a, le, map_sum, eval_C]; congr 1
     change (R * X * Cᵀ) p.1 p.2 = _; simp only [mul_apply, transpose_apply, sum_mul]
     rw [sum_comm]; exact s1c_h rfl fun _ _ => s1c_h rfl fun _ _ => by ring
   simp [g, n8 (Φ X), ev Pi]
 · have hw {l Z} (hZ : ∀ W, s1c_0 n (Rᵀ * diagonal o * R) (Cᵀ * stdSympJ n * C)
       X Z W = fderiv ℝ (g l) X W) (W) :
       s1c_0 n (diagonal o) (stdSympJ n) (Φ X) ((sc l)⁻¹ • Φ Z) W = fderiv ℝ (f l) (Φ X) W := by
    rw [map_smul, LinearMap.smul_apply, s1c_e, <- a3 W, h6, hZ (Ψ W), e9]
    simp [a3, <- s1c_a, s1c_a3 (a7 l)]
   simpa [h6, a7 i, a7 j] using k2 i j (Φ X) ((sc i)⁻¹ • Φ U) ((sc j)⁻¹ • Φ V) (hw hU) (hw hV)
 · have st : {X | LinearIndependent ℝ (fun i => fderiv ℝ (g i) X)} =
       Φ ⁻¹' {Y | LinearIndependent ℝ (fun i => fderiv ℝ (f i) Y)} := Set.ext fun X => by
    change LinearIndependent ℝ _ ↔ LinearIndependent ℝ _; simp only [Fintype.linearIndependent_iff]
    refine ⟨fun h a ha i => (mul_eq_zero.1 (h (fun l => a l * (sc l)⁻¹) (ContinuousLinearMap.ext
      fun U => ?_) i)).resolve_right (inv_ne_zero (a7 i)), fun h a ha i => (mul_eq_zero.1
      (h (fun l => a l * sc l) (ContinuousLinearMap.ext fun W => ?_) i)).resolve_right (a7 i)⟩
    · simpa [e9, Finset.sum_apply, s1c_a, s1c_b4 (a7 _)] using congrArg (· (Φ U)) ha
    · simpa [e9, Finset.sum_apply, a3, s1c_a] using congrArg (· (Ψ W)) ha
   refine ⟨st ▸ k3.preimage Φ.continuous, st ▸ fun X => mem_closure_iff.2 fun U n1 m8 => ?_⟩
   obtain ⟨Y, m7, m6⟩ :=
    l9.inter_open_nonempty (Ψ ⁻¹' U) (n1.preimage Ψ.continuous) ⟨Φ X, by simpa [f6] using m8⟩
   exact ⟨Ψ Y, m7, by simpa [a3] using m6⟩
private lemma s1c_e3 (n : ℕ) (I : s1c_S n) (hX : IsUnit I.det) :
    let A : s1c_S n := I.det • ((Iᵀ * I)⁻¹ * stdSympJ n)
    let γ : ℝ -> s1c_S n := fun t => I * exp ((-t) • A)
    IsHamiltonianTrajectory n (canonicalSympForm n) Matrix.det γ ∧
      γ 0 = I ∧ (∀ t, (γ t).det = I.det) ∧ (∀ t, (γ t)ᵀ * γ t = Iᵀ * I) ∧
      ∀ t, γ t * stdSympJ n * (γ t)ᵀ = I * stdSympJ n * Iᵀ := by
 intro A γ; obtain ⟨j7, j8, _, _, o5⟩ := stdSympJ_props n; let G := Iᵀ * I
 have f4 : IsUnit G.det := by simp only [G, det_mul, det_transpose]; exact hX.mul hX
 have f5 : G⁻¹ᵀ = G⁻¹ := by
  suffices G⁻¹ = I⁻¹ * I⁻¹ᵀ by simp [this]
  exact inv_eq_right_inv (by simp [G, s1c_a, <- s1c_a I I⁻¹, s1c_H I hX, <- s1c_f, s1c_x I hX])
 have hd (t : ℝ) : HasDerivAt γ (γ t * -A) t := by
  have he : HasDerivAt (fun s : ℝ => exp ((-s) • A)) (exp ((-t) • A) * -A) t :=
   s1c_3.2 fun i => s1c_3.2 fun j => by
    have h1 : HasDerivAt (fun s : ℝ => exp (s • -A) i j) ((exp (t • -A) * -A) i j) t := by
     open scoped Matrix.Norms.Operator in
     let pr : s1c_S n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
     exact pr.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const (-A) t)
    simpa only [smul_neg, neg_smul] using h1
  exact s1c_3.2 fun i => s1c_3.2 fun j => by
   have h : HasDerivAt (fun s => γ s i j) _ t := (HasDerivAt.fun_sum (u := univ) fun l _ =>
    (s1c_3.1 (s1c_3.1 he l) j).const_mul (I i l)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => mul_apply)
   rwa [<- mul_apply, <- s1c_a] at h
 have i6 (M B : s1c_S n) (hM : IsUnit M.det) (hB : Bᵀ = -(M * B * M⁻¹)) (t : ℝ) :
     (exp ((-t) • B))ᵀ * M * exp ((-t) • B) = M := by
  rw [<- exp_transpose, s1c_J, hB, show (-t) • -(M * B * M⁻¹) = M * (t • B) * M⁻¹ by simp,
   exp_conj M _ ((isUnit_iff_isUnit_det M).2 hM), s1c_a _ M⁻¹ M, s1c_x M hM, mul_one, s1c_a M,
   <- exp_add_of_commute _ _ (((Commute.refl B).smul_left t).smul_right (-t)), <- add_smul,
   add_neg_cancel, zero_smul, exp_zero, mul_one]
 have e6 (t) : (γ t)ᵀ * γ t = G := by
  have p1 : Aᵀ = -(G * A * G⁻¹) := by
   dsimp only [A]; rw [show Iᵀ * I = G from rfl]; simp [j7, f5, <- s1c_a G, s1c_H G f4]
  simpa only [γ, G, s1c_f, s1c_a] using i6 G A f4 p1 t
 have e5 (t) : γ t * stdSympJ n * (γ t)ᵀ = I * stdSympJ n * Iᵀ := by
  have p2 : Aᵀᵀ = -(stdSympJ n * Aᵀ * (stdSympJ n)⁻¹) := by
   rw [s1c_U, (diag_sign_props (n := n) fun _ : Fin (2 * n) => one_pow 2).2.2.2.2]
   dsimp only [A]; rw [show Iᵀ * I = G from rfl]; simp [j7, f5, <- s1c_a (stdSympJ n), j8]
  have h := i6 (stdSympJ n) Aᵀ o5 p2 t; simp only [<- s1c_J, exp_transpose, s1c_U] at h
  simp only [γ, s1c_f]; rw [<- s1c_a _ _ Iᵀ, s1c_a I, s1c_a I, h]
 have h0 : γ 0 = I := by simp [γ]
 have e7 (t) : (γ t).det = I.det := by
  have g7 (s) : (γ s).det ^ 2 = I.det ^ 2 := by
   simpa [G, det_mul, det_transpose, sq] using congrArg Matrix.det (e6 s)
  have hc : Continuous (fun s => (γ s).det) :=
   continuous_id.matrix_det.comp (Differentiable.continuous fun s => (hd s).differentiableAt)
  by_contra e4
  obtain ⟨s, _, hs⟩ := intermediate_value_uIcc hc.continuousOn (a := 0) (b := t) (by
   rw [h0, (sq_eq_sq_iff_eq_or_eq_neg.1 (g7 t)).resolve_left e4, mem_uIcc]
   exact (le_total I.det 0).imp (fun h => ⟨h, neg_nonneg.2 h⟩) fun h => ⟨neg_nonpos.2 h, h⟩)
  exact hX.ne_zero (by simpa [hs] using (g7 s).symm)
 refine ⟨⟨fun t => (hd t).differentiableAt, fun t V => ?_⟩, h0, e7, e6, e5⟩
 have de : deriv γ t = γ t * -A := (hd t).deriv; rw [de, s1c_a2]
 change (1 * (γ t * -A) * stdSympJ n * Vᵀ).trace = ((adjugate (γ t))ᵀ * Vᵀ).trace; congr 2
 have hi : (γ t)⁻¹ = G⁻¹ * (γ t)ᵀ := inv_eq_left_inv
  (by simpa [<- s1c_a, s1c_x G f4] using congrArg (G⁻¹ * ·) (e6 t))
 rw [s1c_c1 ((e7 t).symm ▸ hX), e7 t, hi, s1c_J, s1c_f, s1c_U, f5, one_mul]
 dsimp only [A]; rw [show Iᵀ * I = G from rfl]; simp [s1c_a, j8]
end
private lemma m2_adj_entries (M : MatrixSpace 1) :
    Matrix.adjugate M 0 0 = M 1 1 ∧ Matrix.adjugate M 0 1 = -M 0 1 ∧
      Matrix.adjugate M 1 0 = -M 1 0 ∧ Matrix.adjugate M 1 1 = M 0 0 := by
 have h := Matrix.adjugate_fin_two M
 exact ⟨congrFun (congrArg (· 0) h) 0, congrFun (congrArg (· 0) h) 1,
  congrFun (congrArg (· 1) h) 0, congrFun (congrArg (· 1) h) 1⟩
private lemma m2_stdSympJ_entries :
    stdSympJ 1 0 0 = 0 ∧ stdSympJ 1 0 1 = 1 ∧ stdSympJ 1 1 0 = -1 ∧ stdSympJ 1 1 1 = 0 := by
 refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [stdSympJ]
section
open Real
open scoped Matrix
private lemma s1c_d1 {X : MatrixSpace 1}
    (h : X 0 0 ^ 2 + X 0 1 ^ 2 + X 1 0 ^ 2 + X 1 1 ^ 2 ≤ 0) : X = 0 := by
 ext i j; rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
  rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;>
  exact sq_eq_zero_iff.1
   (by nlinarith [sq_nonneg (X 0 0), sq_nonneg (X 0 1), sq_nonneg (X 1 0), sq_nonneg (X 1 1)])
private lemma s1c_d2 (X : MatrixSpace 1) (b : ℝ) (hb : b ^ 2 = 1) (c s : ℝ -> ℝ)
    (hc : ∀ t, HasDerivAt c (-b * s t) t) (hs : ∀ t, HasDerivAt s (c t) t) :
    let B : MatrixSpace 1 := Matrix.diagonal ![1, b]; let Z := B * X.adjugateᵀ * stdSympJ 1
    (Z 0 0 = X 1 0 ∧ Z 0 1 = X 1 1 ∧ Z 1 0 = -b * X 0 0 ∧ Z 1 1 = -b * X 0 1) ∧
    IsHamiltonianTrajectory 1 (factorizedTwoForm 1 B (stdSympJ 1)) Matrix.det
      (fun t => c t • X - s t • Z) := by
 intro B Z; have s2 (f : Fin (2 * 1) -> ℝ) : ∑ x, f x = f 0 + f 1 := Fin.sum_univ_two f
 obtain ⟨j0, j1, j2, j3⟩ := m2_stdSympJ_entries; obtain ⟨a0, a1, a2, a3⟩ := m2_adj_entries X
 have hB : B 0 0 = 1 ∧ B 0 1 = 0 ∧ B 1 0 = 0 ∧ B 1 1 = b := ⟨rfl, rfl, rfl, rfl⟩
 have hZ : Z 0 0 = X 1 0 ∧ Z 0 1 = X 1 1 ∧ Z 1 0 = -b * X 0 0 ∧ Z 1 1 = -b * X 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [Z, Matrix.mul_apply, s2, Matrix.transpose_apply,
   hB.1, hB.2.1, hB.2.2.1, hB.2.2.2, a0, a1, a2, a3, j0, j1, j2, j3]; ring)
 let γ (t) := c t • X - s t • Z
 have hd (t) : HasDerivAt γ ((-b * s t) • X - c t • Z) t :=
  ((hc t).smul_const X).sub ((hs t).smul_const Z)
 refine ⟨hZ, fun t => (hd t).differentiableAt, fun t V => ?_⟩
 have de : deriv γ t = (-b * s t) • X - c t • Z := (hd t).deriv; rw [de, hasFDerivAt_matrix_det]
 change (B * ((-b * s t) • X - c t • Z) * stdSympJ 1 * Vᵀ).trace = _
 congr 2; obtain ⟨g0, g1, g2, g3⟩ := m2_adj_entries (c t • X - s t • Z)
 ext i j; rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;>
  rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;>
  (simp only [Matrix.mul_apply, s2, Matrix.transpose_apply, hB.1, hB.2.1, hB.2.2.1,
   hB.2.2.2, g0, g1, g2, g3, j0, j1, j2, j3, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
   hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2]; rcases sq_eq_one_iff.1 hb with rfl | rfl <;> ring)
end

/--
**Theorem 1 (Howe dual-pair polynomial complete integrability of `det` in all even dimensions).**
For every `n ≥ 1`, the constant Howe dual-pair `(O(2n), Sp(2n, ℝ))` symplectic structure
`ω₁(U, V) = tr(U J_{2n} Vᵀ)` on `M_{2n}(ℝ)` is a globally exact constant-coefficient smooth
symplectic structure under which `Matrix.det : M_{2n}(ℝ) → ℝ` is both polynomially completely
integrable (via `2n²` explicit Gelfand-Tsetlin and Thimm-Mikityuk polynomials with open dense
regular locus) and smoothly Liouville completely integrable. -/
theorem howe_dualPair_polynomial_integrability (n : ℕ) (hn : 1 ≤ n) :
    IsSymplecticStructure n (canonicalSympForm n) ∧
      IsExactTwoForm n (canonicalSympForm n) ∧
      IsConstantTwoForm n (canonicalSympForm n) ∧
      IsPolynomiallyIntegrable n (canonicalSympForm n) Matrix.det ∧
      IsCompletelyIntegrable n (canonicalSympForm n) Matrix.det := by
 obtain ⟨hJs, _, _, _, hJu⟩ := stdSympJ_props n
 obtain ⟨hs, he, hc⟩ :=
  factorizedTwoForm_isSymplectic (B := (1 : MatrixSpace n)) Matrix.transpose_one (by simp) hJs hJu
 have hp : IsPolynomiallyIntegrable n (canonicalSympForm n) Matrix.det := by
  dsimp only [canonicalSympForm]; rw [<- Matrix.diagonal_one]; exact s1c_c6 hn fun _ => one_pow 2
 exact ⟨hs, he, hc, hp, let ⟨f, _, a, b, c, _, d⟩ := hp; ⟨f, a, b, c, d⟩⟩

/--
**Theorem 3 (All-signature factorized constant symplectic integrability).**
For every `n ≥ 1`, every symmetric invertible `B ∈ M_{2n}(ℝ)`, and every skew-symmetric invertible
`Ω ∈ M_{2n}(ℝ)`, the factorized constant `2`-form `ω_{B, Ω}(U, V) = tr(B U Ω Vᵀ)` is an exact
constant-coefficient smooth symplectic structure on `M_{2n}(ℝ)` under which `Matrix.det` is
polynomially (and smoothly) completely integrable. In particular, for `n = 1`, `B = diag(1, -1)`,
and `Ω = J₂`, `det(X)` commutes with the explicit indefinite quadratic polynomial
`X₀₀ X₁₀ + X₀₁ X₁₁` with open dense regular locus. -/
theorem factorized_constant_integrability (n : ℕ) (hn : 1 ≤ n)
    (B Ω : MatrixSpace n) (hBs : B.transpose = B) (hBu : IsUnit B.det)
    (hΩs : Ω.transpose = -Ω) (hΩu : IsUnit Ω.det) :
    IsSymplecticStructure n (factorizedTwoForm n B Ω) ∧
      IsExactTwoForm n (factorizedTwoForm n B Ω) ∧
      IsConstantTwoForm n (factorizedTwoForm n B Ω) ∧
      IsPolynomiallyIntegrable n (factorizedTwoForm n B Ω) Matrix.det ∧
      IsCompletelyIntegrable n (factorizedTwoForm n B Ω) Matrix.det := by
 obtain ⟨hs, he, hc⟩ := factorizedTwoForm_isSymplectic hBs hBu hΩs hΩu
 have hp := s1c_e2 hn hBs hBu hΩs hΩu
 exact ⟨hs, he, hc, hp, let ⟨f, _, a, b, c, _, d⟩ := hp; ⟨f, a, b, c, d⟩⟩

/--
**Theorem 2 (Exact closed-form Hamiltonian flow of `det`).**
For every `n ≥ 1` and every `X₀ ∈ GL_{2n}(ℝ)`, the closed-form curve
`γ(t) = X₀ * exp(-t · det(X₀) · (X₀ᵀ X₀)⁻¹ J_{2n})` is a global Hamiltonian trajectory of
`Matrix.det` for `canonicalSympForm n` with `γ(0) = X₀`, preserving `det(γ(t)) = det(X₀)`,
the right Gram matrix `γ(t)ᵀ γ(t) = X₀ᵀ X₀`, the squared Frobenius norm `tr(γ(t)ᵀ γ(t))`,
and the left symplectic Gram matrix `γ(t) J_{2n} γ(t)ᵀ = X₀ J_{2n} X₀ᵀ` for all `t ∈ ℝ`
(so every `GL_{2n}(ℝ)` trajectory is precompact). At `n = 1`, for every `X₀ ∈ M₂(ℝ)` (invertible
or singular), the canonical trajectory is the universal `2π`-periodic harmonic oscillation
`γ(t) = cos t • X₀ - sin t • ((adj X₀)ᵀ J₂)` (of exact minimal period `2π` whenever `X₀ ≠ 0`),
whereas under the indefinite factorized structure `ω_{diag(1, -1), J₂}` the trajectory is the
hyperbolic curve `γ(t) = cosh t • X₀ - sinh t • (diag(1, -1) (adj X₀)ᵀ J₂)`, which is unbounded
for every `X₀ ≠ 0`. -/
theorem howe_dualPair_exact_flow :
    (∀ (n : ℕ), 1 ≤ n → ∀ X₀ : MatrixSpace n, IsUnit X₀.det →
      let A : MatrixSpace n := X₀.det • ((X₀.transpose * X₀)⁻¹ * stdSympJ n)
      let γ : ℝ → MatrixSpace n := fun t => X₀ * NormedSpace.exp ((-t) • A)
      IsHamiltonianTrajectory n (canonicalSympForm n) Matrix.det γ ∧
        γ 0 = X₀ ∧
        (∀ t : ℝ, (γ t).det = X₀.det) ∧
        (∀ t : ℝ, (γ t).transpose * γ t = X₀.transpose * X₀) ∧
        (∀ t : ℝ, ((γ t).transpose * γ t).trace = (X₀.transpose * X₀).trace) ∧
        (∀ t : ℝ, γ t * stdSympJ n * (γ t).transpose =
          X₀ * stdSympJ n * X₀.transpose)) ∧
    (∀ X₀ : MatrixSpace 1,
      let γ : ℝ → MatrixSpace 1 :=
        fun t => Real.cos t • X₀ - Real.sin t • ((Matrix.adjugate X₀).transpose * stdSympJ 1)
      IsHamiltonianTrajectory 1 (canonicalSympForm 1) Matrix.det γ ∧
        γ 0 = X₀ ∧
        (∀ t : ℝ, γ (t + 2 * Real.pi) = γ t) ∧
        (X₀ ≠ 0 → ∀ T : ℝ, 0 < T → T < 2 * Real.pi → γ T ≠ X₀)) ∧
    (∀ X₀ : MatrixSpace 1,
      let B : MatrixSpace 1 := Matrix.diagonal ![1, -1]
      let γ : ℝ → MatrixSpace 1 :=
        fun t => Real.cosh t • X₀ - Real.sinh t • (B * (Matrix.adjugate X₀).transpose * stdSympJ 1)
      IsHamiltonianTrajectory 1 (factorizedTwoForm 1 B (stdSympJ 1)) Matrix.det γ ∧
        γ 0 = X₀ ∧
        (X₀ ≠ 0 → ∀ R : ℝ, ∃ t : ℝ, R < ((γ t).transpose * γ t).trace)) := by
 open Real in
 refine ⟨fun n _ X h => let ⟨a, b, c, d, e⟩ := s1c_e3 n X h;
  ⟨a, b, c, d, fun t => congrArg Matrix.trace (d t), e⟩, fun X₀ => ?_, fun X₀ => ?_⟩
 · intro γ; have h1 : Matrix.diagonal ![(1 : ℝ), 1] = (1 : MatrixSpace 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
   obtain ⟨hY, ht⟩ := s1c_d2 X₀ 1 (one_pow 2) cos sin
    (fun t => by simpa using hasDerivAt_cos t) hasDerivAt_sin
   simp only [h1, one_mul, neg_one_mul] at hY ht
   refine ⟨ht, by simp [γ], fun t => by simp [γ, cos_add_two_pi, sin_add_two_pi],
    fun hX T h0 h2 he => ?_⟩
   let a := cos T - 1; let b := sin T; have hp : 0 < a ^ 2 + b ^ 2 := by
    have := cos_two_mul (T / 2); rw [mul_div_cancel₀ T two_ne_zero] at this
    nlinarith [sin_sq_add_cos_sq (T / 2), sq_nonneg b,
     sq_pos_of_pos (sin_pos_of_pos_of_lt_pi (by linarith : 0 < T / 2) (by linarith))]
   have e (i j) : a * X₀ i j - b * ((Matrix.adjugate X₀).transpose * stdSympJ 1) i j = 0 := by
    have := congrFun (congrArg (· i) he) j
    simp only [γ, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this; linarith
   have e0 := e 0 0; have e1 := e 0 1; have e2 := e 1 0; have e3 := e 1 1
   rw [hY.1] at e0; rw [hY.2.1] at e1; rw [hY.2.2.1] at e2; rw [hY.2.2.2] at e3
   have hz : (a ^ 2 + b ^ 2) * (X₀ 0 0 ^ 2 + X₀ 0 1 ^ 2 + X₀ 1 0 ^ 2 + X₀ 1 1 ^ 2) = 0 := by
    linear_combination (a * X₀ 0 0 - b * X₀ 1 0) * e0 + (a * X₀ 1 0 + b * X₀ 0 0) * e2 +
     (a * X₀ 0 1 - b * X₀ 1 1) * e1 + (a * X₀ 1 1 + b * X₀ 0 1) * e3
   exact hX (s1c_d1 ((mul_eq_zero.1 hz).resolve_left hp.ne').le)
 · intro B γ; have dc (t) : HasDerivAt cosh (-(-1) * sinh t) t := by
    simpa [funext cosh_eq, sinh_eq, <- sub_eq_add_neg] using
     ((hasDerivAt_exp t).add ((hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))).div_const 2
   have ds (t) : HasDerivAt sinh (cosh t) t := by
    simpa [funext sinh_eq, cosh_eq] using
     ((hasDerivAt_exp t).sub ((hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))).div_const 2
   obtain ⟨hZ, ht⟩ := s1c_d2 X₀ (-1) (by norm_num) cosh sinh dc ds
   simp only [neg_neg, one_mul] at hZ; refine ⟨ht, by simp [γ], fun hX R => ?_⟩
   let N := X₀ 0 0 ^ 2 + X₀ 0 1 ^ 2 + X₀ 1 0 ^ 2 + X₀ 1 1 ^ 2
   have hN : 0 < N := lt_of_not_ge (hX ∘ s1c_d1); let K := X₀ 0 0 * X₀ 1 0 + X₀ 0 1 * X₀ 1 1
   have tr (t) : ((γ t).transpose * γ t).trace = cosh (2 * t) * N - 2 * sinh (2 * t) * K := by
    have s2 (f : Fin (2 * 1) → ℝ) : ∑ x, f x = f 0 + f 1 := Fin.sum_univ_two f
    rw [cosh_two_mul, sinh_two_mul]
    simp only [N, K, Matrix.trace, s2, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    simp only [γ, B, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hZ.1, hZ.2.1, hZ.2.2.1,
     hZ.2.2.2]; ring
   let s := max 1 ((|R| + N) / N); have ch : s < cosh (2 * s) := by
    rw [cosh_eq]; linarith [add_one_le_exp (2 * s), exp_pos (-(2 * s))]
   have sh : 0 ≤ sinh (2 * s) := by
    rw [sinh_eq]; linarith [exp_le_exp.2 (by linarith [le_max_left 1 ((|R| + N) / N)] :
     -(2 * s) ≤ 2 * s)]
   have : R < s * N := by
    linarith [(div_le_iff₀ hN).1 (le_max_right 1 ((|R| + N) / N)), le_abs_self R]
   refine ⟨if K ≤ 0 then s else -s, ?_⟩; split_ifs with hK
   · rw [tr]; nlinarith [mul_lt_mul_of_pos_right ch hN, mul_nonpos_of_nonneg_of_nonpos sh hK]
   · rw [tr, mul_neg, cosh_neg, sinh_neg]
     nlinarith [mul_lt_mul_of_pos_right ch hN, mul_nonneg sh (le_of_not_ge hK)]
private def s2_db (U V : MatrixSpace 1) : ℝ :=
  U 0 0 * V 1 1 + U 1 1 * V 0 0 - U 0 1 * V 1 0 - U 1 0 * V 0 1
private lemma s2_dbp :
    (∀ U V, s2_db U V = s2_db V U) ∧
      (∀ X V, fderiv ℝ (Matrix.det : MatrixSpace 1 → ℝ) X V = s2_db X V) ∧
      (∀ U, (∀ V, s2_db U V = 0) → U = 0) := by
  refine ⟨fun U V => by dsimp [s2_db]; ring, fun X V => ?_, fun U h => ?_⟩
  · rw [hasFDerivAt_matrix_det]
    obtain ⟨h00, h01, h10, h11⟩ := m2_adj_entries X
    have hs2 (f : Fin (2 * 1) → ℝ) : (∑ k, f k) = f 0 + f 1 := Fin.sum_univ_two f
    simp only [Matrix.trace, hs2, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      h00, h01, h10, h11, s2_db]; ring
  · have h00 : U 0 0 = 0 := by simpa [s2_db, Matrix.single_apply] using h (Matrix.single 1 1 1)
    have h11 : U 1 1 = 0 := by simpa [s2_db, Matrix.single_apply] using h (Matrix.single 0 0 1)
    have h01 : U 0 1 = 0 := by
      have := h (Matrix.single 1 0 1); simp [s2_db] at this; linarith
    have h10 : U 1 0 = 0 := by
      have := h (Matrix.single 0 1 1); simp [s2_db] at this; linarith
    ext i j; fin_cases i <;> fin_cases j <;> assumption
private noncomputable def s2_mb : Fin 4 → MatrixSpace 1
  | 0 => Matrix.single 0 0 1
  | 1 => Matrix.single 0 1 1
  | 2 => Matrix.single 1 0 1
  | 3 => Matrix.single 1 1 1
private noncomputable def s2_me : MatrixSpace 1 ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun X i :=
    match i with
    | 0 => X 0 0
    | 1 => X 0 1
    | 2 => X 1 0
    | 3 => X 1 1
  invFun v := ∑ i : Fin 4, v i • s2_mb i
  map_add' _ _ := funext fun i => by fin_cases i <;> rfl
  map_smul' _ _ := funext fun i => by fin_cases i <;> rfl
  left_inv X := Matrix.ext fun r c => by
    fin_cases r <;> fin_cases c <;>
      simp [Fin.sum_univ_four, s2_mb]
  right_inv v := funext fun i => by
    fin_cases i <;> simp [Fin.sum_univ_four, s2_mb]
private noncomputable def s2_cw (W : Matrix (Fin 4) (Fin 4) ℝ) : TwoForm 1 :=
  fun _ =>
    { toFun := fun U =>
        { toFun := fun V => ∑ i : Fin 4, ∑ j : Fin 4, s2_me U i * W i j * s2_me V j
          map_add' := fun V₁ V₂ => by
            simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c V => by
            simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring }
      map_add' := fun U₁ U₂ => LinearMap.ext fun V => by
        simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.add_apply]
      map_smul' := fun c U => LinearMap.ext fun V => by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.smul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring }
private lemma s2_pi {W : Matrix (Fin 4) (Fin 4) ℝ} (hW : W.transpose = -W) :
    let pf := W 0 1 * W 2 3 - W 0 2 * W 1 3 + W 0 3 * W 1 2
    let Wpf : Matrix (Fin 4) (Fin 4) ℝ :=
      !![0, -W 2 3, W 1 3, -W 1 2;
         W 2 3, 0, -W 0 3, W 0 2;
         -W 1 3, W 0 3, 0, -W 0 1;
         W 1 2, -W 0 2, W 0 1, 0]
    W * Wpf = pf • 1 ∧ W.det = pf ^ 2 := by
  have hentry (i j : Fin 4) : W j i = -W i j := by
    simpa using congrFun (congrArg (fun M => M i) hW) j
  have h00 : W 0 0 = 0 := by linarith [hentry 0 0]
  have h11 : W 1 1 = 0 := by linarith [hentry 1 1]
  have h22 : W 2 2 = 0 := by linarith [hentry 2 2]
  have h33 : W 3 3 = 0 := by linarith [hentry 3 3]
  have h10 := hentry 0 1; have h20 := hentry 0 2; have h30 := hentry 0 3
  have h21 := hentry 1 2; have h31 := hentry 1 3; have h32 := hentry 2 3
  intro pf Wpf
  have hmul : W * Wpf = pf • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Wpf, pf, Matrix.mul_apply, Fin.sum_univ_four, h00, h11, h22, h33,
        h10, h20, h30, h21, h31, h32] <;> ring
  refine ⟨hmul, ?_⟩
  have hdet : W.det = pf ^ 2 := by
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.det_fin_three, Matrix.submatrix_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (2 : Fin 3).succ = (3 : Fin 4) from rfl,
      show Fin.succAbove (0 : Fin 4) 0 = 1 from rfl, show Fin.succAbove (0 : Fin 4) 1 = 2 from rfl,
      show Fin.succAbove (0 : Fin 4) 2 = 3 from rfl, show Fin.succAbove (1 : Fin 4) 0 = 0 from rfl,
      show Fin.succAbove (1 : Fin 4) 1 = 2 from rfl, show Fin.succAbove (1 : Fin 4) 2 = 3 from rfl,
      show Fin.succAbove (2 : Fin 4) 0 = 0 from rfl, show Fin.succAbove (2 : Fin 4) 1 = 1 from rfl,
      show Fin.succAbove (2 : Fin 4) 2 = 3 from rfl, show Fin.succAbove (3 : Fin 4) 0 = 0 from rfl,
      show Fin.succAbove (3 : Fin 4) 1 = 1 from rfl, show Fin.succAbove (3 : Fin 4) 2 = 2 from rfl,
      h00, h11, h22, h33, h10, h20, h30, h21, h31, h32, pf]
    norm_num; ring
  exact hdet
private lemma s2_cp {a b c d e f pfi : ℝ}
    (hpf : pfi * (a * f - b * e + c * d) = 1) :
    let N : Matrix (Fin 4) (Fin 4) ℝ :=
      !![d, e, -f, 0;
         -b, -c, 0, -f;
         a, 0, c, e;
         0, a, -b, -d]
    let M : Matrix (Fin 4) (Fin 4) ℝ := pfi • N
    let τ : ℝ := (1 / 2 : ℝ) * (M ^ 2).trace
    M.det = pfi ^ 2 ∧
      M.charpoly = Polynomial.X ^ 4 - Polynomial.C τ * Polynomial.X ^ 2 +
        Polynomial.C (pfi ^ 2) := by
  intro N M τ
  have hτ : τ = pfi ^ 2 * (d ^ 2 + c ^ 2 - 2 * b * e - 2 * a * f) := by
    simp only [τ, M, smul_eq_mul, sq, N, Matrix.trace,
      Fin.sum_univ_four, Fin.isValue, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hNdet : N.det = (a * f - b * e + c * d) ^ 2 := by
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.det_fin_three, Matrix.submatrix_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = (3 : Fin 4) from rfl,
      show Fin.succAbove (0 : Fin 4) 0 = 1 from rfl, show Fin.succAbove (0 : Fin 4) 1 = 2 from rfl,
      show Fin.succAbove (0 : Fin 4) 2 = 3 from rfl, show Fin.succAbove (1 : Fin 4) 0 = 0 from rfl,
      show Fin.succAbove (1 : Fin 4) 1 = 2 from rfl, show Fin.succAbove (1 : Fin 4) 2 = 3 from rfl,
      show Fin.succAbove (2 : Fin 4) 0 = 0 from rfl, show Fin.succAbove (2 : Fin 4) 1 = 1 from rfl,
      show Fin.succAbove (2 : Fin 4) 2 = 3 from rfl, show Fin.succAbove (3 : Fin 4) 0 = 0 from rfl,
      show Fin.succAbove (3 : Fin 4) 1 = 1 from rfl, show Fin.succAbove (3 : Fin 4) 2 = 2 from rfl,
      N, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num; ring
  have hrel : pfi ^ 4 * (a * f - b * e + c * d) ^ 2 = pfi ^ 2 := by
    linear_combination (pfi ^ 2 + pfi ^ 3 * (a * f - b * e + c * d)) * hpf
  have hMdet : M.det = pfi ^ 2 := by
    simp only [M, Matrix.det_smul, Fintype.card_fin, hNdet]; exact hrel
  refine ⟨hMdet, ?_⟩
  let C : ℝ →+* Polynomial ℝ := Polynomial.C
  let cm : Matrix (Fin 4) (Fin 4) (Polynomial ℝ) :=
    !![Polynomial.X - C (pfi * d), C (-(pfi * e)), C (pfi * f), 0;
       C (pfi * b), Polynomial.X + C (pfi * c), 0, C (pfi * f);
       C (-(pfi * a)), 0, Polynomial.X - C (pfi * c), C (-(pfi * e));
       0, C (-(pfi * a)), C (pfi * b), Polynomial.X + C (pfi * d)]
  have hcm : Matrix.charmatrix M = cm := Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp [cm, C, M, N, Matrix.charmatrix, sub_eq_add_neg]
  change (Matrix.charmatrix M).det = _
  rw [hcm, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.isValue, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = (3 : Fin 4) from rfl,
    show Fin.succAbove (0 : Fin 4) 0 = 1 from rfl, show Fin.succAbove (0 : Fin 4) 1 = 2 from rfl,
    show Fin.succAbove (0 : Fin 4) 2 = 3 from rfl, show Fin.succAbove (1 : Fin 4) 0 = 0 from rfl,
    show Fin.succAbove (1 : Fin 4) 1 = 2 from rfl, show Fin.succAbove (1 : Fin 4) 2 = 3 from rfl,
    show Fin.succAbove (2 : Fin 4) 0 = 0 from rfl, show Fin.succAbove (2 : Fin 4) 1 = 1 from rfl,
    show Fin.succAbove (2 : Fin 4) 2 = 3 from rfl, show Fin.succAbove (3 : Fin 4) 0 = 0 from rfl,
    show Fin.succAbove (3 : Fin 4) 1 = 1 from rfl, show Fin.succAbove (3 : Fin 4) 2 = 2 from rfl,
    cm, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hτ]
  simp only [C, map_neg, map_mul, map_add, map_sub, map_pow, map_ofNat]
  have hrelC : C pfi ^ 4 * (C a * C f - C b * C e + C c * C d) ^ 2 = C pfi ^ 2 := by
    simpa only [C, map_mul, map_pow, map_sub, map_add] using congrArg C hrel
  norm_num; linear_combination hrelC
private lemma s2_qi {ω : TwoForm 1}
    (hsymp : IsSymplecticStructure 1 ω) (hconst : IsConstantTwoForm 1 ω)
    {L T : MatrixSpace 1 →ₗ[ℝ] MatrixSpace 1}
    (hL : IsLinearHamiltonianGen ω Matrix.det L)
    (hTsym : ∀ U V, s2_db (T U) V = s2_db U (T V))
    (hTL : T.comp L = L.comp T)
    (hnsc : ∀ c : ℝ, T ≠ c • LinearMap.id) :
    ∃ F : MatrixSpace 1 → ℝ,
      IsPolynomialFunction 1 F ∧
        ContDiff ℝ (⊤ : ℕ∞) F ∧
        (∀ (c : ℝ) (X : MatrixSpace 1), F (c • X) = c ^ 2 * F X) ∧
        PoissonCommute 1 ω Matrix.det F ∧
        IsOpen {X : MatrixSpace 1 |
          LinearIndependent ℝ ![fderiv ℝ Matrix.det X, fderiv ℝ F X]} ∧
        Dense {X : MatrixSpace 1 |
          LinearIndependent ℝ ![fderiv ℝ Matrix.det X, fderiv ℝ F X]} := by
  obtain ⟨hBsym, hBfd, hBnd⟩ := s2_dbp
  let F (X : MatrixSpace 1) : ℝ := (1 / 2 : ℝ) * s2_db X (T X)
  have hlin_poly (l : MatrixSpace 1 →ₗ[ℝ] ℝ) :
      ∃ P : MvPolynomial (Fin (2 * 1) × Fin (2 * 1)) ℝ,
        ∀ X : MatrixSpace 1, l X = MvPolynomial.eval (fun ij => X ij.1 ij.2) P :=
    ⟨∑ i : Fin (2 * 1), ∑ j : Fin (2 * 1),
        MvPolynomial.C (l (Matrix.single i j 1)) * MvPolynomial.X (i, j),
      fun X => by
        have hX : X = ∑ i : Fin (2 * 1), ∑ j : Fin (2 * 1), X i j • Matrix.single i j 1 :=
          Matrix.ext fun r c => by
            fin_cases r <;> fin_cases c <;>
              simp [Fin.sum_univ_two]
        conv_lhs => rw [hX]
        simp only [map_sum, map_smul, smul_eq_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C,
          MvPolynomial.eval_X, mul_comm]⟩
  have hT_entry (i j : Fin (2 * 1)) :
      ∃ P : MvPolynomial (Fin (2 * 1) × Fin (2 * 1)) ℝ,
        ∀ X : MatrixSpace 1, T X i j = MvPolynomial.eval (fun ij => X ij.1 ij.2) P :=
    hlin_poly
      { toFun := fun X => T X i j
        map_add' := fun X Y => by simp
        map_smul' := fun c X => by simp }
  choose PT hPT using hT_entry
  have hF_poly : IsPolynomialFunction 1 F :=
    ⟨MvPolynomial.C (1 / 2 : ℝ) *
        (MvPolynomial.X (0, 0) * PT 1 1 + MvPolynomial.X (1, 1) * PT 0 0 -
          MvPolynomial.X (0, 1) * PT 1 0 - MvPolynomial.X (1, 0) * PT 0 1),
      fun X => by simp [F, s2_db, map_mul, map_add, map_sub, hPT]⟩
  have hF_sm : ContDiff ℝ (⊤ : ℕ∞) F := by
    obtain ⟨P, hP⟩ := hF_poly
    have : F = fun X => MvPolynomial.eval (fun ij => X ij.1 ij.2) P := funext hP
    rw [this]; exact contDiff_mvPolynomial_eval P
  have hF_hom (c : ℝ) (X : MatrixSpace 1) : F (c • X) = c ^ 2 * F X := by
    simp only [F, map_smul, s2_db, Matrix.smul_apply, smul_eq_mul]; ring
  have hF_fd (X V : MatrixSpace 1) : fderiv ℝ F X V = s2_db (T X) V := by
    let B : MatrixSpace 1 →L[ℝ] MatrixSpace 1 →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun U => LinearMap.toContinuousLinearMap
            { toFun := fun W => s2_db U W
              map_add' := fun W₁ W₂ => by dsimp [s2_db]; ring
              map_smul' := fun c W => by dsimp [s2_db]; ring }
          map_add' := fun U₁ U₂ => ContinuousLinearMap.ext fun W => by
            change s2_db (U₁ + U₂) W = s2_db U₁ W + s2_db U₂ W; dsimp [s2_db]; ring
          map_smul' := fun c U => ContinuousLinearMap.ext fun W => by
            change s2_db (c • U) W = c * s2_db U W; dsimp [s2_db]; ring }
    let Tc : MatrixSpace 1 →L[ℝ] MatrixSpace 1 := T.toContinuousLinearMap
    have hd : HasFDerivAt F _ X := (((B.isBoundedBilinearMap.hasFDerivAt (X, T X)).comp X
      ((hasFDerivAt_id X).prodMk Tc.hasFDerivAt)).const_mul (1 / 2 : ℝ))
    have : fderiv ℝ F X V = (1 / 2 : ℝ) * (s2_db X (T V) + s2_db V (T X)) := by
      rw [hd.fderiv]
      simp only [
        IsBoundedBilinearMap.deriv]
      rfl
    rw [this, ← hTsym X V, hBsym (T X) V, hBsym V (T X)]; ring
  have hLskew (U V : MatrixSpace 1) : s2_db (L U) V = -s2_db U (L V) := by
    have h1 : ω 0 (L U) (L V) = s2_db U (L V) := by rw [hconst 0 U, hL, hBfd]
    have h2 : ω 0 (L V) (L U) = s2_db V (L U) := by rw [hconst 0 V, hL, hBfd]
    rw [hBsym (L U) V, ← h2, twoForm_skew hsymp.2.1 0 (L V) (L U), h1]
  have hpc : PoissonCommute 1 ω Matrix.det F := by
    intro X U V hU hV
    have hUe : U = L X := sub_eq_zero.mp (hsymp.2.2.1 X (U - L X) fun W => by
      simp [map_sub, LinearMap.sub_apply, hU W, hL X W])
    have hVe : V = L (T X) := sub_eq_zero.mp (hsymp.2.2.1 X (V - L (T X)) fun W => by
      rw [map_sub, LinearMap.sub_apply, hV W, hconst X (T X), hL (T X) W, hBfd, hF_fd, sub_self])
    rw [hUe, hVe, hL X (L (T X)), hBfd]
    have hcomm : L (T X) = T (L X) := (LinearMap.congr_fun hTL X).symm
    have hself : s2_db X (L (T X)) = -s2_db X (L (T X)) := by
      calc s2_db X (L (T X)) = -s2_db (L X) (T X) := by
            have := hLskew X (T X); linarith
        _ = -s2_db (T (L X)) X := by rw [hTsym]
        _ = -s2_db X (L (T X)) := by rw [← hcomm, hBsym]
    linarith
  have hex_indep : ∃ X₀ : MatrixSpace 1, LinearIndependent ℝ ![X₀, T X₀] := by
    by_contra hall; push Not at hall
    have hcol (X : MatrixSpace 1) (hX : X ≠ 0) : ∃ c : ℝ, T X = c • X := by
      obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp (hall X)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      have hg1 : g 1 ≠ 0 := fun h0 => by
        rw [h0, zero_smul, add_zero] at hg
        have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right hX
        fin_cases i <;> contradiction
      exact ⟨-(g 0 / g 1), by
        have := congrArg ((g 1)⁻¹ • ·) (eq_neg_of_add_eq_zero_right hg)
        simpa [smul_smul, inv_mul_cancel₀ hg1, div_eq_inv_mul] using this⟩
    obtain ⟨c₀, hc₀⟩ := hcol (s2_mb 0) (by
      intro h; simpa [s2_mb] using congrFun (congrArg (fun M => M 0) h) 0)
    have hbasis (i : Fin 4) : T (s2_mb i) = c₀ • s2_mb i := by
      by_cases hi : i = 0
      · subst hi; exact hc₀
      · have hne_i : s2_mb i ≠ 0 := fun h => by
          fin_cases i <;> first | contradiction |
            (have := congrArg (fun M => (M 0 1, M 1 0, M 1 1)) h; simp [s2_mb] at this)
        have hli : LinearIndependent ℝ ![s2_mb 0, s2_mb i] := by
          rw [Fintype.linearIndependent_iff]; intro a ha
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at ha
          have h0 : a 0 = 0 := by
            have := congrArg (fun M => s2_me M 0) ha
            fin_cases i <;> first | contradiction |
              (simpa [s2_me, s2_mb, Matrix.single_apply] using this)
          have h1 : a 1 = 0 := by
            have := congrArg (fun M => s2_me M i) ha
            fin_cases i <;> first | contradiction |
              (simpa [s2_me, s2_mb, Matrix.single_apply] using this)
          intro k; fin_cases k <;> assumption
        have hsum_ne : s2_mb 0 + s2_mb i ≠ 0 := fun h => by
          have := (Fintype.linearIndependent_iff.mp hli) ![1, 1]
            (by simpa [Fin.sum_univ_two] using h) 0
          norm_num at this
        obtain ⟨ci, hci⟩ := hcol (s2_mb i) hne_i
        obtain ⟨cs, hcs⟩ := hcol (s2_mb 0 + s2_mb i) hsum_ne
        rw [map_add, hc₀, hci, smul_add] at hcs
        have hrel : (c₀ - cs) • s2_mb 0 + (ci - cs) • s2_mb i = 0 := by
          ext r c; have := congrFun (congrArg (fun M => M r) hcs) c
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this ⊢
          linarith
        have hlin := (Fintype.linearIndependent_iff.mp hli) ![c₀ - cs, ci - cs]
          (by simpa [Fin.sum_univ_two] using hrel)
        have h00 := hlin 0; have h11 := hlin 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h11
        have : ci = c₀ := by linarith
        rwa [this] at hci
    refine hnsc c₀ (LinearMap.ext fun X => ?_)
    rw [← s2_me.left_inv X]
    simp [s2_me, map_sum, map_smul, hbasis]
  obtain ⟨X₀, hX₀⟩ := hex_indep
  have hex_minor : ∃ i j : Fin 4,
      s2_me X₀ i * s2_me (T X₀) j - s2_me X₀ j * s2_me (T X₀) i ≠ 0 := by
    by_contra hall; push Not at hall
    have hX₀_ne : X₀ ≠ 0 := fun h0 => by
      have := (Fintype.linearIndependent_iff.mp hX₀) ![1, 0] (by simp [Fin.sum_univ_two, h0]) 0
      norm_num at this
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 4, s2_me X₀ i₀ ≠ 0 := by
      by_contra hz; push Not at hz
      exact hX₀_ne (s2_me.injective (funext fun i => by simp [hz i]))
    have hdep : s2_me (T X₀) = (s2_me (T X₀) i₀ / s2_me X₀ i₀) • s2_me X₀ :=
      funext fun j => by
        have := hall i₀ j; simp only [Pi.smul_apply, smul_eq_mul]
        field_simp; linarith
    have hTeq : T X₀ = (s2_me (T X₀) i₀ / s2_me X₀ i₀) • X₀ :=
      s2_me.injective (by rw [map_smul, ← hdep])
    let c₀ := s2_me (T X₀) i₀ / s2_me X₀ i₀
    have hsum0 : (∑ k : Fin 2, ![-c₀, (1 : ℝ)] k • ![X₀, T X₀] k) = 0 := by
      rw [Fin.sum_univ_two]
      change (-c₀) • X₀ + (1 : ℝ) • T X₀ = 0
      rw [one_smul, hTeq, neg_smul, neg_add_cancel]
    have := (Fintype.linearIndependent_iff.mp hX₀) ![-c₀, 1] hsum0 1
    norm_num at this
  obtain ⟨i₀, j₀, hmin_ne⟩ := hex_minor
  let mfun (X : MatrixSpace 1) : ℝ :=
    s2_me X i₀ * s2_me (T X) j₀ - s2_me X j₀ * s2_me (T X) i₀
  have hm_poly : IsPolynomialFunction 1 mfun := by
    obtain ⟨P1, hP1⟩ := hlin_poly ((LinearMap.proj i₀).comp s2_me.toLinearMap)
    obtain ⟨P2, hP2⟩ := hlin_poly (((LinearMap.proj j₀).comp s2_me.toLinearMap).comp T)
    obtain ⟨P3, hP3⟩ := hlin_poly ((LinearMap.proj j₀).comp s2_me.toLinearMap)
    obtain ⟨P4, hP4⟩ := hlin_poly (((LinearMap.proj i₀).comp s2_me.toLinearMap).comp T)
    exact ⟨P1 * P2 - P3 * P4, fun X => by
      simp only [mfun, map_sub, map_mul, ← hP1, ← hP2, ← hP3, ← hP4]; rfl⟩
  have hdense_min := (isOpen_and_dense_of_poly_ne_zero hm_poly hmin_ne).2
  have hdet_sm : ContDiff ℝ (⊤ : ℕ∞) (Matrix.det : MatrixSpace 1 → ℝ) := by
    obtain ⟨P, hP⟩ : IsPolynomialFunction 1 (Matrix.det : MatrixSpace 1 → ℝ) :=
      isPoly_det_of_entries fun i j => ⟨MvPolynomial.X (i, j), fun _ => by simp⟩
    rw [show (Matrix.det : MatrixSpace 1 → ℝ) =
      fun X => MvPolynomial.eval (fun ij => X ij.1 ij.2) P from funext hP]
    exact contDiff_mvPolynomial_eval P
  have hopen : IsOpen {X : MatrixSpace 1 |
      LinearIndependent ℝ ![fderiv ℝ Matrix.det X, fderiv ℝ F X]} := by
    have ho := isOpen_linearIndependent_fderiv (f := ![Matrix.det, F]) fun k => by
      fin_cases k
      · exact hdet_sm.of_le (by simp)
      · exact hF_sm.of_le (by simp)
    have hfn (X : MatrixSpace 1) :
        (fun k : Fin 2 => fderiv ℝ (![Matrix.det, F] k) X) =
          ![fderiv ℝ Matrix.det X, fderiv ℝ F X] := funext fun k => by fin_cases k <;> rfl
    simpa only [hfn] using ho
  refine ⟨F, hF_poly, hF_sm, hF_hom, hpc, hopen, hdense_min.mono fun X hX => ?_⟩
  change LinearIndependent ℝ ![fderiv ℝ Matrix.det X, fderiv ℝ F X]
  rw [Fintype.linearIndependent_iff]; intro a ha
  have h0 : a 0 • X + a 1 • T X = 0 := hBnd _ fun V => by
    have h1 := congrArg (fun l => l V) ha
    rw [sum_apply, Fin.sum_univ_two] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_apply,
      zero_apply, smul_eq_mul, hBfd, hF_fd] at h1
    dsimp only [s2_db, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h1 ⊢; linarith
  have hi := congrArg (fun M => s2_me M i₀) h0
  have hj := congrArg (fun M => s2_me M j₀) h0
  simp only [map_add, map_smul, map_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] at hi hj
  have ha0 : a 0 = 0 := by
    have : a 0 * mfun X = 0 := by
      dsimp [mfun]; linear_combination s2_me (T X) j₀ * hi - s2_me (T X) i₀ * hj
    exact (mul_eq_zero.mp this).resolve_right hX
  have ha1 : a 1 = 0 := by
    have : a 1 * mfun X = 0 := by
      dsimp [mfun]; linear_combination s2_me X i₀ * hj - s2_me X j₀ * hi
    exact (mul_eq_zero.mp this).resolve_right hX
  intro k; fin_cases k <;> assumption
private lemma s2_m1 (ω : TwoForm 1) (hsymp : IsSymplecticStructure 1 ω)
    (hconst : IsConstantTwoForm 1 ω) :
    pfaffian2 ω ≠ 0 ∧
      (∃ L : MatrixSpace 1 →ₗ[ℝ] MatrixSpace 1,
        IsLinearHamiltonianGen ω Matrix.det L ∧
        (∀ L', IsLinearHamiltonianGen ω Matrix.det L' → L' = L) ∧
        LinearMap.det L = (pfaffian2 ω ^ 2)⁻¹ ∧
        L.charpoly = Polynomial.X ^ 4 -
          Polynomial.C ((1 / 2 : ℝ) * LinearMap.trace ℝ (MatrixSpace 1) (L ^ 2)) *
            Polynomial.X ^ 2 +
          Polynomial.C ((pfaffian2 ω ^ 2)⁻¹)) := by
  obtain ⟨_, hBfd, _⟩ := s2_dbp
  let W : Matrix (Fin 4) (Fin 4) ℝ := fun i j => ω 0 (s2_mb i) (s2_mb j)
  have hWskew : W.transpose = -W := Matrix.ext fun i j =>
    twoForm_skew hsymp.2.1 0 (s2_mb j) (s2_mb i)
  have hpf_eq : W 0 1 * W 2 3 - W 0 2 * W 1 3 + W 0 3 * W 1 2 = pfaffian2 ω := rfl
  obtain ⟨hWWpf, hWdet⟩ := s2_pi hWskew
  rw [hpf_eq] at hWWpf hWdet
  have hω_expand (X U V : MatrixSpace 1) :
      ω X U V = ∑ i : Fin 4, ∑ j : Fin 4, s2_me U i * W i j * s2_me V j := by
    rw [hconst X 0]
    have hU : U = ∑ i : Fin 4, s2_me U i • s2_mb i :=
      (s2_me.symm_apply_apply U).symm
    have hV : V = ∑ j : Fin 4, s2_me V j • s2_mb j :=
      (s2_me.symm_apply_apply V).symm
    calc ω 0 U V = ω 0 (∑ i : Fin 4, s2_me U i • s2_mb i)
            (∑ j : Fin 4, s2_me V j • s2_mb j) := by rw [← hU, ← hV]
      _ = ∑ i : Fin 4, ∑ j : Fin 4, s2_me U i * W i j * s2_me V j := by
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
          smul_eq_mul, Finset.mul_sum, W]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hpf_ne : pfaffian2 ω ≠ 0 := fun h0 => by
    have hd0 : W.det = 0 := by rw [hWdet, h0, zero_pow two_ne_zero]
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (Matrix.det_transpose W ▸ hd0)
    let U := s2_me.symm v
    have hU0 : U = 0 := hsymp.2.2.1 0 U fun V => by
      rw [hω_expand]
      have hUv : s2_me U = v := s2_me.apply_symm_apply v
      rw [hUv]
      calc (∑ i : Fin 4, ∑ j : Fin 4, v i * W i j * s2_me V j)
          = ∑ j : Fin 4, (W.transpose.mulVec v j) * s2_me V j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by simp [hv0]
    exact hv_ne (by simpa [U] using congrArg s2_me hU0)
  let N : Matrix (Fin 4) (Fin 4) ℝ :=
    !![W 1 2, W 1 3, -W 2 3, 0;
       -W 0 2, -W 0 3, 0, -W 2 3;
       W 0 1, 0, W 0 3, W 1 3;
       0, W 0 1, -W 0 2, -W 1 2]
  let M : Matrix (Fin 4) (Fin 4) ℝ := (pfaffian2 ω)⁻¹ • N
  let L : MatrixSpace 1 →ₗ[ℝ] MatrixSpace 1 :=
    s2_me.symm.toLinearMap.comp (M.mulVecLin.comp s2_me.toLinearMap)
  have hgen : IsLinearHamiltonianGen ω Matrix.det L := fun X V => by
    rw [hω_expand, hBfd]
    have hLU : s2_me (L X) = M.mulVec (s2_me X) := by simp [L]
    rw [hLU]
    have hentry (i j : Fin 4) : W j i = -W i j := by
      simpa using congrFun (congrArg (fun M => M i) hWskew) j
    have h00 : W 0 0 = 0 := by linarith [hentry 0 0]
    have h11 : W 1 1 = 0 := by linarith [hentry 1 1]
    have h22 : W 2 2 = 0 := by linarith [hentry 2 2]
    have h33 : W 3 3 = 0 := by linarith [hentry 3 3]
    have h10 := hentry 0 1; have h20 := hentry 0 2; have h30 := hentry 0 3
    have h21 := hentry 1 2; have h31 := hentry 1 3; have h32 := hentry 2 3
    have hpf_inv : (pfaffian2 ω)⁻¹ * (W 0 1 * W 2 3 - W 0 2 * W 1 3 + W 0 3 * W 1 2) = 1 :=
      inv_mul_cancel₀ hpf_ne
    simp only [M, N, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, h00, h11, h22, h33, h10, h20, h30, h21, h31, h32,
      s2_me, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, s2_db]
    linear_combination
      (X 0 0 * V 1 1 + X 1 1 * V 0 0 - X 0 1 * V 1 0 - X 1 0 * V 0 1) * hpf_inv
  have huniq (L' : MatrixSpace 1 →ₗ[ℝ] MatrixSpace 1)
      (hL' : IsLinearHamiltonianGen ω Matrix.det L') : L' = L :=
    LinearMap.ext fun X => sub_eq_zero.mp (hsymp.2.2.1 X (L' X - L X) fun V => by
      simp [map_sub, LinearMap.sub_apply, hL' X V, hgen X V])
  obtain ⟨hMdet, hMcp⟩ := s2_cp
    (show (pfaffian2 ω)⁻¹ * (W 0 1 * W 2 3 - W 0 2 * W 1 3 + W 0 3 * W 1 2) = 1 from
      inv_mul_cancel₀ hpf_ne)
  let b4 : Module.Basis (Fin 4) ℝ (MatrixSpace 1) :=
    (Pi.basisFun ℝ (Fin 4)).map s2_me.symm
  have htoM : LinearMap.toMatrix b4 b4 L = M := by
    ext i j
    simp [b4, L, LinearMap.toMatrix_apply]
  have htoM2 : LinearMap.toMatrix b4 b4 (L ^ 2) = M ^ 2 := by
    rw [sq, sq, Module.End.mul_eq_comp, LinearMap.toMatrix_comp b4 b4 b4, htoM]
  have hLdet : LinearMap.det L = (pfaffian2 ω ^ 2)⁻¹ := by
    rw [← LinearMap.det_toMatrix b4, htoM, hMdet, inv_pow]
  have hLtr2 : LinearMap.trace ℝ (MatrixSpace 1) (L ^ 2) = (M ^ 2).trace := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b4 (L ^ 2), htoM2]
  have hLcp : L.charpoly = Polynomial.X ^ 4 -
      Polynomial.C ((1 / 2 : ℝ) * LinearMap.trace ℝ (MatrixSpace 1) (L ^ 2)) *
        Polynomial.X ^ 2 + Polynomial.C ((pfaffian2 ω ^ 2)⁻¹) := by
    rw [← LinearMap.charpoly_toMatrix L b4, htoM, hLtr2, ← inv_pow]; exact hMcp
  exact ⟨hpf_ne, L, hgen, huniq, hLdet, hLcp⟩
private lemma s2_xt {L : MatrixSpace 1 →ₗ[ℝ] MatrixSpace 1} {q : ℝ} (hq_pos : 0 < q)
    (hLdet : LinearMap.det L = q) (hLskew : ∀ U V, s2_db (L U) V = -s2_db U (L V)) :
    ∃ T : MatrixSpace 1 →ₗ[ℝ] MatrixSpace 1,
      (∀ U V, s2_db (T U) V = s2_db U (T V)) ∧
        T.comp L = L.comp T ∧ (∀ c : ℝ, T ≠ c • LinearMap.id) := by
  obtain ⟨hBsym, _, hBnd⟩ := s2_dbp
  by_cases hsc : ∀ c : ℝ, L ^ 2 ≠ c • LinearMap.id
  · exact ⟨L ^ 2, fun U V => by
        change s2_db (L (L U)) V = s2_db U (L (L V))
        rw [hLskew, hLskew, neg_neg],
      by ext X; simp [sq], hsc⟩
  · push Not at hsc; obtain ⟨c, hc⟩ := hsc
    have hc_ne : c ≠ 0 := fun h0 => by
      rw [h0, zero_smul] at hc
      let b4 := (Pi.basisFun ℝ (Fin 4)).map s2_me.symm
      have hd : LinearMap.det (L ^ 2) = q ^ 2 := by
        rw [sq, Module.End.mul_eq_comp, LinearMap.det_comp, hLdet, sq]
      have hz : LinearMap.det (0 : Module.End ℝ (MatrixSpace 1)) = 0 := by
        rw [← LinearMap.det_toMatrix b4, map_zero, Matrix.det_zero]
      rw [hc, hz] at hd; linarith [sq_pos_of_pos hq_pos]
    let detL (u : MatrixSpace 1) : MatrixSpace 1 →ₗ[ℝ] ℝ :=
      { toFun := fun X => s2_db u X
        map_add' := fun X Y => by dsimp [s2_db]; ring
        map_smul' := fun r X => by dsimp [s2_db]; ring }
    rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
    · let a := Real.sqrt (-c)
      have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
      let JL : MatrixSpace 1 →ₗ[ℝ] MatrixSpace 1 := a⁻¹ • L
      have hJL2 (X : MatrixSpace 1) : JL (JL X) = -X := by
        have h1 := LinearMap.congr_fun hc X
        have ha2 : a⁻¹ * a⁻¹ = (-c)⁻¹ := by
          rw [← mul_inv, ← sq]; dsimp [a]; rw [Real.sq_sqrt (by linarith)]
        simp only [JL, LinearMap.smul_apply, map_smul, smul_smul, ha2]
        change (-c)⁻¹ • (L ^ 2) X = -X
        rw [h1, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, inv_neg, neg_mul,
          inv_mul_cancel₀ hc_ne, neg_one_smul]
      have hJL_skew (U V : MatrixSpace 1) : s2_db (JL U) V = -s2_db U (JL V) := by
        simp only [JL, LinearMap.smul_apply]
        have h1 : ∀ r W Z, s2_db (r • W) Z = r * s2_db W Z := fun _ _ _ => by
          dsimp [s2_db]; ring
        have h2 : ∀ r W Z, s2_db W (r • Z) = r * s2_db W Z := fun _ _ _ => by
          dsimp [s2_db]; ring
        rw [h1, h2, hLskew]; ring
      have hJL_iso (U V : MatrixSpace 1) : s2_db (JL U) (JL V) = s2_db U V := by
        rw [hJL_skew, hJL2]
        dsimp [s2_db]; ring
      let e₁ : MatrixSpace 1 := Matrix.single 0 0 1 + Matrix.single 1 1 1
      let e₂ : MatrixSpace 1 := JL e₁
      have he₁₁ : s2_db e₁ e₁ = 2 := by simp [e₁, s2_db]; norm_num
      have he₁₂ : s2_db e₁ e₂ = 0 := by
        have := hJL_skew e₁ e₁; rw [hBsym (JL e₁) e₁] at this; dsimp [e₂]; linarith
      let P : MatrixSpace 1 →ₗ[ℝ] MatrixSpace 1 :=
        ((1 / 2 : ℝ) • detL e₁).smulRight e₁ + ((1 / 2 : ℝ) • detL e₂).smulRight e₂
      let T : MatrixSpace 1 →ₗ[ℝ] MatrixSpace 1 := (2 : ℝ) • P - LinearMap.id
      have hPsym (U V : MatrixSpace 1) : s2_db (P U) V = s2_db U (P V) := by
        have hlin (r₁ r₂ : ℝ) (W : MatrixSpace 1) :
            s2_db (r₁ • e₁ + r₂ • e₂) W = r₁ * s2_db e₁ W + r₂ * s2_db e₂ W := by
          dsimp [s2_db]; ring
        change s2_db (((1 / 2 : ℝ) * detL e₁ U) • e₁ +
          ((1 / 2 : ℝ) * detL e₂ U) • e₂) V = _
        rw [hlin, hBsym U (P V)]
        change _ = s2_db (((1 / 2 : ℝ) * detL e₁ V) • e₁ +
          ((1 / 2 : ℝ) * detL e₂ V) • e₂) U
        rw [hlin]; dsimp only [detL, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hBsym e₁ U, hBsym e₂ U, hBsym e₁ V, hBsym e₂ V]; ring
      have hPcomm (X : MatrixSpace 1) : P (JL X) = JL (P X) := by
        have h1 : s2_db e₁ (JL X) = -s2_db e₂ X := by
          dsimp [e₂]; have := hJL_skew e₁ X; linarith
        have h2 : s2_db e₂ (JL X) = s2_db e₁ X := hJL_iso e₁ X
        have hJe₂ : JL e₂ = -e₁ := hJL2 e₁
        simp only [P, detL, LinearMap.add_apply, LinearMap.smulRight_apply,
          LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul,
          map_add, map_smul, h1, h2, hJe₂, show JL e₁ = e₂ from rfl, smul_neg]
        ext i j; simp; ring
      refine ⟨T, fun U V => ?_, LinearMap.ext fun X => ?_, fun s hs => ?_⟩
      · have h1 := hPsym U V
        simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
        have hd (W Z : MatrixSpace 1) :
            s2_db ((2 : ℝ) • W - Z) V = 2 * s2_db W V - s2_db Z V ∧
            s2_db U ((2 : ℝ) • W - Z) = 2 * s2_db U W - s2_db U Z :=
          ⟨by dsimp [s2_db]; ring, by dsimp [s2_db]; ring⟩
        rw [(hd (P U) U).1, (hd (P V) V).2, h1]
      · have hLJ : L = a • JL := by simp [JL, smul_smul, mul_inv_cancel₀ ha.ne']
        rw [hLJ]; simp [T, hPcomm, smul_sub]
      · have hTe₁ : T e₁ = e₁ := by
          have hPe₁ : P e₁ = e₁ := by
            simp [P, detL, he₁₁, hBsym e₂ e₁, he₁₂]
          simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hPe₁]
          ext i j; simp; ring
        have hs1 : s = 1 := by
          have := congrFun (congrArg (fun M => M 0)
            (hTe₁.symm.trans (LinearMap.congr_fun hs e₁))) 0
          simpa [e₁] using this.symm
        let pair : MatrixSpace 1 →ₗ[ℝ] (Fin 2 → ℝ) :=
          { toFun := fun X k => if k = 0 then detL e₁ X else detL e₂ X
            map_add' := fun X Y => funext fun k => by by_cases h : k = 0 <;> simp [h]
            map_smul' := fun r X => funext fun k => by by_cases h : k = 0 <;> simp [h] }
        have hdim := LinearMap.finrank_range_add_finrank_ker pair
        have hr_le : Module.finrank ℝ (LinearMap.range pair) ≤ 2 :=
          (Submodule.finrank_le _).trans (by simp)
        have htot : Module.finrank ℝ (MatrixSpace 1) = 4 := by
          simpa using Module.finrank_matrix ℝ ℝ (Fin (2 * 1)) (Fin (2 * 1))
        have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker pair) := by omega
        obtain ⟨z, hz_mem, hz_ne⟩ : ∃ z ∈ LinearMap.ker pair, z ≠ 0 := by
          obtain ⟨⟨z, hz⟩, hne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
          exact ⟨z, hz, fun h0 => hne (Subtype.ext h0)⟩
        have hz1 : detL e₁ z = 0 := by simpa [pair] using congrFun hz_mem 0
        have hz2 : detL e₂ z = 0 := by simpa [pair] using congrFun hz_mem 1
        have hTz : T z = -z := by simp [T, P, hz1, hz2]
        have hTz' : T z = z := by rw [hs, hs1]; simp
        exact hz_ne (Matrix.ext fun i j => by
          have h := congrFun (congrArg (fun M => M i) (hTz.symm.trans hTz')) j
          simp only [Matrix.neg_apply, Matrix.zero_apply] at h ⊢; linarith)
    · let a := Real.sqrt c
      have ha : 0 < a := Real.sqrt_pos.mpr hc_pos
      let KL : MatrixSpace 1 →ₗ[ℝ] MatrixSpace 1 := a⁻¹ • L
      have hKL2 (X : MatrixSpace 1) : KL (KL X) = X := by
        have h1 := LinearMap.congr_fun hc X
        have ha2 : a⁻¹ * a⁻¹ = c⁻¹ := by
          rw [← mul_inv, ← sq]; dsimp [a]; rw [Real.sq_sqrt hc_pos.le]
        simp only [KL, LinearMap.smul_apply, map_smul, smul_smul, ha2]
        change c⁻¹ • (L ^ 2) X = X
        rw [h1, LinearMap.smul_apply, LinearMap.id_apply, smul_smul,
          inv_mul_cancel₀ hc_ne, one_smul]
      have hKL_skew (U V : MatrixSpace 1) : s2_db (KL U) V = -s2_db U (KL V) := by
        simp only [KL, LinearMap.smul_apply]
        have h1 : ∀ r W Z, s2_db (r • W) Z = r * s2_db W Z := fun _ _ _ => by
          dsimp [s2_db]; ring
        have h2 : ∀ r W Z, s2_db W (r • Z) = r * s2_db W Z := fun _ _ _ => by
          dsimp [s2_db]; ring
        rw [h1, h2, hLskew]; ring
      have hex_v : ∃ v₁ : MatrixSpace 1, v₁ ≠ 0 ∧ KL v₁ = v₁ := by
        let e₁ : MatrixSpace 1 := Matrix.single 0 0 1 + Matrix.single 1 1 1
        refine ⟨e₁ + KL e₁, fun h0 => ?_, by rw [map_add, hKL2, add_comm]⟩
        have hKe : KL e₁ = -e₁ := eq_neg_of_add_eq_zero_right h0
        have h1 := hKL_skew e₁ e₁
        rw [hKe, hBsym e₁ (-e₁)] at h1
        have he₁₁ : s2_db e₁ e₁ = 2 := by simp [e₁, s2_db]; norm_num
        have hneg : s2_db (-e₁) e₁ = -s2_db e₁ e₁ := by dsimp [s2_db]; ring
        linarith
      obtain ⟨v₁, hv₁_ne, hv₁⟩ := hex_v
      have hex_u : ∃ u : MatrixSpace 1, s2_db v₁ u ≠ 0 := by
        by_contra hall; push Not at hall; exact hv₁_ne (hBnd v₁ hall)
      obtain ⟨u, hu_ne⟩ := hex_u
      let w₁ : MatrixSpace 1 := ((2 * s2_db v₁ u)⁻¹) • (u - KL u)
      have hKw₁ : KL w₁ = -w₁ := by
        simp only [w₁, map_smul, map_sub, hKL2, ← smul_neg, neg_sub]
      have hvw₁ : s2_db v₁ w₁ = 1 := by
        have h1 : s2_db v₁ (KL u) = -s2_db v₁ u := by
          have := hKL_skew v₁ u; rw [hv₁] at this; linarith
        have h2 : s2_db v₁ w₁ =
            (2 * s2_db v₁ u)⁻¹ * (s2_db v₁ u - s2_db v₁ (KL u)) := by
          dsimp [w₁, s2_db]; ring
        rw [h2, h1, sub_neg_eq_add, ← two_mul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hu_ne)]
      let P : MatrixSpace 1 →ₗ[ℝ] MatrixSpace 1 :=
        (detL w₁).smulRight v₁ + (detL v₁).smulRight w₁
      let T : MatrixSpace 1 →ₗ[ℝ] MatrixSpace 1 := (2 : ℝ) • P - LinearMap.id
      have hPsym (U V : MatrixSpace 1) : s2_db (P U) V = s2_db U (P V) := by
        have hlin (r₁ r₂ : ℝ) (W : MatrixSpace 1) :
            s2_db (r₁ • v₁ + r₂ • w₁) W = r₁ * s2_db v₁ W + r₂ * s2_db w₁ W := by
          dsimp [s2_db]; ring
        change s2_db (s2_db w₁ U • v₁ + s2_db v₁ U • w₁) V = _
        rw [hlin, hBsym U (P V)]
        change _ = s2_db (s2_db w₁ V • v₁ + s2_db v₁ V • w₁) U
        rw [hlin, hBsym v₁ U, hBsym w₁ U, hBsym v₁ V, hBsym w₁ V]; ring
      have hPcomm (X : MatrixSpace 1) : P (KL X) = KL (P X) := by
        have h1 : s2_db w₁ (KL X) = s2_db w₁ X := by
          have := hKL_skew w₁ X; rw [hKw₁] at this
          have hn : s2_db (-w₁) X = -s2_db w₁ X := by dsimp [s2_db]; ring
          linarith
        have h2 : s2_db v₁ (KL X) = -s2_db v₁ X := by
          have := hKL_skew v₁ X; rw [hv₁] at this; linarith
        simp only [P, detL, LinearMap.add_apply, LinearMap.smulRight_apply,
          LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, h1, h2, hv₁, hKw₁,
          neg_smul, smul_neg]
      refine ⟨T, fun U V => ?_, LinearMap.ext fun X => ?_, fun s hs => ?_⟩
      · have h1 := hPsym U V
        simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
        have hd (W Z : MatrixSpace 1) :
            s2_db ((2 : ℝ) • W - Z) V = 2 * s2_db W V - s2_db Z V ∧
            s2_db U ((2 : ℝ) • W - Z) = 2 * s2_db U W - s2_db U Z :=
          ⟨by dsimp [s2_db]; ring, by dsimp [s2_db]; ring⟩
        rw [(hd (P U) U).1, (hd (P V) V).2, h1]
      · have hLK : L = a • KL := by simp [KL, smul_smul, mul_inv_cancel₀ ha.ne']
        rw [hLK]; simp [T, hPcomm, smul_sub]
      · have hvv0 : s2_db v₁ v₁ = 0 := by
          have := hKL_skew v₁ v₁; rw [hv₁] at this; linarith
        have hPv₁ : P v₁ = v₁ := by simp [P, detL, hvv0, hBsym w₁ v₁, hvw₁]
        have hTv₁ : T v₁ = v₁ := by
          simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hPv₁]
          ext i j; simp; ring
        have hs1 : s = 1 := by
          have h := hTv₁.symm.trans (LinearMap.congr_fun hs v₁)
          have : (s - 1) • v₁ = 0 := by
            ext i j; have := congrFun (congrArg (fun M => M i) h) j
            simp only [LinearMap.smul_apply, LinearMap.id_apply, Matrix.smul_apply,
              smul_eq_mul, Matrix.zero_apply] at this ⊢
            linarith
          exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hv₁_ne)
        let pair : MatrixSpace 1 →ₗ[ℝ] (Fin 2 → ℝ) :=
          { toFun := fun X k => if k = 0 then detL v₁ X else detL w₁ X
            map_add' := fun X Y => funext fun k => by by_cases h : k = 0 <;> simp [h]
            map_smul' := fun r X => funext fun k => by by_cases h : k = 0 <;> simp [h] }
        have hdim := LinearMap.finrank_range_add_finrank_ker pair
        have hr_le : Module.finrank ℝ (LinearMap.range pair) ≤ 2 :=
          (Submodule.finrank_le _).trans (by simp)
        have htot : Module.finrank ℝ (MatrixSpace 1) = 4 := by
          simpa using Module.finrank_matrix ℝ ℝ (Fin (2 * 1)) (Fin (2 * 1))
        obtain ⟨⟨z, hz_mem⟩, hne⟩ :=
          Module.finrank_pos_iff_exists_ne_zero.mp
            (by omega : 0 < Module.finrank ℝ (LinearMap.ker pair))
        have hz_ne : z ≠ 0 := fun h0 => hne (Subtype.ext h0)
        have hz1 : detL v₁ z = 0 := by simpa [pair] using congrFun hz_mem 0
        have hz2 : detL w₁ z = 0 := by simpa [pair] using congrFun hz_mem 1
        have hTz : T z = -z := by simp [T, P, hz1, hz2]
        have hTz' : T z = z := by rw [hs, hs1]; simp
        exact hz_ne (Matrix.ext fun i j => by
          have h := congrFun (congrArg (fun M => M i) (hTz.symm.trans hTz')) j
          simp only [Matrix.neg_apply, Matrix.zero_apply] at h ⊢; linarith)
private lemma s2_mc (W M : Matrix (Fin 4) (Fin 4) ℝ) (hW : W.transpose = -W)
    (pf τ : ℝ) (hpf0 : W 0 1 * W 2 3 - W 0 2 * W 1 3 + W 0 3 * W 1 2 = pf) (hpf : pf ≠ 0)
    (hgenM : ∀ Y V : MatrixSpace 1,
      (∑ i : Fin 4, ∑ j : Fin 4, (M.mulVec (s2_me Y)) i * W i j * s2_me V j) = s2_db Y V)
    (htrM : (M ^ 2).trace = 2 * τ) :
    IsSymplecticStructure 1 (s2_cw W) ∧ IsConstantTwoForm 1 (s2_cw W) ∧
      ∃ L : MatrixSpace 1 →ₗ[ℝ] MatrixSpace 1,
        IsLinearHamiltonianGen (s2_cw W) Matrix.det L ∧
          L.charpoly = Polynomial.X ^ 4 - Polynomial.C τ * Polynomial.X ^ 2 +
            Polynomial.C ((pf ^ 2)⁻¹) := by
  obtain ⟨_, hBfd, _⟩ := s2_dbp
  have hmk_symp (W : Matrix (Fin 4) (Fin 4) ℝ) (hW : W.transpose = -W)
      (hpf : W 0 1 * W 2 3 - W 0 2 * W 1 3 + W 0 3 * W 1 2 ≠ 0) :
      IsSymplecticStructure 1 (s2_cw W) ∧
        IsConstantTwoForm 1 (s2_cw W) := by
    have halt (U : MatrixSpace 1) : s2_cw W 0 U U = 0 := by
      change (∑ i : Fin 4, ∑ j : Fin 4, s2_me U i * W i j * s2_me U j) = 0
      have hself : (∑ i : Fin 4, ∑ j : Fin 4, s2_me U i * W i j * s2_me U j) =
          -(∑ i : Fin 4, ∑ j : Fin 4, s2_me U i * W i j * s2_me U j) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => by
            have hij : W j i = -W i j := by simpa using congrFun (congrArg (fun M => M i) hW) j
            rw [hij]; ring
      linarith
    have hnd (U : MatrixSpace 1) (h : ∀ V, s2_cw W 0 U V = 0) : U = 0 := by
      obtain ⟨hWWpf, _⟩ := s2_pi hW
      have hvec : W.transpose.mulVec (s2_me U) = 0 := funext fun j => by
        have := h (s2_mb j)
        have hbj (k : Fin 4) : s2_me (s2_mb j) k = if k = j then 1 else 0 := by
          fin_cases j <;> fin_cases k <;> simp [s2_me, s2_mb]
        change (∑ i : Fin 4, ∑ k : Fin 4,
          s2_me U i * W i k * s2_me (s2_mb j) k) = 0 at this
        simp only [hbj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte] at this
        simpa [Matrix.mulVec, dotProduct, mul_comm] using this
      rw [hW] at hvec
      have h1 : (W.mulVec (s2_me U)) = 0 := by
        ext j; have := congrFun hvec j; simp [Matrix.mulVec, dotProduct] at this ⊢; linarith
      have h2 := congrArg (fun v => W.transpose.mulVec v) h1
      let _ := h2
      have hWu : IsUnit W.det := by
        rw [(s2_pi hW).2]; exact isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hpf)
      have h3 : s2_me U = 0 := by
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul W hWu] using
          congrArg W⁻¹.mulVec h1
      exact s2_me.injective (by simpa using h3)
    obtain ⟨hs, _, hc⟩ := constant_isExact_and_closed (s2_cw W 0) halt hnd
    exact ⟨hs, hc⟩
  have hs := hmk_symp W hW (by rw [hpf0]; exact hpf)
  obtain ⟨_, L, hL, hLu, _, hcp⟩ := s2_m1 _ hs.1 hs.2
  have heq : L = s2_me.symm.toLinearMap.comp (M.mulVecLin.comp s2_me.toLinearMap) :=
    (hLu _ fun Y V => by
      rw [hBfd]
      change ∑ i, ∑ j, s2_me (s2_me.symm (M.mulVec (s2_me Y))) i *
        W i j * s2_me V j = s2_db Y V
      simpa only [LinearEquiv.apply_symm_apply] using hgenM Y V).symm
  let b4 : Module.Basis (Fin 4) ℝ (MatrixSpace 1) :=
    (Pi.basisFun ℝ (Fin 4)).map s2_me.symm
  have htoM : LinearMap.toMatrix b4 b4 L = M := Matrix.ext fun i j => by
    simp [b4, heq, LinearMap.toMatrix_apply]
  have htr : LinearMap.trace ℝ (MatrixSpace 1) (L ^ 2) = 2 * τ := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b4 (L ^ 2), sq, Module.End.mul_eq_comp,
      LinearMap.toMatrix_comp b4 b4 b4, htoM, ← sq, htrM]
  have heval (i j : Fin 4) : s2_cw W 0 (s2_mb i) (s2_mb j) = W i j := by
    have hb (a k : Fin 4) : s2_me (s2_mb a) k = if k = a then 1 else 0 := by
      have hba : s2_mb a = s2_me.symm (Pi.single a 1) := by
        change s2_mb a = ∑ r : Fin 4, (Pi.single a (1 : ℝ) : Fin 4 → ℝ) r • s2_mb r
        simp [Pi.single_apply]
      rw [hba, LinearEquiv.apply_symm_apply, Pi.single_apply]
    change (∑ r : Fin 4, ∑ c : Fin 4,
      s2_me (s2_mb i) r * W r c * s2_me (s2_mb j) c) = W i j
    simp [hb]
  have hpfe : pfaffian2 (s2_cw W) = pf := by
    change s2_cw W 0 (s2_mb 0) (s2_mb 1) *
        s2_cw W 0 (s2_mb 2) (s2_mb 3) -
        s2_cw W 0 (s2_mb 0) (s2_mb 2) *
        s2_cw W 0 (s2_mb 1) (s2_mb 3) +
        s2_cw W 0 (s2_mb 0) (s2_mb 3) *
        s2_cw W 0 (s2_mb 1) (s2_mb 2) = pf
    simp only [heval]; exact hpf0
  refine ⟨hs.1, hs.2, L, hL, ?_⟩
  rw [hcp, htr, hpfe, show (1 / 2 : ℝ) * (2 * τ) = τ by ring]
private lemma s2_w3 : ∃ ω_ee ω_hh ω_ff : TwoForm 1,
    (IsSymplecticStructure 1 ω_ee ∧ IsConstantTwoForm 1 ω_ee ∧
      ∃ L, IsLinearHamiltonianGen ω_ee Matrix.det L ∧ IsEllipticElliptic L) ∧
    (IsSymplecticStructure 1 ω_hh ∧ IsConstantTwoForm 1 ω_hh ∧
      ∃ L, IsLinearHamiltonianGen ω_hh Matrix.det L ∧ IsHyperbolicHyperbolic L) ∧
    (IsSymplecticStructure 1 ω_ff ∧ IsConstantTwoForm 1 ω_ff ∧
      ∃ L, IsLinearHamiltonianGen ω_ff Matrix.det L ∧ IsFocusFocus L) := by
  let W_ee : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]
  let W_hh : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]
  let W_ff : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, 1, 0, 1; -1, 0, 1, 0; 0, -1, 0, 1; -1, 0, -1, 0]
  obtain ⟨see, cee, Lee, hLee, hcpee⟩ := s2_mc W_ee
    !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0]
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [W_ee]) 1 (-2)
    (by simp [W_ee]) one_ne_zero
    (fun Y V => by
      simp only [W_ee, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        s2_me, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, s2_db]; ring)
    (by simp only [sq, Matrix.trace, Fin.sum_univ_four, Fin.isValue, Matrix.diag_apply,
          Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; norm_num)
  obtain ⟨shh, chh, Lhh, hLhh, hcphh⟩ := s2_mc W_hh
    !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1]
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [W_hh]) 1 2
    (by simp [W_hh]) one_ne_zero
    (fun Y V => by
      simp only [W_hh, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        s2_me, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, s2_db]; ring)
    (by simp only [sq, Matrix.trace, Fin.sum_univ_four, Fin.isValue, Matrix.diag_apply,
          Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; norm_num)
  obtain ⟨sff, cff, Lff, hLff, hcpff⟩ := s2_mc W_ff
    ((1 / 2 : ℝ) • !![1, 0, -1, 0; 0, -1, 0, -1; 1, 0, 1, 0; 0, 1, 0, -1])
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [W_ff]) 2 0
    (by simp [W_ff]; norm_num) two_ne_zero
    (fun Y V => by
      simp only [W_ff, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue,
        Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, s2_me, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, s2_db]; ring)
    (by simp only [sq, Matrix.trace, Fin.sum_univ_four, Fin.isValue, Matrix.diag_apply,
          Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num)
  refine ⟨s2_cw W_ee, s2_cw W_hh, s2_cw W_ff,
    ⟨see, cee, Lee, hLee, 1, 1, zero_lt_one, le_rfl, ?_⟩,
    ⟨shh, chh, Lhh, hLhh, 1, 1, zero_lt_one, le_rfl, ?_⟩,
    ⟨sff, cff, Lff, hLff, 1 / 2, 1 / 2, by norm_num, by norm_num, ?_⟩⟩
  · rw [hcpee]; norm_num; simp only [Polynomial.C_ofNat]; ring
  · rw [hcphh]; norm_num; simp only [Polynomial.C_ofNat]; ring
  · have hqr : Polynomial.C ((1 : ℝ) / 4) = Polynomial.C ((1 : ℝ) / 2) ^ 2 := by
      rw [← map_pow]; norm_num
    have hsg : Polynomial.C ((1 : ℝ) / 2) ^ 4 * 4 = Polynomial.C ((1 : ℝ) / 2) ^ 2 := by
      rw [← Polynomial.C_ofNat, ← map_pow, ← map_pow, ← map_mul]; norm_num
    rw [hcpff]; norm_num; rw [hqr]; linear_combination -hsg

/-- **Theorem 4 (Complete `M₂(ℝ)` constant-symplectic rigidity and Williamson trichotomy).**
For *every* constant-coefficient symplectic structure `ω` on `M₂(ℝ)`:
1. `pfaffian2 ω ≠ 0`, and `Matrix.det` admits a unique linear Hamiltonian generator `L`, which
   satisfies `L.det = (pfaffian2 ω ^ 2)⁻¹ > 0`, the exact biquadratic characteristic polynomial
   `L.charpoly = X⁴ - ((1/2) tr(L²)) X² + (pfaffian2 ω ^ 2)⁻¹`, and the Cayley-Hamilton identity
   `L⁴ - ((1/2) tr(L²)) • L² + (pfaffian2 ω ^ 2)⁻¹ • 1 = 0`;
2. `Matrix.det` is polynomially (and smoothly) completely integrable with respect to `ω` via an
   explicit homogeneous degree-`2` quadratic polynomial `F` (`F(c • X) = c² F(X)`) with open dense
   regular locus — so no constant-coefficient symplectic structure on `M₂(ℝ)` can ever make `det`
   non-integrable;
3. `L` obeys the exact mutually exclusive Williamson trichotomy
   `IsEllipticElliptic L ∨ IsHyperbolicHyperbolic L ∨ IsFocusFocus L`, and the center-saddle
   regime `IsEllipticHyperbolic L` is strictly impossible (`¬ IsEllipticHyperbolic L`);
4. all three admissible Williamson regimes (elliptic-elliptic, hyperbolic-hyperbolic, and
   focus-focus) are explicitly realized by constant symplectic structures on `M₂(ℝ)`. -/
theorem twoByTwo_constant_rigidity_and_trichotomy :
    (∀ ω : TwoForm 1, IsSymplecticStructure 1 ω → IsConstantTwoForm 1 ω →
      pfaffian2 ω ≠ 0 ∧
        (∃! L : MatrixSpace 1 →ₗ[ℝ] MatrixSpace 1, IsLinearHamiltonianGen ω Matrix.det L) ∧
        (∀ L : MatrixSpace 1 →ₗ[ℝ] MatrixSpace 1, IsLinearHamiltonianGen ω Matrix.det L →
          LinearMap.det L = (pfaffian2 ω ^ 2)⁻¹ ∧
            L.charpoly = Polynomial.X ^ 4 -
              Polynomial.C ((1 / 2 : ℝ) * LinearMap.trace ℝ (MatrixSpace 1) (L ^ 2)) *
                Polynomial.X ^ 2 +
              Polynomial.C ((pfaffian2 ω ^ 2)⁻¹) ∧
            L ^ 4 - ((1 / 2 : ℝ) * LinearMap.trace ℝ (MatrixSpace 1) (L ^ 2)) • L ^ 2 +
              (pfaffian2 ω ^ 2)⁻¹ • (1 : Module.End ℝ (MatrixSpace 1)) = 0 ∧
            (IsEllipticElliptic L ∨ IsHyperbolicHyperbolic L ∨ IsFocusFocus L) ∧
            ¬ (IsEllipticElliptic L ∧ IsHyperbolicHyperbolic L) ∧
            ¬ (IsEllipticElliptic L ∧ IsFocusFocus L) ∧
            ¬ (IsHyperbolicHyperbolic L ∧ IsFocusFocus L) ∧
            ¬ IsEllipticHyperbolic L) ∧
        (∃ F : MatrixSpace 1 → ℝ,
          IsPolynomialFunction 1 F ∧
            ContDiff ℝ (⊤ : ℕ∞) F ∧
            (∀ (c : ℝ) (X : MatrixSpace 1), F (c • X) = c ^ 2 * F X) ∧
            PoissonCommute 1 ω Matrix.det F ∧
            IsOpen {X : MatrixSpace 1 |
              LinearIndependent ℝ ![fderiv ℝ Matrix.det X, fderiv ℝ F X]} ∧
            Dense {X : MatrixSpace 1 |
              LinearIndependent ℝ ![fderiv ℝ Matrix.det X, fderiv ℝ F X]}) ∧
        IsPolynomiallyIntegrable 1 ω Matrix.det ∧
        IsCompletelyIntegrable 1 ω Matrix.det) ∧
    (∃ ω_ee ω_hh ω_ff : TwoForm 1,
      (IsSymplecticStructure 1 ω_ee ∧ IsConstantTwoForm 1 ω_ee ∧
        ∃ L, IsLinearHamiltonianGen ω_ee Matrix.det L ∧ IsEllipticElliptic L) ∧
      (IsSymplecticStructure 1 ω_hh ∧ IsConstantTwoForm 1 ω_hh ∧
        ∃ L, IsLinearHamiltonianGen ω_hh Matrix.det L ∧ IsHyperbolicHyperbolic L) ∧
      (IsSymplecticStructure 1 ω_ff ∧ IsConstantTwoForm 1 ω_ff ∧
        ∃ L, IsLinearHamiltonianGen ω_ff Matrix.det L ∧ IsFocusFocus L)) := by
  obtain ⟨hBsym, hBfd, _⟩ := s2_dbp
  refine ⟨fun ω hsymp hconst => ?_, s2_w3⟩
  obtain ⟨hpf_ne, L, hL, hLuniq, hLdet, hLcp⟩ := s2_m1 ω hsymp hconst
  set τ : ℝ := (1 / 2 : ℝ) * LinearMap.trace ℝ (MatrixSpace 1) (L ^ 2)
  set q : ℝ := (pfaffian2 ω ^ 2)⁻¹
  have hq_pos : 0 < q := inv_pos.mpr (sq_pos_of_ne_zero hpf_ne)
  have hch : L ^ 4 - τ • L ^ 2 + q • (1 : Module.End ℝ (MatrixSpace 1)) = 0 := by
    have h := LinearMap.aeval_self_charpoly L
    rw [hLcp] at h
    simpa [map_add, map_sub, map_mul, map_pow, Algebra.algebraMap_eq_smul_one] using h
  have htri : IsEllipticElliptic L ∨ IsHyperbolicHyperbolic L ∨ IsFocusFocus L := by
    let Δ : ℝ := τ ^ 2 - 4 * q
    by_cases hΔ : 0 ≤ Δ
    · have hs_lt : Real.sqrt Δ < |τ| := by
        have : Δ < τ ^ 2 := by dsimp [Δ]; linarith
        simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_lt_sqrt hΔ this
      have hτ_ne : τ ≠ 0 := fun h0 => by rw [h0, abs_zero] at hs_lt; linarith [Real.sqrt_nonneg Δ]
      rcases lt_or_gt_of_ne hτ_ne with hτ_neg | hτ_pos
      · refine Or.inl ?_
        rw [abs_of_neg hτ_neg] at hs_lt
        let r₁ := (-τ - Real.sqrt Δ) / 2
        let r₂ := (-τ + Real.sqrt Δ) / 2
        have hr₁ : 0 < r₁ := by dsimp [r₁]; linarith
        have hr₂ : r₁ ≤ r₂ := by dsimp [r₁, r₂]; linarith [Real.sqrt_nonneg Δ]
        refine ⟨Real.sqrt r₁, Real.sqrt r₂, Real.sqrt_pos.mpr hr₁, Real.sqrt_le_sqrt hr₂, ?_⟩
        rw [Real.sq_sqrt hr₁.le, Real.sq_sqrt (hr₁.le.trans hr₂), hLcp]
        have hsum : r₁ + r₂ = -τ := by dsimp [r₁, r₂]; ring
        have hprod : r₁ * r₂ = q := by
          dsimp [r₁, r₂]
          calc (-τ - Real.sqrt Δ) / 2 * ((-τ + Real.sqrt Δ) / 2)
              = (τ ^ 2 - Real.sqrt Δ ^ 2) / 4 := by ring
            _ = q := by rw [Real.sq_sqrt hΔ]; dsimp [Δ]; ring
        rw [show (Polynomial.X ^ 2 + Polynomial.C r₁) * (Polynomial.X ^ 2 + Polynomial.C r₂) =
            Polynomial.X ^ 4 + Polynomial.C (r₁ + r₂) * Polynomial.X ^ 2 +
              Polynomial.C (r₁ * r₂) by simp only [Polynomial.C_add, Polynomial.C_mul]; ring,
          hsum, hprod, Polynomial.C_neg, neg_mul, sub_eq_add_neg]
      · refine Or.inr (Or.inl ?_)
        rw [abs_of_pos hτ_pos] at hs_lt
        let r₁ := (τ - Real.sqrt Δ) / 2
        let r₂ := (τ + Real.sqrt Δ) / 2
        have hr₁ : 0 < r₁ := by dsimp [r₁]; linarith
        have hr₂ : r₁ ≤ r₂ := by dsimp [r₁, r₂]; linarith [Real.sqrt_nonneg Δ]
        refine ⟨Real.sqrt r₁, Real.sqrt r₂, Real.sqrt_pos.mpr hr₁, Real.sqrt_le_sqrt hr₂, ?_⟩
        rw [Real.sq_sqrt hr₁.le, Real.sq_sqrt (hr₁.le.trans hr₂), hLcp]
        have hsum : r₁ + r₂ = τ := by dsimp [r₁, r₂]; ring
        have hprod : r₁ * r₂ = q := by
          dsimp [r₁, r₂]
          calc (τ - Real.sqrt Δ) / 2 * ((τ + Real.sqrt Δ) / 2)
              = (τ ^ 2 - Real.sqrt Δ ^ 2) / 4 := by ring
            _ = q := by rw [Real.sq_sqrt hΔ]; dsimp [Δ]; ring
        rw [show (Polynomial.X ^ 2 - Polynomial.C r₁) * (Polynomial.X ^ 2 - Polynomial.C r₂) =
            Polynomial.X ^ 4 - Polynomial.C (r₁ + r₂) * Polynomial.X ^ 2 +
              Polynomial.C (r₁ * r₂) by simp only [Polynomial.C_add, Polynomial.C_mul]; ring,
          hsum, hprod]
    · refine Or.inr (Or.inr ?_)
      push Not at hΔ
      have hτ_abs : |τ| < 2 * Real.sqrt q := by
        have h1 : τ ^ 2 < (2 * Real.sqrt q) ^ 2 := by
          have hsq : (2 * Real.sqrt q) ^ 2 = 4 * q := by
            rw [mul_pow, Real.sq_sqrt hq_pos.le]; ring
          rw [hsq]; change τ ^ 2 - 4 * q < 0 at hΔ; linarith
        simpa [Real.sqrt_sq_eq_abs, abs_of_pos (show 0 < 2 * Real.sqrt q by positivity)] using
          Real.sqrt_lt_sqrt (sq_nonneg τ) h1
      rw [abs_lt] at hτ_abs
      let u := (2 * Real.sqrt q + τ) / 4
      let v := (2 * Real.sqrt q - τ) / 4
      have hu : 0 < u := by dsimp [u]; linarith
      have hv : 0 < v := by dsimp [v]; linarith
      refine ⟨Real.sqrt u, Real.sqrt v, Real.sqrt_pos.mpr hu, Real.sqrt_pos.mpr hv, ?_⟩
      rw [Real.sq_sqrt hv.le, hLcp]
      set α := Real.sqrt u
      have hα2 : α ^ 2 = u := Real.sq_sqrt hu.le
      have hexp : ((Polynomial.X - Polynomial.C α) ^ 2 + Polynomial.C v) *
          ((Polynomial.X + Polynomial.C α) ^ 2 + Polynomial.C v) =
          Polynomial.X ^ 4 - Polynomial.C (2 * α ^ 2 - 2 * v) * Polynomial.X ^ 2 +
            Polynomial.C ((α ^ 2 + v) ^ 2) := by
        simp only [Polynomial.C_sub, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow,
          Polynomial.C_ofNat]; ring
      rw [hexp, hα2, show 2 * u - 2 * v = τ by dsimp [u, v]; ring,
        show (u + v) ^ 2 = q by
          have : u + v = Real.sqrt q := by dsimp [u, v]; ring
          rw [this, Real.sq_sqrt hq_pos.le]]
  have hq_coeff (p r : ℝ) :
      (Polynomial.X ^ 4 + Polynomial.C p * Polynomial.X ^ 2 + Polynomial.C r).coeff 2 = p ∧
        (Polynomial.X ^ 4 + Polynomial.C p * Polynomial.X ^ 2 + Polynomial.C r).coeff 0 = r := by
    constructor <;>
      simp [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_C]
  have hcoeff20 : L.charpoly.coeff 2 = -τ ∧ L.charpoly.coeff 0 = q := by
    have : L.charpoly = Polynomial.X ^ 4 + Polynomial.C (-τ) * Polynomial.X ^ 2 +
        Polynomial.C q := by rw [hLcp, Polynomial.C_neg]; ring
    rw [this]; exact hq_coeff (-τ) q
  have hEE_c : IsEllipticElliptic L → τ < 0 ∧ 0 ≤ τ ^ 2 - 4 * q := fun ⟨a, b, ha, _, h⟩ => by
    have hp : L.charpoly = Polynomial.X ^ 4 + Polynomial.C (a ^ 2 + b ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (a ^ 2 * b ^ 2) := by
      rw [h]; simp only [Polynomial.C_add, Polynomial.C_mul]; ring
    have c2 : -τ = a ^ 2 + b ^ 2 := by rw [← hcoeff20.1, hp]; exact (hq_coeff _ _).1
    have c0 : q = a ^ 2 * b ^ 2 := by rw [← hcoeff20.2, hp]; exact (hq_coeff _ _).2
    exact ⟨by nlinarith [sq_pos_of_pos ha, sq_nonneg b],
      by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]⟩
  have hHH_c : IsHyperbolicHyperbolic L → 0 < τ ∧ 0 ≤ τ ^ 2 - 4 * q := fun ⟨a, b, ha, _, h⟩ => by
    have hp : L.charpoly = Polynomial.X ^ 4 + Polynomial.C (-(a ^ 2 + b ^ 2)) * Polynomial.X ^ 2 +
        Polynomial.C (a ^ 2 * b ^ 2) := by
      rw [h]; simp only [Polynomial.C_neg, Polynomial.C_add, Polynomial.C_mul]; ring
    have c2 : -τ = -(a ^ 2 + b ^ 2) := by rw [← hcoeff20.1, hp]; exact (hq_coeff _ _).1
    have c0 : q = a ^ 2 * b ^ 2 := by rw [← hcoeff20.2, hp]; exact (hq_coeff _ _).2
    exact ⟨by nlinarith [sq_pos_of_pos ha, sq_nonneg b],
      by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]⟩
  have hFF_c : IsFocusFocus L → τ ^ 2 - 4 * q < 0 := fun ⟨α, β, hα, hβ, h⟩ => by
    have hp : L.charpoly = Polynomial.X ^ 4 +
        Polynomial.C (-(2 * α ^ 2 - 2 * β ^ 2)) * Polynomial.X ^ 2 +
        Polynomial.C ((α ^ 2 + β ^ 2) ^ 2) := by
      rw [h]; simp only [Polynomial.C_neg, Polynomial.C_sub, Polynomial.C_add,
        Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_ofNat]; ring
    have c2 : -τ = -(2 * α ^ 2 - 2 * β ^ 2) := by rw [← hcoeff20.1, hp]; exact (hq_coeff _ _).1
    have c0 : q = (α ^ 2 + β ^ 2) ^ 2 := by rw [← hcoeff20.2, hp]; exact (hq_coeff _ _).2
    nlinarith [mul_pos (sq_pos_of_pos hα) (sq_pos_of_pos hβ)]
  have hnot_EH : ¬ IsEllipticHyperbolic L := fun ⟨a, b, ha, hb, h⟩ => by
    have hp : L.charpoly = Polynomial.X ^ 4 + Polynomial.C (a ^ 2 - b ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (-(a ^ 2 * b ^ 2)) := by
      rw [h]; simp only [Polynomial.C_neg, Polynomial.C_sub, Polynomial.C_mul]; ring
    have c0 : q = -(a ^ 2 * b ^ 2) := by rw [← hcoeff20.2, hp]; exact (hq_coeff _ _).2
    nlinarith [mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos hb)]
  have hLskew (U V : MatrixSpace 1) : s2_db (L U) V = -s2_db U (L V) := by
    have h1 : ω 0 (L U) (L V) = s2_db U (L V) := by rw [hconst 0 U, hL, hBfd]
    have h2 : ω 0 (L V) (L U) = s2_db V (L U) := by rw [hconst 0 V, hL, hBfd]
    rw [hBsym (L U) V, ← h2, twoForm_skew hsymp.2.1 0 (L V) (L U), h1]
  obtain ⟨T, hTsym, hTL, hnsc⟩ := s2_xt hq_pos hLdet hLskew
  obtain ⟨F, hFp, hFs, hFh, hFpc, hFop, hFd⟩ :=
    s2_qi hsymp hconst hL hTsym hTL hnsc
  have hpi : IsPolynomiallyIntegrable 1 ω Matrix.det := by
    let f : Fin (2 * 1 ^ 2) → MatrixSpace 1 → ℝ := fun i => if i.1 = 0 then Matrix.det else F
    have hdet_p : IsPolynomialFunction 1 Matrix.det :=
      ⟨MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
        MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0), fun X => by simp [Matrix.det_fin_two]⟩
    have hdet_s : ContDiff ℝ (⊤ : ℕ∞) (Matrix.det : MatrixSpace 1 → ℝ) := by
      obtain ⟨P, hP⟩ := hdet_p
      have : (Matrix.det : MatrixSpace 1 → ℝ) =
          fun X => MvPolynomial.eval (fun ij => X ij.1 ij.2) P := funext hP
      rw [this]; exact contDiff_mvPolynomial_eval P
    have hself_pc (g : MatrixSpace 1 → ℝ) : PoissonCommute 1 ω g g := fun X U V hU hV => by
      have : U = V := sub_eq_zero.mp (hsymp.2.2.1 X (U - V) fun W => by simp [hU W, hV W])
      rw [this]; exact hsymp.2.1 X V
    have heq_fn : (fun i : Fin 2 => f i) = ![Matrix.det, F] := by
      ext i X; fin_cases i <;> rfl
    refine ⟨f,
      fun i => by dsimp [f]; split_ifs <;> [exact hdet_p; exact hFp],
      fun i => by dsimp [f]; split_ifs <;> [exact hdet_s; exact hFs],
      ⟨0, rfl⟩,
      fun i j => by
        dsimp [f]; split_ifs
        · exact hself_pc _
        · exact hFpc
        · exact fun X U V hU hV => by
            rw [twoForm_skew hsymp.2.1 X U V, hFpc X V U hV hU, neg_zero]
        · exact hself_pc _,
      by
        have hfn (X : MatrixSpace 1) :
            (fun i : Fin (2 * 1 ^ 2) => fderiv ℝ (f i) X) =
              ![fderiv ℝ Matrix.det X, fderiv ℝ F X] :=
          funext fun i => by fin_cases i <;> rfl
        simpa only [hfn] using hFop,
      by
        have hfn (X : MatrixSpace 1) :
            (fun i : Fin (2 * 1 ^ 2) => fderiv ℝ (f i) X) =
              ![fderiv ℝ Matrix.det X, fderiv ℝ F X] :=
          funext fun i => by fin_cases i <;> rfl
        simpa only [hfn] using hFd⟩
  refine ⟨hpf_ne, ⟨L, hL, hLuniq⟩, fun L' hL' => ?_,
    ⟨F, hFp, hFs, hFh, hFpc, hFop, hFd⟩, hpi,
    let ⟨g, _, hgs, hg0, hgc, hgd⟩ := hpi; ⟨g, hgs, hg0, hgc, hgd.2⟩⟩
  rw [hLuniq L' hL']
  exact ⟨hLdet, hLcp, hch, htri,
    fun ⟨h1, h2⟩ => by linarith [(hEE_c h1).1, (hHH_c h2).1],
    fun ⟨h1, h2⟩ => by linarith [(hEE_c h1).2, hFF_c h2],
    fun ⟨h1, h2⟩ => by linarith [(hHH_c h1).2, hFF_c h2],
    hnot_EH⟩
section
open Real Set Metric Filter ContinuousLinearMap intervalIntegral MeasureTheory
private abbrev s3a_P := ℝ × ℝ
private abbrev s3a_Q := ℝ × s3a_P
private abbrev s3a_C {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) := ContDiff ℝ (⊤ : ℕ∞) f
private lemma s3a_e {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (h : s3a_C f) (x : E) :
    HasFDerivAt f (fderiv ℝ f x) x := (h.differentiable (by simp) x).hasFDerivAt
private lemma s3a_z (c : ℕ) : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ (k + c)) atTop (nhds 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    (tendsto_add_atTop_nat c)
private lemma s3a_s {E : Type} [PseudoMetricSpace E] (u : ℕ → E) {c : ℝ}
    (h : ∀ k, dist (u (k + 1)) (u k) ≤ c / 2 * (1 / 2) ^ k) (t : ℕ) : dist (u t) (u 0) ≤ c := by
  have hi (n : ℕ) : dist (u n) (u 0) ≤ c * (1 - (1 / 2) ^ n) := by
    induction n with
    | zero => simp
    | succ m ih =>
      exact (dist_triangle _ (u m) _).trans
        ((add_le_add (h m) ih).trans_eq (by rw [pow_succ]; ring))
  have hc : 0 ≤ c := by
    have := h 0; simp only [pow_zero, mul_one] at this
    linarith [dist_nonneg (x := u 1) (y := u 0)]
  exact (hi t).trans (mul_le_of_le_one_right hc
    (by linarith [show (0 : ℝ) ≤ (1 / 2) ^ t by positivity]))
private lemma s3a_X {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℕ → E → ℝ)
    (hs : ∀ k, s3a_C (g k)) (hc : ∀ k m, m ≤ k + 1 → ∀ x,
      ‖iteratedFDeriv ℝ m (g (k + 1) - g k) x‖ ≤ (1 / 2 : ℝ) ^ (k + 10)) :
    ∃ gL : E → ℝ, s3a_C gL ∧ TendstoUniformly g gL atTop ∧
      TendstoUniformly (fun k => fderiv ℝ (g k)) (fderiv ℝ gL) atTop := by
  have hi : ∀ (r : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (f : ℕ → E → F), (∀ k, s3a_C (f k)) →
      (∃ K, ∀ k ≥ K, ∀ m ≤ r, ∀ x, ‖iteratedFDeriv ℝ m (f (k + 1) - f k) x‖ ≤ (1 / 2 : ℝ) ^ k) →
      ∃ fL : E → F, ContDiff ℝ r fL ∧ TendstoUniformly f fL atTop ∧
        (1 ≤ r → TendstoUniformly (fun k => fderiv ℝ (f k)) (fderiv ℝ fL) atTop) := by
    intro r; induction r with
    | zero =>
     intro F _ _ _ f hf ⟨K, hK⟩
     have hd {n : ℕ} (hn : K ≤ n) (x : E) (k : ℕ) :
         dist (f (n + (k + 1)) x) (f (n + k) x) ≤ (1 / 2 : ℝ) ^ n * (1 / 2) ^ k := by
       have h0 := hK (n + k) (by omega) 0 le_rfl x
       rwa [norm_iteratedFDeriv_zero, Pi.sub_apply, ← dist_eq_norm, pow_add, Nat.add_assoc] at h0
     have hcs (x : E) : CauchySeq (fun n => f n x) := by
       have h1 : CauchySeq (fun k => f (K + k) x) :=
         cauchySeq_of_le_geometric (1 / 2) ((1 / 2) ^ K) (by norm_num) fun k => by
           rw [dist_comm]; exact hd le_rfl x k
       rw [Metric.cauchySeq_iff] at h1 ⊢; intro e he; obtain ⟨N, hN⟩ := h1 e he
       refine ⟨K + N, fun a ha b hb => ?_⟩
       simpa [Nat.add_sub_of_le (by omega : K ≤ a), Nat.add_sub_of_le (by omega : K ≤ b)] using
         hN (a - K) (by omega) (b - K) (by omega)
     choose fL hfL using fun x => cauchySeq_tendsto_of_complete (hcs x)
     have hu : TendstoUniformly f fL atTop := by
       rw [Metric.tendstoUniformly_iff]; intro e he
       have hp : Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n) atTop (nhds 0) := by
         simpa using (s3a_z 0).const_mul 2
       obtain ⟨N, hN⟩ := (hp.eventually (gt_mem_nhds he)).exists_forall_of_atTop
       refine eventually_atTop.mpr ⟨max K N, fun n hn x =>
         lt_of_le_of_lt ?_ (hN n ((le_max_right K N).trans hn))⟩
       have ht := ((hfL x).comp (tendsto_add_atTop_nat n)).dist (tendsto_const_nhds (x := f n x))
       refine le_of_tendsto' ht fun t => ?_
       simpa only [Function.comp_apply, add_comm t n, add_zero] using
         s3a_s (fun k => f (n + k) x) (c := 2 * (1 / 2) ^ n) (fun k => by
           rw [mul_div_cancel_left₀ _ two_ne_zero]
           exact hd ((le_max_left K N).trans hn) x k) t
     exact ⟨fL, contDiff_zero.mpr (hu.continuous (Frequently.of_forall fun k => (hf k).continuous)),
       hu, by omega⟩
    | succ s ih =>
     intro F _ _ _ f hf ⟨K, hK⟩
     obtain ⟨fL, _, hu, _⟩ := ih f hf ⟨K, fun k hk m hm => hK k hk m (by omega)⟩
     obtain ⟨dL, hdc, hdu, _⟩ := ih (fun k => fderiv ℝ (f k))
       (fun k => (hf k).fderiv_right (by simp)) ⟨K, fun k hk m hm x => by
         have e : fderiv ℝ (f (k + 1)) - fderiv ℝ (f k) = fderiv ℝ (f (k + 1) - f k) :=
           funext fun y =>
           (fderiv_sub ((s3a_e (hf (k + 1)) y).differentiableAt)
             ((s3a_e (hf k) y).differentiableAt)).symm
         rw [e, norm_iteratedFDeriv_fderiv]; exact hK k hk (m + 1) (by omega) x⟩
     have hfd (x : E) : HasFDerivAt fL (dL x) x :=
       hasFDerivAt_of_tendstoUniformly hdu (fun k => s3a_e (hf k)) hu.tendsto_at x
     have he : fderiv ℝ fL = dL := funext fun x => (hfd x).fderiv
     exact ⟨fL, (contDiff_succ_iff_fderiv (n := (s : ℕ∞))).mpr
       ⟨fun x => (hfd x).differentiableAt, by simp, by rwa [he]⟩, hu, fun _ => by rwa [he]⟩
  have hg (r : ℕ) : ∃ K, ∀ k ≥ K, ∀ m ≤ r, ∀ x,
      ‖iteratedFDeriv ℝ m (g (k + 1) - g k) x‖ ≤ (1 / 2 : ℝ) ^ k :=
    ⟨r, fun k hk m hm x => (hc k m (by omega) x).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))⟩
  obtain ⟨gL, _, hu, hfu⟩ := hi 1 g hs (hg 1)
  refine ⟨gL, contDiff_infty.mpr fun r => ?_, hu, hfu le_rfl⟩
  obtain ⟨gR, hcR, huR, _⟩ := hi r g hs (hg r)
  rwa [show gL = gR by
    exact funext fun x => tendsto_nhds_unique (hu.tendsto_at x) (huR.tendsto_at x)]
private noncomputable def smoothStep (a b x : ℝ) : ℝ :=
  Real.smoothTransition ((x - a) / (b - a))
private lemma smoothStep_props {a b : ℝ} (hab : a < b) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothStep a b) ∧
      (∀ x, 0 ≤ smoothStep a b x ∧ smoothStep a b x ≤ 1) ∧
      (∀ x, x ≤ a → smoothStep a b x = 0) ∧ (∀ x, b ≤ x → smoothStep a b x = 1) :=
  ⟨smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _),
    fun _ => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩,
    fun _ h => smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),
    fun _ h => smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hab)).mpr (by linarith))⟩
private noncomputable def smoothPlateau (a₁ b₁ b₂ a₂ x : ℝ) : ℝ :=
  smoothStep a₁ b₁ x * (1 - smoothStep b₂ a₂ x)
private lemma smoothPlateau_props {a₁ b₁ b₂ a₂ : ℝ}
    (h1 : a₁ < b₁) (h2 : b₁ ≤ b₂) (h3 : b₂ < a₂) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothPlateau a₁ b₁ b₂ a₂) ∧
      (∀ x, 0 ≤ smoothPlateau a₁ b₁ b₂ a₂ x ∧ smoothPlateau a₁ b₁ b₂ a₂ x ≤ 1) ∧
      (∀ x, x ≤ a₁ ∨ a₂ ≤ x → smoothPlateau a₁ b₁ b₂ a₂ x = 0) ∧
      (∀ x, b₁ ≤ x ∧ x ≤ b₂ → smoothPlateau a₁ b₁ b₂ a₂ x = 1) := by
  let _ := h2; obtain ⟨c1, b1, z1, o1⟩ := smoothStep_props h1
  obtain ⟨c2, b2, z2, o2⟩ := smoothStep_props h3
  exact ⟨c1.mul (contDiff_const.sub c2), fun x => ⟨mul_nonneg (b1 x).1 (by linarith [(b2 x).2]),
      mul_le_one₀ (b1 x).2 (by linarith [(b2 x).2]) (by linarith [(b2 x).1])⟩,
    fun x h => by rcases h with h | h <;> simp [smoothPlateau, z1, o2, h],
    fun x ⟨u, v⟩ => by simp [smoothPlateau, o1 x u, z2 x v]⟩
private def sqNorm2 (z : ℝ × ℝ) : ℝ := z.1 ^ 2 + z.2 ^ 2
private lemma sqNorm2_contDiff : ContDiff ℝ (⊤ : ℕ∞) sqNorm2 :=
  (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
private lemma s3a_D {w : s3a_P} {r : ℝ} (hr : 0 ≤ r) (h : r ≤ ‖w‖) : r ^ 2 ≤ sqNorm2 w := by
  rw [Prod.norm_def, le_max_iff] at h
  rcases h with u | u <;> rw [norm_eq_abs] at u <;> dsimp [sqNorm2]
  · nlinarith [sq_abs w.1, sq_nonneg w.2]
  · nlinarith [sq_abs w.2, sq_nonneg w.1]
private lemma s3a_K (z : s3a_P) :
    HasFDerivAt sqNorm2 ((2 * z.1) • fst ℝ ℝ ℝ + (2 * z.2) • snd ℝ ℝ ℝ) z :=
  ((((fst ℝ ℝ ℝ).hasFDerivAt (x := z)).pow 2).add
    (((snd ℝ ℝ ℝ).hasFDerivAt (x := z)).pow 2)).congr_fderiv (ext fun _ => by simp)
private lemma contDiff_deriv_top {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv f) :=
  (hf.fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).clm_apply contDiff_const
private lemma s3a_L {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x) (hg : s3a_C g) : s3a_C f := by
  have df : Differentiable ℝ f := fun x => (hd x).differentiableAt
  refine contDiff_infty.mpr fun r => ?_
  cases r with
  | zero => exact contDiff_zero.mpr df.continuous
  | succ k => exact (contDiff_succ_iff_deriv (n := (k : ℕ∞))).mpr ⟨df, by simp, by
      rw [show deriv f = g by exact funext fun x => (hd x).deriv]
      exact hg.of_le (WithTop.coe_le_coe.mpr le_top)⟩
private lemma s3a_E {f : ℝ → ℝ} (hf : s3a_C f) (x : ℝ) :
    HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, f s) (f x) x :=
  integral_hasDerivAt_right (hf.continuous.intervalIntegrable 0 x)
    (hf.continuous.stronglyMeasurableAtFilter volume (nhds x)) hf.continuous.continuousAt
private lemma contDiffAt_complex_arg {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ContDiffAt ℝ (⊤ : ℕ∞) Complex.arg z := by
  rw [show Complex.arg = fun w : ℂ => (Complex.log w).im by
    exact funext fun w => (Complex.log_im w).symm]
  exact Complex.imCLM.contDiff.contDiffAt.comp z ((Complex.contDiffAt_log hz).restrict_scalars ℝ)
private lemma hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {df dg : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f df x) (hg : HasFDerivAt g dg x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y => f y / g y) ((g x ^ 2)⁻¹ • (g x • df - f x • dg)) x := by
  have hi : HasFDerivAt (fun y => (g y)⁻¹) ((-(g x ^ 2)⁻¹) • dg) x :=
    ((hasDerivAt_inv hg0).comp_hasFDerivAt x hg).congr_fderiv (ext fun _ => by simp)
  have hm : HasFDerivAt (fun y => f y * (g y)⁻¹) _ x := hf.mul hi
  simp only [← div_eq_mul_inv] at hm
  refine hm.congr_fderiv (ext fun _ => ?_)
  simp only [FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_add, Pi.smul_apply, Pi.sub_apply,
    Pi.add_apply, smul_eq_mul]; field_simp; ring
private noncomputable def rot2 (φ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos φ * z.1 - Real.sin φ * z.2, Real.sin φ * z.1 + Real.cos φ * z.2)
private def s3a_g (u v : s3a_P) : ℝ := u.1 * v.2 - u.2 * v.1
private lemma s3a_M (L : s3a_P →L[ℝ] s3a_P) (u : s3a_P) :
    L u = u.1 • L (1, 0) + u.2 • L (0, 1) := by
  conv_lhs => rw [show u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
  rw [map_add, map_smul, map_smul]
private lemma rot2_props :
    (∀ z, rot2 0 z = z) ∧ (∀ φ₁ φ₂ z, rot2 φ₁ (rot2 φ₂ z) = rot2 (φ₁ + φ₂) z) ∧
      (∀ φ z, sqNorm2 (rot2 φ z) = sqNorm2 z) ∧
      (∀ (k : ℤ) z, rot2 (2 * Real.pi * (k : ℝ)) z = z) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (ℝ × ℝ) => rot2 p.1 p.2) :=
  ⟨fun _ => by ext <;> simp [rot2],
    fun _ _ _ => by ext <;> simp [rot2, cos_add, sin_add] <;> ring,
    fun a z => by
      dsimp [sqNorm2, rot2]; linear_combination (z.1 ^ 2 + z.2 ^ 2) * sin_sq_add_cos_sq a,
    fun k z => by
      have c : cos (2 * π * k) = 1 := by simpa [mul_comm] using cos_int_mul_two_pi k
      have s : sin (2 * π * k) = 0 := by
        simpa only [show 2 * π * (k : ℝ) = ((2 * k : ℤ) : ℝ) * π by push_cast; ring] using
          sin_int_mul_pi (2 * k)
      ext <;> simp [rot2, c, s], by dsimp [rot2]; fun_prop⟩
private lemma s3a_N {g : ℝ → ℝ} (hg : s3a_C g) (z u v : s3a_P) :
    s3a_g (fderiv ℝ (fun y => rot2 (g (sqNorm2 y)) y) z u)
      (fderiv ℝ (fun y => rot2 (g (sqNorm2 y)) y) z v) = s3a_g u v := by
  set L := fderiv ℝ (fun y => rot2 (g (sqNorm2 y)) y) z
  have hd : (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1 = 1 := by
    set a := g (sqNorm2 z); set d := deriv g (sqNorm2 z)
    have ha : HasFDerivAt (fun y => g (sqNorm2 y))
        (d • ((2 * z.1) • fst ℝ ℝ ℝ + (2 * z.2) • snd ℝ ℝ ℝ)) z :=
      ((hg.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z (s3a_K z)).congr_fderiv
        (ext fun _ => by simp [d, mul_comm])
    have c := (hasDerivAt_cos a).comp_hasFDerivAt z ha
    have s := (hasDerivAt_sin a).comp_hasFDerivAt z ha
    have t : HasFDerivAt (fun y => rot2 (g (sqNorm2 y)) y) _ z :=
      ((c.mul (fst ℝ ℝ ℝ).hasFDerivAt).sub (s.mul (snd ℝ ℝ ℝ).hasFDerivAt)).prodMk
        ((s.mul (fst ℝ ℝ ℝ).hasFDerivAt).add (c.mul (snd ℝ ℝ ℝ).hasFDerivAt))
    dsimp only [L]; rw [t.fderiv]
    simp only [prod_apply, FunLike.coe_sub, add_apply, FunLike.coe_smul, Pi.sub_apply,
      Pi.smul_apply, Function.comp_apply, coe_fst', coe_snd', smul_eq_mul, mul_zero, mul_one,
      add_zero, zero_add]; linear_combination sin_sq_add_cos_sq a
  rw [s3a_M L u, s3a_M L v]
  simp only [s3a_g, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination (u.1 * v.2 - u.2 * v.1) * hd
private structure s3a_b where
  a : s3a_P → s3a_P
  b : s3a_P → s3a_P
  c : s3a_C a
  d : s3a_C b
  l : ∀ z, b (a z) = z
  r : ∀ z, a (b z) = z
  e : ∀ z u v, s3a_g (fderiv ℝ a z u) (fderiv ℝ a z v) = s3a_g u v
  o : ∀ z, (4 / 9 : ℝ) ≤ sqNorm2 z → a z = z
private lemma s3a_n (f : s3a_b) {z : s3a_P} (h : f.a z = z) : f.b z = z := by
  simpa [f.l] using (congrArg f.b h).symm
private def s3a_b.i : s3a_b :=
  ⟨id, id, contDiff_id, contDiff_id, fun _ => rfl, fun _ => rfl, fun _ _ _ => by simp,
    fun _ _ => rfl⟩
private def s3a_b.m (f g : s3a_b) : s3a_b :=
  ⟨f.a ∘ g.a, g.b ∘ f.b, f.c.comp g.c, g.d.comp f.d, fun z => by simp [f.l, g.l],
    fun z => by simp [f.r, g.r], fun z u v => by
      rw [((s3a_e f.c _).comp z (s3a_e g.c z)).fderiv, comp_apply, comp_apply, f.e, g.e],
    fun z h => by simp [g.o z h, f.o z h]⟩
private def s3a_b.v (f : s3a_b) : s3a_b :=
  ⟨f.b, f.a, f.d, f.c, f.r, f.l, fun z u v => by
      have h := ((s3a_e f.c _).comp z (s3a_e f.d z)).fderiv
      rw [show f.a ∘ f.b = fun w => w by exact funext f.r, fderiv_fun_id] at h
      simpa [← comp_apply, h.symm] using (f.e (f.b z) (fderiv ℝ f.b z u) (fderiv ℝ f.b z v)).symm,
    fun z h => s3a_n f (f.o z h)⟩
private lemma s3a_rc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E → ℝ}
    {b : E → s3a_P} (ha : s3a_C a) (hb : s3a_C b) : s3a_C fun x => rot2 (a x) (b x) :=
  (((contDiff_cos.comp ha).mul hb.fst).sub ((contDiff_sin.comp ha).mul hb.snd)).prodMk
    (((contDiff_sin.comp ha).mul hb.fst).add ((contDiff_cos.comp ha).mul hb.snd))
private noncomputable def s3a_F (g : ℝ → ℝ) (hg : s3a_C g)
    (ho : ∀ s, (4 / 9 : ℝ) ≤ s → g s = 0) : s3a_b :=
  ⟨fun z => rot2 (g (sqNorm2 z)) z, fun z => rot2 (-g (sqNorm2 z)) z,
    s3a_rc (hg.comp sqNorm2_contDiff) contDiff_id,
    s3a_rc (hg.comp sqNorm2_contDiff).neg contDiff_id,
    fun _ => by simp [rot2_props.2.2.1, rot2_props.2.1, rot2_props.1],
    fun _ => by simp [rot2_props.2.2.1, rot2_props.2.1, rot2_props.1],
    s3a_N hg, fun z h => by rw [ho _ h, rot2_props.1]⟩
private lemma s3a_O (z c : s3a_P) : (√(sqNorm2 z) - √(sqNorm2 c)) ^ 2 ≤ sqNorm2 (z - c) := by
  have h1 : 0 ≤ sqNorm2 z := by dsimp [sqNorm2]; positivity
  have h2 : 0 ≤ sqNorm2 c := by dsimp [sqNorm2]; positivity
  have hc : z.1 * c.1 + z.2 * c.2 ≤ √(sqNorm2 z) * √(sqNorm2 c) := by
    by_cases h : z.1 * c.1 + z.2 * c.2 ≤ 0
    · exact h.trans (by positivity)
    · rw [← sqrt_sq (by linarith : 0 ≤ z.1 * c.1 + z.2 * c.2), ← sqrt_mul h1]
      exact sqrt_le_sqrt (by dsimp [sqNorm2]; nlinarith [sq_nonneg (z.1 * c.2 - z.2 * c.1)])
  have e1 := sq_sqrt h1; have e2 := sq_sqrt h2
  dsimp [sqNorm2] at e1 e2 hc ⊢; nlinarith
private lemma s3a_R {t a : ℝ} (ha : 0 < a) (h1 : a ≤ t) (h2 : t ≤ π - a) : sin a ≤ sin t := by
  rcases le_or_gt t (π / 2) with h | h
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) h h1
  · rw [← sin_pi_sub t]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
private lemma s3a_T {x y a b : ℝ} (ha : 1 / 4 ≤ a) (hb : 1 / 4 ≤ b) :
    (sin ((x - y) / 2) / 2) ^ 2 ≤ sqNorm2 (rot2 x (a, 0) - rot2 y (b, 0)) := by
  set t := (x - y) / 2
  have e : sqNorm2 (rot2 x (a, 0) - rot2 y (b, 0)) = (a - b) ^ 2 + 4 * a * b * sin t ^ 2 := by
    have h2 : cos (x - y) = cos t ^ 2 - sin t ^ 2 := by
      rw [show x - y = 2 * t by dsimp [t]; ring]; exact cos_two_mul' t
    dsimp [sqNorm2, rot2]
    linear_combination a ^ 2 * sin_sq_add_cos_sq x + b ^ 2 * sin_sq_add_cos_sq y +
      2 * a * b * cos_sub x y - 2 * a * b * h2 - 2 * a * b * sin_sq_add_cos_sq t
  have ab : 1 / 4 ≤ 4 * a * b := by nlinarith
  rw [e]; nlinarith [sq_nonneg (a - b), mul_nonneg (sub_nonneg.mpr ab) (sq_nonneg (sin t))]
private noncomputable def s3a_Y (c : s3a_P) (d : ℝ) (hd : 0 < d) (h1 : 1 / 4 + d ≤ √(sqNorm2 c))
    (h2 : √(sqNorm2 c) + d ≤ 2 / 5) : s3a_b :=
  let sp := smoothStep_props (by nlinarith : d ^ 2 / 4 < d ^ 2)
  let r := s3a_F (fun s => π * (1 - smoothStep (d ^ 2 / 4) (d ^ 2) s))
    (contDiff_const.mul (contDiff_const.sub sp.1)) fun s hs => by simp [sp.2.2.2 s (by nlinarith)]
  ⟨fun z => c + r.a (z - c), fun z => c + r.b (z - c),
    contDiff_const.add (r.c.comp (contDiff_id.sub contDiff_const)),
    contDiff_const.add (r.d.comp (contDiff_id.sub contDiff_const)),
    fun z => by simp [r.l], fun z => by simp [r.r], fun z u v => by
      have fd : HasFDerivAt (fun y => c + r.a (y - c)) _ z :=
        ((s3a_e r.c (z - c)).comp z ((hasFDerivAt_id z).sub_const c)).const_add c
      rw [fd.fderiv]; simp [r.e],
    fun z hz => by
      have : 2 / 3 ≤ √(sqNorm2 z) := by
        rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]; exact sqrt_le_sqrt (by linarith)
      have hge : d ^ 2 ≤ sqNorm2 (z - c) :=
        (by nlinarith : d ^ 2 ≤ (√(sqNorm2 z) - √(sqNorm2 c)) ^ 2).trans (s3a_O z c)
      dsimp [r, s3a_F]; simp [sp.2.2.2 _ hge, rot2_props.1]⟩
private noncomputable def s3a_w : ℝ := 2 * π
private lemma s3a_o : 0 < s3a_w := mul_pos two_pos pi_pos
private abbrev s3a_I : Set ℝ := Icc 0 s3a_w
private def s3a_t (q : ℕ) (f : s3a_b) : Prop :=
  (∀ z, f.a (rot2 (s3a_w / q) z) = rot2 (s3a_w / q) (f.a z)) ∧
    ∀ z, sqNorm2 z ≤ 1 / 16 ∨ (4 / 25 : ℝ) ≤ sqNorm2 z → f.a z = z
private lemma s3a_Z {q : ℕ} (hq : 1 ≤ q) {R d h : ℝ} (hd : 0 < d)
    (hdq : d ≤ sin (π / (4 * q)) / 4) (h1 : 1 / 4 + d ≤ R) (h2 : R + d ≤ 2 / 5)
    (hh : 0 < h) (hhd : h ≤ d / 2) :
    ∃ f : s3a_b, s3a_t q f ∧ f.a (R - h, 0) = (R + h, 0) ∧
      ∀ r, 1 / 4 ≤ r → f.a (rot2 (π / (2 * q)) (r, 0)) = rot2 (π / (2 * q)) (r, 0) := by
  have hp := pi_pos; have qp : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have a0 : 0 < π / (4 * q) := by positivity
  have s0 : 0 < sin (π / (4 * q)) := sin_pos_of_pos_of_lt_pi a0
    (by rw [div_lt_iff₀ (by positivity)]; nlinarith)
  have ds : 16 * d ^ 2 ≤ sin (π / (4 * q)) ^ 2 := by nlinarith
  let g (s : ℝ) := π * (1 - smoothStep (d ^ 2 / 4) (d ^ 2) s)
  obtain ⟨_, _, sz, so⟩ := smoothStep_props (by nlinarith : d ^ 2 / 4 < d ^ 2)
  let c (j : ℕ) := rot2 (s3a_w * j / q) (R, 0)
  have sc (j : ℕ) : √(sqNorm2 (c j)) = R := by
    rw [rot2_props.2.2.1]; simp [sqNorm2, sqrt_sq (by linarith : 0 ≤ R)]
  let V (j : ℕ) := s3a_Y (c j) d hd (by rwa [sc]) (by rwa [sc])
  have vf (j : ℕ) (z : s3a_P) : (V j).a z = c j + rot2 (g (sqNorm2 (z - c j))) (z - c j) := rfl
  have vo (j : ℕ) {z : s3a_P} (hz : d ^ 2 ≤ sqNorm2 (z - c j)) : (V j).a z = z := by
    rw [vf]; simp [g, so _ hz, rot2_props.1]
  have dj {i j : ℕ} (hi : i < q) (hj : j < q) (ne : i ≠ j) {z : s3a_P}
      (hz : sqNorm2 (z - c i) < d ^ 2) : d ^ 2 ≤ sqNorm2 (z - c j) := by
    have lc {a b : ℕ} (lt : a < b) (hb : b < q) : 4 * d ^ 2 ≤ sqNorm2 (c b - c a) := by
      have u1 : (a : ℝ) + 1 ≤ b := by exact_mod_cast lt
      have u2 : (b : ℝ) + 1 ≤ q := by exact_mod_cast hb
      have sl : sin (π / (4 * q)) ≤ sin ((s3a_w * b / q - s3a_w * a / q) / 2) := by
        rw [show (s3a_w * (b : ℝ) / q - s3a_w * a / q) / 2 = π * (b - a) / q by dsimp [s3a_w]; ring]
        exact s3a_R a0 (by rw [show π / (4 * (q : ℝ)) = π / 4 / q by ring]; exact
            div_le_div_of_nonneg_right (by nlinarith) qp.le)
          (by rw [show π - π / (4 * q) = π * (q - 1 / 4) / q by field_simp]; exact
            div_le_div_of_nonneg_right (by nlinarith) qp.le)
      have ch := s3a_T (x := s3a_w * b / q) (y := s3a_w * a / q) (a := R) (b := R)
        (by linarith) (by linarith)
      have ss : sin (π / (4 * q)) ^ 2 ≤ sin ((s3a_w * b / q - s3a_w * a / q) / 2) ^ 2 := by
        nlinarith
      linarith
    have cd : 4 * d ^ 2 ≤ sqNorm2 (c j - c i) := by
      rcases lt_or_gt_of_ne ne with l | l
      · exact lc l hj
      · rw [show sqNorm2 (c j - c i) = sqNorm2 (c i - c j) by dsimp [sqNorm2]; ring]; exact lc l hi
    dsimp [sqNorm2] at cd hz ⊢
    nlinarith [sq_nonneg ((c j).1 - z.1 - (z.1 - (c i).1)),
      sq_nonneg ((c j).2 - z.2 - (z.2 - (c i).2))]
  let Q (m : ℕ) : s3a_b := Nat.rec s3a_b.i (fun j a => (V j).m a) m
  have qo : ∀ m, ∀ {z}, (∀ j < m, d ^ 2 ≤ sqNorm2 (z - c j)) → (Q m).a z = z := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ u ih =>
      intro z hz
      exact (congrArg (V u).a (ih fun j l => hz j (by omega))).trans (vo u (hz u (by omega)))
  have qi : ∀ m ≤ q, ∀ {j z}, j < m → sqNorm2 (z - c j) < d ^ 2 →
      (Q m).a z = (V j).a z := by
    intro m; induction m with
    | zero => intro _ _ _ h; omega
    | succ u ih =>
     intro hm j z hj hz; change (V u).a ((Q u).a z) = _
     rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | l
     · rw [qo j fun i hi => dj (by omega) (by omega) (by omega) hz]
     · rw [ih (by omega) l hz]; exact vo u (dj (by omega) (by omega) l.ne
         (by rwa [vf, add_sub_cancel_left, rot2_props.2.2.1]))
  set t := s3a_w / q
  have rs (u v : s3a_P) : rot2 t u - rot2 t v = rot2 t (u - v) := by ext <;> dsimp [rot2] <;> ring
  have cs {j : ℕ} (hj : j < q) : c ((j + 1) % q) = rot2 t (c j) := by
    dsimp only [c]; rw [rot2_props.2.1]
    rcases eq_or_lt_of_le (show j + 1 ≤ q by omega) with e | l
    · rw [e, Nat.mod_self, Nat.cast_zero, mul_zero, zero_div, rot2_props.1,
        show t + s3a_w * (j : ℝ) / q = s3a_w * ((j + 1 : ℕ) : ℝ) / q by dsimp [t]; push_cast; ring,
        e, mul_div_cancel_right₀ _ qp.ne']
      simpa [s3a_w] using (rot2_props.2.2.2.1 1 (R, 0)).symm
    · rw [Nat.mod_eq_of_lt l]; congr 1; dsimp [t]; push_cast; ring
  refine ⟨Q q, ⟨fun z => ?_, fun z hz => qo q fun j _ => ?_⟩, ?_, fun r hr => qo q fun j hj => ?_⟩
  · by_cases ex : ∃ j < q, sqNorm2 (z - c j) < d ^ 2
    · obtain ⟨j, hj, zj⟩ := ex
      rw [qi q le_rfl (Nat.mod_lt _ (by omega)) (by rwa [cs hj, rs, rot2_props.2.2.1]),
        qi q le_rfl hj zj, vf, vf, cs hj, rs, rot2_props.2.2.1,
        rot2_props.2.1 (g (sqNorm2 (z - c j))) t, add_comm _ t, ← rot2_props.2.1 t]
      ext <;> dsimp [rot2] <;> ring
    · push Not at ex; rw [qo q ex, qo q fun k hk => ?_]
      let j := (k + q - 1) % q; have hj : j < q := Nat.mod_lt _ (by omega)
      have jk : (j + 1) % q = k := by
        dsimp only [j]; rw [Nat.mod_add_mod, show k + q - 1 + 1 = k + q by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      rw [← jk, cs hj, rs, rot2_props.2.2.1]; exact ex j hj
  · have tr := s3a_O z (c j); rw [sc] at tr
    rcases hz with u | u
    · have : √(sqNorm2 z) ≤ 1 / 4 := by
        rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]; exact sqrt_le_sqrt (by linarith)
      exact (by nlinarith : d ^ 2 ≤ (√(sqNorm2 z) - R) ^ 2).trans tr
    · have : 2 / 5 ≤ √(sqNorm2 z) := by
        rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 5)]; exact sqrt_le_sqrt (by linarith)
      exact (by nlinarith : d ^ 2 ≤ (√(sqNorm2 z) - R) ^ 2).trans tr
  · have c0 : c 0 = (R, 0) := by simp [c, rot2_props.1]
    have sb : (R - h, (0 : ℝ)) - c 0 = (-h, 0) := by rw [c0]; ext <;> simp
    have sq : sqNorm2 ((R - h, (0 : ℝ)) - c 0) = h ^ 2 := by rw [sb]; dsimp [sqNorm2]; ring
    rw [qi q le_rfl (by omega : 0 < q) (by rw [sq]; nlinarith), vf, sq, sb, c0]
    simp [g, sz _ (by nlinarith : h ^ 2 ≤ d ^ 2 / 4), rot2]
  · have ss : sin (π / (4 * q)) ^ 2 ≤ sin ((π / (2 * q) - s3a_w * j / q) / 2) ^ 2 := by
      rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | jp
      · exact le_of_eq (congrArg (fun x => sin x ^ 2) (by push_cast; ring))
      · have u1 : (1 : ℝ) ≤ j := by exact_mod_cast jp
        have u2 : (j : ℝ) + 1 ≤ q := by exact_mod_cast hj
        rw [show (π / (2 * (q : ℝ)) - s3a_w * j / q) / 2 = -((4 * j - 1) * π / (4 * q)) by
          dsimp [s3a_w]; ring, sin_neg, neg_sq]
        have sl : sin (π / (4 * q)) ≤ sin ((4 * j - 1) * π / (4 * q)) :=
          s3a_R a0 (div_le_div_of_nonneg_right
              (by simpa using mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 4 * j - 1) hp.le)
              (by positivity))
            (by rw [show π - π / (4 * q) = (4 * q - 1) * π / (4 * q) by field_simp]
                exact div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (by linarith) hp.le) (by positivity))
        exact pow_le_pow_left₀ s0.le sl 2
    have ch := s3a_T (x := π / (2 * q)) (y := s3a_w * j / q) hr (by linarith : 1 / 4 ≤ R)
    rw [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at ch
    exact (show d ^ 2 ≤ sin ((π / (2 * q) - s3a_w * j / q) / 2) ^ 2 / 4 by
      linarith [sq_nonneg d]).trans ch
private lemma s3a_U {q : ℕ} (hq : 1 ≤ q) {a b : ℝ} (h1 : 1 / 4 < a) (h2 : b < 2 / 5)
    (hl : a < b) : ∃ f : s3a_b, s3a_t q f ∧ f.a (a, 0) = (b, 0) ∧
      ∀ r, 1 / 4 ≤ r → f.a (rot2 (π / (2 * q)) (r, 0)) = rot2 (π / (2 * q)) (r, 0) := by
  have hp := pi_pos; have q1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have qp : 0 < 4 * (q : ℝ) := by positivity
  have s0 : 0 < sin (π / (4 * q)) := sin_pos_of_pos_of_lt_pi (div_pos hp qp)
    ((div_lt_iff₀ qp).mpr (lt_of_lt_of_le (by linarith)
      (mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ 4 * q) hp.le)))
  set s4 := sin (π / (4 * q)) / 4
  have sp : 0 < s4 := div_pos s0 (by norm_num)
  have sq : s4 ≤ sin (π / (4 * q)) / 4 := le_rfl; clear_value s4
  let d := min (min (a - 1 / 4) (2 / 5 - b)) s4
  have hd : 0 < d := lt_min (lt_min (by linarith) (by linarith)) sp
  have d1 : d ≤ a - 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have d2 : d ≤ 2 / 5 - b := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨L, hL⟩ := exists_nat_gt ((b - a) / d)
  have Lp : (0 : ℝ) < L := (div_pos (by linarith) hd).trans hL
  let h := (b - a) / (2 * L); have hh : 0 < h := by positivity
  have le : 2 * (L : ℝ) * h = b - a := by dsimp [h]; rw [mul_div_cancel₀ _ (by positivity)]
  have hd' : h ≤ d / 2 := by
    have ld := (div_lt_iff₀ hd).mp hL
    dsimp only [h]; rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
  have st : ∀ m ≤ L, ∃ f : s3a_b, s3a_t q f ∧ f.a (a, 0) = (a + 2 * m * h, 0) ∧
      ∀ r, 1 / 4 ≤ r → f.a (rot2 (π / (2 * q)) (r, 0)) = rot2 (π / (2 * q)) (r, 0) := by
    intro m; induction m with
    | zero => exact fun _ =>
        ⟨s3a_b.i, ⟨fun _ => rfl, fun _ _ => rfl⟩, by simp [s3a_b.i], fun _ _ => rfl⟩
    | succ t ih =>
     intro ht; obtain ⟨g, ⟨ge, gf⟩, g1, gr⟩ := ih (by omega)
     have tL : (t : ℝ) + 1 ≤ L := by exact_mod_cast ht
     let R := a + (2 * t + 1) * h
     have rl : 1 / 4 + d ≤ R := by
       have : 0 ≤ (2 * (t : ℝ) + 1) * h := by positivity
       change 1 / 4 + d ≤ a + (2 * (t : ℝ) + 1) * h; linarith
     have ru : R + d ≤ 2 / 5 := by
       have : (2 * (t : ℝ) + 1) * h ≤ 2 * L * h :=
         mul_le_mul_of_nonneg_right (by linarith) hh.le
       change a + (2 * (t : ℝ) + 1) * h + d ≤ 2 / 5; linarith
     obtain ⟨v, ⟨ve, vf⟩, v1, vr⟩ := s3a_Z hq hd ((min_le_right _ _).trans sq) rl ru hh hd'
     exact ⟨v.m g, ⟨fun z => (congrArg v.a (ge z)).trans (ve _),
         fun z hz => (congrArg v.a (gf z hz)).trans (vf z hz)⟩,
       by change v.a (g.a _) = _; rw [g1, show a + 2 * (t : ℝ) * h = R - h by ring, v1]
          congr 1; push_cast; ring,
       fun r hr => (congrArg v.a (gr r hr)).trans (vr r hr)⟩
  obtain ⟨f, fe, f1, fr⟩ := st L le_rfl; rw [show a + 2 * (L : ℝ) * h = b by linarith] at f1
  exact ⟨f, fe, f1, fr⟩
private lemma s3a_0 (q : ℕ) (hq : 1 ≤ q) (u v : s3a_P)
    (hu : (1 / 16 : ℝ) < sqNorm2 u ∧ sqNorm2 u < 4 / 25)
    (hv : (1 / 16 : ℝ) < sqNorm2 v ∧ sqNorm2 v < 4 / 25) (hn : sqNorm2 u ≠ sqNorm2 v) :
    ∃ h : s3a_b, s3a_t q h ∧ rot2 (-(π / (2 * q))) (h.a u) = h.a v := by
  set a := sqNorm2 u; set b := sqNorm2 v
  let ag (w : s3a_P) := Complex.arg ((w.1 : ℂ) + (w.2 : ℂ) * Complex.I)
  have al (w : s3a_P) (t : ℝ) : rot2 (t - ag w) w = rot2 t (√(sqNorm2 w), 0) := by
    let c : ℂ := (w.1 : ℂ) + (w.2 : ℂ) * Complex.I
    have nc : ‖c‖ = √(sqNorm2 w) := by
      rw [← sqrt_sq (norm_nonneg c), ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]; rfl
    have ew : w = rot2 (ag w) (√(sqNorm2 w), 0) := by
      rw [← nc]
      ext <;> simp [rot2, c, ag, mul_comm, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
    conv_lhs => arg 2; rw [ew]
    rw [rot2_props.2.1, sub_add_cancel]
  have sp0 : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hn)
  let d := min (|a - b| / 4) (min (min (a - 1 / 16) (4 / 25 - a))
    (min (b - 1 / 16) (4 / 25 - b)) / 2)
  have dp : 0 < d := lt_min (by linarith)
    (half_pos (lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))))
  have sp : 4 * d ≤ |a - b| := by have : d ≤ |a - b| / 4 := min_le_left _ _; linarith
  have mr : 2 * d ≤ min (min (a - 1 / 16) (4 / 25 - a)) (min (b - 1 / 16) (4 / 25 - b)) := by
    have : d ≤ _ / 2 := min_le_right _ _; linarith
  have m1 := mr.trans (min_le_left _ _); have m2 := mr.trans (min_le_right _ _)
  let pl (t : ℝ) := smoothPlateau (t - 2 * d) (t - d) (t + d) (t + 2 * d)
  have pp (t : ℝ) := smoothPlateau_props (by linarith : t - 2 * d < t - d) (by linarith)
    (by linarith : t + d < t + 2 * d)
  let g (s : ℝ) := (π / (2 * q) - ag u) * pl a s + (-ag v) * pl b s
  have gf (s : ℝ) (hs : s ≤ 1 / 16 ∨ (4 / 25 : ℝ) ≤ s) : g s = 0 := by
    have l1 := le_min_iff.mp m1; have l2 := le_min_iff.mp m2
    rcases hs with h | h
    · simp [g, pl, (pp a).2.2.1 s (Or.inl (by linarith)), (pp b).2.2.1 s (Or.inl (by linarith))]
    · simp [g, pl, (pp a).2.2.1 s (Or.inr (by linarith)), (pp b).2.2.1 s (Or.inr (by linarith))]
  let tw := s3a_F g ((contDiff_const.mul (pp a).1).add (contDiff_const.mul (pp b).1))
    fun s h => gf s (Or.inr (by linarith))
  have pz {x y : ℝ} (h : 4 * d ≤ |x - y|) : pl x y = 0 := (pp x).2.2.1 y (by
    rcases abs_cases (x - y) with ⟨e, _⟩ | ⟨e, _⟩
    exacts [Or.inl (by linarith), Or.inr (by linarith)])
  have po (x : ℝ) : pl x x = 1 := (pp x).2.2.2 x ⟨by linarith, by linarith⟩
  have rb {s : ℝ} (h : (1 / 16 : ℝ) < s ∧ s < 4 / 25) : 1 / 4 < √s ∧ √s < 2 / 5 :=
    ⟨by rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        exact sqrt_lt_sqrt (by norm_num) (by linarith),
     by rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 5)]
        exact sqrt_lt_sqrt (by linarith) (by linarith)⟩
  have rn : √a ≠ √b := fun e => hn (by
    rw [← sq_sqrt (by linarith : 0 ≤ a), ← sq_sqrt (by linarith : 0 ≤ b), e])
  obtain ⟨W, ⟨we, wf⟩, w2, w1⟩ : ∃ W : s3a_b, s3a_t q W ∧ W.a (√b, 0) = (√a, 0) ∧
      W.a (rot2 (π / (2 * q)) (√a, 0)) = rot2 (π / (2 * q)) (√a, 0) := by
    rcases lt_or_gt_of_ne rn with l | l
    · obtain ⟨f, ⟨fe, ff⟩, f1, fr⟩ := s3a_U hq (rb hu).1 (rb hv).2 l
      exact ⟨f.v, ⟨fun z => by simpa [s3a_b.v, f.l, f.r] using (congrArg f.b (fe (f.b z))).symm,
          fun z hz => s3a_n f (ff z hz)⟩, by simpa [s3a_b.v, f.l] using congrArg f.b f1.symm,
        s3a_n f (fr _ (rb hu).1.le)⟩
    · obtain ⟨f, fe, f1, fr⟩ := s3a_U hq (rb hv).1 (rb hu).2 l
      exact ⟨f, fe, f1, fr _ (rb hu).1.le⟩
  refine ⟨W.m tw, ⟨fun z => (congrArg W.a (by dsimp [tw, s3a_F]; rw [rot2_props.2.2.1,
      rot2_props.2.1, rot2_props.2.1, add_comm])).trans (we _),
    fun z hz => by
      change W.a (rot2 (g (sqNorm2 z)) z) = z; rw [gf _ hz, rot2_props.1, wf z hz]⟩, ?_⟩
  change rot2 _ (W.a (rot2 (g a) u)) = W.a (rot2 (g b) v)
  rw [show g a = π / (2 * q) - ag u by simp [g, po, pz (by rwa [abs_sub_comm] : 4 * d ≤ |b - a|)],
    show g b = 0 - ag v by simp [g, po, pz sp], al, al, w1, rot2_props.1, w2, rot2_props.2.1,
    neg_add_cancel, rot2_props.1]
private noncomputable def s3a_d (t : ℝ) : ℝ := t - s3a_w * ⌊t / s3a_w⌋
private def s3a_p (t : ℝ) : Prop := s3a_d t ≤ 2 * π / 5 ∨ 8 * π / 5 ≤ s3a_d t
private lemma s3a_l {t : ℝ} {k : ℤ} (h1 : s3a_w * k ≤ t) (h2 : t < s3a_w * (k + 1)) :
    ⌊t / s3a_w⌋ = k :=
  Int.floor_eq_iff.mpr ⟨(le_div_iff₀ s3a_o).mpr (by linarith),
    (div_lt_iff₀ s3a_o).mpr (by linarith)⟩
private lemma s3a_G (t : ℝ) : 0 ≤ s3a_d t ∧ s3a_d t < s3a_w :=
  ⟨by dsimp [s3a_d]; linarith [(le_div_iff₀ s3a_o).mp (Int.floor_le (t / s3a_w))],
    by dsimp [s3a_d]; linarith [(div_lt_iff₀ s3a_o).mp (Int.lt_floor_add_one (t / s3a_w))]⟩
private def s3a_v (t : ℝ) : Prop :=
  (-2 * π / 5 < t ∧ t ≤ 2 * π / 5) ∨ (8 * π / 5 ≤ t ∧ t < 12 * π / 5)
private lemma s3a_r {t : ℝ} (h : s3a_v t) : s3a_p t := by
  have := pi_pos; dsimp only [s3a_p, s3a_d]
  rcases h with ⟨u, v⟩ | ⟨u, v⟩
  · rcases lt_or_ge t 0 with n | n
    · right; rw [s3a_l (k := -1) (by dsimp [s3a_w]; push_cast; linarith) (by push_cast; linarith)]
      dsimp [s3a_w]; push_cast; linarith
    · left; rw [s3a_l (k := 0) (by simpa) (by dsimp [s3a_w]; push_cast; linarith)]; simpa
  · rcases lt_or_ge t s3a_w with n | n
    · right; rw [s3a_l (k := 0) (by dsimp [s3a_w]; push_cast; linarith) (by simpa)]; simpa
    · left; rw [s3a_l (k := 1) (by simpa) (by dsimp [s3a_w]; push_cast; linarith)]
      dsimp [s3a_w]; push_cast; linarith
private lemma s3a_x (a b : ℝ) : IsOpen {p : s3a_Q | a < p.1 ∧ p.1 < b} :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
private lemma s3a_1 {g : s3a_Q → ℝ} (hg : s3a_C g) (hz : ∀ t x, s3a_v t → g (t, x) = 0) :
    s3a_C (fun p : s3a_Q => g (s3a_d p.1, p.2)) ∧
      (∀ t x, g (s3a_d (t + s3a_w), x) = g (s3a_d t, x)) ∧
      (∀ t ∈ s3a_I, ∀ x, g (s3a_d t, x) = g (t, x)) ∧
      ∀ t x, s3a_p t → g (s3a_d t, x) = 0 := by
  have hp := pi_pos; have hw : s3a_w = 2 * π := rfl
  have zt (t : ℝ) (x : s3a_P) (h : s3a_p t) : g (s3a_d t, x) = 0 := by
    have ⟨m0, m1⟩ := s3a_G t
    exact hz _ x (h.imp (fun u => ⟨by linarith, u⟩) fun u => ⟨u, by linarith⟩)
  refine ⟨contDiff_iff_contDiffAt.mpr fun ⟨t, x⟩ => ?_, fun t x => ?_, fun t ht x => ?_, zt⟩
  · let k := ⌊t / s3a_w⌋; have ⟨m0, m1⟩ := s3a_G t; have me : s3a_d t = t - s3a_w * k := rfl
    by_cases hm : π / 5 < s3a_d t ∧ s3a_d t < 9 * π / 5
    · refine ((hg.comp ((contDiff_fst.sub (contDiff_const (c := s3a_w * (k : ℝ)))).prodMk
        contDiff_snd)).contDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [(s3a_x (s3a_w * k) (s3a_w * (k + 1))).mem_nhds
        ⟨by linarith, by linarith⟩] with p ⟨u, v⟩; simp [s3a_d, s3a_l u.le v]
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      rcases le_or_gt (s3a_d t) (π / 5) with l | l
      · filter_upwards [(s3a_x (s3a_w * k - 2 * π / 5) (s3a_w * k + 2 * π / 5)).mem_nhds
          ⟨by linarith, by linarith⟩] with p ⟨u, v⟩
        exact zt p.1 p.2 (by
          dsimp only [s3a_p, s3a_d]; rcases lt_or_ge p.1 (s3a_w * k) with h | h
          · right; rw [s3a_l (k := k - 1) (by push_cast; linarith) (by push_cast; linarith)]
            push_cast; linarith
          · left; rw [s3a_l h (by linarith)]; linarith)
      · have : 9 * π / 5 ≤ s3a_d t := not_lt.mp fun h => hm ⟨l, h⟩
        filter_upwards [(s3a_x (s3a_w * k + 8 * π / 5) (s3a_w * (k + 1) + 2 * π / 5)).mem_nhds
          ⟨by linarith, by linarith⟩] with p ⟨u, v⟩
        exact zt p.1 p.2 (by
          dsimp only [s3a_p, s3a_d]; rcases lt_or_ge p.1 (s3a_w * (k + 1)) with h | h
          · right; rw [s3a_l (by linarith) h]; linarith
          · left; rw [s3a_l (k := k + 1) (by push_cast; linarith) (by push_cast; linarith)]
            push_cast; linarith)
  · congr 2; dsimp [s3a_d]; rw [add_div, div_self s3a_o.ne', Int.floor_add_one]; push_cast; ring
  · rcases eq_or_lt_of_le ht.2 with rfl | l
    · dsimp [s3a_d]; rw [div_self s3a_o.ne', Int.floor_one]; push_cast; rw [mul_one, sub_self,
        hz 0 x (Or.inl ⟨by linarith, by linarith⟩), hz s3a_w x (Or.inr ⟨by linarith, by linarith⟩)]
    · simp [s3a_d, s3a_l (k := 0) (by simpa using ht.1) (by simpa using l)]
private noncomputable def s3a_q : ℝ → ℝ :=
  smoothPlateau (2 * π / 5) (π / 2) (3 * π / 2) (8 * π / 5)
private noncomputable def s3a_h (t : ℝ) : ℝ := s3a_q t / ∫ s in (0 : ℝ)..s3a_w, s3a_q s
private noncomputable def s3a_f (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, s3a_h s
private lemma s3a_y :
    s3a_C s3a_h ∧ s3a_C s3a_f ∧ (∀ t, HasDerivAt s3a_f (s3a_h t) t) ∧
      (∀ t ≤ 2 * π / 5, s3a_h t = 0 ∧ s3a_f t = 0) ∧
      (∀ t, 8 * π / 5 ≤ t → s3a_h t = 0 ∧ s3a_f t = 1) ∧
      ∀ t ∈ s3a_I, 0 ≤ s3a_f t ∧ s3a_f t ≤ 1 := by
  have hp := pi_pos; have hw : s3a_w = 2 * π := rfl
  obtain ⟨cs, cb, cz, co⟩ := smoothPlateau_props (by linarith : 2 * π / 5 < π / 2) (by linarith)
    (by linarith : 3 * π / 2 < 8 * π / 5)
  have hi (a b : ℝ) : IntervalIntegrable s3a_q volume a b := cs.continuous.intervalIntegrable a b
  have ip : 0 < ∫ s in (0 : ℝ)..s3a_w, s3a_q s := by
    have m : π ≤ ∫ s in (π / 2)..(3 * π / 2), s3a_q s := by
      simpa [show 3 * π / 2 - π / 2 = π by ring] using
        integral_mono_on (by linarith) intervalIntegrable_const (hi _ _) fun s h => (co s h).ge
    have n1 : 0 ≤ ∫ s in (0 : ℝ)..(π / 2), s3a_q s :=
      integral_nonneg (by linarith) fun s _ => (cb s).1
    have n2 : 0 ≤ ∫ s in (3 * π / 2)..s3a_w, s3a_q s :=
      integral_nonneg (by linarith) fun s _ => (cb s).1
    linarith [integral_add_adjacent_intervals (hi 0 (π / 2)) (hi (π / 2) (3 * π / 2)),
      integral_add_adjacent_intervals (hi 0 (3 * π / 2)) (hi (3 * π / 2) s3a_w)]
  have vs : s3a_C s3a_h := cs.div_const _
  have vi (a b : ℝ) : IntervalIntegrable s3a_h volume a b := vs.continuous.intervalIntegrable a b
  have vz {t : ℝ} (h : t ≤ 2 * π / 5 ∨ 8 * π / 5 ≤ t) : s3a_h t = 0 := by
    simp [s3a_h, s3a_q, cz t h]
  have p1 : s3a_f s3a_w = 1 := by
    dsimp [s3a_f, s3a_h]; rw [intervalIntegral.integral_div, div_self ip.ne']
  have hi' (t : ℝ) (ht : 8 * π / 5 ≤ t) : s3a_h t = 0 ∧ s3a_f t = 1 := by
    have tl {b : ℝ} (hb : 8 * π / 5 ≤ b) : ∫ s in (8 * π / 5)..b, s3a_h s = 0 := by
      rw [integral_congr fun s h => vz (Or.inr (by
        rcases mem_uIcc.mp h with ⟨u, _⟩ | ⟨u, _⟩ <;> linarith))]; simp
    refine ⟨vz (Or.inr ht), ?_⟩; dsimp [s3a_f] at p1 ⊢
    linarith [integral_add_adjacent_intervals (vi 0 (8 * π / 5)) (vi (8 * π / 5) t),
      integral_add_adjacent_intervals (vi 0 (8 * π / 5)) (vi (8 * π / 5) s3a_w),
      tl ht, tl (by linarith : 8 * π / 5 ≤ s3a_w)]
  refine ⟨vs, s3a_L (s3a_E vs) vs, s3a_E vs, fun t ht => ⟨vz (Or.inl ht), ?_⟩, hi',
    fun t ht => ⟨integral_nonneg ht.1 fun s _ => div_nonneg (cb s).1 ip.le, ?_⟩⟩
  · dsimp [s3a_f]; rw [integral_congr fun s h => vz (Or.inl (by
      rcases mem_uIcc.mp h with ⟨_, u⟩ | ⟨_, u⟩ <;> linarith))]; simp
  · have : 0 ≤ ∫ s in t..s3a_w, s3a_h s :=
      integral_nonneg ht.2 fun s _ => div_nonneg (cb s).1 ip.le
    dsimp [s3a_f] at p1 ⊢; linarith [integral_add_adjacent_intervals (vi 0 t) (vi t s3a_w)]
private noncomputable def s3a_u (t : ℝ) : ℝ := 1 - smoothStep (1 / 2) (9 / 16) t
private noncomputable def s3a_k (z : s3a_P) : ℝ := -π * ∫ t in sqNorm2 z..(9 / 16 : ℝ), s3a_u t
private noncomputable def s3a_i (a : ℝ) (z : s3a_P) : s3a_P :=
  rot2 (s3a_w * a * s3a_u (sqNorm2 z)) z
private noncomputable def s3a_c (H : s3a_b) (a : ℝ) (z : s3a_P) : s3a_P := H.a (s3a_i a (H.b z))
private noncomputable def s3a_a (K : s3a_P → ℝ) (w : s3a_P) : s3a_P :=
  (-(fderiv ℝ K w (0, 1)), fderiv ℝ K w (1, 0))
private lemma s3a_m :
    s3a_C s3a_u ∧ (∀ t ≤ (1 / 2 : ℝ), s3a_u t = 1) ∧ (∀ t, (9 / 16 : ℝ) ≤ t → s3a_u t = 0) ∧
      s3a_C s3a_k ∧ (∀ z, (9 / 16 : ℝ) ≤ sqNorm2 z → s3a_k z = 0) ∧
      (∀ z, s3a_a s3a_k z = (s3a_w * s3a_u (sqNorm2 z) * -z.2, s3a_w * s3a_u (sqNorm2 z) * z.1)) ∧
      ∀ a z u v, s3a_g (fderiv ℝ (s3a_i a) z u) (fderiv ℝ (s3a_i a) z v) = s3a_g u v := by
  obtain ⟨ss, _, sz, so⟩ := smoothStep_props (by norm_num : (1 / 2 : ℝ) < 9 / 16)
  have us : s3a_C s3a_u := contDiff_const.sub ss
  have uo (t : ℝ) (h : (9 / 16 : ℝ) ≤ t) : s3a_u t = 0 := by simp only [s3a_u, so t h, sub_self]
  let pr (s : ℝ) := ∫ t in (0 : ℝ)..s, s3a_u t
  have ui (b : ℝ) : IntervalIntegrable s3a_u volume 0 b := us.continuous.intervalIntegrable 0 b
  have he : s3a_k = fun w => π * pr (sqNorm2 w) - π * pr (9 / 16) := funext fun w => by
    dsimp [s3a_k, pr]; rw [← integral_interval_sub_left (ui _) (ui _)]; ring
  refine ⟨us, fun t h => by simp only [s3a_u, sz t h, sub_zero], uo,
    by rw [he]; exact (contDiff_const.mul ((s3a_L (s3a_E us) us).comp sqNorm2_contDiff)).sub
         contDiff_const,
    fun z h => by dsimp [s3a_k]; rw [integral_congr fun t ht => uo t (by
      rcases mem_uIcc.mp ht with ⟨u, _⟩ | ⟨u, _⟩ <;> linarith)]; simp,
    fun z => ?_, fun a => s3a_N (g := fun s => s3a_w * a * s3a_u s) (contDiff_const.mul us)⟩
  have hd := (((s3a_E us (sqNorm2 z)).comp_hasFDerivAt z (s3a_K z)).const_mul π).sub
    (hasFDerivAt_const (π * pr (9 / 16)) z)
  have fe : fderiv ℝ s3a_k z = _ := (congrArg (fun f => fderiv ℝ f z) he).trans hd.fderiv
  dsimp only [s3a_a, s3a_w]; rw [fe]; ext <;> simp <;> ring
private lemma s3a_H (H : s3a_b) :
    s3a_C (fun p : s3a_Q => s3a_c H p.1 p.2) ∧ (∀ z, s3a_c H 0 z = z) ∧
      (∀ a z, (9 / 16 : ℝ) ≤ sqNorm2 z → s3a_c H a z = z) ∧
      (∀ a z, s3a_c H (-a) (s3a_c H a z) = z) ∧
      ∀ a z, sqNorm2 z < 9 / 16 → sqNorm2 (s3a_c H a z) < 9 / 16 := by
  have rs : s3a_C (fun p : s3a_Q => s3a_i p.1 p.2) := s3a_rc
    ((contDiff_const.mul contDiff_fst).mul
      (s3a_m.1.comp (sqNorm2_contDiff.comp contDiff_snd))) contDiff_snd
  have co (a : ℝ) (z : s3a_P) (h : (9 / 16 : ℝ) ≤ sqNorm2 z) : s3a_c H a z = z := by
    have o := H.o z (by linarith)
    dsimp [s3a_c, s3a_i]; rw [s3a_n H o, s3a_m.2.2.1 _ h, mul_zero, rot2_props.1, o]
  have ci (a : ℝ) (z : s3a_P) : s3a_c H (-a) (s3a_c H a z) = z := by
    dsimp [s3a_c, s3a_i]; rw [H.l, rot2_props.2.2.1, rot2_props.2.1,
      show s3a_w * -a * _ + s3a_w * a * _ = 0 by ring, rot2_props.1, H.r]
  have hcs : s3a_C (fun p : s3a_Q => s3a_c H p.1 p.2) :=
    H.c.comp (show s3a_C ((fun q : s3a_Q => s3a_i q.1 q.2) ∘ fun p : s3a_Q => (p.1, H.b p.2)) from
      rs.comp (contDiff_fst.prodMk (H.d.comp contDiff_snd)))
  refine ⟨hcs,
    fun z => by simp [s3a_c, s3a_i, rot2_props.1, H.r], co, ci, fun a z h => ?_⟩
  by_contra g; push Not at g; have e := co (-a) _ g; rw [ci] at e; rw [← e] at g; linarith
private lemma s3a_V {f g : s3a_P → s3a_P} (hf : s3a_C f) (hg : s3a_C g) (hl : ∀ z, g (f z) = z)
    (hr : ∀ z, f (g z) = z) (he : ∀ z u v, s3a_g (fderiv ℝ f z u) (fderiv ℝ f z v) = s3a_g u v)
    {K : s3a_P → ℝ} (hK : Differentiable ℝ K) (w : s3a_P) :
    fderiv ℝ f w (s3a_a K w) = s3a_a (K ∘ g) (f w) := by
  have hc := ((s3a_e hf (g (f w))).comp (f w) (s3a_e hg (f w))).fderiv
  rw [hl w, show f ∘ g = fun x => x by exact funext hr, fderiv_fun_id] at hc
  have hp (u : s3a_P) :
      s3a_g (fderiv ℝ f w (s3a_a K w)) u = -(fderiv ℝ (K ∘ g) (f w) u) := by
    conv_lhs => arg 2; rw [show u = fderiv ℝ f w (fderiv ℝ g (f w) u) by
      simpa using DFunLike.congr_fun hc u]
    rw [he]; set v := fderiv ℝ g (f w) u
    have hx : s3a_g (s3a_a K w) v = -(fderiv ℝ K w v) := by
      conv_rhs => rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
      rw [map_add, map_smul, map_smul]; simp [s3a_a, s3a_g]; ring
    have h1 := ((hK (g (f w))).hasFDerivAt.comp (f w) (s3a_e hg (f w))).fderiv
    rw [hl w] at h1; rw [hx, h1]; rfl
  ext <;> [have := hp (0, 1); have := hp (1, 0)] <;> dsimp [s3a_g, s3a_a] at this ⊢ <;> linarith
private noncomputable def s3a_j (H : s3a_b) (G : s3a_Q → ℝ) (e : ℝ) (p : s3a_Q) : ℝ :=
  e * s3a_h p.1 * s3a_k (H.b p.2) + G (p.1, s3a_c H (-s3a_f p.1 * e) p.2)
private lemma s3a_2 {D : ℝ → s3a_Q → ℝ} (m : ℕ) (hD : s3a_C (fun q : ℝ × s3a_Q => D q.1 q.2))
    (h0 : ∀ p, D 0 p = 0) (ho : ∀ e (p : s3a_Q), (9 / 16 : ℝ) ≤ sqNorm2 p.2 → D e p = 0)
    {d : ℝ} (hd : 0 < d) :
    ∃ n > 0, ∀ e, |e| < n → ∀ p : s3a_Q, p.1 ∈ s3a_I → ‖iteratedFDeriv ℝ m (D e) p‖ ≤ d := by
  let J (q : ℝ × s3a_Q) := D q.1 q.2
  have dm : ContDiff ℝ m J := hD.of_le (WithTop.coe_le_coe.mpr le_top)
  let iR := inr ℝ ℝ s3a_Q
  have ni : ‖iR‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun _ => by simp [iR, Prod.norm_def]
  have re (e : ℝ) (p : s3a_Q) : iteratedFDeriv ℝ m (D e) p =
      (iteratedFDeriv ℝ m J (e, p)).compContinuousLinearMap fun _ => iR := by
    have hs : ContDiff ℝ m (fun y => J ((e, (0 : s3a_Q)) + y)) :=
      dm.comp (contDiff_const.add contDiff_id)
    rw [show D e = (fun y => J ((e, (0 : s3a_Q)) + y)) ∘ iR by ext; simp [iR, J],
      iR.iteratedFDeriv_comp_right hs p le_rfl, iteratedFDeriv_comp_add_left]; simp [iR]
  have z0 (p : s3a_Q) : iteratedFDeriv ℝ m (fun _ : s3a_Q => (0 : ℝ)) p = 0 := by
    cases m with
    | zero => ext; simp
    | succ k =>
     exact congrFun (iteratedFDeriv_const_of_ne (E := s3a_Q) k.succ_ne_zero (0 : ℝ)) p
  obtain ⟨n, hn, cl⟩ := Metric.uniformContinuousOn_iff.mp ((isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_closedBall (0 : s3a_P) 1))).uniformContinuousOn_of_continuous
      (dm.continuous_iteratedFDeriv le_rfl).continuousOn) d hd
  refine ⟨min n 1, lt_min hn zero_lt_one, fun e he p hp => ?_⟩
  by_cases hb : p.2 ∈ closedBall (0 : s3a_P) 1
  · have e1 := abs_lt.mp (he.trans_le (min_le_right _ _))
    have lt : ‖iteratedFDeriv ℝ m J (e, p) - iteratedFDeriv ℝ m J (0, p)‖ < d := by
      rw [← dist_eq_norm]; exact cl (e, p) ⟨⟨e1.1.le, e1.2.le⟩, hp, hb⟩ (0, p)
        ⟨by norm_num, hp, hb⟩
        (by simpa [Prod.dist_eq, Real.dist_eq] using he.trans_le (min_le_left _ _))
    have eq : iteratedFDeriv ℝ m (D e) p =
        (iteratedFDeriv ℝ m J (e, p) - iteratedFDeriv ℝ m J (0, p)).compContinuousLinearMap
          fun _ => iR := by
      ext v; have hv := congrArg (fun M => M v) ((congrArg (fun f => iteratedFDeriv ℝ m f p)
        (funext h0)).trans (z0 p))
      simp only [re, ContinuousMultilinearMap.compContinuousLinearMap_apply, sub_apply, zero_apply]
        at hv ⊢; rw [hv, sub_zero]
    rw [eq]; exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _)
        (by simpa using pow_le_one₀ (norm_nonneg iR) ni)).trans lt.le)
  · simp only [mem_closedBall, dist_zero_right, not_le] at hb
    have ev : D e =ᶠ[nhds p] fun _ => 0 := by
      filter_upwards [((sqNorm2_contDiff.continuous.comp continuous_snd).tendsto p).eventually
        (lt_mem_nhds (by linarith [s3a_D zero_le_one hb.le] : (9 / 16 : ℝ) < sqNorm2 p.2))]
        with x hx; exact ho e x hx.le
    rw [(ev.iteratedFDeriv ℝ m).eq_of_nhds, z0 p, norm_zero]; exact hd.le
private lemma s3a_3 (H : s3a_b) {G : s3a_Q → ℝ} (gs : s3a_C G)
    (go : ∀ t z, (9 / 16 : ℝ) ≤ sqNorm2 z → G (t, z) = 0) (M : ℕ) {d : ℝ} (hd : 0 < d) :
    (∀ e, s3a_C (s3a_j H G e)) ∧
      ∃ n > 0, (∀ e, |e| < n → ∀ m ≤ M, ∀ p : s3a_Q, p.1 ∈ s3a_I →
        ‖iteratedFDeriv ℝ m (fun x => s3a_j H G e x - G x) p‖ ≤ d) ∧
        ∀ a, |a| < n → ∀ w, ‖s3a_c H a w - w‖ ≤ d := by
  obtain ⟨cs, c0, co, _, _⟩ := s3a_H H
  let D (e : ℝ) (p : s3a_Q) := s3a_j H G e p - G p
  have dj : s3a_C (fun q : ℝ × s3a_Q => D q.1 q.2) := by
    have q1 : s3a_C (fun q : ℝ × s3a_Q => q.2.1) := contDiff_fst.comp contDiff_snd
    have q2 : s3a_C (fun q : ℝ × s3a_Q => q.2.2) := contDiff_snd.comp contDiff_snd
    exact (((contDiff_fst.mul (s3a_y.1.comp q1)).mul (s3a_m.2.2.2.1.comp (H.d.comp q2))).add
      (gs.comp (q1.prodMk (cs.comp (((s3a_y.2.1.comp q1).neg.mul contDiff_fst).prodMk q2))))).sub
      (gs.comp contDiff_snd)
  have hm (m : ℕ) := s3a_2 m dj (fun x => by simp [D, s3a_j, c0]) (fun e x hx => by
    simp [D, s3a_j, s3a_n H (H.o x.2 (by linarith)), s3a_m.2.2.2.2.1 x.2 hx, co _ x.2 hx,
      go _ x.2 hx]) hd
  obtain ⟨n1, p1, h1⟩ : ∃ n > 0, ∀ e, |e| < n → ∀ m ≤ M, ∀ p : s3a_Q, p.1 ∈ s3a_I →
      ‖iteratedFDeriv ℝ m (D e) p‖ ≤ d := by
    induction M with
    | zero =>
     obtain ⟨n, p, h⟩ := hm 0
     exact ⟨n, p, fun e he m l => by obtain rfl := Nat.le_zero.mp l; exact h e he⟩
    | succ t ih =>
     obtain ⟨u, pu, hu⟩ := ih; obtain ⟨v, pv, hv⟩ := hm (t + 1)
     refine ⟨min u v, lt_min pu pv, fun e he m l => ?_⟩
     rcases eq_or_lt_of_le l with rfl | r
     · exact hv e (he.trans_le (min_le_right _ _))
     · exact hu e (he.trans_le (min_le_left _ _)) m (by omega)
  obtain ⟨n2, p2, cl⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod (isCompact_closedBall (0 : s3a_P) 1)).uniformContinuousOn_of_continuous
      (f := fun p : s3a_Q => s3a_c H p.1 p.2) cs.continuous.continuousOn) d hd
  refine ⟨fun e => by
      have h : s3a_C (D e) := dj.comp (contDiff_const.prodMk contDiff_id)
      simpa only [D, sub_add_cancel] using h.add gs,
    min n1 (min n2 1), lt_min p1 (lt_min p2 zero_lt_one),
    fun e he => h1 e (he.trans_le (min_le_left _ _)), fun a ha w => ?_⟩
  have a' := ha.trans_le (min_le_right _ _)
  by_cases hw : w ∈ closedBall (0 : s3a_P) 1
  · have a1 := abs_lt.mp (a'.trans_le (min_le_right _ _))
    have c := cl (a, w) ⟨⟨a1.1.le, a1.2.le⟩, hw⟩ (0, w) ⟨by norm_num, hw⟩
      (by simpa [Prod.dist_eq, Real.dist_eq] using a'.trans_le (min_le_left _ _))
    rw [c0, dist_eq_norm] at c; exact c.le
  · simp only [mem_closedBall, dist_zero_right, not_le] at hw
    rw [co a w (by linarith [s3a_D zero_le_one hw.le]), sub_self, norm_zero]; exact hd.le
private lemma s3a_4 (H : s3a_b) (a : ℝ) (w : s3a_P) :
    deriv (fun x => s3a_c H x w) a = s3a_a (s3a_k ∘ H.b) (s3a_c H a w) := by
  obtain ⟨_, _, _, hs, _, hd0, _⟩ := s3a_m; set u0 := H.b w; set u1 := s3a_i a u0
  have rd : HasDerivAt (fun x => s3a_i x u0) (s3a_a s3a_k u1) a := by
    rw [hd0 u1, show sqNorm2 u1 = sqNorm2 u0 by exact rot2_props.2.2.1 _ _]
    set k := s3a_w * s3a_u (sqNorm2 u0)
    have ha : HasDerivAt (fun x => s3a_w * x * s3a_u (sqNorm2 u0)) k a :=
      (((hasDerivAt_id a).const_mul s3a_w).mul_const
        (s3a_u (sqNorm2 u0))).congr_deriv (by simp [k])
    have c := (hasDerivAt_cos (s3a_w * a * s3a_u (sqNorm2 u0))).comp a ha
    have s := (hasDerivAt_sin (s3a_w * a * s3a_u (sqNorm2 u0))).comp a ha
    exact (((c.mul_const u0.1).sub (s.mul_const u0.2)).prodMk
      ((s.mul_const u0.1).add (c.mul_const u0.2))).congr_deriv
      (by dsimp [u1, s3a_i, rot2, k]; ext <;> dsimp <;> ring)
  have ch : deriv (fun x => s3a_c H x w) a = fderiv ℝ H.a u1 (s3a_a s3a_k u1) :=
    ((s3a_e H.c u1).comp_hasDerivAt a rd).deriv
  rw [ch]; exact s3a_V H.c H.d H.l H.r H.e (hs.differentiable (by simp)) u1
private lemma s3a_5 (H : s3a_b) (a : ℝ) (w u v : s3a_P) :
    s3a_g (fderiv ℝ (s3a_c H a) w u) (fderiv ℝ (s3a_c H a) w v) = s3a_g u v := by
  have rs : s3a_C (s3a_i a) :=
    s3a_rc (contDiff_const.mul (s3a_m.1.comp sqNorm2_contDiff)) contDiff_id
  have ch := ((s3a_e H.c (s3a_i a (H.b w))).comp w
    ((s3a_e rs (H.b w)).comp w (s3a_e H.d w))).fderiv
  change fderiv ℝ (s3a_c H a) w = _ at ch
  have ia : ∀ z u v, s3a_g (fderiv ℝ H.b z u) (fderiv ℝ H.b z v) = s3a_g u v := H.v.e
  rw [ch]; simp only [comp_apply, H.e, s3a_m.2.2.2.2.2.2, ia]
private lemma s3a_6 {C : s3a_Q → s3a_P} (hC : s3a_C C) (a r : ℝ) (w v : s3a_P) :
    fderiv ℝ C (a, w) (r, v) =
      r • deriv (fun x => C (x, w)) a + fderiv ℝ (fun y => C (a, y)) w v := by
  have d := s3a_e hC (a, w)
  have e1 : deriv (fun x => C (x, w)) a = fderiv ℝ C (a, w) (1, 0) :=
    (HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, w)) a d
      ((hasDerivAt_id' a).prodMk (hasDerivAt_const a w))).deriv
  have e2 : fderiv ℝ (fun y => C (a, y)) w v = fderiv ℝ C (a, w) (0, v) := by
    have h : HasFDerivAt (fun y => C (a, y)) _ w :=
      d.comp w ((hasFDerivAt_const a w).prodMk (hasFDerivAt_id w))
    rw [h.fderiv]; simp
  rw [e1, e2, ← map_smul, ← map_add]
  exact congrArg (fderiv ℝ C (a, w)) (by ext <;> simp)
private lemma s3a_7 {f g : s3a_P → ℝ} (hf : s3a_C f) (hg : s3a_C g) (c : ℝ) (w : s3a_P) :
    s3a_a (fun y => c * f y + g y) w = c • s3a_a f w + s3a_a g w := by
  have h : HasFDerivAt (fun y => c * f y + g y) _ w :=
    ((s3a_e hf w).const_mul c).add (s3a_e hg w)
  dsimp only [s3a_a]; rw [h.fderiv]; ext <;> simp; ring
private lemma s3a_8 (H : s3a_b) {G G1 : s3a_Q → ℝ} {F : ℝ → s3a_P → s3a_P} (gs : s3a_C G) (e : ℝ)
    (h1 : ∀ s ∈ s3a_I, ∀ w, G1 (s, w) = s3a_j H G e (s, w)) {z : s3a_P} {t : ℝ} (ht : t ∈ s3a_I)
    (fd : HasDerivAt (fun s => F s z) (s3a_a (fun w => G (t, w)) (F t z)) t) :
    HasDerivAt (fun s => s3a_c H (s3a_f s * e) (F s z))
      (s3a_a (fun w => G1 (t, w)) (s3a_c H (s3a_f t * e) (F t z))) t := by
  obtain ⟨_, _, Td, _, _, _⟩ := s3a_y; obtain ⟨cs, _, _, ci, _⟩ := s3a_H H
  set a := s3a_f t * e; set w0 := F t z
  have ca (b : ℝ) : s3a_C (s3a_c H b) :=
    show s3a_C ((fun p : s3a_Q => s3a_c H p.1 p.2) ∘ fun w : s3a_P => (b, w)) from
      cs.comp ((contDiff_const (c := b)).prodMk contDiff_id)
  have gt : s3a_C (fun y => G (t, y)) := gs.comp ((contDiff_const (c := t)).prodMk contDiff_id)
  have cr (w : s3a_P) : s3a_c H a (s3a_c H (-a) w) = w := by
    simpa only [neg_neg] using ci (-a) w
  have t2 := s3a_V (ca a) (ca (-a)) (ci a) cr (s3a_5 H a) (gt.differentiable (by simp)) w0
  have ge : (fun w => G1 (t, w)) = fun w => s3a_h t * e * (s3a_k ∘ H.b) w +
      ((fun y => G (t, y)) ∘ s3a_c H (-a)) w := funext fun w => by
    rw [h1 t ht w]; dsimp only [s3a_j, Function.comp_apply, a]; rw [neg_mul, mul_comm e]
  refine ((s3a_e cs (a, w0)).comp_hasDerivAt t (((Td t).mul_const e).prodMk fd)).congr_deriv ?_
  rw [s3a_6 cs, s3a_4, t2, ge, s3a_7 (s3a_m.2.2.2.1.comp H.d) (gt.comp (ca (-a)))]
private def s3a_A : Set s3a_P := {z | (1 / 16 : ℝ) < sqNorm2 z ∧ sqNorm2 z < 4 / 25}
private lemma s3a_J : IsOpen s3a_A :=
  (isOpen_lt continuous_const sqNorm2_contDiff.continuous).inter
    (isOpen_lt sqNorm2_contDiff.continuous continuous_const)
private abbrev s3a_B : Type := {t : (ℚ × ℚ) × (ℚ × ℚ) × ℚ // 0 < t.2.2 ∧
  ball ((t.1.1 : ℝ), (t.1.2 : ℝ)) t.2.2 ⊆ s3a_A ∧
  ball ((t.2.1.1 : ℝ), (t.2.1.2 : ℝ)) t.2.2 ⊆ s3a_A}
private structure s3a_S where
  H : s3a_b
  p : ℕ
  q : ℕ
  G : s3a_Q → ℝ
  F : ℝ → s3a_P → s3a_P
  z : ℕ → s3a_P
  m : ℕ → ℕ
  hq : 1 ≤ q
  cp : Nat.Coprime p q
  hf : ∀ w, sqNorm2 w ≤ 1 / 16 ∨ (4 / 25 : ℝ) ≤ sqNorm2 w → H.a w = w
  gs : s3a_C G
  gp : ∀ t w, G (t + s3a_w, w) = G (t, w)
  go : ∀ t w, (9 / 16 : ℝ) ≤ sqNorm2 w → G (t, w) = 0
  gt : ∀ t w, s3a_p t → G (t, w) = 0
  f0 : ∀ w, F 0 w = w
  fl : ∀ t w, 0 ≤ t → t ≤ 2 * π / 5 → F t w = w
  fo : ∀ t w, (9 / 16 : ℝ) ≤ sqNorm2 w → F t w = w
  fi : ∀ t ∈ s3a_I, ∀ w, sqNorm2 w < 9 / 16 → sqNorm2 (F t w) < 9 / 16
  fd : ∀ w t, t ∈ s3a_I → HasDerivAt (fun s => F s w) (s3a_a (fun y => G (t, y)) (F t w)) t
  fc : Continuous (fun x : s3a_Q => F x.1 x.2)
  fp : ∀ w, sqNorm2 w ≤ 1 / 2 → F s3a_w w = H.a (rot2 (s3a_w * (p / q)) (H.b w))
private noncomputable def s3a_W : s3a_S :=
  ⟨s3a_b.i, 0, 1, fun _ => 0, fun _ w => w, fun _ => (0, 0), fun _ => 0, le_rfl,
    Nat.coprime_zero_left 1 |>.mpr rfl, fun _ _ => rfl, contDiff_const, fun _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ h => h, fun w t _ => (hasDerivAt_const t w).congr_deriv (by simp [s3a_a]; rfl),
    continuous_snd, fun _ _ => by simp [s3a_b.i, rot2_props.1]⟩
private lemma s3a_9 {f : s3a_P → s3a_P} (fc : Continuous f)
    (fo : ∀ z, (9 / 16 : ℝ) ≤ sqNorm2 z → f z = z) (m : ℕ) {g0 : ℝ} (hg : 0 < g0) :
    ∃ d > 0, ∀ g : s3a_P → s3a_P, (∀ z, ‖g z - f z‖ ≤ d) → ∀ z, dist (g^[m] z) (f^[m] z) ≤ g0 := by
  induction m generalizing g0 with
  | zero => exact ⟨1, zero_lt_one, fun _ _ _ => by simp [hg.le]⟩
  | succ t ih =>
   obtain ⟨n, hn, cl⟩ := Metric.uniformContinuousOn_iff.mp
     ((isCompact_closedBall (0 : s3a_P) 2).uniformContinuousOn_of_continuous fc.continuousOn)
     (g0 / 2) (half_pos hg)
   let n1 := min (min (n / 2) (g0 / 2)) (1 / 2)
   obtain ⟨d, hd, hi⟩ := ih (lt_min (lt_min (half_pos hn) (half_pos hg)) (by norm_num) : 0 < n1)
   refine ⟨min d (g0 / 2), lt_min hd (half_pos hg), fun g gb z => ?_⟩
   rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
   set u := g^[t] z; set v := f^[t] z
   have uv : dist u v ≤ n1 := hi g (fun w => (gb w).trans (min_le_left _ _)) z
   have d1 : dist (g u) (f u) ≤ g0 / 2 := by
     rw [dist_eq_norm]; exact (gb u).trans (min_le_right _ _)
   have d2 : dist (f u) (f v) ≤ g0 / 2 := by
     have : n1 ≤ 1 / 2 := min_le_right _ _
     by_cases hv : v ∈ closedBall (0 : s3a_P) (5 / 4)
     · exact (cl u (by rw [mem_closedBall] at hv ⊢; linarith [dist_triangle u v 0]) v
         (closedBall_subset_closedBall (by norm_num) hv)
         (by linarith [uv.trans ((min_le_left _ _).trans (min_le_left _ _))])).le
     · simp only [mem_closedBall, dist_zero_right, not_le] at hv
       have nu : (3 / 4 : ℝ) ≤ ‖u‖ := by
         have := dist_triangle v u 0; simp only [dist_zero_right, dist_comm v u] at this; linarith
       have su := s3a_D (by norm_num : (0 : ℝ) ≤ 3 / 4) nu
       have sv := s3a_D (by norm_num : (0 : ℝ) ≤ 3 / 4) (by linarith : (3 / 4 : ℝ) ≤ ‖v‖)
       rw [fo u (by norm_num at su; linarith), fo v (by norm_num at sv; linarith)]
       exact uv.trans ((min_le_left _ _).trans (min_le_right _ _))
   exact (dist_triangle _ _ _).trans (by linarith)
private lemma s3a_mi {p q t : ℕ} (hq : 1 ≤ q) (cp : Nat.Coprime p q) (ht : t < q) :
    ∃ m, (m * p) % q = t := by
  have bz : (p : ℤ) * p.gcdA q + q * p.gcdB q = 1 := by
    simpa [cp.gcd_eq_one] using (Nat.gcd_eq_gcd_ab p q).symm
  refine ⟨t * (p.gcdA q % (q : ℤ)).toNat, ?_⟩
  conv_rhs => rw [← Nat.mod_eq_of_lt ht]
  apply Int.ofNat.inj
  change (((t * (p.gcdA q % (q : ℤ)).toNat * p) % q : ℕ) : ℤ) = ((t % q : ℕ) : ℤ)
  rw [Int.natCast_emod, Int.natCast_emod, Int.natCast_mul, Int.natCast_mul,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Nat.cast_ne_zero.mpr (by omega))), mul_assoc,
    Int.mul_emod, Int.mul_emod (p.gcdA q % q), Int.emod_emod, ← Int.mul_emod (p.gcdA q),
    mul_comm (p.gcdA q), show (p : ℤ) * p.gcdA q = 1 + q * -p.gcdB q by linarith,
    Int.add_mul_emod_self_left, ← Int.mul_emod, mul_one]
private lemma s3a_su (s : s3a_S) (H : s3a_b) (M : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ N : ℕ, 1 ≤ N ∧ let e : ℝ := 1 / (4 * (N : ℝ) * (s.q : ℝ) ^ 2)
      let G1 (x : s3a_Q) := s3a_j H s.G e (s3a_d x.1, x.2)
      let F1 (t : ℝ) (w : s3a_P) := s3a_c H (s3a_f t * e) (s.F t w)
      s3a_C G1 ∧ (∀ t w, G1 (t + s3a_w, w) = G1 (t, w)) ∧
        (∀ t w, (9 / 16 : ℝ) ≤ sqNorm2 w → G1 (t, w) = 0) ∧
        (∀ t w, s3a_p t → G1 (t, w) = 0) ∧ (∀ w, F1 0 w = w) ∧
        (∀ t w, 0 ≤ t → t ≤ 2 * π / 5 → F1 t w = w) ∧
        (∀ t w, (9 / 16 : ℝ) ≤ sqNorm2 w → F1 t w = w) ∧
        (∀ t ∈ s3a_I, ∀ w, sqNorm2 w < 9 / 16 → sqNorm2 (F1 t w) < 9 / 16) ∧
        (∀ w t, t ∈ s3a_I → HasDerivAt (fun r => F1 r w) (s3a_a (fun y => G1 (t, y)) (F1 t w)) t) ∧
        Continuous (fun x : s3a_Q => F1 x.1 x.2) ∧
        (∀ m ≤ M, ∀ x, ‖iteratedFDeriv ℝ m (G1 - s.G) x‖ ≤ d) ∧
        ∀ t ∈ s3a_I, ∀ w, ‖F1 t w - s.F t w‖ ≤ d := by
  have hp := pi_pos; obtain ⟨_, Ts, _, Tl, Th, Tb⟩ := s3a_y
  obtain ⟨cs, c0, co, _, cl⟩ := s3a_H H
  obtain ⟨bs, n, hn, db, cb⟩ := s3a_3 H s.gs s.go M hd
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / n)
  have Np : (0 : ℝ) < N := (div_pos zero_lt_one hn).trans hN
  have N1 : 1 ≤ N := Nat.pos_of_ne_zero fun z => by simp [z] at Np
  let e : ℝ := 1 / (4 * N * (s.q : ℝ) ^ 2)
  have qp : (0 : ℝ) < s.q := Nat.cast_pos.mpr s.hq; have ep : 0 < e := by positivity
  have q1 : (1 : ℝ) ≤ (s.q : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast s.hq)
  have el : e < n := (one_div_le_one_div_of_le Np (by nlinarith)).trans_lt
    ((div_lt_iff₀ Np).mpr (by linarith [(div_lt_iff₀ hn).mp hN]))
  have nr (t : ℝ) (w : s3a_P) (h : s3a_v t) : s3a_j H s.G e (t, w) = 0 := by
    have v0 : s3a_h t = 0 := h.elim (fun u => (Tl t u.2).1) fun u => (Th t u.1).1
    simp [s3a_j, v0, s.gt t _ (s3a_r h)]
  obtain ⟨p1, p2, p3, p4⟩ := s3a_1 (bs e) nr
  let G1 (x : s3a_Q) := s3a_j H s.G e (s3a_d x.1, x.2)
  have pk {f : s3a_Q → ℝ} (hf : ∀ t w, f (t + s3a_w, w) = f (t, w)) (t : ℝ) (w : s3a_P) (j : ℤ) :
      f (t + s3a_w * j, w) = f (t, w) := by
    induction j using Int.induction_on with
    | zero => simp
    | succ u ih =>
      push_cast at ih ⊢; rw [show t + s3a_w * (u + 1) = t + s3a_w * u + s3a_w by ring, hf, ih]
    | pred u ih =>
      push_cast at ih ⊢; rwa [← hf, show t + s3a_w * (-u - 1) + s3a_w = t + s3a_w * -u by ring]
  refine ⟨N, N1, p1, p2, fun t w h => by
      dsimp only [G1, s3a_j]; rw [s3a_n H (H.o w (by linarith)), s3a_m.2.2.2.2.1 w h,
        mul_zero, zero_add, co _ w h, s.go _ w h],
    p4, fun w => by dsimp; rw [(Tl 0 (by linarith)).2, zero_mul, s.f0, c0],
    fun t w u v => by dsimp; rw [(Tl t v).2, zero_mul, s.fl t w u v, c0],
    fun t w h => by dsimp; rw [s.fo t w h, co _ w h], fun t ht w h => cl _ _ (s.fi t ht w h),
    fun w t ht => s3a_8 (G1 := G1) H s.gs e p3 ht (s.fd w t ht),
    show Continuous ((fun p : s3a_Q => s3a_c H p.1 p.2) ∘
        fun x : s3a_Q => (s3a_f x.1 * e, s.F x.1 x.2)) from
      cs.continuous.comp (((Ts.continuous.comp continuous_fst).mul continuous_const).prodMk s.fc),
    fun m hm x => ?_, fun t ht w => cb _ (by
      rw [abs_of_nonneg (mul_nonneg (Tb t ht).1 ep.le)]
      exact (mul_le_of_le_one_left ep.le (Tb t ht).2).trans_lt el) _⟩
  set k := ⌊x.1 / s3a_w⌋; set r := s3a_d x.1; have ⟨r0, r1⟩ := s3a_G x.1
  have sh : (fun y : s3a_Q => (G1 - s.G) (y + (s3a_w * k, 0))) = G1 - s.G := by
    ext ⟨t, w⟩; simp [Pi.sub_apply, pk (f := G1) p2, pk s.gp]
  have nm := congrArg (fun f => ‖iteratedFDeriv ℝ m f (r, x.2)‖) sh
  rw [iteratedFDeriv_comp_add_right, show (r, x.2) + (s3a_w * k, (0 : s3a_P)) = x by
    exact Prod.ext (by dsimp [r, s3a_d]; ring) (add_zero _)] at nm
  change ‖iteratedFDeriv ℝ m (G1 - s.G) x‖ ≤ d; rw [nm]
  have ev : G1 - s.G =ᶠ[nhds (r, x.2)] fun y => s3a_j H s.G e y - s.G y := by
    rcases lt_or_ge (π / 5) r with l | l
    · filter_upwards [(s3a_x 0 s3a_w).mem_nhds ⟨by linarith, r1⟩] with y ⟨u, v⟩
      simp [Pi.sub_apply, G1, p3 y.1 ⟨u.le, v.le⟩]
    · filter_upwards [(s3a_x (-2 * π / 5) (2 * π / 5)).mem_nhds ⟨by linarith, by linarith⟩]
        with y ⟨u, v⟩
      have nz : s3a_v y.1 := Or.inl ⟨u, v.le⟩
      simp [Pi.sub_apply, G1, p4 y.1 y.2 (s3a_r nz), s.gt y.1 y.2 (s3a_r nz), nr y.1 y.2 nz]
  rw [(ev.iteratedFDeriv ℝ m).eq_of_nhds]; exact db e (by rwa [abs_of_pos ep]) m hm _ ⟨r0, r1.le⟩
private lemma s3a_nx (en : ℕ → s3a_B) (k : ℕ) (s : s3a_S) :
    ∃ s' : s3a_S, (∀ m ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ m (s'.G - s.G) x‖ ≤ (1 / 2 : ℝ) ^ (k + 10)) ∧
      (∀ t ∈ s3a_I, ∀ z, ‖s'.F t z - s.F t z‖ ≤ (1 / 2 : ℝ) ^ (k + 10)) ∧
      (∀ j < k, s'.z j = s.z j ∧ s'.m j = s.m j ∧
        dist ((s'.F s3a_w)^[s.m j] (s.z j)) ((s.F s3a_w)^[s.m j] (s.z j)) ≤
          (1 / 2 : ℝ) ^ (k + 3) * (en j).1.2.2) ∧
      s'.z k ∈ ball (((en k).1.1.1 : ℝ), ((en k).1.1.2 : ℝ)) (en k).1.2.2 ∧
      (s'.F s3a_w)^[s'.m k] (s'.z k) = (((en k).1.2.1.1 : ℝ), ((en k).1.2.1.2 : ℝ)) := by
  have ia {z : s3a_P} (hz : z ∈ s3a_A) : s.H.b z ∈ s3a_A := by
    by_contra n; simp only [s3a_A, mem_ofPred_eq, not_and_or, not_lt] at n
    have e := s.hf _ n; rw [s.H.r] at e; rw [← e] at n
    rcases n with h | h <;> linarith [hz.1, hz.2]
  set b := en k; let c1 : s3a_P := (b.1.1.1, b.1.1.2); let c2 : s3a_P := (b.1.2.1.1, b.1.2.1.2)
  let rk : ℝ := b.1.2.2; have rp : 0 < rk := Rat.cast_pos.mpr b.2.1
  let w2 := s.H.b c2; have a2 := ia (b.2.2.2 (mem_ball_self rp))
  let w0 := s.H.b c1; have a0 := ia (b.2.2.1 (mem_ball_self rp))
  obtain ⟨w1, a1, zw, wn⟩ : ∃ w ∈ s3a_A, s.H.a w ∈ ball c1 rk ∧ sqNorm2 w ≠ sqNorm2 w2 := by
    by_cases n : sqNorm2 w0 ≠ sqNorm2 w2
    · exact ⟨w0, a0, by simp [w0, s.H.r, rp], n⟩
    · push Not at n
      have ct : Continuous (fun t : ℝ => ((1 + t) * w0.1, (1 + t) * w0.2)) := by fun_prop
      have ev := (ct.tendsto 0).eventually ((s3a_J.inter
        ((isOpen_ball (x := c1) (ε := rk)).preimage s.H.c.continuous)).mem_nhds
          (by simpa [w0, s.H.r, rp] using a0))
      have mw : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
          0 < t ∧ ((1 + t) * w0.1, (1 + t) * w0.2) ∈ s3a_A ∩ (s.H.a ⁻¹' ball c1 rk) :=
        Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds ev)
      obtain ⟨t, tp, ti⟩ := mw.exists; refine ⟨_, ti.1, ti.2, ?_⟩
      rw [show sqNorm2 ((1 + t) * w0.1, (1 + t) * w0.2) = (1 + t) ^ 2 * sqNorm2 w0 by
        dsimp [sqNorm2]; ring, ← n]
      nlinarith [a0.1, sq_pos_of_pos tp]
  obtain ⟨hk, ⟨ke, kf⟩, kh⟩ := s3a_0 s.q s.hq w1 w2 a1 a2 wn
  let H1 := s.H.m hk.v
  have hf1 (z : s3a_P) (hz : sqNorm2 z ≤ 1 / 16 ∨ (4 / 25 : ℝ) ≤ sqNorm2 z) : H1.a z = z :=
    (congrArg s.H.a (s3a_n hk (kf z hz))).trans (s.hf z hz)
  have aj (r : ℕ) : ∃ d > 0, d ≤ (1 / 2 : ℝ) ^ (k + 10) ∧
      ∀ g : s3a_P → s3a_P, (∀ z, ‖g z - s.F s3a_w z‖ ≤ d) → ∀ j < r,
        dist (g^[s.m j] (s.z j)) ((s.F s3a_w)^[s.m j] (s.z j)) ≤
          (1 / 2 : ℝ) ^ (k + 3) * (en j).1.2.2 := by
    induction r with
    | zero => exact ⟨_, by positivity, le_rfl, by omega⟩
    | succ u ih =>
     obtain ⟨d1, p1, l1, h1⟩ := ih
     have ru : (0 : ℝ) < (en u).1.2.2 := Rat.cast_pos.mpr (en u).2.1
     obtain ⟨d2, p2, h2⟩ := s3a_9 (s.fc.comp (continuous_const.prodMk continuous_id))
       (s.fo s3a_w) (s.m u) (by positivity : 0 < (1 / 2 : ℝ) ^ (k + 3) * (en u).1.2.2)
     refine ⟨min d1 d2, lt_min p1 p2, (min_le_left _ _).trans l1, fun g hg j hj => ?_⟩
     rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | l
     · exact h2 g (fun z => (hg z).trans (min_le_right _ _)) (s.z j)
     · exact h1 g (fun z => (hg z).trans (min_le_left _ _)) j l
  obtain ⟨dA, dp, dl, di⟩ := aj k
  obtain ⟨N, hN, gs, gp, go, gt, f0, fl, fo, fi, fd, fc, gb, fb⟩ := s3a_su s H1 (k + 1) dp
  let p1 := 4 * N * s.q * s.p + 1; let q1 := 4 * N * s.q ^ 2
  have hq1 : 1 ≤ q1 := Nat.mul_pos (Nat.mul_pos (by norm_num) hN) (Nat.pow_pos s.hq)
  have cp1 : Nat.Coprime p1 q1 := by
    have c : Nat.Coprime p1 (4 * N * s.q) := by dsimp [p1]; rw [mul_comm (4 * N * s.q)]; simp
    simpa [q1, sq, mul_assoc] using c.mul_right (c.coprime_dvd_right (dvd_mul_left s.q _))
  set e : ℝ := 1 / (4 * N * (s.q : ℝ) ^ 2)
  set F1 : ℝ → s3a_P → s3a_P := fun t z => s3a_c H1 (s3a_f t * e) (s.F t z)
  have km (m : ℕ) (z : s3a_P) :
      hk.a (rot2 (s3a_w * (m / s.q)) z) = rot2 (s3a_w * (m / s.q)) (hk.a z) := by
    induction m with
    | zero => simp [rot2_props.1]
    | succ u ih => rw [show s3a_w * (((u + 1 : ℕ) : ℝ) / s.q) = s3a_w / s.q + s3a_w * (u / s.q) by
        push_cast; ring, ← rot2_props.2.1, ke, ih, rot2_props.2.1]
  have il {z : s3a_P} (hz : sqNorm2 z ≤ 1 / 2) : sqNorm2 (H1.b z) ≤ 1 / 2 := by
    by_contra g; push Not at g
    have o := hf1 _ (Or.inr (by linarith : (4 / 25 : ℝ) ≤ sqNorm2 (H1.b z)))
    rw [H1.r] at o; rw [← o] at g; linarith
  have fp (z : s3a_P) (hz : sqNorm2 z ≤ 1 / 2) :
      F1 s3a_w z = H1.a (rot2 (s3a_w * (p1 / q1)) (H1.b z)) := by
    dsimp [F1, s3a_c, s3a_i]
    rw [(s3a_y.2.2.2.2.1 s3a_w (by dsimp [s3a_w]; linarith [pi_pos])).2, one_mul, s.fp z hz]
    have hi : H1.b (s.H.a (rot2 (s3a_w * (s.p / s.q)) (s.H.b z))) =
        rot2 (s3a_w * (s.p / s.q)) (H1.b z) := by
      change hk.a (s.H.b (s.H.a _)) = _; rw [s.H.l, km]; rfl
    rw [hi, s3a_m.2.1 _ (by rw [rot2_props.2.2.1]; exact il hz), mul_one, rot2_props.2.1]; congr 2
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have : (s.q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := s.hq; omega)
    dsimp [e, p1, q1]; push_cast; field_simp; ring
  have it (m : ℕ) {z : s3a_P} (hz : sqNorm2 z ≤ 1 / 2) :
      (F1 s3a_w)^[m] z = H1.a (rot2 (s3a_w * (m * (p1 / q1))) (H1.b z)) := by
    induction m with
    | zero => simp [rot2_props.1, H1.r]
    | succ u ih =>
     rw [Function.iterate_succ_apply', ih]; set w := H1.a _
     have wl : sqNorm2 w ≤ 1 / 2 := by
       by_contra g; push Not at g
       have e1 : sqNorm2 (H1.b w) = sqNorm2 (H1.b z) := by dsimp [w]; rw [H1.l, rot2_props.2.2.1]
       rw [s3a_n H1 (hf1 w (Or.inr (by linarith)))] at e1; linarith [il hz]
     rw [fp w wl]; dsimp [w]; rw [H1.l, rot2_props.2.1]; congr 2; push_cast; ring
  let tg := (4 * s.q - 1) * N * s.q
  have tl : tg < q1 := by
    have := s.hq
    calc tg = (4 * s.q - 1) * (N * s.q) := by ring
      _ < 4 * s.q * (N * s.q) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos hN s.hq)
      _ = q1 := by dsimp [q1]; ring
  obtain ⟨mk, hmk⟩ := s3a_mi hq1 cp1 tl; let zk := s.H.a w1
  have ht : (F1 s3a_w)^[mk] zk = c2 := by
    have zl : sqNorm2 zk ≤ 1 / 2 := by
      by_contra g; push Not at g; have o := s3a_n s.H (s.H.o zk (by linarith))
      simp only [zk, s.H.l] at o; dsimp [zk] at g; rw [← o] at g; linarith [a1.2]
    rw [it mk zl, show H1.b zk = hk.a w1 by change hk.a (s.H.b (s.H.a w1)) = _; rw [s.H.l]]
    let d := mk * p1 / q1
    have dv : ((mk * p1 : ℕ) : ℝ) = ((q1 * d + tg : ℕ) : ℝ) := by
      rw [← hmk, Nat.div_add_mod]
    have sb : ((4 * s.q - 1 : ℕ) : ℝ) = 4 * s.q - 1 := by
      have := s.hq; rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have ca : (mk : ℝ) * p1 = q1 * d + (4 * s.q - 1) * N * s.q := by simpa [tg, sb] using dv
    have : (q1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have : (s.q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := s.hq; omega)
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show s3a_w * ((mk : ℝ) * (p1 / q1)) = -(π / (2 * s.q)) + 2 * π * (((d : ℤ) + 1 : ℤ) : ℝ) by
      rw [← mul_div_assoc, ca]; dsimp [q1, s3a_w]; push_cast; field_simp; ring,
      ← rot2_props.2.1, rot2_props.2.2.2.1, kh]
    change s.H.a (hk.b (hk.a w2)) = c2; rw [hk.l, s.H.r]
  exact ⟨⟨H1, p1, q1, _, F1, fun j => if j = k then zk else s.z j,
      fun j => if j = k then mk else s.m j, hq1, cp1, hf1, gs, gp, go, gt, f0, fl, fo, fi, fd, fc,
      fp⟩, fun m hm x => (gb m hm x).trans dl, fun t m z => (fb t m z).trans dl,
    fun j l => ⟨if_neg l.ne, if_neg l.ne, di _ (fb s3a_w ⟨s3a_o.le, le_rfl⟩) j l⟩,
    by simp only [↓reduceIte]; exact zw, by simp only [↓reduceIte]; exact ht⟩
private lemma s3a_fm (sq : ℕ → s3a_S)
    (fb : ∀ k, ∀ t ∈ s3a_I, ∀ z, ‖(sq (k + 1)).F t z - (sq k).F t z‖ ≤ (1 / 2 : ℝ) ^ (k + 10))
    (f0 : ∀ t z, (sq 0).F t z = z) {gL : s3a_Q → ℝ} (hg : s3a_C gL)
    (fu : TendstoUniformly (fun k => fderiv ℝ (sq k).G) (fderiv ℝ gL) atTop) :
    ∃ B : ℝ → s3a_P → s3a_P,
      (∀ t ∈ s3a_I, ∀ z, Tendsto (fun k => (sq k).F t z) atTop (nhds (B t z))) ∧
      (∀ t ∈ s3a_I, ∀ z, (9 / 16 : ℝ) ≤ sqNorm2 z → B t z = z) ∧
      (∀ t ∈ Icc 0 (2 * π / 5), ∀ z, B t z = z) ∧
      (∀ t ∈ Icc (8 * π / 5) s3a_w, ∀ z, B t z = B s3a_w z) ∧
      (∀ k z, dist (B s3a_w z) ((sq k).F s3a_w z) ≤ (1 / 2 : ℝ) ^ (k + 9)) ∧
      ∀ z t, 0 < t ∧ t < s3a_w →
        HasDerivAt (fun s => B s z) (s3a_a (fun w => gL (t, w)) (B t z)) t := by
  have hp := pi_pos; have wp := s3a_o; have hw : s3a_w = 2 * π := rfl
  have wm : s3a_w ∈ s3a_I := ⟨wp.le, le_rfl⟩
  have cs (t : ℝ) (z : s3a_P) : CauchySeq (fun k => if t ∈ s3a_I then (sq k).F t z else z) := by
    by_cases ht : t ∈ s3a_I
    · simp only [ht, ↓reduceIte]
      refine cauchySeq_of_le_geometric (1 / 2) ((1 / 2) ^ 10) (by norm_num) fun k => ?_
      rw [dist_comm, dist_eq_norm, show (1 / 2 : ℝ) ^ 10 * (1 / 2) ^ k = (1 / 2) ^ (k + 10) by
        rw [pow_add, mul_comm]]; exact fb k t ht z
    · simpa [ht] using cauchySeq_const z
  choose B hB using fun t z => cauchySeq_tendsto_of_complete (cs t z)
  have pt (t : ℝ) (ht : t ∈ s3a_I) (z : s3a_P) :
      Tendsto (fun k => (sq k).F t z) atTop (nhds (B t z)) := by simpa [ht] using hB t z
  have tl (k : ℕ) {t : ℝ} (ht : t ∈ s3a_I) (z : s3a_P) :
      dist (B t z) ((sq k).F t z) ≤ (1 / 2 : ℝ) ^ (k + 9) :=
    le_of_tendsto' (((pt t ht z).comp (tendsto_add_atTop_nat k)).dist tendsto_const_nhds)
      fun n => by
      simpa only [Function.comp_apply, add_comm n k, add_zero] using
        s3a_s (fun i => (sq (k + i)).F t z) (fun i => by
          rw [dist_eq_norm, ← Nat.add_assoc,
            show (1 / 2 : ℝ) ^ (k + 9) / 2 * (1 / 2) ^ i = (1 / 2) ^ (k + i + 10) by
              rw [show k + i + 10 = k + 9 + i + 1 by omega, pow_succ, pow_add]; ring]
          exact fb (k + i) t ht z) n
  have un (z : s3a_P) : TendstoUniformlyOn (fun k t => (sq k).F t z) (fun t => B t z) atTop s3a_I :=
    Metric.tendstoUniformlyOn_iff.mpr fun e he => ((s3a_z 9).eventually (gt_mem_nhds he)).mono
      fun k hk t ht => (tl k ht z).trans_lt hk
  have xe {K : s3a_Q → ℝ} (hK : s3a_C K) (s : ℝ) (w : s3a_P) : s3a_a (fun y => K (s, y)) w =
      (-(fderiv ℝ K (s, w) (0, (0, 1))), fderiv ℝ K (s, w) (0, (1, 0))) := by
    have d : HasFDerivAt (fun y => K (s, y)) _ w :=
      (s3a_e hK (s, w)).comp w ((hasFDerivAt_const s w).prodMk (hasFDerivAt_id w))
    simp [s3a_a, d.fderiv]
  have xc (k : ℕ) (z : s3a_P) :
      Continuous (fun s => s3a_a (fun y => (sq k).G (s, y)) ((sq k).F s z)) := by
    rw [funext fun s => xe (sq k).gs s ((sq k).F s z)]
    have c := ((sq k).gs.fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).continuous.comp
      (continuous_id.prodMk ((sq k).fc.comp (continuous_id.prodMk (continuous_const (y := z)))))
    exact (((apply ℝ ℝ _).continuous.comp c).neg).prodMk ((apply ℝ ℝ _).continuous.comp c)
  refine ⟨B, pt,
    fun t ht z h => tendsto_nhds_unique (pt t ht z)
      (by simpa only [fun k => (sq k).fo t z h] using tendsto_const_nhds),
    fun t ht z => tendsto_nhds_unique (pt t ⟨ht.1, by linarith [ht.2]⟩ z)
      (by simpa only [fun k => (sq k).fl t z ht.1 ht.2] using tendsto_const_nhds),
    fun t ht z => ?_, fun k z => tl k wm z, fun z t hm => ?_⟩
  · have eq (k : ℕ) : (sq k).F t z = (sq k).F s3a_w z := by
      have hd (s : ℝ) (hs : s ∈ Icc (8 * π / 5) s3a_w) : HasDerivAt (fun r => (sq k).F r z) 0 s :=
        ((sq k).fd z s ⟨by linarith [hs.1], hs.2⟩).congr_deriv (by
          simp [s3a_a, show (fun w => (sq k).G (s, w)) = fun _ => 0 by
            ext w; exact (sq k).gt s w (s3a_r (Or.inr ⟨hs.1, by linarith [hs.2]⟩))])
      exact Convex.is_const_of_fderivWithin_eq_zero (convex_Icc _ _)
        (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => by rw [(hd s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_Icc (by linarith) s hs)]; ext <;> simp) ht ⟨by linarith, le_rfl⟩
    exact tendsto_nhds_unique (pt t ⟨by linarith [ht.1], ht.2⟩ z)
      (by simpa [eq] using pt s3a_w wm z)
  · have du : TendstoUniformlyOn (fun k s => s3a_a (fun y => (sq k).G (s, y)) ((sq k).F s z))
        (fun s => s3a_a (fun y => gL (s, y)) (B s z)) atTop s3a_I := by
      rw [Metric.tendstoUniformlyOn_iff]; intro e he
      have bR {s : ℝ} (hs : s ∈ s3a_I) (k : ℕ) : ‖(sq k).F s z‖ ≤ ‖z‖ + 1 := by
        have d := s3a_s (fun i => (sq i).F s z) (c := 1) (fun i => by
          rw [dist_eq_norm]; exact (fb i s hs z).trans (by
            rw [pow_add, show (1 / 2 : ℝ) ^ 10 = 1 / 1024 by norm_num]
            linarith [show (0 : ℝ) ≤ (1 / 2) ^ i by positivity])) k
        rw [f0, dist_eq_norm] at d; linarith [norm_sub_norm_le ((sq k).F s z) z]
      obtain ⟨n, hn, cl⟩ := Metric.uniformContinuousOn_iff.mp
        ((isCompact_Icc.prod
          (isCompact_closedBall (0 : s3a_P) (‖z‖ + 1))).uniformContinuousOn_of_continuous
          (hg.fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast)).continuous.continuousOn)
        (e / 2) (half_pos he)
      filter_upwards [Metric.tendstoUniformly_iff.mp fu (e / 2) (half_pos he),
        Metric.tendstoUniformlyOn_iff.mp (un z) n hn] with k k1 k2 s hs
      rw [xe hg, xe (sq k).gs]
      have nx (U V : s3a_Q →L[ℝ] ℝ) :
          dist (-(U (0, (0, 1))), U (0, (1, 0))) (-(V (0, (0, 1))), V (0, (1, 0))) ≤ dist U V := by
        rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, dist_eq_norm]
        refine max_le ?_
          (by simpa [norm_sub_rev, Prod.norm_def] using (U - V).le_opNorm (0, (1, 0)))
        rw [show -U (0, (0, 1)) - -V (0, (0, 1)) = -((U - V) (0, (0, 1))) by
          simp only [sub_apply]; ring, norm_neg]
        simpa [Prod.norm_def] using (U - V).le_opNorm (0, (0, 1))
      have d1 : dist (fderiv ℝ gL (s, B s z)) (fderiv ℝ gL (s, (sq k).F s z)) < e / 2 :=
        cl _ ⟨hs, mem_closedBall_zero_iff.mpr (le_of_tendsto' (pt s hs z).norm (bR hs))⟩
          _ ⟨hs, mem_closedBall_zero_iff.mpr (bR hs k)⟩
          (by rw [Prod.dist_eq, dist_self]; exact max_lt hn (k2 s hs))
      exact (nx _ _).trans_lt ((dist_triangle _ _ _).trans_lt (by linarith [k1 (s, (sq k).F s z)]))
    have cl : ContinuousOn (fun s => s3a_a (fun y => gL (s, y)) (B s z)) s3a_I :=
      du.continuousOn (Frequently.of_forall fun k => (xc k z).continuousOn)
    have sb {s : ℝ} (hs : s ∈ s3a_I) : uIcc 0 s ⊆ s3a_I := by
      rw [uIcc_of_le hs.1]; exact fun r hr => ⟨hr.1, hr.2.trans hs.2⟩
    have ie (s : ℝ) (hs : s ∈ s3a_I) :
        B s z = z + ∫ r in (0 : ℝ)..s, s3a_a (fun y => gL (r, y)) (B r z) := by
      have ik (k : ℕ) : (sq k).F s z =
          z + ∫ r in (0 : ℝ)..s, s3a_a (fun y => (sq k).G (r, y)) ((sq k).F r z) := by
        have h := integral_eq_sub_of_hasDerivAt (fun r hr => (sq k).fd z r (sb hs hr))
          ((xc k z).intervalIntegrable 0 s)
        rw [(sq k).f0, eq_sub_iff_add_eq, add_comm] at h; exact h.symm
      have it :
          Tendsto (fun k => ∫ r in (0 : ℝ)..s, s3a_a (fun y => (sq k).G (r, y)) ((sq k).F r z))
          atTop (nhds (∫ r in (0 : ℝ)..s, s3a_a (fun y => gL (r, y)) (B r z))) := by
        rw [Metric.tendsto_atTop]; intro e he
        have np : 0 < e / (s3a_w + 1) := div_pos he (by positivity)
        obtain ⟨K, hK⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp du _ np)
        refine ⟨K, fun k hk => ?_⟩
        rw [dist_eq_norm, ← integral_sub ((xc k z).intervalIntegrable 0 s)
          ((cl.mono (sb hs)).intervalIntegrable)]
        have b := norm_integral_le_of_norm_le_const (C := e / (s3a_w + 1))
          (f := fun r => s3a_a (fun y => (sq k).G (r, y)) ((sq k).F r z) -
            s3a_a (fun y => gL (r, y)) (B r z)) fun r hr => by
          rw [uIoc_of_le hs.1] at hr; rw [← dist_eq_norm, dist_comm]
          exact (hK k hk r ⟨hr.1.le, hr.2.trans hs.2⟩).le
        rw [sub_zero, abs_of_nonneg hs.1] at b
        exact b.trans_lt ((mul_le_mul_of_nonneg_left hs.2 np.le).trans_lt
          ((mul_lt_mul_of_pos_left (by linarith) np).trans_eq
            (div_mul_cancel₀ e (by positivity))))
      exact tendsto_nhds_unique (pt s hs z) (by simpa [← ik] using it.const_add z)
    have ft := integral_hasDerivAt_right ((cl.mono (sb ⟨hm.1.le, hm.2.le⟩)).intervalIntegrable)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (cl.mono Ioo_subset_Icc_self) t hm)
      (cl.continuousAt (Icc_mem_nhds hm.1 hm.2))
    refine ((ft.const_add z).congr_of_eventuallyEq ?_).congr_deriv (by simp)
    filter_upwards [isOpen_Ioo.mem_nhds hm] with s hs; exact ie s ⟨hs.1.le, hs.2.le⟩
private lemma s3a_tr {en : ℕ → s3a_B} (he : Function.Surjective en) (sq : ℕ → s3a_S)
    {P : s3a_P → s3a_P} (tl : ∀ k z, dist (P z) ((sq k).F s3a_w z) ≤ (1 / 2 : ℝ) ^ (k + 9))
    (st : ∀ k j, j < k → (sq (k + 1)).z j = (sq k).z j ∧ (sq (k + 1)).m j = (sq k).m j ∧
      dist (((sq (k + 1)).F s3a_w)^[(sq k).m j] ((sq k).z j))
        (((sq k).F s3a_w)^[(sq k).m j] ((sq k).z j)) ≤ (1 / 2 : ℝ) ^ (k + 3) * (en j).1.2.2)
    (ht : ∀ k, (sq (k + 1)).z k ∈ ball (((en k).1.1.1 : ℝ), ((en k).1.1.2 : ℝ)) (en k).1.2.2 ∧
      ((sq (k + 1)).F s3a_w)^[(sq (k + 1)).m k] ((sq (k + 1)).z k) =
        (((en k).1.2.1.1 : ℝ), ((en k).1.2.1.2 : ℝ)))
    (pd : ∀ z, sqNorm2 z < 3 / 5 → sqNorm2 (P z) < 3 / 5) {F : s3a_P → ℝ}
    (fc : ContinuousOn F {z | sqNorm2 z < 3 / 5}) (fi : ∀ z, sqNorm2 z < 3 / 5 → F (P z) = F z)
    {u v : s3a_P} (hu : u ∈ s3a_A) (hv : v ∈ s3a_A) : F u = F v := by
  have pi (m : ℕ) : ∀ {z}, sqNorm2 z < 3 / 5 → F (P^[m] z) = F z := by
    induction m with
    | zero => intro _ _; rfl
    | succ n ih => intro z h; rw [Function.iterate_succ_apply, ih (pd z h), fi z h]
  by_contra ne; let e := |F u - F v| / 3
  have ep : 0 < e := div_pos (abs_pos.mpr (sub_ne_zero.mpr ne)) (by norm_num)
  have cf {z : s3a_P} (h : z ∈ s3a_A) := Metric.continuousAt_iff.mp (fc.continuousAt
    ((isOpen_lt sqNorm2_contDiff.continuous continuous_const).mem_nhds
      (by linarith [h.2] : sqNorm2 z < 3 / 5))) e ep
  obtain ⟨d1, p1, c1⟩ := cf hu; obtain ⟨d2, p2, c2⟩ := cf hv
  obtain ⟨r1, q1, b1⟩ := Metric.isOpen_iff.mp s3a_J u hu
  obtain ⟨r2, q2, b2⟩ := Metric.isOpen_iff.mp s3a_J v hv
  let r := min (min d1 d2) (min r1 r2)
  have rp : 0 < r := lt_min (lt_min p1 p2) (lt_min q1 q2)
  obtain ⟨rq, r0, r3⟩ := exists_rat_btwn (by linarith : (0 : ℝ) < r / 3)
  have qb (z : s3a_P) : ∃ q : ℚ × ℚ, ball ((q.1 : ℝ), (q.2 : ℝ)) rq ⊆ ball z r := by
    obtain ⟨x, x1, x2⟩ := exists_rat_btwn (by linarith : z.1 - rq < z.1 + rq)
    obtain ⟨y, y1, y2⟩ := exists_rat_btwn (by linarith : z.2 - rq < z.2 + rq)
    refine ⟨(x, y), fun w hw =>
      mem_ball.mpr ((dist_triangle w ((x : ℝ), (y : ℝ)) z).trans_lt ?_)⟩
    have : dist ((x : ℝ), (y : ℝ)) z < rq := by
      simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    linarith [mem_ball.mp hw]
  obtain ⟨a1, s1⟩ := qb u; obtain ⟨a2, s2⟩ := qb v
  have mr := min_le_right (min d1 d2) (min r1 r2); have ml := min_le_left (min d1 d2) (min r1 r2)
  let bk : s3a_B := ⟨(a1, a2, rq), by exact_mod_cast r0,
    s1.trans ((ball_subset_ball (mr.trans (min_le_left _ _))).trans b1),
    s2.trans ((ball_subset_ball (mr.trans (min_le_right _ _))).trans b2)⟩
  obtain ⟨j, hj⟩ := he bk; let zj := (sq (j + 1)).z j; let mj := (sq (j + 1)).m j
  have zi : zj ∈ ball ((a1.1 : ℝ), (a1.2 : ℝ)) rq := by simpa [zj, hj] using (ht j).1
  have zm (t : ℕ) : (sq (j + 1 + t)).z j = zj ∧ (sq (j + 1 + t)).m j = mj := by
    induction t with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih => have h := st (j + 1 + n) j (by omega); exact ⟨h.1.trans ih.1, h.2.1.trans ih.2⟩
  have pc : Continuous P := (Metric.tendstoUniformly_iff.mpr fun a ha =>
    ((s3a_z 9).eventually (gt_mem_nhds ha)).mono fun k hk z => (tl k z).trans_lt hk).continuous
    (Frequently.of_forall fun k => (sq k).fc.comp (continuous_const.prodMk continuous_id))
  have il (m : ℕ) : Tendsto (fun k => ((sq k).F s3a_w)^[m] zj) atTop (nhds (P^[m] zj)) := by
    induction m with
    | zero => exact tendsto_const_nhds
    | succ n ih =>
     simp only [Function.iterate_succ_apply']; rw [Metric.tendsto_atTop]; intro a ha
     obtain ⟨g, hg, cl⟩ := Metric.continuousAt_iff.mp pc.continuousAt (a / 2) (half_pos ha)
     obtain ⟨K, hK⟩ := eventually_atTop.mp
       ((ih.eventually (ball_mem_nhds _ hg)).and
         ((s3a_z 9).eventually (gt_mem_nhds (half_pos ha))))
     refine ⟨K, fun k hk => (dist_triangle _ (P (((sq k).F s3a_w)^[n] zj)) _).trans_lt ?_⟩
     have d := (tl k (((sq k).F s3a_w)^[n] zj)).trans_lt (hK k hk).2
     rw [dist_comm] at d; linarith [cl (hK k hk).1]
  have hl : dist (P^[mj] zj) ((a2.1 : ℝ), (a2.2 : ℝ)) ≤ (rq : ℝ) / 2 := by
    have h0 : ((sq (j + 1)).F s3a_w)^[mj] zj = ((a2.1 : ℝ), (a2.2 : ℝ)) := by
      have h := (ht j).2; rwa [hj] at h
    refine le_of_tendsto' (((il mj).comp (tendsto_add_atTop_nat (j + 1))).dist tendsto_const_nhds)
      fun t => ?_
    simpa only [Function.comp_apply, add_comm t (j + 1), add_zero, ← h0] using
      s3a_s (fun n => ((sq (j + 1 + n)).F s3a_w)^[mj] zj) (c := (rq : ℝ) / 2) (fun n => by
        have h := (st (j + 1 + n) j (by omega)).2.2; rw [(zm n).1, (zm n).2, hj] at h
        exact h.trans (by
          rw [show (rq : ℝ) / 2 / 2 * (1 / 2) ^ n = (1 / 2) ^ (n + 2) * rq by
            rw [pow_succ, pow_succ]; ring]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) r0.le)) t
  have u1 : |F zj - F u| < e := by
    simpa [Real.dist_eq] using c1 ((mem_ball.mp (s1 zi)).trans_le (ml.trans (min_le_left _ _)))
  have u2 : |F (P^[mj] zj) - F v| < e := by
    simpa [Real.dist_eq] using c2
      ((mem_ball.mp (s2 (mem_ball.mpr (by linarith)))).trans_le (ml.trans (min_le_right _ _)))
  rw [pi mj (by linarith [(bk.2.2.1 zi).2])] at u2
  rw [abs_sub_comm (F zj) (F u)] at u1
  have ee : e = |F u - F v| / 3 := rfl; linarith [abs_sub_le (F u) (F zj) (F v)]
private lemma exists_anosov_katok_hamiltonian :
    ∃ (G : ℝ × (ℝ × ℝ) → ℝ) (Φ : ℝ → ℝ × ℝ → ℝ × ℝ),
      ContDiff ℝ (⊤ : ℕ∞) G ∧ (∀ θ z, G (θ + 2 * Real.pi, z) = G (θ, z)) ∧
        (∀ θ z, (9 / 16 : ℝ) ≤ sqNorm2 z → G (θ, z) = 0) ∧ (∀ θ z, |G (θ, z)| ≤ 1 / 64) ∧
        (∀ θ z, |θ| ≤ Real.pi / 3 → G (θ, z) = 0 ∧ Φ θ z = z) ∧ (∀ z, Φ 0 z = z) ∧
        (∀ z, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          sqNorm2 z < 3 / 5 → sqNorm2 (Φ θ z) < 3 / 5) ∧
        (∀ z, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun s => Φ s z) (-(fderiv ℝ (fun w => G (θ, w)) (Φ θ z) (0, 1)),
            fderiv ℝ (fun w => G (θ, w)) (Φ θ z) (1, 0)) θ) ∧
        (∀ F : ℝ × ℝ → ℝ, ContinuousOn F {z | sqNorm2 z < 3 / 5} →
          (∀ z, sqNorm2 z < 3 / 5 → F (Φ (2 * Real.pi) z) = F z) →
          ∀ z₁ z₂, ((1 / 16 : ℝ) < sqNorm2 z₁ ∧ sqNorm2 z₁ < 4 / 25) →
            ((1 / 16 : ℝ) < sqNorm2 z₂ ∧ sqNorm2 z₂ < 4 / 25) → F z₁ = F z₂) := by
  have hp := pi_pos; have wp := s3a_o; have hw : s3a_w = 2 * π := rfl
  have wm : s3a_w ∈ s3a_I := ⟨wp.le, le_rfl⟩
  have : Nonempty s3a_B := by
    have hs : ball ((3 / 10 : ℝ), (0 : ℝ)) (1 / 100) ⊆ s3a_A := fun z h => by
      simp only [mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff, sub_zero, abs_lt] at h
      exact ⟨by dsimp [sqNorm2]; nlinarith, by dsimp [sqNorm2]; nlinarith⟩
    exact ⟨⟨((3 / 10, 0), (3 / 10, 0), 1 / 100), by norm_num, by push_cast; exact hs,
      by push_cast; exact hs⟩⟩
  have : Countable s3a_B := Subtype.countable
  obtain ⟨en, he⟩ := exists_surjective_nat s3a_B; choose nf hn using s3a_nx en
  let sq (k : ℕ) : s3a_S := Nat.rec s3a_W nf k
  obtain ⟨gL, hg, gu, fu⟩ := s3a_X (fun k => (sq k).G) (fun k => (sq k).gs) fun k => (hn k _).1
  have gt (t : ℝ) (z : s3a_P) (h : s3a_p t) : gL (t, z) = 0 :=
    tendsto_nhds_unique (gu.tendsto_at _)
      (by simpa only [fun k => (sq k).gt t z h] using tendsto_const_nhds)
  have gb (t : ℝ) (z : s3a_P) : |gL (t, z)| ≤ 1 / 64 :=
    le_of_tendsto' (gu.tendsto_at (t, z)).abs fun k => by
      have d := s3a_s (fun i => (sq i).G (t, z)) (c := 1 / 64) (fun i => by
        have b := (hn i (sq i)).1 0 (by omega) (t, z)
        rw [norm_iteratedFDeriv_zero, Pi.sub_apply, Real.norm_eq_abs, ← Real.dist_eq] at b
        refine b.trans ?_; rw [pow_add, mul_comm]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) k
      simpa [Real.dist_eq, sq, s3a_W] using d
  obtain ⟨B, pt, fo, fl, fh, tl, fd⟩ := s3a_fm sq (fun k => (hn k _).2.1) (fun _ _ => rfl) hg fu
  let F (t : ℝ) (z : s3a_P) : s3a_P := if t ≤ 0 then z else if t ≤ s3a_w then B t z else B s3a_w z
  have fi {t : ℝ} (ht : t ∈ s3a_I) (z : s3a_P) : F t z = B t z := by
    dsimp [F]; split_ifs with h1 h2
    · obtain rfl : t = 0 := le_antisymm h1 ht.1; exact (fl 0 ⟨le_rfl, by linarith⟩ z).symm
    · rfl
    · exact absurd ht.2 h2
  have sm (t : ℝ) (z : s3a_P) (ht : |t| ≤ π / 3) : gL (t, z) = 0 ∧ F t z = z := by
    have a := abs_le.mp ht; refine ⟨gt t z (s3a_r (Or.inl ⟨by linarith, by linarith⟩)), ?_⟩
    dsimp [F]; split_ifs with h1 h2; exacts [rfl, fl t ⟨by linarith, by linarith⟩ z, by linarith]
  have di (z : s3a_P) (t : ℝ) (ht : t ∈ s3a_I) (hz : sqNorm2 z < 3 / 5) :
      sqNorm2 (F t z) < 3 / 5 := by
    rw [fi ht]; by_cases h : (9 / 16 : ℝ) ≤ sqNorm2 z
    · rwa [fo t ht z h]
    · linarith [le_of_tendsto' (sqNorm2_contDiff.continuous.continuousAt.tendsto.comp (pt t ht z))
        fun k => ((sq k).fi t ht z (not_le.mp h)).le]
  refine ⟨gL, F, hg, fun t z => tendsto_nhds_unique (gu.tendsto_at (t + s3a_w, z))
      (by simpa only [fun k => (sq k).gp t z] using gu.tendsto_at (t, z)),
    fun t z h => tendsto_nhds_unique (gu.tendsto_at _)
      (by simpa only [fun k => (sq k).go t z h] using tendsto_const_nhds),
    gb, sm, fun z => if_pos le_rfl, di, fun z t ht => ?_,
    fun K kc ki u v h1 h2 => s3a_tr he sq tl (fun k => (hn k _).2.2.1) (fun k => (hn k _).2.2.2)
      (fun z h => by rw [← fi wm]; exact di z s3a_w wm h) kc
      (fun z h => by rw [← fi wm]; exact ki z h) h1 h2⟩
  change HasDerivAt (fun s => F s z) (s3a_a (fun w => gL (t, w)) (F t z)) t
  change t ∈ s3a_I at ht; rw [fi ht]
  have z0 {r : ℝ} (h : s3a_v r) : s3a_a (fun w => gL (r, w)) (B r z) = 0 := by
    simp [s3a_a, show (fun w => gL (r, w)) = fun _ => 0 by ext w; exact gt r w (s3a_r h)]
  rcases eq_or_lt_of_le ht.1 with rfl | l1
  · rw [z0 (Or.inl ⟨by linarith, by linarith⟩)]
    refine (hasDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds
      (⟨by linarith, by linarith⟩ : -π / 3 < (0 : ℝ) ∧ (0 : ℝ) < π / 3)]
      with s hs; exact (sm s z (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)).2
  · rcases lt_or_eq_of_le ht.2 with l2 | rfl
    · refine (fd z t ⟨l1, l2⟩).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨l1, l2⟩] with s hs; exact fi ⟨hs.1.le, hs.2.le⟩ z
    · rw [z0 (Or.inr ⟨by linarith, by linarith⟩)]
      refine (hasDerivAt_const s3a_w (B s3a_w z)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds (by linarith : 8 * π / 5 < s3a_w)] with s hs
      change 8 * π / 5 < s at hs
      dsimp [F]; rw [if_neg (by linarith)]; split_ifs with h; exacts [fh s ⟨hs.le, h⟩ z, rfl]
end
section
open Matrix Real Finset Set Metric Filter Submodule Module Function
open LinearMap (toContinuousLinearMap mk₂ flip_apply congr_fun
 injective_iff_surjective_of_finrank_eq_finrank)
open ContinuousLinearMap (apply coe_fst' coe_snd' coe_coe)
open Complex (I arg ofRealCLM)
open Eventually (of_forall)
private abbrev s3b_M := MatrixSpace
private abbrev s3b_Q := ℝ × ℝ
private abbrev s3b_f := canonicalSympForm
section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F]
private abbrev s3b_S (f : E → F) := ContDiff ℝ (⊤ : ℕ∞) f
private abbrev s3b_N (f : E → F) (x : E) := ContDiffAt ℝ (⊤ : ℕ∞) f x
private lemma s3b_h {f : E → F} (h : s3b_S f) (x : E) : HasFDerivAt f (fderiv ℝ f x) x :=
 (h.differentiable (by simp) x).hasFDerivAt
private lemma s3b_z1 {f : E → F} (h : ContDiff ℝ 1 f) (x : E) : HasFDerivAt f (fderiv ℝ f x) x :=
 (h.differentiable one_ne_zero x).hasFDerivAt
private lemma s3b_E {f g : E → F} {dg : E →L[ℝ] F} {x : E} (hg : HasFDerivAt g dg x)
 (he : ∀ᶠ y in nhds x, f y = g y) (u : E) : fderiv ℝ f x u = dg u :=
 congrArg (· u) (hg.congr_of_eventuallyEq he).fderiv
end
private lemma s3b_D {k : ℕ} : s3b_S (det : Matrix (Fin k) (Fin k) ℝ → ℝ) := contDiff_det_matrix
private lemma s3b_v {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] {f : E → F}
 (hf : Continuous f) {x : E} {s : Set F} (hs : s ∈ nhds (f x)) : ∀ᶠ y in nhds x, f y ∈ s :=
 (hf.tendsto x).eventually hs
private lemma s3b_n (n : ℕ) : IsSymplecticStructure n (s3b_f n) :=
 (factorizedTwoForm_isSymplectic transpose_one (by simp)
  (stdSympJ_props n).1 (stdSympJ_props n).2.2.2.2).1
private lemma s3b_x (n : ℕ) (U V : s3b_M n) : s3b_f n 0 U V = -s3b_f n 0 V U :=
 twoForm_skew (s3b_n n).2.1 0 U V
private lemma s3b_9 {n : ℕ} (b : s3b_M n →ₗ[ℝ] s3b_M n →ₗ[ℝ] ℝ)
 (hnd : ∀ U, (∀ V, b U V = 0) → U = 0) (l : s3b_M n →L[ℝ] ℝ) : ∃ U, ∀ W, b U W = l W := by
 have hi : Injective b := fun A B h => sub_eq_zero.mp
  (hnd (A - B) fun C => by simp [map_sub, congr_fun h C])
 obtain ⟨U, hU⟩ := (injective_iff_surjective_of_finrank_eq_finrank
  (Subspace.dual_finrank_eq (K := ℝ) (V := s3b_M n)).symm).mp hi l.toLinearMap
 exact ⟨U, congr_fun hU⟩
private lemma s3b_l {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
 M = ∑ i, ∑ j, M i j • single i j 1 := ext fun r c => by
 have hi (i) : (∑ j, if i = r ∧ j = c then M i j else 0) = if i = r then M i c else 0 := by
  by_cases h : i = r <;> simp [h]
 simp [Matrix.sum_apply, single_apply, hi]
private noncomputable def s3b_e {a b : Type*} [Fintype a] [Fintype b] (i : a) (j : b) :
 Matrix a b ℝ →L[ℝ] ℝ :=
 toContinuousLinearMap ⟨⟨fun M => M i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
private def s3b_s {m : ℕ} (A : s3b_M m) : ℝ := ∑ i, ∑ j, A i j ^ 2
private lemma s3b_j {m : ℕ} (A : s3b_M m) (i j) : A i j ^ 2 ≤ s3b_s A :=
 (single_le_sum (fun c _ => sq_nonneg (A i c)) (mem_univ j)).trans
  (single_le_sum (f := fun a => ∑ c, A a c ^ 2)
   (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))
private lemma s3b_r (m : ℕ) : s3b_S (s3b_s (m := m)) :=
 ContDiff.sum fun i _ => ContDiff.sum fun j _ => (s3b_e i j).contDiff.pow 2
private noncomputable def s3b_R {n : ℕ} (a : OneForm n) (ha : ∀ U, s3b_S fun X => a X U) :
 TwoForm n := fun X =>
 have h1 (A B W) : fderiv ℝ (fun Y => a Y (A + B)) X W =
   fderiv ℝ (fun Y => a Y A) X W + fderiv ℝ (fun Y => a Y B) X W :=
  s3b_E ((s3b_h (ha A) X).add (s3b_h (ha B) X)) (of_forall fun Y => map_add (a Y) A B) W
 have h2 (r : ℝ) (A W) : fderiv ℝ (fun Y => a Y (r • A)) X W = r * fderiv ℝ (fun Y => a Y A) X W :=
  s3b_E ((s3b_h (ha A) X).const_mul r) (of_forall fun Y => by simp) W
 mk₂ ℝ (fun U V => fderiv ℝ (fun Y => a Y V) X U - fderiv ℝ (fun Y => a Y U) X V)
  (fun _ _ _ => by rw [map_add, h1]; ring)
  (fun _ _ _ => by rw [map_smul, h2, smul_eq_mul, smul_eq_mul]; ring)
  (fun _ _ _ => by rw [h1, map_add]; ring)
  (fun _ _ _ => by rw [h2, map_smul, smul_eq_mul, smul_eq_mul]; ring)
private lemma s3b_i {a b : ℝ} {g : ℝ → ℝ} (hd : ∀ s ∈ Icc a b, HasDerivAt g 0 s) {x y : ℝ}
 (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : g x = g y := by
 have lt {u v} (h : u < v) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) : g u = g v := by
  have m {s} (hs : s ∈ Icc u v) : s ∈ Icc a b := ⟨hu.1.trans hs.1, hs.2.trans hv.2⟩
  obtain ⟨c, hc, e⟩ := exists_deriv_eq_slope g h
   (fun s hs => (hd s (m hs)).continuousAt.continuousWithinAt)
   (fun s hs => (hd s (m ⟨hs.1.le, hs.2.le⟩)).differentiableAt.differentiableWithinAt)
  rw [(hd c (m ⟨hc.1.le, hc.2.le⟩)).deriv, eq_div_iff (sub_ne_zero.mpr h.ne')] at e; linarith
 rcases lt_trichotomy x y with h | rfl | h
 · exact lt h hx hy
 · rfl
 · exact (lt h hy hx).symm
private noncomputable def s3b_4 {k : ℕ} (p : s3b_M k → s3b_M k) (a : OneForm k) : OneForm k :=
 fun X => (a (p X)).comp (fderiv ℝ p X).toLinearMap
private noncomputable def s3b_F {k : ℕ} (p : s3b_M k → s3b_M k) (w : TwoForm k) : TwoForm k :=
 fun X => (w (p X)).compl₁₂ (fderiv ℝ p X).toLinearMap (fderiv ℝ p X).toLinearMap
private lemma s3b_J {k : ℕ} {p : s3b_M k → s3b_M k} (hp : s3b_S p) {a : OneForm k}
 (ha : ∀ U, s3b_S fun X => a X U) {w : TwoForm k}
 (hw : ∀ X U V, w X U V = fderiv ℝ (fun Y => a Y V) X U - fderiv ℝ (fun Y => a Y U) X V) :
 (∀ U, s3b_S fun X => s3b_4 p a X U) ∧ ∀ X U V, s3b_F p w X U V =
  fderiv ℝ (fun Y => s3b_4 p a Y V) X U - fderiv ℝ (fun Y => s3b_4 p a Y U) X V := by
 have hg (i j) : s3b_S fun Z => p Z i j := (s3b_e i j).contDiff.comp hp
 have ge (i j Y B) : fderiv ℝ (fun Z => p Z i j) Y B = fderiv ℝ p Y B i j :=
  congrArg (· B) ((s3b_e i j).hasFDerivAt.comp Y (s3b_h hp Y)).fderiv
 have ex (Y B) : s3b_4 p a Y B =
   ∑ i, ∑ j, fderiv ℝ (fun Z => p Z i j) Y B * a (p Y) (single i j 1) := by
  change a (p Y) (fderiv ℝ p Y B) = _; conv_lhs => arg 2; rw [s3b_l (fderiv ℝ p Y B)]
  simp only [map_sum, map_smul, smul_eq_mul, ge]
 have hu (i j B) : s3b_S fun Y => fderiv ℝ (fun Z => p Z i j) Y B :=
  ((hg i j).fderiv_right (by simp)).clm_apply contDiff_const
 refine ⟨fun U => ?_, fun X U V => ?_⟩
 · rw [show (fun X => s3b_4 p a X U) = _ from funext fun Y => ex Y U]
   exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    (hu i j U).mul ((ha (single i j 1)).comp hp)
 have sy (i j) : fderiv ℝ (fun Y => fderiv ℝ (fun Z => p Z i j) Y V) X U =
   fderiv ℝ (fun Y => fderiv ℝ (fun Z => p Z i j) Y U) X V := by
  have hf := (hg i j).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have ap (A B) : fderiv ℝ (fun Y => fderiv ℝ (fun Z => p Z i j) Y A) X B =
    fderiv ℝ (fderiv ℝ (fun Z => p Z i j)) X B A :=
   congrArg (· B) ((apply ℝ ℝ A).hasFDerivAt.comp X (s3b_h hf X)).fderiv
  rw [ap V U, ap U V]; exact ((hg i j).contDiffAt.isSymmSndFDerivAt
   (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)).eq U V
 have pt (A B) : fderiv ℝ (fun Y => s3b_4 p a Y B) X A =
   (∑ i, ∑ j, fderiv ℝ (fun Y => fderiv ℝ (fun Z => p Z i j) Y B) X A * a (p X) (single i j 1)) +
   fderiv ℝ (fun Z => a Z (fderiv ℝ p X B)) (p X) (fderiv ℝ p X A) := by
  have hm (i j) : HasFDerivAt (fun Y => fderiv ℝ (fun Z => p Z i j) Y B *
    a (p Y) (single i j 1)) _ X := (s3b_h (hu i j B) X).mul
   ((s3b_h (ha (single i j 1)) (p X)).comp X (s3b_h hp X))
  have e1 := s3b_E (f := fun Y => s3b_4 p a Y B) (HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) =>
   HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) => hm i j)
   (of_forall fun Y => by rw [ex Y B]; simp only [Finset.sum_apply]) A
  have e2 := s3b_E (f := fun Z => a Z (fderiv ℝ p X B))
   (HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) => HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) =>
    (s3b_h (ha (single i j 1)) (p X)).const_mul (fderiv ℝ p X B i j)) (of_forall fun Z => by
    simp only [Finset.sum_apply]; change a Z _ = ∑ i, ∑ j, fderiv ℝ p X B i j * a Z (single i j 1)
    conv_lhs => arg 2; rw [s3b_l (fderiv ℝ p X B)]
    simp only [map_sum, map_smul, smul_eq_mul]) (fderiv ℝ p X A)
  refine e1.trans (Eq.trans ?_ (congrArg (_ + ·) e2.symm))
  simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
   smul_eq_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [ge i j X B]; exact (add_comm _ _).trans (congrArg (· + _) (mul_comm _ _))
 change w (p X) (fderiv ℝ p X U) (fderiv ℝ p X V) = _
 rw [pt U V, pt V U, hw, sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [sy i j]]; ring
private noncomputable def s3b_a : s3b_M 1 →L[ℝ] ℝ := (sqrt 2)⁻¹ • (s3b_e 0 0 + s3b_e 1 1)
private noncomputable def s3b_b : s3b_M 1 →L[ℝ] ℝ := (sqrt 2)⁻¹ • (s3b_e 1 0 - s3b_e 0 1)
private noncomputable def s3b_c : s3b_M 1 →L[ℝ] ℝ := (sqrt 2)⁻¹ • (s3b_e 0 0 - s3b_e 1 1)
private noncomputable def s3b_d : s3b_M 1 →L[ℝ] ℝ := (sqrt 2)⁻¹ • (s3b_e 1 0 + s3b_e 0 1)
private noncomputable def s3b_p (X : s3b_M 1) : ℝ := s3b_a X ^ 2 + s3b_b X ^ 2
private noncomputable def s3b_q (X : s3b_M 1) : ℝ := s3b_c X ^ 2 + s3b_d X ^ 2
private lemma s3b_7 : s3b_S s3b_p ∧ s3b_S s3b_q :=
 ⟨(s3b_a.contDiff.pow 2).add (s3b_b.contDiff.pow 2),
  (s3b_c.contDiff.pow 2).add (s3b_d.contDiff.pow 2)⟩
private lemma s3b_A (X : s3b_M 1) : s3b_a X = (X 0 0 + X 1 1) / sqrt 2 ∧
 s3b_b X = (X 1 0 - X 0 1) / sqrt 2 ∧ s3b_c X = (X 0 0 - X 1 1) / sqrt 2 ∧
 s3b_d X = (X 1 0 + X 0 1) / sqrt 2 :=
 ⟨(div_eq_inv_mul (X 0 0 + X 1 1) _).symm, (div_eq_inv_mul (X 1 0 - X 0 1) _).symm,
  (div_eq_inv_mul (X 0 0 - X 1 1) _).symm, (div_eq_inv_mul (X 1 0 + X 0 1) _).symm⟩
private lemma s3b_2 : (∀ X, 2 * X.det = s3b_p X - s3b_q X) ∧
 (∀ X, 0 < X.det → 0 < s3b_p X) ∧ (∀ U V, s3b_f 1 0 U V =
  -(s3b_a U * s3b_b V - s3b_a V * s3b_b U) + (s3b_c U * s3b_d V - s3b_c V * s3b_d U)) := by
 have s2 : sqrt 2 ≠ 0 := (sqrt_pos.mpr two_pos).ne'; have q2 : sqrt 2 ^ 2 = 2 := sq_sqrt two_pos.le
 have hd (X : s3b_M 1) : 2 * X.det = s3b_p X - s3b_q X := by
  obtain ⟨e1, e2, e3, e4⟩ := s3b_A X; rw [det_fin_two]
  simp only [s3b_p, s3b_q, e1, e2, e3, e4, div_pow, q2]; ring
 refine ⟨hd, fun X hX => by
  have := hd X; dsimp only [s3b_q] at this; nlinarith [sq_nonneg (s3b_c X), sq_nonneg (s3b_d X)],
  fun U V => ?_⟩
 have hs (f : Fin (2 * 1) → ℝ) : ∑ k, f k = f 0 + f 1 := Fin.sum_univ_two f
 have j0 : stdSympJ 1 0 0 = 0 ∧ stdSympJ 1 0 1 = 1 ∧ stdSympJ 1 1 0 = -1 ∧ stdSympJ 1 1 1 = 0 :=
  by simp [stdSympJ]
 obtain ⟨u1, u2, u3, u4⟩ := s3b_A U; obtain ⟨v1, v2, v3, v4⟩ := s3b_A V
 change (1 * U * stdSympJ 1 * V.transpose).trace = _
 simp only [one_mul, trace, Matrix.diag_apply, mul_apply, transpose_apply, hs, j0.1, j0.2.1,
  j0.2.2.1, j0.2.2.2, u1, u2, u3, u4, v1, v2, v3, v4]; field_simp [s2]; rw [q2]; ring
private noncomputable def s3b_m (c t : ℝ) (z : s3b_Q) : s3b_M 1 :=
 let r := sqrt (2 * c + sqNorm2 z); let w := rot2 t z
 of fun i j => if i = 0 ∧ j = 0 then (r * cos t + w.1) / sqrt 2
  else if i = 0 ∧ j = 1 then (w.2 - r * sin t) / sqrt 2
  else if i = 1 ∧ j = 0 then (r * sin t + w.2) / sqrt 2 else (r * cos t - w.1) / sqrt 2
private noncomputable def s3b_P (p : s3b_Q × s3b_Q) : s3b_M 1 := s3b_m p.1.1 p.1.2 p.2
private noncomputable def s3b_z (X : s3b_M 1) : s3b_Q :=
 ((s3b_a X * s3b_c X + s3b_b X * s3b_d X) / sqrt (s3b_p X),
  (s3b_a X * s3b_d X - s3b_b X * s3b_c X) / sqrt (s3b_p X))
private lemma s3b_5 {c : ℝ} (hc : 0 < c) (z : s3b_Q) : 0 < 2 * c + sqNorm2 z := by
 dsimp only [sqNorm2]; nlinarith [sq_nonneg z.1, sq_nonneg z.2]
private lemma s3b_3 (c t : ℝ) (z : s3b_Q) (hp : 0 < 2 * c + sqNorm2 z) :
 let X := s3b_m c t z; let r := sqrt (2 * c + sqNorm2 z)
  s3b_a X = r * cos t ∧ s3b_b X = r * sin t ∧ (s3b_c X, s3b_d X) = rot2 t z ∧ X.det = c := by
 intro X r; have s2 : sqrt 2 ≠ 0 := (sqrt_pos.mpr two_pos).ne'
 have h0 : (0 : Fin (2 * 1)) ≠ 1 := fun h => by simpa using congrArg Fin.val h
 obtain ⟨u1, u2, u3, u4⟩ := s3b_A X; have e0 : X 0 0 = (r * cos t + (rot2 t z).1) / sqrt 2 := rfl
 have n1 {p} : ¬((1 : Fin 2) = 0 ∧ p) := fun h => h0 h.1.symm
 have e1 : X 0 1 = ((rot2 t z).2 - r * sin t) / sqrt 2 := by
  dsimp only [X, s3b_m, of_apply]; rw [if_neg fun h => h0 h.2.symm, if_pos ⟨rfl, rfl⟩]
 have e2 : X 1 0 = (r * sin t + (rot2 t z).2) / sqrt 2 := by
  dsimp only [X, s3b_m, of_apply]; rw [if_neg n1, if_neg n1, if_pos ⟨rfl, rfl⟩]
 have e3 : X 1 1 = (r * cos t - (rot2 t z).1) / sqrt 2 := by
  dsimp only [X, s3b_m, of_apply]; rw [if_neg n1, if_neg n1, if_neg fun h => h0 h.2.symm]
 have q2 : sqrt 2 ^ 2 = 2 := sq_sqrt two_pos.le
 have h1 : s3b_a X = r * cos t := by rw [u1, e0, e3]; field_simp [s2]; rw [q2]; ring
 have h2 : s3b_b X = r * sin t := by rw [u2, e2, e1]; field_simp [s2]; rw [q2]; ring
 have h3 : (s3b_c X, s3b_d X) = rot2 t z := Prod.ext
  (by rw [u3, e0, e3]; field_simp [s2]; rw [q2]; ring)
  (by rw [u4, e2, e1]; field_simp [s2]; rw [q2]; ring)
 have hm : s3b_q X = sqNorm2 z := (congrArg sqNorm2 h3).trans (rot2_props.2.2.1 t z)
 have hr : s3b_p X = 2 * c + sqNorm2 z := by
  rw [s3b_p, h1, h2, show (r * cos t) ^ 2 + (r * sin t) ^ 2 = r ^ 2 * (sin t ^ 2 + cos t ^ 2)
   by ring, sin_sq_add_cos_sq, mul_one]; exact sq_sqrt hp.le
 exact ⟨h1, h2, h3, by linarith [s3b_2.1 X]⟩
private lemma s3b_1 : (∀ c t z, s3b_m c (t + 2 * π) z = s3b_m c t z) ∧
 (∀ c t z, 0 < c → s3b_z (s3b_m c t z) = z) ∧ (∀ X, 0 < X.det → sqNorm2 (s3b_z X) = s3b_q X) ∧
 (∀ X, 0 < X.det → s3b_N s3b_z X) ∧ (∀ p, 0 < p.1.1 → s3b_N s3b_P p) := by
 refine ⟨fun c t z => ?_, fun c t z hc => ?_, fun X hX => ?_, fun X hX => ?_, fun p hc => ?_⟩
 · simp only [s3b_m, cos_add_two_pi, sin_add_two_pi, ← rot2_props.2.1 t (2 * π) z,
    show rot2 (2 * π) z = z by simpa using rot2_props.2.2.2.1 1 z]
 · have hp := s3b_5 hc z; obtain ⟨ha, hb, hw, _⟩ := s3b_3 c t z hp
   have wc : s3b_c (s3b_m c t z) = (rot2 t z).1 := congrArg Prod.fst hw
   have wd : s3b_d (s3b_m c t z) = (rot2 t z).2 := congrArg Prod.snd hw
   set r := sqrt (2 * c + sqNorm2 z); have rp := sqrt_pos.mpr hp; have rn := rp.ne'
   have sc := sin_sq_add_cos_sq t
   have sr : sqrt (s3b_p (s3b_m c t z)) = r := by
    rw [show s3b_p (s3b_m c t z) = r ^ 2 by rw [s3b_p, ha, hb]; linear_combination r ^ 2 * sc,
     sqrt_sq rp.le]
   dsimp only [s3b_z]; rw [sr, ha, hb, wc, wd]; dsimp only [rot2]
   ext <;> dsimp only <;> rw [div_eq_iff rn] <;>
    [linear_combination r * z.1 * sc; linear_combination r * z.2 * sc]
 · have rp := s3b_2.2.1 X hX; have rn := rp.ne'
   dsimp only [sqNorm2, s3b_z, s3b_q]; rw [div_pow, div_pow, sq_sqrt rp.le]
   dsimp only [s3b_p] at rn ⊢; field_simp [rn]; ring
 · have rp := s3b_2.2.1 X hX; have sr := (s3b_7.1.contDiffAt (x := X)).sqrt rp.ne'
   have rn := (sqrt_pos.mpr rp).ne'
   have sa : s3b_S s3b_a := s3b_a.contDiff; have sb : s3b_S s3b_b := s3b_b.contDiff
   exact (((sa.mul s3b_c.contDiff).add (sb.mul s3b_d.contDiff)).contDiffAt.div sr rn).prodMk
    (((sa.mul s3b_d.contDiff).sub (sb.mul s3b_c.contDiff)).contDiffAt.div sr rn)
 · have hr : s3b_N (fun q : s3b_Q × s3b_Q => sqrt (2 * q.1.1 + sqNorm2 q.2)) p :=
    (((contDiff_const.mul (contDiff_fst.comp contDiff_fst)).add
     (sqNorm2_contDiff.comp contDiff_snd)).contDiffAt).sqrt (s3b_5 hc p.2).ne'
   have ht : s3b_S fun q : s3b_Q × s3b_Q => q.1.2 := contDiff_snd.comp contDiff_fst
   have ca := hr.mul (contDiff_cos.comp ht).contDiffAt
   have cb := hr.mul (contDiff_sin.comp ht).contDiffAt
   have cw := rot2_props.2.2.2.2.contDiffAt.comp p (ht.prodMk contDiff_snd).contDiffAt
   have w1 := contDiff_fst.contDiffAt.comp p cw; have w2 := contDiff_snd.contDiffAt.comp p cw
   exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => by
    fin_cases i <;> fin_cases j
    · exact (ca.add w1).div_const _
    · exact (w2.sub cb).div_const _
    · exact (cb.add w2).div_const _
    · exact (ca.sub w1).div_const _
private lemma s3b_y {X : s3b_M 1} (hX : 0 < X.det) :
 let t := arg ((s3b_a X : ℂ) + (s3b_b X : ℂ) * I)
 s3b_m X.det t (s3b_z X) = X ∧ (1 / 2 * sqrt (s3b_p X) < s3b_a X → |t| < π / 3) := by
 let z : ℂ := (s3b_a X : ℂ) + (s3b_b X : ℂ) * I; intro t
 have rp := s3b_2.2.1 X hX; have srp := sqrt_pos.mpr rp; have rn := srp.ne'
 have hn : ‖z‖ = sqrt (s3b_p X) := by
  rw [← show ‖z‖ ^ 2 = s3b_p X from (Complex.normSq_eq_norm_sq z).symm.trans
   (Complex.normSq_add_mul_I _ _), sqrt_sq (norm_nonneg z)]
 have mc : sqrt (s3b_p X) * cos t = s3b_a X := by rw [← hn, Complex.norm_mul_cos_arg]; simp [z]
 have ms : sqrt (s3b_p X) * sin t = s3b_b X := by rw [← hn, Complex.norm_mul_sin_arg]; simp [z]
 have hr : 2 * X.det + sqNorm2 (s3b_z X) = s3b_p X := by
  rw [s3b_1.2.2.1 X hX, s3b_2.1 X]; ring
 obtain ⟨ca, cb, cm, _⟩ := s3b_3 X.det t (s3b_z X) (by linarith)
 refine ⟨?_, fun hc => ?_⟩
 · rw [hr] at ca cb
   have c1 : cos t = s3b_a X / sqrt (s3b_p X) := by rw [eq_div_iff rn, mul_comm, mc]
   have s1 : sin t = s3b_b X / sqrt (s3b_p X) := by rw [eq_div_iff rn, mul_comm, ms]
   have me : rot2 t (s3b_z X) = (s3b_c X, s3b_d X) := by
    dsimp only [rot2, s3b_z]; rw [c1, s1]
    ext <;> dsimp only <;> field_simp [rn] <;> rw [sq_sqrt rp.le, s3b_p] <;> ring
   rw [me] at cm; have s2 : sqrt 2 ≠ 0 := (sqrt_pos.mpr two_pos).ne'
   obtain ⟨u1, u2, u3, u4⟩ := s3b_A (s3b_m X.det t (s3b_z X)); obtain ⟨v1, v2, v3, v4⟩ := s3b_A X
   have k {x y} (h : x / sqrt 2 = y / sqrt 2) : x = y := (div_left_inj' s2).mp h
   have e1 := k (u1.symm.trans ((ca.trans mc).trans v1))
   have e2 := k (u2.symm.trans ((cb.trans ms).trans v2))
   have e3 := k (u3.symm.trans ((congrArg Prod.fst cm).trans v3))
   have e4 := k (u4.symm.trans ((congrArg Prod.snd cm).trans v4))
   exact ext fun i j => by fin_cases i <;> fin_cases j <;> (dsimp at *; linarith)
 · have h2 : |t| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr (by dsimp [z]; simp; linarith)
   by_contra hg; push Not at hg
   have hl := strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [pi_pos]⟩
    ⟨by linarith [pi_pos], h2.trans (by linarith [pi_pos])⟩ hg
   rw [cos_abs, cos_pi_div_three] at hl; nlinarith
private noncomputable def s3b_t (X : s3b_M 1) : s3b_M 1 →ₗ[ℝ] ℝ :=
 if X.det ≤ 1 / 2 then 0 else (s3b_p X)⁻¹ • (s3b_a X • s3b_b.toLinearMap -
  s3b_b X • s3b_a.toLinearMap)
private lemma s3b_K (c t : ℝ) (z : s3b_Q) (hc : 1 / 2 < c) (u v : s3b_Q × s3b_Q) :
 let o := ((c, t), z); let D := fderiv ℝ s3b_P o
  fderiv ℝ det (s3b_P o) (D u) = u.1.1 ∧ s3b_f 1 (s3b_P o) (D u) (D v) =
   -(u.1.1 * v.1.2 - v.1.1 * u.1.2) + (u.2.1 * v.2.2 - v.2.1 * u.2.2) ∧
   s3b_t (s3b_P o) (D u) = u.1.2 := by
 intro o D; have c0 : 0 < c := by linarith
 have hp := s3b_5 c0 z; obtain ⟨ha, hb, _, H⟩ := s3b_3 c t z hp
 have pd := ((s3b_1.2.2.2.2 o c0).differentiableAt (by simp)).hasFDerivAt
 let f1 := ContinuousLinearMap.fst ℝ s3b_Q s3b_Q; let p1 := ContinuousLinearMap.fst ℝ ℝ ℝ
 let f2 := ContinuousLinearMap.snd ℝ s3b_Q s3b_Q; let p2 := ContinuousLinearMap.snd ℝ ℝ ℝ
 let lc := p1.comp f1; let lt := p2.comp f1; let lu := p1.comp f2; let lv := p2.comp f2
 have ep : ∀ᶠ q : s3b_Q × s3b_Q in nhds o, 0 < 2 * q.1.1 + sqNorm2 q.2 :=
  (s3b_v lc.continuous (lt_mem_nhds c0)).mono fun q hq => s3b_5 hq q.2
 have T : fderiv ℝ det (s3b_P o) (D u) = u.1.1 :=
  (congrArg (· u) ((s3b_h s3b_D (s3b_P o)).comp o pd).fderiv.symm).trans
   (s3b_E lc.hasFDerivAt (ep.mono fun q hq => (s3b_3 q.1.1 q.1.2 q.2 hq).2.2.2) u)
 set r := sqrt (2 * c + sqNorm2 z); have rn := (sqrt_pos.mpr hp).ne'; have sc := sin_sq_add_cos_sq t
 have hl (x : s3b_Q × s3b_Q) : let dr := (x.1.1 + z.1 * x.2.1 + z.2 * x.2.2) / r
   s3b_a (D x) = dr * cos t - r * sin t * x.1.2 ∧ s3b_b (D x) = dr * sin t + r * cos t * x.1.2 ∧
   s3b_c (D x) = cos t * x.2.1 - sin t * x.2.2 - (sin t * z.1 + cos t * z.2) * x.1.2 ∧
   s3b_d (D x) = sin t * x.2.1 + cos t * x.2.2 + (cos t * z.1 - sin t * z.2) * x.1.2 := by
  intro dr
  have hq : HasFDerivAt (fun q : s3b_Q × s3b_Q => 2 * q.1.1 + sqNorm2 q.2) _ o :=
   (((lc.hasFDerivAt (x := o)).const_mul 2).add ((lu.hasFDerivAt.mul lu.hasFDerivAt).add
    (lv.hasFDerivAt.mul lv.hasFDerivAt))).congr_of_eventuallyEq
    (of_forall fun _ => by dsimp [sqNorm2, lc, lu, lv, f1, f2, p1, p2]; ring)
  have dr' : HasFDerivAt (fun q : s3b_Q × s3b_Q => sqrt (2 * q.1.1 + sqNorm2 q.2))
    (r⁻¹ • (lc + z.1 • lu + z.2 • lv)) o :=
   ((hasDerivAt_sqrt hp.ne').comp_hasFDerivAt o hq).congr_fderiv (ContinuousLinearMap.ext fun w =>
    by simp [lc, lu, lv, f1, f2, p1, p2, o, r]; ring)
  have hc' := (hasDerivAt_cos t).comp_hasFDerivAt o lt.hasFDerivAt
  have hs' := (hasDerivAt_sin t).comp_hasFDerivAt o lt.hasFDerivAt
  have hL (L : s3b_M 1 →L[ℝ] ℝ) {g dg} (hg : HasFDerivAt g dg o)
    (he : ∀ᶠ q in nhds o, L (s3b_P q) = g q) : L (D x) = dg x :=
   (congrArg (· x) (L.hasFDerivAt.comp o pd).fderiv.symm).trans (s3b_E hg he x)
  have cr : sqrt (2 * o.1.1 + sqNorm2 o.2) = r := rfl
  have mc (q : s3b_Q × s3b_Q) := s3b_3 q.1.1 q.1.2 q.2
  exact ⟨by rw [hL s3b_a (dr'.mul hc') (ep.mono fun q h => (mc q h).1)]
            simp [lc, lt, lu, lv, f1, f2, p1, p2, cr, o, dr, div_eq_inv_mul]; ring,
   by rw [hL s3b_b (dr'.mul hs') (ep.mono fun q h => (mc q h).2.1)]
      simp [lc, lt, lu, lv, f1, f2, p1, p2, cr, o, dr, div_eq_inv_mul]; ring,
   by rw [hL s3b_c ((hc'.mul lu.hasFDerivAt).sub (hs'.mul lv.hasFDerivAt))
       (ep.mono fun q h => congrArg Prod.fst (mc q h).2.2.1)]
      simp [lt, lu, lv, f1, f2, p1, p2, o]; ring,
   by rw [hL s3b_d ((hs'.mul lu.hasFDerivAt).add (hc'.mul lv.hasFDerivAt))
       (ep.mono fun q h => congrArg Prod.snd (mc q h).2.2.1)]
      simp [lt, lu, lv, f1, f2, p1, p2, o]; ring⟩
 refine ⟨T, ?_, ?_⟩
 · change s3b_f 1 0 (D u) (D v) = _; rw [s3b_2.2.2]
   obtain ⟨a1, b1, c1, d1⟩ := hl u; obtain ⟨a2, b2, c2, d2⟩ := hl v
   rw [a1, b1, c1, d1, a2, b2, c2, d2]
   set A := u.1.1 + z.1 * u.2.1 + z.2 * u.2.2; set B := v.1.1 + z.1 * v.2.1 + z.2 * v.2.2
   rw [show (A / r * cos t - r * sin t * u.1.2) * (B / r * sin t + r * cos t * v.1.2) -
    (B / r * cos t - r * sin t * v.1.2) * (A / r * sin t + r * cos t * u.1.2) =
    (sin t ^ 2 + cos t ^ 2) * (r * (A / r) * v.1.2 - r * (B / r) * u.1.2) by ring,
    sc, one_mul, mul_div_cancel₀ _ rn, mul_div_cancel₀ _ rn]; dsimp only [A, B]
   linear_combination (u.2.1 * v.2.2 - v.2.1 * u.2.2 +
    (z.1 * u.2.1 + z.2 * u.2.2) * v.1.2 - (z.1 * v.2.1 + z.2 * v.2.2) * u.1.2) * sc
 · change (s3b_P o).det = c at H; obtain ⟨da, db, _, _⟩ := hl u
   simp only [s3b_t, H, if_neg (not_le.mpr hc), LinearMap.smul_apply, LinearMap.sub_apply,
    coe_coe, smul_eq_mul, show s3b_p (s3b_P o) = r ^ 2 by
     dsimp [s3b_p, s3b_P]; rw [ha, hb]; linear_combination r ^ 2 * sc]
   dsimp only [s3b_P] at da db ⊢; rw [ha, hb, da, db]
   set A := u.1.1 + z.1 * u.2.1 + z.2 * u.2.2
   rw [show r * cos t * (A / r * sin t + r * cos t * u.1.2) -
    r * sin t * (A / r * cos t - r * sin t * u.1.2) = r ^ 2 * (sin t ^ 2 + cos t ^ 2) * u.1.2
    by ring, sc, mul_one, inv_mul_cancel_left₀ (pow_ne_zero 2 rn)]
private lemma s3b_O : ∃ (W : ℝ) (q : ℝ → ℝ), 1 ≤ W ∧ s3b_S q ∧
 (∀ x, x ≤ 1 ∨ 3 + 2 * W ≤ x → q x = 0) ∧ (∀ x, 1 + W ≤ x ∧ x ≤ 3 + W → q x = 1) ∧
 ∀ c, |deriv q c| ≤ 1 := by
 obtain ⟨t0, _, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (zero_le_one' ℝ))
  (contDiff_deriv_top smoothTransition.contDiff).continuous.norm.continuousOn
 set M := |deriv smoothTransition t0|
 have hM (t) : |deriv smoothTransition t| ≤ M := by
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact hm ht
  · simp only [Set.mem_Icc, not_and_or, not_le] at ht
    rw [ht.elim (fun h => (EventuallyEq.deriv_eq ((gt_mem_nhds h).mono fun _ s =>
      smoothTransition.zero_of_nonpos s.le)).trans (deriv_const t 0))
     (fun h => (EventuallyEq.deriv_eq ((lt_mem_nhds h).mono fun _ s =>
      smoothTransition.one_of_one_le s.le)).trans (deriv_const t 1)), abs_zero]
    exact abs_nonneg _
 let W := M + 1; have hW : 1 ≤ W := by linarith [abs_nonneg (deriv smoothTransition t0)]
 let q := smoothPlateau 1 (1 + W) (3 + W) (3 + 2 * W); have w1 : (1 : ℝ) < 1 + W := by linarith
 have w3 : 3 + W < 3 + 2 * W := by linarith
 obtain ⟨hs, _, hz, ho⟩ := smoothPlateau_props w1 (by linarith) w3
 refine ⟨W, q, hW, hs, hz, ho, fun c => ?_⟩
 have sd (a x : ℝ) : |deriv (smoothStep a (a + W)) x| ≤ 1 := by
  have h1 := (smoothTransition.contDiff.differentiable one_ne_zero
   ((x - a) / (a + W - a))).hasDerivAt
  have h2 : HasDerivAt (fun s => (s - a) / (a + W - a)) W⁻¹ x := by
   simpa only [add_sub_cancel_left, div_eq_mul_inv, id_eq, one_mul] using
    ((hasDerivAt_id x).sub_const a).mul_const W⁻¹
  change |deriv (smoothTransition ∘ fun s => (s - a) / (a + W - a)) x| ≤ 1
  rw [(h1.comp x h2).deriv, add_sub_cancel_left, abs_mul, abs_inv, abs_of_pos (by linarith : 0 < W)]
  exact (mul_le_mul_of_nonneg_right (hM _) (by positivity)).trans
   (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)
 rcases lt_or_ge c (2 + W) with h | h
 · have eq : q =ᶠ[nhds c] smoothStep 1 (1 + W) := (gt_mem_nhds h).mono fun s (hs : s < 2 + W) => by
    simp [q, smoothPlateau, (smoothStep_props w3).2.2.1 s (by linarith)]
   rw [eq.deriv_eq]; exact sd 1 c
 · have eq : q =ᶠ[nhds c] fun s => 1 - smoothStep (3 + W) (3 + 2 * W) s :=
    (lt_mem_nhds (by linarith : 1 + W < c)).mono fun s (hs : 1 + W < s) => by
     simp [q, smoothPlateau, (smoothStep_props w1).2.2.2 s hs.le]
   have hd : HasDerivAt (fun s => 1 - smoothStep (3 + W) (3 + 2 * W) s) _ c :=
    (hasDerivAt_const c 1).sub (((smoothStep_props w3).1.differentiable (by simp) c).hasDerivAt)
   rw [eq.deriv_eq, hd.deriv, zero_sub, abs_neg, show 3 + 2 * W = 3 + W + W by ring]
   exact sd (3 + W) c
private noncomputable def s3b_G (X : s3b_M 1) : ℝ := arg (-((s3b_a X : ℂ) + (s3b_b X : ℂ) * I)) + π
private noncomputable def s3b_H (q : ℝ → ℝ) (G : ℝ × s3b_Q → ℝ) (X : s3b_M 1) : ℝ :=
 if X.det ≤ 1 / 2 then 0 else q X.det * G (s3b_G X, s3b_z X)
private lemma s3b_U {q : ℝ → ℝ} {G : ℝ × s3b_Q → ℝ} (hq : s3b_S q)
 (qZ : ∀ x, x ≤ 1 → q x = 0) (hG : s3b_S G) (gP : ∀ t z, G (t + 2 * π, z) = G (t, z))
 (gS : ∀ t z, |t| ≤ π / 3 → G (t, z) = 0) : s3b_S (s3b_H q G) ∧
  ∀ c t z, 1 / 2 < c → ∀ x : s3b_Q × s3b_Q,
   fderiv ℝ (s3b_H q G) (s3b_P ((c, t), z)) (fderiv ℝ s3b_P ((c, t), z) x) =
    deriv q c * G (t, z) * x.1.1 + q c * (fderiv ℝ (fun s => G (s, z)) t 1 * x.1.2 +
     fderiv ℝ (fun w => G (t, w)) z (1, 0) * x.2.1 +
     fderiv ℝ (fun w => G (t, w)) z (0, 1) * x.2.2) := by
 have gI (t z) (k : ℤ) : G (t + 2 * π * (k : ℝ), z) = G (t, z) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
   rw [← ih, ← gP (t + 2 * π * (m : ℤ))]
   exact congrArg (fun u => G (u, z)) (by push_cast; ring)
  | pred m ih => rw [← ih, ← gP]; exact congrArg (fun u => G (u, z)) (by push_cast; ring)
 have tG {c} (t z) (hc : 0 < c) : G (s3b_G (s3b_m c t z), z) = G (t, z) := by
  have hp := s3b_5 hc z; obtain ⟨ha, hb, _, _⟩ := s3b_3 c t z hp
  set r := sqrt (2 * c + sqNorm2 z); have hr := sqrt_pos.mpr hp
  set u : ℂ := -((s3b_a (s3b_m c t z) : ℂ) + (s3b_b (s3b_m c t z) : ℂ) * I)
  have hu : u = (r : ℂ) * (-Complex.exp ((t : ℂ) * I)) := by
   simp only [u, ha, hb, Complex.exp_mul_I]; push_cast; apply Complex.ext <;> simp
  have hn : ‖u‖ = r := by
   rw [hu, norm_mul, Complex.norm_of_nonneg hr.le, norm_neg, Complex.norm_exp_ofReal_mul_I]
   exact mul_one _
  have ae := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne')
   ((hn ▸ Complex.norm_mul_exp_arg_mul_I u).trans hu)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (show
   Complex.exp ((s3b_G (s3b_m c t z) : ℂ) * I) = Complex.exp ((t : ℂ) * I) by
   rw [show (s3b_G (s3b_m c t z) : ℂ) * I = (arg u : ℂ) * I + (π : ℂ) * I by
    simp only [s3b_G, u]; push_cast; ring, Complex.exp_add, ae, Complex.exp_pi_mul_I]; ring)
  have hi : s3b_G (s3b_m c t z) = t + k * (2 * π) := by simpa using congrArg Complex.im hk
  rw [hi, mul_comm (k : ℝ), gI]
 have dc : Continuous (det : s3b_M 1 → ℝ) := s3b_D.continuous
 have sM : s3b_S (s3b_H q G) := contDiff_iff_contDiffAt.mpr fun X => by
  by_cases hl : X.det < 1
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
     ((s3b_v dc (gt_mem_nhds hl)).mono fun Y (hY : Y.det < 1) => ?_)
    dsimp only [s3b_H]; split_ifs
    · rfl
    · simp [qZ Y.det (le_of_lt hY)]
  · have xp : 1 / 2 < X.det := by linarith
    by_cases hs : (-((s3b_a X : ℂ) + (s3b_b X : ℂ) * I)) ∈ Complex.slitPlane
    · have zs : s3b_S fun Y => -((s3b_a Y : ℂ) + (s3b_b Y : ℂ) * I) :=
       ((ofRealCLM.contDiff.comp s3b_a.contDiff).add
        ((ofRealCLM.contDiff.comp s3b_b.contDiff).mul contDiff_const)).neg
      have cd : s3b_N (fun Y => q Y.det * G (s3b_G Y, s3b_z Y)) X :=
       (hq.comp s3b_D).contDiffAt.mul (hG.contDiffAt.comp X
        ((((contDiffAt_complex_arg hs).comp X zs.contDiffAt).add contDiffAt_const).prodMk
         (s3b_1.2.2.2.1 X (by linarith))))
      exact cd.congr_of_eventuallyEq ((s3b_v dc (lt_mem_nhds xp)).mono
       fun Y (hY : 1 / 2 < Y.det) => if_neg (not_le.mpr hY))
    · rw [Complex.mem_slitPlane_iff, not_or] at hs; push Not at hs
      have b0 : s3b_b X = 0 := by simpa using hs.2
      have a0 : 0 < s3b_a X := by
       have := s3b_2.2.1 X (by linarith); have : 0 ≤ s3b_a X := by simpa using hs.1
       dsimp only [s3b_p] at *; nlinarith
      have ho : IsOpen {Y : s3b_M 1 | 1 / 2 < Y.det ∧ 1 / 2 * sqrt (s3b_p Y) < s3b_a Y} :=
       (isOpen_lt continuous_const dc).inter (isOpen_lt
        (continuous_const.mul (continuous_sqrt.comp s3b_7.1.continuous)) s3b_a.continuous)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
       (Eventually.mono (ho.mem_nhds ⟨xp, by
       rw [s3b_p, b0, zero_pow two_ne_zero, add_zero, sqrt_sq a0.le]; linarith⟩)
       fun Y ⟨h1, h2⟩ => ?_)
      have y0 : 0 < Y.det := by linarith
      obtain ⟨he, hb⟩ := s3b_y y0; dsimp only [s3b_H]; rw [if_neg (not_le.mpr h1)]
      conv_lhs => arg 2; arg 1; arg 1; rw [← he]
      rw [tG _ _ y0, gS _ _ (hb h2).le, mul_zero]
 refine ⟨sM, fun c t z hc x => ?_⟩
 set o := ((c, t), z); have pd := ((s3b_1.2.2.2.2 o (by linarith)).differentiableAt
  (by simp)).hasFDerivAt
 let f1 := ContinuousLinearMap.fst ℝ s3b_Q s3b_Q; let lc := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp f1
 let lz := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp f1).prod (ContinuousLinearMap.snd ℝ s3b_Q s3b_Q)
 have hd := ((hq.differentiable (by simp) c).hasDerivAt.comp_hasFDerivAt o lc.hasFDerivAt).mul
  ((s3b_h hG (t, z)).comp o lz.hasFDerivAt)
 have gd := s3b_h hG (t, z)
 have e1 : fderiv ℝ (fun s => G (s, z)) t 1 = fderiv ℝ G (t, z) (1, (0, 0)) :=
  s3b_E (f := fun s => G (s, z)) (gd.comp t ((hasFDerivAt_id t).prodMk
   (hasFDerivAt_const z t))) (of_forall fun _ => rfl) 1
 have e2 (w) : fderiv ℝ (fun y => G (t, y)) z w = fderiv ℝ G (t, z) (0, w) :=
  s3b_E (f := fun y => G (t, y)) (gd.comp z ((hasFDerivAt_const t z).prodMk
   (hasFDerivAt_id z))) (of_forall fun _ => rfl) w
 have hev : s3b_H q G ∘ s3b_P =ᶠ[nhds o] fun p => q p.1.1 * G (p.1.2, p.2) :=
  (s3b_v lc.continuous (lt_mem_nhds hc)).mono fun p (hp : 1 / 2 < p.1.1) => by
   have p' : 0 < p.1.1 := by linarith
   change s3b_H q G (s3b_m p.1.1 p.1.2 p.2) = _
   rw [s3b_H, (s3b_3 p.1.1 p.1.2 p.2 (s3b_5 p' p.2)).2.2.2, if_neg (not_le.mpr hp),
    s3b_1.2.1 _ _ _ p', tG _ _ p']
 have hch : fderiv ℝ (s3b_H q G) (s3b_P o) (fderiv ℝ s3b_P o x) =
   fderiv ℝ (s3b_H q G ∘ s3b_P) o x :=
  congrArg (· x) ((s3b_h sM (s3b_P o)).comp o pd).fderiv.symm
 rw [hch, s3b_E (f := s3b_H q G ∘ s3b_P) hd hev x]
 simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
  Function.comp_apply, lc, lz, f1, o,
  coe_fst', coe_snd', ContinuousLinearMap.prod_apply, smul_eq_mul]
 rw [show ((x.1.2, x.2) : ℝ × s3b_Q) =
  x.1.2 • (1, (0, 0)) + x.2.1 • (0, (1, 0)) + x.2.2 • (0, (0, 1)) by ext <;> simp,
  map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
  ← e1, ← e2, ← e2]; ring
private noncomputable def s3b_L (h : s3b_M 1 → ℝ) : OneForm 1 :=
 fun X => (1 / 2 : ℝ) • s3b_f 1 0 X - h X • s3b_t X
private lemma s3b_V {h : s3b_M 1 → ℝ} (hh : s3b_S h) (h0 : ∀ X, X.det < 1 → h X = 0) :
 ∃ hs : ∀ U, s3b_S fun X => s3b_L h X U,
  (∀ X U V, 1 / 2 < X.det → s3b_R (s3b_L h) hs X U V = s3b_f 1 X U V -
   (fderiv ℝ h X U * s3b_t X V - fderiv ℝ h X V * s3b_t X U)) ∧
  ∀ X, (h =ᶠ[nhds X] fun _ => 0) → s3b_R (s3b_L h) hs X = s3b_f 1 X := by
 have dc : Continuous (det : s3b_M 1 → ℝ) := s3b_D.continuous
 let e0 (Y W) := (s3b_b W * s3b_a Y - s3b_a W * s3b_b Y) / s3b_p Y
 have te {Y} (hY : 1 / 2 < Y.det) (W) : s3b_t Y W = e0 Y W := by
  dsimp only [s3b_t, e0]; rw [if_neg (not_le.mpr hY)]
  dsimp only [LinearMap.smul_apply, LinearMap.sub_apply, coe_coe, smul_eq_mul]
  rw [div_eq_inv_mul]; ring
 have es (W X) (rn : s3b_p X ≠ 0) : s3b_N (e0 · W) X :=
  ((contDiff_const.mul s3b_a.contDiff).sub (contDiff_const.mul s3b_b.contDiff)).contDiffAt.div
   s3b_7.1.contDiffAt rn
 have hs (U) : s3b_S fun X => s3b_L h X U :=
  (contDiff_const.mul ((s3b_f 1 0).flip U).toContinuousLinearMap.contDiff).sub
   (contDiff_iff_contDiffAt.mpr fun X => by
    by_cases hl : X.det < 1
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
       ((s3b_v dc (gt_mem_nhds hl)).mono fun Y (hY : Y.det < 1) => by simp [h0 Y hY])
    · have hp : 1 / 2 < X.det := by linarith
      exact (hh.contDiffAt.mul (es U X (s3b_2.2.1 X (by linarith)).ne')).congr_of_eventuallyEq
       ((s3b_v dc (lt_mem_nhds hp)).mono fun Y (hY : 1 / 2 < Y.det) => by
        change h Y * s3b_t Y U = h Y * e0 Y U; rw [te hY]))
 have cL (B X) :=
  (((s3b_f 1 0).flip B).toContinuousLinearMap.hasFDerivAt (x := X)).const_mul (1 / 2)
 refine ⟨hs, fun X U V hX => ?_, fun X he => LinearMap.ext fun U => LinearMap.ext fun V => ?_⟩
 · have rn := (s3b_2.2.1 X (by linarith)).ne'
   have dr : HasFDerivAt s3b_p _ X := ((s3b_a.hasFDerivAt.mul s3b_a.hasFDerivAt).add
    (s3b_b.hasFDerivAt.mul s3b_b.hasFDerivAt)).congr_of_eventuallyEq
    (of_forall fun _ => by simp [s3b_p, sq])
   have ed (W) : HasFDerivAt (fun Y => e0 Y W) _ X := hasFDerivAt_div_real
    ((s3b_a.hasFDerivAt.const_mul (s3b_b W)).sub (s3b_b.hasFDerivAt.const_mul (s3b_a W))) dr rn
   have cl : fderiv ℝ (fun Y => e0 Y V) X U - fderiv ℝ (fun Y => e0 Y U) X V = 0 := by
    have ev (A B) : fderiv ℝ (fun Y => e0 Y B) X A = (s3b_p X ^ 2)⁻¹ *
      (s3b_p X * (s3b_b B * s3b_a A - s3b_a B * s3b_b A) - (s3b_b B * s3b_a X - s3b_a B * s3b_b X)
       * (s3b_a X * s3b_a A + s3b_a X * s3b_a A + (s3b_b X * s3b_b A + s3b_b X * s3b_b A))) :=
     congrArg (· A) (ed B).fderiv
    rw [ev U V, ev V U]
    have n2 := pow_ne_zero 2 rn; dsimp only [s3b_p] at n2 ⊢; field_simp [n2]; ring
   have pt (A B) : fderiv ℝ (fun Y => s3b_L h Y B) X A = 1 / 2 * s3b_f 1 0 A B -
     (fderiv ℝ h X A * s3b_t X B + h X * fderiv ℝ (fun Y => e0 Y B) X A) := by
    have hde := (cL B X).sub ((s3b_h hh X).mul ((es B X rn).differentiableAt (by simp)).hasFDerivAt)
    have hev : (fun Y => s3b_L h Y B) =ᶠ[nhds X] fun Y => 1 / 2 * s3b_f 1 0 Y B - h Y * e0 Y B :=
     (s3b_v dc (lt_mem_nhds hX)).mono fun Y (hY : 1 / 2 < Y.det) => by
      change 1 / 2 * s3b_f 1 0 Y B - h Y * s3b_t Y B = 1 / 2 * s3b_f 1 0 Y B - h Y * e0 Y B
      rw [te hY]
    refine (s3b_E (f := fun Y => s3b_L h Y B) hde hev A).trans ?_
    change 1 / 2 * s3b_f 1 0 A B -
     (h X * fderiv ℝ (fun Y => e0 Y B) X A + e0 X B * fderiv ℝ h X A) = _
    rw [te hX]; ring
   change fderiv ℝ (fun Y => s3b_L h Y V) X U - fderiv ℝ (fun Y => s3b_L h Y U) X V =
    s3b_f 1 0 U V - _
   rw [pt U V, pt V U, s3b_x 1 V U]; linear_combination -h X * cl
 · have pt (A B) : fderiv ℝ (fun Y => s3b_L h Y B) X A = 1 / 2 * s3b_f 1 0 A B :=
    s3b_E (f := fun Y => s3b_L h Y B) (cL B X)
     (he.mono fun Y (hY : h Y = 0) => by simp [s3b_L, hY]) A
   change fderiv ℝ (fun Y => s3b_L h Y V) X U - fderiv ℝ (fun Y => s3b_L h Y U) X V =
    s3b_f 1 0 U V; rw [pt U V, pt V U, s3b_x 1 V U]; ring
private lemma s3b_m2 : ∃ (O : TwoForm 1) (a2 : OneForm 1) (K M N : Set (s3b_M 1)),
 IsSymplecticStructure 1 O ∧ (∀ U, s3b_S fun X => a2 X U) ∧
  (∀ X U V, O X U V = fderiv ℝ (fun Y => a2 Y V) X U - fderiv ℝ (fun Y => a2 Y U) X V) ∧
  IsCompact K ∧ (∀ X ∈ K, 0 < X.det) ∧ (∀ X, X ∉ K → O X = s3b_f 1 X) ∧
  IsOpen M ∧ IsOpen N ∧ N.Nonempty ∧ N ⊆ M ∧ (∀ X ∈ M, 0 < X.det) ∧
  ∀ f, ContDiff ℝ 1 f → PoissonCommuteOn 1 O det f M →
   ∀ X ∈ N, ∃ k : ℝ, fderiv ℝ f X = k • fderiv ℝ det X := by
 obtain ⟨G, F, gS, gP, gO, gB, gM, f0, fD, fO, gT⟩ := exists_anosov_katok_hamiltonian
 obtain ⟨W, q, hW, hqs, qZ, qO, qD⟩ := s3b_O
 obtain ⟨hP, pF⟩ := s3b_U hqs (fun x h => qZ x (Or.inl h)) gS gP fun t z h => (gM t z h).1
 have l0 (X : s3b_M 1) (h : X.det < 1) : s3b_H q G X = 0 := by
  dsimp [s3b_H]; split_ifs
  · rfl
  · simp [qZ X.det (Or.inl h.le)]
 obtain ⟨aS, wF, wZ⟩ := s3b_V hP l0; set a2 := s3b_L (s3b_H q G); set O := s3b_R a2 aS
 obtain ⟨wS, wA, wC⟩ := exact_isClosed aS (ω := O) fun _ _ _ => rfl
 have pl (c t z) (hc : 1 / 2 < c) (R S : s3b_Q × s3b_Q) :
   let D := fderiv ℝ s3b_P ((c, t), z)
   let P := fderiv ℝ (fun w => G (t, w)) z (1, 0); let Q := fderiv ℝ (fun w => G (t, w)) z (0, 1)
   fderiv ℝ det (s3b_P ((c, t), z)) (D R) = R.1.1 ∧ O (s3b_P ((c, t), z)) (D R) (D S) =
    -(1 + deriv q c * G (t, z)) * (R.1.1 * S.1.2 - S.1.1 * R.1.2) +
    (R.2.1 * S.2.2 - S.2.1 * R.2.2) -
    q c * ((P * R.2.1 + Q * R.2.2) * S.1.2 - (P * S.2.1 + Q * S.2.2) * R.1.2) := by
  obtain ⟨d1, o1, e1⟩ := s3b_K c t z hc R S
  have xd : 1 / 2 < (s3b_P ((c, t), z)).det := by
   change 1 / 2 < (s3b_m c t z).det; rwa [(s3b_3 c t z (s3b_5 (by linarith) z)).2.2.2]
  refine ⟨d1, ?_⟩
  rw [wF _ _ _ xd, o1, e1, (s3b_K c t z hc S R).2.2, pF c t z hc R, pF c t z hc S]; ring
 have bj (c t z) (hc : 1 / 2 < c) : Surjective (fderiv ℝ s3b_P ((c, t), z)) ∧
   ∀ U, (∀ V, O (s3b_P ((c, t), z)) U V = 0) → U = 0 := by
  have hb : |deriv q c * G (t, z)| ≤ 1 / 64 := by
   simpa only [abs_mul, one_mul] using mul_le_mul (qD c) (gB t z) (abs_nonneg _) zero_le_one
  have fc : 1 / 2 ≤ 1 + deriv q c * G (t, z) := by linarith [neg_abs_le (deriv q c * G (t, z))]
  let L := (fderiv ℝ s3b_P ((c, t), z)).toLinearMap
  have hk (x) (h : ∀ y, O (s3b_P ((c, t), z)) (L x) (L y) = 0) : x = 0 := by
   have p (y) := (h y).symm.trans (pl c t z hc x y).2
   have h1 := p ((1, 0), (0, 0)); have et : x.1.2 = 0 := by dsimp only at h1; nlinarith
   have h2 := p ((0, 0), (0, 1)); dsimp only at h2; rw [et] at h2
   have eu : x.2.1 = 0 := by linarith
   have h3 := p ((0, 0), (1, 0)); dsimp only at h3; rw [et] at h3
   have ev : x.2.2 = 0 := by linarith
   have h4 := p ((0, 1), (0, 0)); dsimp only at h4
   simp only [et, eu, ev, mul_zero, mul_one, sub_zero, add_zero] at h4
   exact Prod.ext (Prod.ext ((mul_eq_zero.mp h4.symm).resolve_left (by linarith)) et)
    (Prod.ext eu ev)
  have hi : Injective L := fun a b e => sub_eq_zero.mp (hk (a - b) fun _ => by
   rw [map_sub, e, sub_self, map_zero, LinearMap.zero_apply])
  have su := (injective_iff_surjective_of_finrank_eq_finrank (by simp [finrank_matrix])).mp hi
  exact ⟨su, fun U hU => by obtain ⟨x, rfl⟩ := su U; rw [hk x fun y => hU (L y), map_zero]⟩
 have cc {a : ℝ} : Continuous fun _ : s3b_M 1 => a := continuous_const
 have dc : Continuous (det : s3b_M 1 → ℝ) := s3b_D.continuous; have mc := s3b_7.2.continuous
 let K : Set (s3b_M 1) := {X | 1 ≤ X.det ∧ X.det ≤ 3 + 2 * W ∧ s3b_q X ≤ 9 / 16}
 have kc : IsCompact K := isCompact_of_isClosed_isBounded ((isClosed_le continuous_const dc).inter
   ((isClosed_le dc continuous_const).inter (isClosed_le mc continuous_const)))
  ((isBounded_iff_subset_closedBall 0).mpr ⟨sqrt (8 + 4 * W), fun X ⟨_, h2, hm⟩ => by
   have hR := sqrt_nonneg (8 + 4 * W); obtain ⟨e1, e2, e3, e4⟩ := s3b_A X
   have hs : s3b_s X ≤ sqrt (8 + 4 * W) ^ 2 := by
    rw [show s3b_s X = s3b_p X + s3b_q X by
     have f2 (g : Fin (2 * 1) → ℝ) : ∑ k, g k = g 0 + g 1 := Fin.sum_univ_two g
     simp only [s3b_s, f2, s3b_p, s3b_q, e1, e2, e3, e4, div_pow, sq_sqrt two_pos.le]
     ring,
     sq_sqrt (by linarith)]; linarith [s3b_2.1 X]
   rw [mem_closedBall, dist_zero_right]
   refine (pi_norm_le_iff_of_nonneg hR).mpr fun i => (pi_norm_le_iff_of_nonneg hR).mpr fun j => ?_
   simpa [sqrt_sq_eq_abs, sqrt_sq hR] using sqrt_le_sqrt ((s3b_j X i j).trans hs)⟩)
 have ho (X) (hX : X ∉ K) : O X = s3b_f 1 X := wZ X (by
  simp only [K, mem_ofPred_eq, not_and_or, not_le] at hX
  rcases hX with h | h | h
  · exact (s3b_v dc (gt_mem_nhds h)).mono l0
  · exact (s3b_v dc (lt_mem_nhds h)).mono fun Y (hY : _ < Y.det) => by
     dsimp [s3b_H]; split_ifs
     · rfl
     · simp [qZ Y.det (Or.inr hY.le)]
  · by_cases h1 : X.det < 1
    · exact (s3b_v dc (gt_mem_nhds h1)).mono l0
    · filter_upwards [s3b_v dc (lt_mem_nhds (by linarith : 1 / 2 < X.det)),
       s3b_v mc (lt_mem_nhds h)] with Y (yd : 1 / 2 < Y.det) (ym : 9 / 16 < s3b_q Y)
      dsimp only [s3b_H]; rw [if_neg (not_le.mpr yd),
       gO _ _ (by rw [s3b_1.2.2.1 Y (by linarith)]; exact ym.le), mul_zero])
 have nD (X U) (hU : ∀ V, O X U V = 0) : U = 0 := by
  by_cases hK : X ∈ K
  · have h := (bj X.det (arg ((s3b_a X : ℂ) + (s3b_b X : ℂ) * I)) (s3b_z X) (by linarith [hK.1])).2
    dsimp only [s3b_P] at h; rw [(s3b_y (by linarith [hK.1])).1] at h; exact h U hU
  · exact (s3b_n 1).2.2.1 X U fun V => ho X hK ▸ hU V
 let M : Set (s3b_M 1) := {X | 1 + W < X.det ∧ X.det < 3 + W ∧ s3b_q X < 3 / 5}
 let N : Set (s3b_M 1) := {X | X ∈ M ∧ 1 / 16 < s3b_q X ∧ s3b_q X < 4 / 25 ∧
  1 / 2 * sqrt (s3b_p X) < s3b_a X}
 have uo : IsOpen M := (isOpen_lt cc dc).inter ((isOpen_lt dc cc).inter (isOpen_lt mc cc))
 have vo : IsOpen N := uo.inter ((isOpen_lt cc mc).inter ((isOpen_lt mc cc).inter
  (isOpen_lt (cc.mul (continuous_sqrt.comp s3b_7.1.continuous)) s3b_a.continuous)))
 have vn : N.Nonempty := by
  have sz : sqNorm2 ((3 / 10 : ℝ), (0 : ℝ)) = 9 / 100 := by dsimp [sqNorm2]; norm_num
  have hp : 0 < 2 * (2 + W) + sqNorm2 ((3 / 10 : ℝ), (0 : ℝ)) := by rw [sz]; linarith
  obtain ⟨ca, cb, cm, cd⟩ := s3b_3 (2 + W) 0 (3 / 10, 0) hp; have r0 := sqrt_pos.mpr hp
  have hm : s3b_q (s3b_m (2 + W) 0 (3 / 10, 0)) = 9 / 100 :=
   (congrArg sqNorm2 cm).trans ((rot2_props.1 _).symm ▸ sz)
  simp only [cos_zero, sin_zero, mul_one, mul_zero] at ca cb
  exact ⟨_, ⟨by linarith, by linarith, by linarith⟩, by linarith, by linarith,
   by rw [s3b_p, ca, cb, zero_pow two_ne_zero, add_zero, sqrt_sq r0.le]; linarith⟩
 refine ⟨O, a2, K, M, N, ⟨wS, wA, nD, wC⟩, aS, fun _ _ _ => rfl, kc,
  fun _ h => by linarith [h.1], ho, uo, vo, vn, fun _ h => h.1, fun _ h => by linarith [h.1],
  fun f hf pC X ⟨⟨c1, c2, _⟩, m1, m2, co⟩ => ?_⟩
 have k0 {c} (t z) (hc : 1 + W < c ∧ c < 3 + W) (hz : sqNorm2 z < 3 / 5) :
   fderiv ℝ f (s3b_P ((c, t), z)) (fderiv ℝ s3b_P ((c, t), z) ((0, 1),
    (-fderiv ℝ (fun w => G (t, w)) z (0, 1), fderiv ℝ (fun w => G (t, w)) z (1, 0)))) = 0 := by
  have c' : 1 / 2 < c := by linarith
  obtain ⟨_, _, cm, cd⟩ := s3b_3 c t z (s3b_5 (by linarith) z); set Y := s3b_P ((c, t), z)
  have ym : Y ∈ M := ⟨cd.symm ▸ hc.1, cd.symm ▸ hc.2, by
   rwa [show s3b_q Y = sqNorm2 z from (congrArg sqNorm2 cm).trans (rot2_props.2.2.1 t z)]⟩
  have q1 : deriv q c = 0 := (EventuallyEq.deriv_eq (Eventually.mono
   (inter_mem (lt_mem_nhds hc.1) (gt_mem_nhds hc.2)) fun s h => qO s ⟨h.1.le, h.2.le⟩)).trans
   (deriv_const c 1)
  let v0 : s3b_Q × s3b_Q := ((0, 1),
   (-fderiv ℝ (fun w => G (t, w)) z (0, 1), fderiv ℝ (fun w => G (t, w)) z (1, 0)))
  have hU (A) : O Y (fderiv ℝ s3b_P ((c, t), z) v0) A = fderiv ℝ det Y A := by
   obtain ⟨y, rfl⟩ := (bj c t z c').1 A
   rw [(pl c t z c' v0 y).2, (pl c t z c' y 0).1, qO c ⟨hc.1.le, hc.2.le⟩, q1]; ring
  obtain ⟨V, hV⟩ := s3b_9 (O Y) (nD Y) (fderiv ℝ f Y)
  rw [← hV, twoForm_skew wA Y V, pC Y ym _ V hU hV, neg_zero]
 set o := X.det; set B := s3b_z X; have p0 : 0 < o := by linarith
 have p1 : 1 / 2 < o := by linarith
 have ch (g : ℝ → s3b_Q × s3b_Q) {dg s} (hg : HasDerivAt g dg s) (hs : 0 < (g s).1.1) :
   HasDerivAt (fun u => f (s3b_P (g u))) (fderiv ℝ f (s3b_P (g s)) (fderiv ℝ s3b_P (g s) dg)) s :=
  (s3b_z1 hf _).comp_hasDerivAt s
   (((s3b_1.2.2.2.2 _ hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hg)
 have cn (t) (ht : |t| < π / 3) (z) (hz : 1 / 16 < sqNorm2 z ∧ sqNorm2 z < 4 / 25) :
   f (s3b_P ((o, t), z)) = f (s3b_P ((o, 0), (3 / 10, 0))) := by
  let H (w) := f (s3b_P ((o, 0), w))
  have fc : ContinuousOn H {w | sqNorm2 w < 3 / 5} := fun w _ => (hf.continuous.continuousAt.comp
   ((s3b_1.2.2.2.2 ((o, 0), w) p0).continuousAt.comp
    (continuous_const.prodMk continuous_id).continuousAt)).continuousWithinAt
  have fi (w) (hw : sqNorm2 w < 3 / 5) : H (F (2 * π) w) = H w := by
   have he := s3b_i (a := 0) (b := 2 * π) (g := fun s => f (s3b_P ((o, s), F s w)))
    (fun s hs => by
     simpa only [k0 s (F s w) ⟨c1, c2⟩ (fD w s hs hw)] using ch _
      (((hasDerivAt_const s o).prodMk (hasDerivAt_id' s)).prodMk (fO w s hs)) p0)
    ⟨by positivity, le_rfl⟩ ⟨le_rfl, by positivity⟩
   dsimp only [s3b_P] at he; rwa [← zero_add (2 * π), s3b_1.1, zero_add, f0] at he
  have ha := abs_lt.mp ht
  have hgd (s : ℝ) (hs : s ∈ Icc (-(π / 3)) (π / 3)) :
    HasDerivAt (fun u => f (s3b_P ((o, u), z))) 0 s := by
   have h0 := k0 s z ⟨c1, c2⟩ (by linarith [hz.2])
   have eg : (fun w => G (s, w)) = fun _ => 0 := funext fun w => (gM s w (abs_le.mpr hs)).1
   simp only [eg, fderiv_const_apply, _root_.zero_apply, neg_zero] at h0
   have hd1 : HasDerivAt (fun u : ℝ => ((o, u), z)) ((0, 1), (0, 0)) s :=
    ((hasDerivAt_const s o).prodMk (hasDerivAt_id' s)).prodMk (hasDerivAt_const s z)
   simpa only [h0] using ch (fun u => ((o, u), z)) hd1 p0
  have hrot : f (s3b_P ((o, t), z)) = f (s3b_P ((o, 0), z)) :=
   s3b_i (a := -(π / 3)) (b := π / 3) (g := fun s => f (s3b_P ((o, s), z))) hgd
    ⟨ha.1.le, ha.2.le⟩ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  exact hrot.trans (gT H fc fi z (3 / 10, 0) hz (by dsimp [sqNorm2]; norm_num))
 set C := arg ((s3b_a X : ℂ) + (s3b_b X : ℂ) * I); obtain ⟨xe, tL⟩ := s3b_y p0
 set q0 := ((o, C), B); set D := fderiv ℝ s3b_P q0; have xe' : s3b_P q0 = X := xe
 refine ⟨fderiv ℝ f X (D ((1, 0), (0, 0))), ContinuousLinearMap.ext fun V => ?_⟩
 obtain ⟨x, rfl⟩ := (bj o C B p1).1 V
 have hk (v : s3b_Q × s3b_Q) (hv : v.1.1 = 0) : fderiv ℝ f X (D v) = 0 := by
  let J (s : ℝ) := q0 + s • v; have l1 : J 0 = q0 := by simp [J]
  have ld : HasDerivAt J v 0 := by
   simpa only [id_eq, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add q0
  have lc : Continuous J := by fun_prop
  have sc := sqNorm2_contDiff.continuous.comp (continuous_snd (X := s3b_Q))
  have o0 : IsOpen {p : s3b_Q × s3b_Q |
    |p.1.2| < π / 3 ∧ 1 / 16 < sqNorm2 p.2 ∧ sqNorm2 p.2 < 4 / 25} :=
   (isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_fst)) continuous_const).inter
    ((isOpen_lt continuous_const sc).inter (isOpen_lt sc continuous_const))
  have he : (fun s => f (s3b_P (J s))) =ᶠ[nhds 0] fun _ => f (s3b_P ((o, 0), (3 / 10, 0))) :=
   (s3b_v lc (o0.mem_nhds (by rw [l1]; exact ⟨tL co, by rwa [s3b_1.2.2.1 X p0],
    by rwa [s3b_1.2.2.1 X p0]⟩))).mono fun s ⟨a, b, c⟩ => by
    have : (J s).1.1 = o := by simp [J, q0, hv]
    dsimp only; rw [show J s = ((o, (J s).1.2), (J s).2) by ext <;> simp [this]]
    exact cn _ a _ ⟨b, c⟩
  have d1 := ch J ld (by rw [l1]; exact p0); rw [l1, xe'] at d1
  exact d1.unique ((hasDerivAt_const (0 : ℝ) _).congr_of_eventuallyEq he)
 change fderiv ℝ f X (D x) = fderiv ℝ f X (D ((1, 0), (0, 0))) * fderiv ℝ det X (D x)
 rw [show fderiv ℝ det X (D x) = x.1.1 by rw [← xe']; exact (pl o C B p1 x 0).1]
 conv_lhs => rw [show x = x.1.1 • ((1, 0), (0, 0)) + ((0, x.1.2), x.2) by ext <;> simp]
 rw [map_add, map_smul, map_add, map_smul, hk ((0, x.1.2), x.2) rfl, add_zero, smul_eq_mul]; ring
private def s3b_g (m : ℕ) : Fin 2 ⊕ Fin (2 * m) ≃ Fin (2 * (m + 1)) :=
 finSumFinEquiv.trans (Fin.castOrderIso (by omega)).toEquiv
private noncomputable def s3b_u {m a b : ℕ} (f : Fin a → Fin 2 ⊕ Fin (2 * m))
 (g : Fin b → Fin 2 ⊕ Fin (2 * m)) : s3b_M (m + 1) →L[ℝ] Matrix (Fin a) (Fin b) ℝ :=
 toContinuousLinearMap ⟨⟨fun X i j => X (s3b_g m (f i)) (s3b_g m (g j)), fun _ _ => rfl⟩,
  fun _ _ => rfl⟩
private noncomputable abbrev s3b_Y {m : ℕ} : s3b_M (m + 1) →L[ℝ] s3b_M 1 := s3b_u .inl .inl
private noncomputable abbrev s3b_B {m : ℕ} := s3b_u (m := m) .inl .inr
private noncomputable abbrev s3b_C {m : ℕ} := s3b_u (m := m) .inr .inl
private noncomputable abbrev s3b_Z {m : ℕ} : s3b_M (m + 1) →L[ℝ] s3b_M m := s3b_u .inr .inr
private def s3b_k {m : ℕ} (Y : s3b_M 1) (B : Matrix (Fin 2) (Fin (2 * m)) ℝ)
 (C : Matrix (Fin (2 * m)) (Fin 2) ℝ) (Z : s3b_M m) : s3b_M (m + 1) :=
 (fromBlocks Y B C Z).submatrix (s3b_g m).symm (s3b_g m).symm
private lemma s3b_ka {m : ℕ} (Y1 Y2 : s3b_M 1) (B1 B2) (C1 C2) (Z1 Z2 : s3b_M m) :
 s3b_k (Y1 + Y2) (B1 + B2) (C1 + C2) (Z1 + Z2) = s3b_k Y1 B1 C1 Z1 + s3b_k Y2 B2 C2 Z2 :=
 ext fun a b => by dsimp only [s3b_k, submatrix_apply, Matrix.add_apply]
                   cases (s3b_g m).symm a <;> cases (s3b_g m).symm b <;> simp
private lemma s3b_6 {m : ℕ} (X : s3b_M (m + 1)) :
 s3b_k (s3b_Y X) (s3b_B X) (s3b_C X) (s3b_Z X) = X := ext fun i j => by
 dsimp only [s3b_k, submatrix_apply]; cases h1 : (s3b_g m).symm i <;> cases h2 : (s3b_g m).symm j
  <;> exact (congrArg₂ X ((s3b_g m).symm_apply_eq.mp h1) ((s3b_g m).symm_apply_eq.mp h2)).symm
private lemma s3b_0 {m : ℕ} (Y : s3b_M 1) (B) (C) (Z : s3b_M m) : s3b_Y (s3b_k Y B C Z) = Y ∧
 s3b_B (s3b_k Y B C Z) = B ∧ s3b_C (s3b_k Y B C Z) = C ∧ s3b_Z (s3b_k Y B C Z) = Z :=
 by refine ⟨?_, ?_, ?_, ?_⟩ <;> exact ext fun _ _ => by change fromBlocks Y B C Z _ _ = _; simp
private lemma s3b_X (m : ℕ) : ∃ (d : ℝ) (M N : s3b_M (m + 1) → s3b_M (m + 1)),
 0 < d ∧ s3b_S M ∧ s3b_S N ∧ (∀ X, N (M X) = X) ∧ (∀ X, M (N X) = X) ∧
  (∀ X, s3b_Z (M X) = s3b_Z X) ∧ (∀ X, s3b_Z (N X) = s3b_Z X) ∧
  (∀ X, (fderiv ℝ N (M X)).comp (fderiv ℝ M X) = .id ℝ _ ∧
   (fderiv ℝ M X).comp (fderiv ℝ N (M X)) = .id ℝ _) ∧
  ∀ X, s3b_s (s3b_Z X - 1) < (d / 3) ^ 2 → X.det = (s3b_Y (M X)).det := by
 obtain ⟨d, hd, dD⟩ : ∃ d > 0, ∀ Z : s3b_M m, s3b_s (Z - 1) < d ^ 2 → 1 / 2 < Z.det := by
  obtain ⟨d, hd, hb⟩ := Metric.isOpen_iff.mp (isOpen_lt
   (continuous_const : Continuous fun _ : s3b_M m => (1 / 2 : ℝ)) s3b_D.continuous) 1
   (by simp; norm_num)
  refine ⟨d, hd, fun Z hZ => hb (mem_ball.mpr ?_)⟩; rw [dist_eq_norm]
  refine (pi_norm_lt_iff hd).mpr fun i => (pi_norm_lt_iff hd).mpr fun j => ?_
  simpa [sqrt_sq_eq_abs, sqrt_sq hd.le] using
   sqrt_lt_sqrt (sq_nonneg _) ((s3b_j (Z - 1) i j).trans_lt hZ)
 obtain ⟨sS, b0, s0, s1⟩ :=
  smoothStep_props (by nlinarith [sq_pos_of_pos hd] : (d / 3) ^ 2 < (2 * d / 3) ^ 2)
 have F : s3b_S fun Z : s3b_M m => s3b_s (Z - 1) :=
  (s3b_r m).comp (contDiff_id.sub contDiff_const)
 let r (Z : s3b_M m) := 1 - smoothStep ((d / 3) ^ 2) ((2 * d / 3) ^ 2) (s3b_s (Z - 1))
 have rs : s3b_S r := contDiff_const.sub (sS.comp F)
 let A (Z) : ℝ := if s3b_s (Z - 1) < d ^ 2 then 1 - r Z + r Z * sqrt Z.det else 1
 let B (X : s3b_M (m + 1)) := if s3b_s (s3b_Z X - 1) < d ^ 2 then
  (r (s3b_Z X) * sqrt (s3b_Z X).det) • (s3b_B X * (s3b_Z X)⁻¹ * s3b_C X) else 0
 have ap (Z) : 1 / 2 < A Z := by
  dsimp [A]; split_ifs with h
  · have hs : sqrt (1 / 4) < sqrt Z.det := sqrt_lt_sqrt (by norm_num) (by linarith [dD Z h])
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)] at hs
    obtain ⟨u0, u1⟩ := b0 (s3b_s (Z - 1))
    rcases eq_or_lt_of_le (show 0 ≤ r Z by dsimp only [r]; linarith) with e | p
    · rw [← e]; norm_num
    · have : r Z ≤ 1 := by dsimp only [r]; linarith
      linarith [mul_lt_mul_of_pos_left hs p]
  · norm_num
 have r0 {Z} (h : ¬ s3b_s (Z - 1) < d ^ 2) : ∀ᶠ W in nhds Z, r W = 0 :=
  (s3b_v F.continuous (lt_mem_nhds (by nlinarith [sq_pos_of_pos hd] :
   (2 * d / 3) ^ 2 < s3b_s (Z - 1)))).mono fun W (hW : _ < _) => sub_eq_zero.mpr (s1 _ hW.le).symm
 have as : s3b_S A := contDiff_iff_contDiffAt.mpr fun Z => by
  by_cases h : s3b_s (Z - 1) < d ^ 2
  · exact ((contDiffAt_const.sub rs.contDiffAt).add (rs.contDiffAt.mul
     (s3b_D.contDiffAt.sqrt (by linarith [dD Z h])))).congr_of_eventuallyEq
     ((s3b_v F.continuous (gt_mem_nhds h)).mono fun _ hW => if_pos hW)
  · exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
     ((r0 h).mono fun W (e : r W = 0) => by dsimp only [A]; split_ifs <;> simp [e])
 have G : s3b_S (s3b_Z (m := m)) := s3b_Z.contDiff
 have bs : s3b_S B := contDiff_iff_contDiffAt.mpr fun X => by
  by_cases h : s3b_s (s3b_Z X - 1) < d ^ 2
  · have zp : (s3b_Z X).det ≠ 0 := by linarith [dD (s3b_Z X) h]
    have hi (a b) : s3b_N (fun W : s3b_M (m + 1) => (s3b_Z W)⁻¹ a b) X :=
     (show (fun W => (s3b_Z W)⁻¹ a b) = fun W => (s3b_Z W).adjugate a b / (s3b_Z W).det from
      funext fun _ => by simp [Matrix.inv_def, div_eq_inv_mul]) ▸
      ((contDiff_adjugate_apply a b).comp G).contDiffAt.div (s3b_D.comp G).contDiffAt zp
    have cf := ((rs.comp G).contDiffAt (x := X)).mul ((s3b_D.comp G).contDiffAt.sqrt zp)
    let B0 (W : s3b_M (m + 1)) : s3b_M 1 :=
     (r (s3b_Z W) * sqrt (s3b_Z W).det) • (s3b_B W * (s3b_Z W)⁻¹ * s3b_C W)
    have hB0 : s3b_N B0 X := contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => by
     simp only [B0, Matrix.smul_apply, smul_eq_mul, mul_apply]
     exact cf.mul (ContDiffAt.sum fun b _ => (ContDiffAt.sum fun a _ =>
      (((s3b_e i a).contDiff.comp s3b_B.contDiff).contDiffAt.mul (hi a b))).mul
      ((s3b_e b j).contDiff.comp s3b_C.contDiff).contDiffAt)
    exact hB0.congr_of_eventuallyEq
     ((s3b_v (F.comp G).continuous (gt_mem_nhds h)).mono fun _ hW => if_pos hW)
  · exact contDiffAt_const.congr_of_eventuallyEq (((s3b_Z.continuous.tendsto X).eventually
     (r0 h)).mono fun W (e : r (s3b_Z W) = 0) => by
      dsimp only [B]; split_ifs
      · rw [e, zero_mul, zero_smul]
      · rfl)
 have mK {g : s3b_M (m + 1) → s3b_M 1} (hg : s3b_S g) :
   s3b_S fun X => s3b_k (g X) (s3b_B X) (s3b_C X) (s3b_Z X) :=
  contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => by
   dsimp [s3b_k]; cases (s3b_g m).symm i <;> cases (s3b_g m).symm j
   · exact (s3b_e _ _).contDiff.comp hg
   · exact (s3b_e _ _).contDiff.comp s3b_B.contDiff
   · exact (s3b_e _ _).contDiff.comp s3b_C.contDiff
   · exact (s3b_e _ _).contDiff.comp G
 let M (X) := s3b_k (A (s3b_Z X) • s3b_Y X - B X) (s3b_B X) (s3b_C X) (s3b_Z X)
 let N (X) := s3b_k ((A (s3b_Z X))⁻¹ • (s3b_Y X + B X)) (s3b_B X) (s3b_C X) (s3b_Z X)
 have aN (X : s3b_M (m + 1)) : A (s3b_Z X) ≠ 0 := by linarith [ap (s3b_Z X)]
 have ms : s3b_S M := mK (((as.comp G).smul s3b_Y.contDiff).sub bs)
 have is : s3b_S N := mK (((as.comp G).inv aN).smul (s3b_Y.contDiff.add bs))
 have bY (Y X) : B (s3b_k Y (s3b_B X) (s3b_C X) (s3b_Z X)) = B X := by
  obtain ⟨_, b, c, e⟩ := s3b_0 Y (s3b_B X) (s3b_C X) (s3b_Z X); dsimp [B]; rw [b, c, e]
 have li (X) : N (M X) = X := by
  obtain ⟨a, b, c, e⟩ := s3b_0 _ (s3b_B X) (s3b_C X) (s3b_Z X)
  dsimp only [N]; rw [a, b, c, e, bY, sub_add_cancel, inv_smul_smul₀ (aN X), s3b_6]
 have ri (X) : M (N X) = X := by
  obtain ⟨a, b, c, e⟩ := s3b_0 _ (s3b_B X) (s3b_C X) (s3b_Z X)
  dsimp only [M]; rw [a, b, c, e, bY, smul_inv_smul₀ (aN X), add_sub_cancel_right, s3b_6]
 refine ⟨d, M, N, hd, ms, is, li, ri, fun _ => (s3b_0 _ _ _ _).2.2.2,
  fun _ => (s3b_0 _ _ _ _).2.2.2, fun X => ?_, fun X hZ => ?_⟩
 · have h1 := ((s3b_h is (M X)).comp X (s3b_h ms X)).fderiv
   have h2 := ((s3b_h ms (N (M X))).comp (M X) (s3b_h is (M X))).fderiv
   rw [show N ∘ M = fun x => x from funext li, fderiv_fun_id] at h1
   rw [show M ∘ N = fun x => x from funext ri, fderiv_fun_id, li X] at h2
   exact ⟨h1.symm, h2.symm⟩
 · have hl : s3b_s (s3b_Z X - 1) < d ^ 2 := by nlinarith [sq_pos_of_pos hd]
   have zp := dD (s3b_Z X) hl
   let _ := invertibleOfIsUnitDet (s3b_Z X) (isUnit_iff_ne_zero.mpr (by linarith))
   have c2 : Fintype.card (Fin (2 * 1)) = 2 := rfl
   rw [show s3b_Y (M X) = sqrt (s3b_Z X).det • (s3b_Y X - s3b_B X * (s3b_Z X)⁻¹ * s3b_C X) by
    simp [M, (s3b_0 _ _ _ _).1, A, B, hl, r, s0 _ hZ.le, smul_sub], det_smul, c2,
    sq_sqrt (by linarith)]
   exact ((congrArg det (s3b_6 X).symm).trans (det_submatrix_equiv_self (s3b_g m).symm _)).trans
    (det_fromBlocks₂₂ (s3b_Y X) (s3b_B X) (s3b_C X) (s3b_Z X))
private noncomputable def s3b_T {a b : ℕ} :
 Matrix (Fin a) (Fin b) ℝ →ₗ[ℝ] Matrix (Fin b) (Fin a) ℝ →ₗ[ℝ] ℝ :=
 mk₂ ℝ (fun A B => (A * B).trace) (fun _ _ _ => by rw [Matrix.add_mul, trace_add])
  (fun _ _ _ => by rw [Matrix.smul_mul, trace_smul])
  (fun _ _ _ => by rw [Matrix.mul_add, trace_add])
  (fun _ _ _ => by rw [Matrix.mul_smul, trace_smul])
private noncomputable def s3b_w (m : ℕ) : s3b_M (m + 1) →ₗ[ℝ] s3b_M (m + 1) →ₗ[ℝ] ℝ :=
 let b := s3b_T.compl₁₂ (s3b_B (m := m)).toLinearMap s3b_C.toLinearMap
 b - b.flip + (s3b_f m 0).compl₁₂ s3b_Z.toLinearMap s3b_Z.toLinearMap
private lemma s3b_8 {m : ℕ} (U V : s3b_M (m + 1)) : s3b_w m U V = -s3b_w m V U := by
 simp only [s3b_w, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.compl₁₂_apply,
  flip_apply, coe_coe, s3b_T, LinearMap.mk₂_apply]
 rw [s3b_x m (s3b_Z U) (s3b_Z V)]; ring
private lemma s3b_o {m : ℕ} (Y : s3b_M 1) (W : s3b_M (m + 1)) :
 s3b_w m (s3b_k Y 0 0 0) W = 0 ∧ s3b_w m W (s3b_k Y 0 0 0) = 0 := by
 obtain ⟨_, e2, e3, e4⟩ := s3b_0 (m := m) Y 0 0 0
 have h : s3b_w m (s3b_k Y 0 0 0) W = 0 := by simp [s3b_w, s3b_T, e2, e3, e4]
 exact ⟨h, by rw [s3b_8, h, neg_zero]⟩
private noncomputable def s3b_W (m : ℕ) (w1 : TwoForm 1) : TwoForm (m + 1) :=
 fun X => (w1 (s3b_Y X)).compl₁₂ s3b_Y.toLinearMap s3b_Y.toLinearMap + s3b_w m
private lemma s3b_pr (m : ℕ) {w1 : TwoForm 1} {a1 : OneForm 1}
 (hnd : ∀ X U, (∀ V, w1 X U V = 0) → U = 0) (ha1 : ∀ U, s3b_S fun X => a1 X U)
 (hd1 : ∀ X U V, w1 X U V = fderiv ℝ (fun Y => a1 Y V) X U - fderiv ℝ (fun Y => a1 Y U) X V) :
 (∀ X U, (∀ V, s3b_W m w1 X U V = 0) → U = 0) ∧ ∃ aP : OneForm (m + 1),
  (∀ U, s3b_S fun X => aP X U) ∧ ∀ X U V, s3b_W m w1 X U V =
   fderiv ℝ (fun Y => aP Y V) X U - fderiv ℝ (fun Y => aP Y U) X V := by
 have tr0 {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (i j) :
   (M * single j i (1 : ℝ)).trace = M i j := by
  have hi (r) : (∑ c, if j = c ∧ i = r then M r c else 0) = if i = r then M r j else 0 := by
   by_cases h : i = r <;> simp [h]
  simp [trace, mul_apply, single_apply, hi]
 refine ⟨fun X U h => ?_, ?_⟩
 · have eY := hnd (s3b_Y X) (s3b_Y U) fun V => by
    simpa [s3b_W, (s3b_0 V 0 0 0).1, (s3b_o V U).2] using h (s3b_k V 0 0 0)
   have hk (Y B C Z) : s3b_W m w1 X U (s3b_k Y B C Z) = w1 (s3b_Y X) (s3b_Y U) Y +
     ((s3b_B U * C).trace - (B * s3b_C U).trace + s3b_f m 0 (s3b_Z U) Z) := by
    obtain ⟨a, b, c, d⟩ := s3b_0 (m := m) Y B C Z; simp [s3b_W, s3b_w, s3b_T, a, b, c, d]
   have eB : s3b_B U = 0 := ext fun i j => by
    simpa [hk, tr0] using h (s3b_k 0 0 (single j i 1) 0)
   have eC : s3b_C U = 0 := ext fun i j => by
    rw [← tr0 (s3b_C U) i j, trace_mul_comm]; simpa [hk] using h (s3b_k 0 (single j i 1) 0 0)
   have eZ := (s3b_n m).2.2.1 0 (s3b_Z U) fun V => by simpa [hk] using h (s3b_k 0 0 0 V)
   rw [← s3b_6 U, eY, eB, eC, eZ]; ext i j; dsimp [s3b_k]
   cases (s3b_g m).symm i <;> cases (s3b_g m).symm j <;> simp
 · let aP : OneForm (m + 1) := fun X =>
    (a1 (s3b_Y X)).comp s3b_Y.toLinearMap + (1 / 2 : ℝ) • s3b_w m X
   refine ⟨aP, fun U => by
    change s3b_S fun X => a1 (s3b_Y X) (s3b_Y U) + 1 / 2 * s3b_w m X U
    exact ((ha1 (s3b_Y U)).comp s3b_Y.contDiff).add
     (contDiff_const.mul ((s3b_w m).flip U).toContinuousLinearMap.contDiff), fun X U V => ?_⟩
   have pt (A B) : fderiv ℝ (fun Y => aP Y B) X A =
     fderiv ℝ (fun y => a1 y (s3b_Y B)) (s3b_Y X) (s3b_Y A) + 1 / 2 * s3b_w m A B :=
    s3b_E (((s3b_h (ha1 (s3b_Y B)) (s3b_Y X)).comp X s3b_Y.hasFDerivAt).add
     (((s3b_w m).flip B).toContinuousLinearMap.hasFDerivAt.const_mul (1 / 2)))
     (of_forall fun _ => rfl) A
   change w1 (s3b_Y X) (s3b_Y U) (s3b_Y V) + s3b_w m U V = _
   rw [pt U V, pt V U, s3b_8 V U, hd1]; ring
private lemma s3b_lf (m : ℕ) : ∃ (O : TwoForm (m + 1)) (T V0 : Set (s3b_M (m + 1))),
 IsSymplecticStructure (m + 1) O ∧ IsExactTwoForm (m + 1) O ∧
  IsOpen T ∧ IsOpen V0 ∧ V0.Nonempty ∧ V0 ⊆ T ∧ (∀ X ∈ T, 0 < X.det) ∧
  ∀ (k : ℕ) (f : Fin k → s3b_M (m + 1) → ℝ), (∀ i, ContDiff ℝ 1 (f i)) →
   (∀ i, PoissonCommuteOn (m + 1) O det (f i) T) →
   (∀ i j, PoissonCommuteOn (m + 1) O (f i) (f j) T) → ∀ X ∈ V0,
    finrank ℝ (span ℝ (range fun i => fderiv ℝ (f i) X)) ≤ 2 * (m + 1) ^ 2 - 1 := by
 obtain ⟨w1, a1, _, U1, V1, s1, a0, d0, _, _, _, u1, v1, n1, b1, o1, c1⟩ := s3b_m2
 obtain ⟨d, M, N, hd, sA, sB, li, ri, zM, zI, dI, dS⟩ := s3b_X m
 obtain ⟨pN, aP, haP, hdP⟩ := s3b_pr m s1.2.2.1 a0 d0
 set p := s3b_W m w1; set a2 := s3b_4 M aP; set O := s3b_F M p
 obtain ⟨a3, d3⟩ := s3b_J sA haP hdP; obtain ⟨wS, wA, wC⟩ := exact_isClosed a3 d3
 have nD (X U) (hU : ∀ V, O X U V = 0) : U = 0 := by
  have h0 := pN (M X) (fderiv ℝ M X U) fun W => by
   have h := hU (fderiv ℝ N (M X) W)
   change p (M X) (fderiv ℝ M X U) (fderiv ℝ M X (fderiv ℝ N (M X) W)) = 0 at h
   rwa [show fderiv ℝ M X (fderiv ℝ N (M X) W) = W from DFunLike.congr_fun (dI X).2 W] at h
  simpa [h0] using (DFunLike.congr_fun (dI X).1 U).symm
 have fc : Continuous fun X : s3b_M (m + 1) => s3b_s (s3b_Z X - 1) :=
  ((s3b_r m).comp (s3b_Z.contDiff.sub contDiff_const)).continuous
 let T : Set (s3b_M (m + 1)) := {X | s3b_Y (M X) ∈ U1 ∧ s3b_s (s3b_Z X - 1) < (d / 3) ^ 2}
 let V0 : Set (s3b_M (m + 1)) := {X | s3b_Y (M X) ∈ V1 ∧ s3b_s (s3b_Z X - 1) < (d / 3) ^ 2}
 have yc := (s3b_Y.contDiff.comp sA).continuous; obtain ⟨Y0, y0⟩ := n1
 refine ⟨O, T, V0, ⟨wS, wA, nD, wC⟩, ⟨a2, a3, d3⟩,
  (u1.preimage yc).inter (isOpen_lt fc continuous_const),
  (v1.preimage yc).inter (isOpen_lt fc continuous_const),
  ⟨N (s3b_k Y0 0 0 1), by rwa [ri, (s3b_0 Y0 0 0 1).1], by
   rw [zI, (s3b_0 Y0 0 0 1).2.2.2, sub_self]; simp only [s3b_s, Matrix.zero_apply, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]
   positivity⟩, fun _ ⟨a, b⟩ => ⟨b1 a, b⟩, fun X h => (dS X h.2).symm ▸ o1 _ h.1,
  fun k f hf hH cP X hX => ?_⟩
 set P := M X; let g (i) := f i ∘ N
 have hg (i) : ContDiff ℝ 1 (g i) := (hf i).comp (sB.of_le (by simp))
 have dQ {Q} (hQ : s3b_s (s3b_Z Q - 1) < (d / 3) ^ 2) (W) :
   fderiv ℝ (det ∘ N) Q W = fderiv ℝ det (s3b_Y Q) (s3b_Y W) :=
  s3b_E ((s3b_h s3b_D (s3b_Y Q)).comp Q s3b_Y.hasFDerivAt)
   ((s3b_v fc (gt_mem_nhds hQ)).mono fun R (hR : s3b_s (s3b_Z R - 1) < (d / 3) ^ 2) => by
    dsimp only [Function.comp_apply]; rw [dS (N R) (by rwa [zI]), ri]) W
 have pC {h1 h2} (d1 : ∀ Y, DifferentiableAt ℝ h1 Y) (d2 : ∀ Y, DifferentiableAt ℝ h2 Y)
   (hc : PoissonCommuteOn (m + 1) O h1 h2 T) {Q}
   (hQ : s3b_Y Q ∈ U1 ∧ s3b_s (s3b_Z Q - 1) < (d / 3) ^ 2) {U V}
   (hU : ∀ W, p Q U W = fderiv ℝ (h1 ∘ N) Q W)
   (hV : ∀ W, p Q V W = fderiv ℝ (h2 ∘ N) Q W) : p Q U V = 0 := by
  set Y := N Q; have my : M Y = Q := ri Q; have hD := my ▸ dI Y
  have d2' (E) : fderiv ℝ M Y (fderiv ℝ N Q E) = E := DFunLike.congr_fun hD.2 E
  have tr {A h} (dh : DifferentiableAt ℝ h Y) (hA : ∀ W, p Q A W = fderiv ℝ (h ∘ N) Q W) (W) :
    O Y (fderiv ℝ N Q A) W = fderiv ℝ h Y W := by
   change p (M Y) (fderiv ℝ M Y (fderiv ℝ N Q A)) (fderiv ℝ M Y W) = _; rw [my, d2', hA]
   exact (congrArg (· (fderiv ℝ M Y W)) (dh.hasFDerivAt.comp Q (s3b_h sB Q)).fderiv).trans
    (congrArg (fderiv ℝ h Y) (DFunLike.congr_fun hD.1 W))
  have h0 := hc Y ⟨my.symm ▸ hQ.1, (zI Q).symm ▸ hQ.2⟩ _ _ (tr (d1 Y) hU) (tr (d2 Y) hV)
  change p (M Y) (fderiv ℝ M Y (fderiv ℝ N Q U)) (fderiv ℝ M Y (fderiv ℝ N Q V)) = 0 at h0
  rwa [my, d2', d2'] at h0
 have pZ : s3b_s (s3b_Z P - 1) < (d / 3) ^ 2 := (zM X).symm ▸ hX.2
 let eL : s3b_M 1 →L[ℝ] s3b_M (m + 1) := toContinuousLinearMap ⟨⟨fun V => s3b_k V 0 0 0,
  fun A B => by simpa using s3b_ka (m := m) A B 0 0 0 0 0 0⟩, fun _ _ => ext fun a b => by
   dsimp only [s3b_k, submatrix_apply, Matrix.smul_apply]
   cases (s3b_g m).symm a <;> cases (s3b_g m).symm b <;> simp⟩
 let G (y) := s3b_k 0 (s3b_B P) (s3b_C P) (s3b_Z P) + eL y
 have eM (y) : G y = s3b_k y (s3b_B P) (s3b_C P) (s3b_Z P) := by
  simpa [G, eL] using (s3b_ka 0 y (s3b_B P) 0 (s3b_C P) 0 (s3b_Z P) 0).symm
 have sL (i) : ∃ r : ℝ, ∀ V, fderiv ℝ (g i) P (eL V) = r * fderiv ℝ det (s3b_Y P) V := by
  let gi (y) := g i (G y)
  have gf (y V) : fderiv ℝ gi y V = fderiv ℝ (g i) (G y) (eL V) := congrArg (· V)
   ((s3b_z1 (hg i) _).comp y
    ((eL.hasFDerivAt (x := y)).const_add _)).fderiv
  have wL (Q u W) : p Q (eL u) W = w1 (s3b_Y Q) u (s3b_Y W) := by
   change w1 (s3b_Y Q) (s3b_Y (s3b_k u 0 0 0)) (s3b_Y W) + s3b_w m (s3b_k u 0 0 0) W = _
   rw [(s3b_0 u 0 0 0).1, (s3b_o u W).1, add_zero]
  obtain ⟨r, hr⟩ := c1 gi ((hg i).comp (contDiff_const.add eL.contDiff)) (fun y hy u v hu hv => by
   have qY : s3b_Y (G y) = y := (eM y).symm ▸ (s3b_0 _ _ _ _).1
   have qZ : s3b_Z (G y) = s3b_Z P := (eM y).symm ▸ (s3b_0 _ _ _ _).2.2.2
   obtain ⟨S, vG⟩ := s3b_9 (p (G y)) (pN (G y)) (fderiv ℝ (g i) (G y))
   have h0 := pC (s3b_D.differentiable (by simp)) ((hf i).differentiable one_ne_zero) (hH i)
    ⟨qY.symm ▸ hy, qZ.symm ▸ pZ⟩ (U := eL u)
    (fun W => by rw [wL, qY, hu, dQ (qZ.symm ▸ pZ), qY]) vG
   have vY : s3b_Y S = v := sub_eq_zero.mp (s1.2.2.1 y (s3b_Y S - v) fun w => by
    have hw := vG (eL w)
    change w1 (s3b_Y (G y)) (s3b_Y S) (s3b_Y (s3b_k w 0 0 0)) + s3b_w m S (s3b_k w 0 0 0) = _
     at hw; rw [qY, (s3b_0 w 0 0 0).1, (s3b_o w S).2, add_zero] at hw
    rw [map_sub, LinearMap.sub_apply, hw, hv, gf, sub_self])
   rwa [wL, qY, vY] at h0) (s3b_Y P) hX.1
  exact ⟨r, fun V => by simpa [gf, eM, s3b_6] using congrArg (· V) hr⟩
 choose r hr using sL; choose U hU using fun i => s3b_9 (p P) (pN P) (fderiv ℝ (g i) P)
 obtain ⟨u0, uO⟩ := s3b_9 (w1 (s3b_Y P)) (s1.2.2.1 (s3b_Y P))
  (fderiv ℝ (det : s3b_M 1 → ℝ) (s3b_Y P))
 let F := LinearMap.ker (s3b_Y (m := m)).toLinearMap
 let K (W : s3b_M (m + 1)) : F := ⟨s3b_k 0 (s3b_B W) (s3b_C W) (s3b_Z W), (s3b_0 0 _ _ _).1⟩
 have p1 (A B) : s3b_w m (K A).1 B = s3b_w m A B := by
  obtain ⟨_, a, b, c⟩ := s3b_0 0 (s3b_B A) (s3b_C A) (s3b_Z A); simp [K, s3b_w, a, b, c]
 have p2 (A B) : s3b_w m A (K B).1 = s3b_w m A B := by rw [s3b_8, p1, s3b_8, neg_neg]
 have iZ (i j) : s3b_w m (K (U i)).1 (K (U j)).1 = 0 := by
  have cl (l) : s3b_Y (U l) = r l • u0 := sub_eq_zero.mp (s1.2.2.1 (s3b_Y P) _ fun w => by
   have hw := hU l (eL w)
   change w1 _ (s3b_Y (U l)) (s3b_Y (s3b_k w 0 0 0)) + s3b_w m _ (s3b_k w 0 0 0) = _ at hw
   rw [(s3b_0 w 0 0 0).1, (s3b_o w (U l)).2, add_zero, hr l w] at hw
   simp [map_sub, map_smul, uO w, hw])
  have h0 := pC ((hf i).differentiable one_ne_zero) ((hf j).differentiable one_ne_zero) (cP i j)
   ⟨b1 hX.1, pZ⟩ (hU i) (hU j)
  change w1 _ (s3b_Y (U i)) (s3b_Y (U j)) + s3b_w m (U i) (U j) = 0 at h0
  rw [cl i, cl j, map_smul, map_smul, LinearMap.smul_apply, s1.2.1, smul_zero, smul_zero,
   zero_add] at h0; rwa [p1 _ _, p2 _ _]
 let bF : LinearMap.BilinForm ℝ F := (s3b_w m).compl₁₂ F.subtype F.subtype
 let H := span ℝ (range fun i => K (U i))
 have rkF : finrank ℝ F = 4 * (m + 1) ^ 2 - 4 := by
  have hd := LinearMap.finrank_range_add_finrank_ker (s3b_Y (m := m)).toLinearMap
  rw [LinearMap.range_eq_top.mpr (fun y => ⟨eL y, (s3b_0 y 0 0 0).1⟩), finrank_top,
   show finrank ℝ (s3b_M 1) = 4 by simp [finrank_matrix],
   show finrank ℝ (s3b_M (m + 1)) = 4 * (m + 1) ^ 2 by
    simp only [finrank_matrix, finrank_self, Fintype.card_fin, mul_one]; ring] at hd
  change finrank ℝ (LinearMap.ker _) = _; omega
 have wI : finrank ℝ H ≤ 2 * (m + 1) ^ 2 - 2 := by
  have h2 := isotropic_two_mul_finrank_le bF
   (fun u => by have := s3b_8 u.1 u.1; change s3b_w m u.1 u.1 = 0; linarith)
   (fun u hu => Subtype.ext (pN 0 u.1 fun V => by
    change w1 0 (s3b_Y u.1) _ + s3b_w m u.1 V = 0
    rw [show s3b_Y u.1 = 0 from u.2, map_zero, LinearMap.zero_apply, zero_add, ← p2 u.1 V]
    exact hu (K V))) H (fun u hu => span_induction (by
    rintro _ ⟨i, rfl⟩ _ hv; exact span_induction (by rintro _ ⟨j, rfl⟩; exact iZ i j) (map_zero _)
     (fun _ _ _ _ a b => by simp [a, b]) (fun _ _ _ a => by simp [a]) hv) (fun _ _ => by simp)
    (fun _ _ _ _ a b v hv => by simp [a v hv, b v hv]) (fun _ _ _ a v hv => by simp [a v hv]) hu)
  rw [rkF] at h2; omega
 let D := fderiv ℝ M X; let C := (fderiv ℝ (det : s3b_M 1 → ℝ) (s3b_Y P)).comp (s3b_Y.comp D)
 let J : F →ₗ[ℝ] (s3b_M (m + 1) →L[ℝ] ℝ) :=
  ⟨⟨fun u => (s3b_w m u.1).toContinuousLinearMap.comp D,
   fun _ _ => ContinuousLinearMap.ext fun _ => by simp⟩,
   fun _ _ => ContinuousLinearMap.ext fun _ => by simp⟩
 have sP : span ℝ (range fun i => fderiv ℝ (f i) X) ≤ span ℝ {C} ⊔ map J H := by
  rw [span_le]; rintro _ ⟨i, rfl⟩
  have he : fderiv ℝ (f i) X = r i • C + J (K (U i)) := ContinuousLinearMap.ext fun W => by
   have hc : fderiv ℝ (g i) P (D W) = fderiv ℝ (f i) X W := by
    have e := congrArg (· (D W))
     ((s3b_z1 (hf i) (N P)).comp P (s3b_h sB P)).fderiv
    refine e.trans ?_; dsimp only [ContinuousLinearMap.comp_apply]; congr 1
    · exact congrArg (fderiv ℝ (f i)) (li X)
    · exact DFunLike.congr_fun (dI X).1 W
   rw [← hc]
   rw [show D W = eL (s3b_Y (D W)) + (K (D W)).1 by
    conv_lhs => rw [← s3b_6 (D W)]
    simpa [eL, K] using s3b_ka (s3b_Y (D W)) 0 0 (s3b_B (D W)) 0 (s3b_C (D W)) 0 (s3b_Z (D W)),
    map_add, hr i, ← hU i (K (D W)).1]
   change _ + (w1 _ _ (s3b_Y (K (D W)).1) + s3b_w m (U i) (K (D W)).1) = _
   rw [show s3b_Y (K (D W)).1 = 0 from (K (D W)).2, map_zero, zero_add, p2 _ _]
   simp [C, J, p1 _ _]
  dsimp only; rw [he]; exact add_mem (mem_sup_left (smul_mem _ _ (subset_span (mem_singleton _))))
   (mem_sup_right ⟨K (U i), subset_span ⟨i, rfl⟩, rfl⟩)
 have h1 := Submodule.finrank_mono sP
 have h1' := finrank_sup_add_finrank_inf_eq (span ℝ {C}) (map J H)
 have h2 : finrank ℝ (span ℝ {C}) ≤ ({C} : Set _).toFinset.card := finrank_span_le_card _
 rw [toFinset_singleton, Finset.card_singleton] at h2
 have h3 := finrank_map_le J H
 have : 2 ≤ 2 * (m + 1) ^ 2 := Nat.le_mul_of_pos_right 2 (by positivity)
 omega
private lemma s3b_ni {n : ℕ} (hn : 1 ≤ n) {w : TwoForm n} {U0 V0 : Set (s3b_M n)} (vo : IsOpen V0)
 (vn : V0.Nonempty) (hc : ∀ (k : ℕ) (f : Fin k → s3b_M n → ℝ), (∀ i, ContDiff ℝ 1 (f i)) →
  (∀ i, PoissonCommuteOn n w det (f i) U0) → (∀ i j, PoissonCommuteOn n w (f i) (f j) U0) →
  ∀ X ∈ V0, finrank ℝ (span ℝ (range fun i => fderiv ℝ (f i) X)) ≤
   2 * n ^ 2 - 1) : ¬ IsC1CompletelyIntegrable n w det ∧ ¬ IsCompletelyIntegrable n w det := by
 have c1 : ¬ IsC1CompletelyIntegrable n w det := fun ⟨f, hf, hH, hp, hd⟩ => by
  obtain ⟨X, hX, li⟩ := hd.inter_open_nonempty V0 vo vn
  have hl := hc (2 * n ^ 2) f hf (fun i Y _ => hH i Y) (fun i j Y _ => hp i j Y) X hX
  rw [finrank_span_eq_card li, Fintype.card_fin] at hl; have : 1 ≤ 2 * n ^ 2 := by nlinarith
  omega
 exact ⟨c1, fun ⟨f, hf, ⟨i, hi⟩, hp, hd⟩ =>
  c1 ⟨f, fun j => (hf j).of_le (by simp), fun j => hi ▸ hp i j, hp, hd⟩⟩
end

/--
Step D (all `n ≥ 1`): Global `C^∞` Schur-complement symplectic lift of `ω₂^{(1)}` from
`M₂(ℝ)` to `M_{2n}(ℝ)` with open-set `C^1` rank cap `≤ 2n² - 1`.

**Theorem 5 (Global exact smooth non-integrable symplectic structures for `det` in all even
dimensions).** For every `n ≥ 1`, there exists a globally exact smooth symplectic structure `ω₂`
on `M_{2n}(ℝ)` (and, when `n = 1`, agreeing identically with `canonicalSympForm 1` outside a
compact subset of `GL₂⁺(ℝ)`) together with nonempty open subsets `𝒱 ⊆ 𝒰 ⊆ {X | 0 < X.det}` such
that:
1. every `C^1` family `f : ι → M_{2n}(ℝ) → ℝ` commuting with `Matrix.det` and pairwise commuting
   on `𝒰` satisfies `finrank ℝ (span ℝ (range fun i => fderiv ℝ (f i) X)) ≤ 2n² - 1` at every
   `X ∈ 𝒱` (so at `n = 1`, every `C^1` local integral of `det` on `𝒰` has differential parallel
   to `d(det)_X` throughout `𝒱`);
2. `¬ IsC1CompletelyIntegrable n ω₂ Matrix.det`; and
3. `¬ IsCompletelyIntegrable n ω₂ Matrix.det`.
-/
theorem exists_smooth_nonintegrable_symplectic (n : ℕ) (hn : 1 ≤ n) :
    ∃ (ω₂ : TwoForm n) (𝒰 𝒱 : Set (MatrixSpace n)),
      IsSymplecticStructure n ω₂ ∧
        IsExactTwoForm n ω₂ ∧
        IsOpen 𝒰 ∧ IsOpen 𝒱 ∧ 𝒱.Nonempty ∧ 𝒱 ⊆ 𝒰 ∧ (∀ X ∈ 𝒰, 0 < X.det) ∧
        (∀ (k : ℕ) (f : Fin k → MatrixSpace n → ℝ),
          (∀ i, ContDiff ℝ 1 (f i)) →
          (∀ i, PoissonCommuteOn n ω₂ Matrix.det (f i) 𝒰) →
          (∀ i j, PoissonCommuteOn n ω₂ (f i) (f j) 𝒰) →
          ∀ X ∈ 𝒱,
            Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => fderiv ℝ (f i) X)) ≤
              2 * n ^ 2 - 1) ∧
        ¬ IsC1CompletelyIntegrable n ω₂ Matrix.det ∧
        ¬ IsCompletelyIntegrable n ω₂ Matrix.det ∧
        (n = 1 → ∃ K : Set (MatrixSpace n),
          IsCompact K ∧ (∀ X ∈ K, 0 < X.det) ∧
            ∀ X, X ∉ K → ω₂ X = canonicalSympForm n X) := by
 rcases eq_or_lt_of_le hn with rfl | hgt
 · obtain ⟨w2, a2, K1, U1, V1, hs, ha, hd, kc, kp, ho, uo, vo, vn, sb, hp, cl⟩ := s3b_m2
   have hc (k) (f : Fin k → _) (hf : ∀ i, ContDiff ℝ 1 (f i))
     (hH : ∀ i, PoissonCommuteOn 1 w2 Matrix.det (f i) U1)
     (_ : ∀ i j, PoissonCommuteOn 1 w2 (f i) (f j) U1) (X) (hX : X ∈ V1) :
     Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => fderiv ℝ (f i) X)) ≤ 2 * 1 ^ 2 - 1 :=
    (Submodule.finrank_mono (Submodule.span_le.mpr (by
     rintro _ ⟨i, rfl⟩; obtain ⟨r, hr⟩ := cl (f i) (hf i) (hH i) X hX; dsimp only; rw [hr]
     exact Submodule.smul_mem _ r (Submodule.subset_span rfl)))).trans
     (finrank_span_le_card ({fderiv ℝ Matrix.det X} : Set _))
   obtain ⟨c1, sm⟩ := s3b_ni le_rfl vo vn hc
   exact ⟨w2, U1, V1, hs, ⟨a2, ha, hd⟩, uo, vo, vn, sb, hp, hc, c1, sm, fun _ => ⟨K1, kc, kp, ho⟩⟩
 · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
   obtain ⟨w2, U0, V0, hs, ex, uo, vo, vn, sb, hp, hc⟩ := s3b_lf m
   obtain ⟨c1, sm⟩ := s3b_ni (by omega) vo vn hc
   exact ⟨w2, U0, V0, hs, ex, uo, vo, vn, sb, hp, hc, c1, sm, fun h => by omega⟩

/--
**Theorem 6 (Complete affirmative resolution of MathOverflow 306032 in all even dimensions).**
For every `n ≥ 1`, `M_{2n}(ℝ)` admits two smooth (and globally exact) symplectic structures
`ω₁, ω₂` such that `Matrix.det : M_{2n}(ℝ) → ℝ` is completely integrable (and polynomially
completely integrable, with constant-coefficient `ω₁ = canonicalSympForm n`) with respect to `ω₁`,
and is not completely integrable (nor even `C^1` completely integrable) with respect to `ω₂`.
-/
theorem mathoverflow_306032 :
    ∀ n : ℕ, 1 ≤ n →
      ∃ ω₁ ω₂ : TwoForm n,
        IsSymplecticStructure n ω₁ ∧
          IsSymplecticStructure n ω₂ ∧
          IsCompletelyIntegrable n ω₁ Matrix.det ∧
          ¬ IsCompletelyIntegrable n ω₂ Matrix.det := fun n hn => by
 obtain ⟨hs₁, _, _, _, hi₁⟩ := howe_dualPair_polynomial_integrability n hn
 obtain ⟨ω₂, _, _, hs₂, _, _, _, _, _, _, _, _, hni₂, _⟩ :=
  exists_smooth_nonintegrable_symplectic n hn
 exact ⟨canonicalSympForm n, ω₂, hs₁, hs₂, hi₁, hni₂⟩

end Mathoverflow306032

theorem OMA.solution : type_of% @OMA.S_mo_306032.main :=
  Mathoverflow306032.mathoverflow_306032
