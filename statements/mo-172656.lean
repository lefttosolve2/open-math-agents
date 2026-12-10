import Mathlib

/-!
# Integrability of Hessian eigenspace distributions on a Riemannian manifold

Source: https://mathoverflow.net/questions/172656

Let `(M, g)` be a Riemannian manifold, `f : M → ℝ` a smooth function, and `H` the Hessian of `f`
with respect to the Levi-Civita connection of `g`. Suppose `lam : ℝ` is nowhere an eigenvalue of
`H`, so the tangent space at every point splits orthogonally into `T^{<lam}` and `T^{>lam}`, the
sums of eigenspaces with eigenvalues `< lam` and `> lam`, respectively.

Working in any local coordinate chart `U ⊆ ℝ^n` with `C³` Riemannian metric `g` and `C³` function
`f`, `T^{<lam}` and `T^{>lam}` are `C¹` distributions, so by Frobenius's theorem integrability is
equivalent to involutivity (`IsInvolutiveOn`). We prove:

1. **Orthogonal splitting and exact necessary and sufficient conditions**:
   At every `x ∈ U`, `T^{<lam}_x` and `T^{>lam}_x` form a `g`-orthogonal direct sum. Moreover,
   `T^{<lam}` is involutive on `U` if and only if at every `x ∈ U`, for all eigenvectors `v, w`
   of `H_x` with eigenvalues `α, α' < lam` and every eigenvector `z` of `H_x` with eigenvalue
   `β > lam`,
   `(α - α') * (∇_v Hess_f)(w, z) + (β - α') * R(v, w, z, grad f) = 0`
   (and dually for `T^{>lam}` with `α, α' > lam` and `β < lam`).
2. **Constant-sectional-curvature specialization**:
   When `(U, g)` has constant sectional curvature `κ` (in particular, flat `ℝ^n`), the curvature
   term vanishes identically, so `T^{<lam}` is involutive iff `(∇_v Hess_f)(w, z) = 0` whenever
   `α ≠ α' < lam < β`. In particular, if `H` has at most one distinct eigenvalue `< lam` at every
   point of `U`, then `T^{<lam}` is automatically involutive (and dually for `T^{>lam}`).
3. **Flat counterexample (distinct eigenvalues)**:
   On flat `ℝ^3` near `0`, there exists a `C³` function `f` with `0` nowhere an eigenvalue of `H`
   and `finrank(T^{<0}_0) = 2` such that `T^{<0}` is not involutive.
4. **Curved counterexample (pure curvature obstruction)**:
   On `ℝ^3` near `0`, there exist a `C³` Riemannian metric `g` and a `C³` function `f` with `0`
   nowhere an eigenvalue of `H`, `finrank(T^{<0}_0) = 2`, and `T^{<0}_0` a single eigenspace of
   `H_0` (eigenvalue `-1`), such that `T^{<0}` is not involutive.
-/

namespace OMA.S_mo_172656

open Matrix

/-- Coordinate tangent vector space `ℝ^n`. -/
abbrev Vec (n : ℕ) := Fin n → ℝ

/-- Partial derivative in coordinate direction `i` via `fderiv`. -/
noncomputable def pderiv {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Vec n → F) (i : Fin n) (x : Vec n) : F :=
  fderiv ℝ h x (Pi.single i 1)

/-- Riemannian inner product `g_x(u, v)`. -/
def metricInner {n : ℕ} (g : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (x : Vec n) (u v : Vec n) : ℝ :=
  dotProduct u (g x *ᵥ v)

/-- `g` is a `C³` Riemannian metric on `U`: each entry is `C³`, and `g x` is symmetric and
positive definite at every `x ∈ U`. -/
def IsRiemannianMetricOn {n : ℕ} (U : Set (Vec n))
    (g : Vec n → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j : Fin n, ContDiffOn ℝ 3 (fun x => g x i j) U) ∧ ∀ x ∈ U, (g x).PosDef

/-- Levi-Civita Christoffel symbols `Γ^k_{ij}(x)`. -/
noncomputable def christoffel {n : ℕ} (g : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (x : Vec n) (k i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ m : Fin n,
    (g x)⁻¹ k m *
      (pderiv (fun y => g y j m) i x +
       pderiv (fun y => g y i m) j x -
       pderiv (fun y => g y i j) m x)

/-- Lie bracket `[X, Y](x) = DY_x(X_x) - DX_x(Y_x)` of vector fields on `ℝ^n`. -/
noncomputable def lieBracket {n : ℕ} (X Y : Vec n → Vec n) (x : Vec n) : Vec n :=
  fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)

/-- Riemannian gradient `(grad_g f)^k(x) = ∑_j g^{kj}(x) ∂_j f(x)`. -/
noncomputable def grad {n : ℕ} (g : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (f : Vec n → ℝ) (x : Vec n) : Vec n :=
  (g x)⁻¹ *ᵥ (fun j => pderiv f j x)

/-- Coordinate matrix of the Hessian `(0, 2)`-tensor `Hess_{ij}(f)(x)`. -/
noncomputable def hessianMatrix {n : ℕ} (g : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (f : Vec n → ℝ) (x : Vec n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    pderiv (pderiv f j) i x - ∑ k : Fin n, christoffel g x k i j * pderiv f k x

/-- Self-adjoint `(1, 1)`-Hessian operator `H_f(x) = g(x)⁻¹ * Hess_f(x)`. -/
noncomputable def hessianOp {n : ℕ} (g : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (f : Vec n → ℝ) (x : Vec n) : Matrix (Fin n) (Fin n) ℝ :=
  (g x)⁻¹ * hessianMatrix g f x

/-- Components `(∇_k Hess_f)_{ij}(x)` of the covariant derivative of the Hessian. -/
noncomputable def covDerivHessianComp {n : ℕ} (g : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (f : Vec n → ℝ) (x : Vec n) (k i j : Fin n) : ℝ :=
  pderiv (fun y => hessianMatrix g f y i j) k x -
    ∑ m : Fin n, christoffel g x m k i * hessianMatrix g f x m j -
    ∑ m : Fin n, christoffel g x m k j * hessianMatrix g f x i m

/-- Covariant derivative `(∇_u Hess_f)(v, w)` at `x`. -/
noncomputable def covDerivHessian {n : ℕ} (g : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (f : Vec n → ℝ) (x : Vec n) (u v w : Vec n) : ℝ :=
  ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
    covDerivHessianComp g f x k i j * u k * v i * w j

/-- Riemann curvature components `R^l_{kij}(x)` with `R(∂_i, ∂_j) ∂_k = ∑_l R^l_{kij} ∂_l`. -/
noncomputable def riemannComp {n : ℕ} (g : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (x : Vec n) (l k i j : Fin n) : ℝ :=
  pderiv (fun y => christoffel g y l j k) i x -
    pderiv (fun y => christoffel g y l i k) j x +
    ∑ m : Fin n,
      (christoffel g x l i m * christoffel g x m j k -
       christoffel g x l j m * christoffel g x m i k)

/-- Riemann curvature `(0, 4)`-tensor `R_x(u, v, w, z) = g_x(R(u, v) w, z)`. -/
noncomputable def riemannForm {n : ℕ} (g : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (x : Vec n) (u v w z : Vec n) : ℝ :=
  ∑ a : Fin n, ∑ l : Fin n, ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
    g x a l * riemannComp g x l k i j * u i * v j * w k * z a

/-- Constant sectional curvature `κ` on `U`. -/
def HasConstSectionalCurvatureOn {n : ℕ} (U : Set (Vec n))
    (g : Vec n → Matrix (Fin n) (Fin n) ℝ) (κ : ℝ) : Prop :=
  ∀ x ∈ U, ∀ u v w z : Vec n,
    riemannForm g x u v w z =
      κ * (metricInner g x v w * metricInner g x u z -
           metricInner g x u w * metricInner g x v z)

/-- `lam` is nowhere an eigenvalue of `hessianOp g f` on `U`. -/
def NowhereEigenvalueOn {n : ℕ} (U : Set (Vec n))
    (g : Vec n → Matrix (Fin n) (Fin n) ℝ) (f : Vec n → ℝ) (lam : ℝ) : Prop :=
  ∀ x ∈ U, ∀ v : Vec n, hessianOp g f x *ᵥ v = lam • v → v = 0

/-- The subbundle `T^{<lam}_x`, spanned by eigenvectors of `H_f(x)` with eigenvalue `< lam`. -/
noncomputable def subbundleLt {n : ℕ} (g : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (f : Vec n → ℝ) (lam : ℝ) (x : Vec n) : Submodule ℝ (Vec n) :=
  Submodule.span ℝ {v : Vec n | ∃ μ : ℝ, μ < lam ∧ hessianOp g f x *ᵥ v = μ • v}

/-- The subbundle `T^{>lam}_x`, spanned by eigenvectors of `H_f(x)` with eigenvalue `> lam`. -/
noncomputable def subbundleGt {n : ℕ} (g : Vec n → Matrix (Fin n) (Fin n) ℝ)
    (f : Vec n → ℝ) (lam : ℝ) (x : Vec n) : Submodule ℝ (Vec n) :=
  Submodule.span ℝ {v : Vec n | ∃ μ : ℝ, lam < μ ∧ hessianOp g f x *ᵥ v = μ • v}

/-- A distribution `D` on an open set `U ⊆ ℝ^n` is involutive (Frobenius-integrable for `C¹`
distributions) if the Lie bracket of any two `C¹` local sections lies in `D`. -/
def IsInvolutiveOn {n : ℕ} (U : Set (Vec n)) (D : Vec n → Submodule ℝ (Vec n)) : Prop :=
  ∀ V : Set (Vec n), IsOpen V → V ⊆ U →
    ∀ X Y : Vec n → Vec n,
      ContDiffOn ℝ 1 X V → ContDiffOn ℝ 1 Y V →
      (∀ x ∈ V, X x ∈ D x) → (∀ x ∈ V, Y x ∈ D x) →
      ∀ x ∈ V, lieBracket X Y x ∈ D x

/-- Pointwise algebraic integrability condition for `T^{<lam}`. -/
def IntegrabilityCondLt {n : ℕ} (U : Set (Vec n))
    (g : Vec n → Matrix (Fin n) (Fin n) ℝ) (f : Vec n → ℝ) (lam : ℝ) : Prop :=
  ∀ x ∈ U, ∀ v w z : Vec n, ∀ α α' β : ℝ,
    α < lam → α' < lam → lam < β →
    hessianOp g f x *ᵥ v = α • v →
    hessianOp g f x *ᵥ w = α' • w →
    hessianOp g f x *ᵥ z = β • z →
    (α - α') * covDerivHessian g f x v w z +
      (β - α') * riemannForm g x v w z (grad g f x) = 0

/-- Pointwise algebraic integrability condition for `T^{>lam}`. -/
def IntegrabilityCondGt {n : ℕ} (U : Set (Vec n))
    (g : Vec n → Matrix (Fin n) (Fin n) ℝ) (f : Vec n → ℝ) (lam : ℝ) : Prop :=
  ∀ x ∈ U, ∀ v w z : Vec n, ∀ α α' β : ℝ,
    lam < α → lam < α' → β < lam →
    hessianOp g f x *ᵥ v = α • v →
    hessianOp g f x *ᵥ w = α' • w →
    hessianOp g f x *ᵥ z = β • z →
    (α - α') * covDerivHessian g f x v w z +
      (β - α') * riemannForm g x v w z (grad g f x) = 0

/-- Complete characterization of Frobenius integrability (involutivity) of the Hessian spectral
subbundles `T^{<lam}` and `T^{>lam}`, together with the constant-curvature specialization and
sharp flat and curved non-integrability counterexamples. -/
theorem main :
    (∀ (n : ℕ) (U : Set (Vec n)) (g : Vec n → Matrix (Fin n) (Fin n) ℝ)
        (f : Vec n → ℝ) (lam : ℝ),
      IsOpen U → IsRiemannianMetricOn U g → ContDiffOn ℝ 3 f U →
      NowhereEigenvalueOn U g f lam →
      (∀ x ∈ U,
        IsCompl (subbundleLt g f lam x) (subbundleGt g f lam x) ∧
        ∀ u ∈ subbundleLt g f lam x, ∀ v ∈ subbundleGt g f lam x,
          metricInner g x u v = 0) ∧
      (IsInvolutiveOn U (subbundleLt g f lam) ↔ IntegrabilityCondLt U g f lam) ∧
      (IsInvolutiveOn U (subbundleGt g f lam) ↔ IntegrabilityCondGt U g f lam)) ∧
    (∀ (n : ℕ) (U : Set (Vec n)) (g : Vec n → Matrix (Fin n) (Fin n) ℝ)
        (f : Vec n → ℝ) (lam κ : ℝ),
      IsOpen U → IsRiemannianMetricOn U g → ContDiffOn ℝ 3 f U →
      NowhereEigenvalueOn U g f lam → HasConstSectionalCurvatureOn U g κ →
      (IsInvolutiveOn U (subbundleLt g f lam) ↔
        ∀ x ∈ U, ∀ v w z : Vec n, ∀ α α' β : ℝ,
          α < lam → α' < lam → α ≠ α' → lam < β →
          hessianOp g f x *ᵥ v = α • v →
          hessianOp g f x *ᵥ w = α' • w →
          hessianOp g f x *ᵥ z = β • z →
          covDerivHessian g f x v w z = 0) ∧
      ((∀ x ∈ U, ∃ α : ℝ, ∀ v ∈ subbundleLt g f lam x, hessianOp g f x *ᵥ v = α • v) →
        IsInvolutiveOn U (subbundleLt g f lam)) ∧
      ((∀ x ∈ U, ∃ β : ℝ, ∀ v ∈ subbundleGt g f lam x, hessianOp g f x *ᵥ v = β • v) →
        IsInvolutiveOn U (subbundleGt g f lam))) ∧
    (∃ (U : Set (Vec 3)) (f : Vec 3 → ℝ),
      IsOpen U ∧ (0 : Vec 3) ∈ U ∧ ContDiffOn ℝ 3 f U ∧
      let g : Vec 3 → Matrix (Fin 3) (Fin 3) ℝ := fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)
      IsRiemannianMetricOn U g ∧
      HasConstSectionalCurvatureOn U g 0 ∧
      NowhereEigenvalueOn U g f 0 ∧
      Module.finrank ℝ (subbundleLt g f 0 0) = 2 ∧
      ¬ IsInvolutiveOn U (subbundleLt g f 0)) ∧
    (∃ (U : Set (Vec 3)) (g : Vec 3 → Matrix (Fin 3) (Fin 3) ℝ) (f : Vec 3 → ℝ),
      IsOpen U ∧ (0 : Vec 3) ∈ U ∧ IsRiemannianMetricOn U g ∧ ContDiffOn ℝ 3 f U ∧
      NowhereEigenvalueOn U g f 0 ∧
      Module.finrank ℝ (subbundleLt g f 0 0) = 2 ∧
      (∀ v ∈ subbundleLt g f 0 0, hessianOp g f 0 *ᵥ v = (-1 : ℝ) • v) ∧
      ¬ IsInvolutiveOn U (subbundleLt g f 0)) := by sorry

end OMA.S_mo_172656
