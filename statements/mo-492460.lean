import Mathlib

/-!
# Are all gradient almost Ricci solitons locally multiply warped products?

Source: https://mathoverflow.net/questions/492460

A smooth Riemannian manifold `(M, g)` is a non-trivial gradient almost Ricci soliton if
there exist smooth non-constant functions `f, λ : M → ℝ` satisfying
`Ric(g) + Hess_g(f) = λ · g`.

The question conjectures that every non-trivial gradient almost Ricci soliton is locally
a (possibly multiply) warped product over a one-dimensional base with Einstein fibers:
around every point `p ∈ M`, there exists an open neighborhood `U ∋ p` isometric to an open
subset of `(I × N₁ × ⋯ × N_k, ds² + ∑_{r=1}^k h_r(s)² g_r)` where each `(N_r, g_r)` is an
Einstein manifold and each `h_r : I → (0, ∞)` is a smooth function of `s` alone.

Conventions:
* We state the conjecture for global smooth Riemannian metrics on `ℝ^n` (`Fin n → ℝ`,
  `n ≥ 3`), represented by smooth symmetric positive-definite matrix-valued functions
  `g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ`. Since any smooth manifold is locally
  diffeomorphic to an open subset of Euclidean space, a local isometry into a multiply
  warped product with Einstein fibers is faithfully represented in coordinate charts
  `I × W₁ × ⋯ × W_k ⊆ ℝ^n` by a smooth map `φ : U → ℝ^n` pulling back the warped product
  metric `ds² + ∑_r h_r(s)² g_r` to `g` on `U`.
* Partial derivatives use `fderiv ℝ` along standard basis vectors `Pi.single i 1`;
  Christoffel symbols, the Ricci tensor, and the Riemannian Hessian are defined by their
  standard coordinate formulas.
* An Einstein metric on an open set `W ⊆ ℝ^d` satisfies `Ric(g) = c • g` on `W` for a
  constant `c : ℝ`.
-/

namespace OMA.S_mo_492460

/-- Partial derivative along the `i`-th standard coordinate direction in `ℝ^n`. -/
noncomputable def pderiv {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : (Fin n → ℝ) → F) (i : Fin n) (x : Fin n → ℝ) : F :=
  fderiv ℝ φ x (Pi.single i (1 : ℝ))

/-- A smooth Riemannian metric on an open subset `U ⊆ ℝ^n`. -/
def IsSmoothRiemannianMetric {n : ℕ} (U : Set (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsOpen U ∧
  (∀ i j : Fin n, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x i j) U) ∧
  ∀ x ∈ U, (g x).IsSymm ∧ ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v ((g x).mulVec v)

/-- Christoffel symbols `Γ^k_{ij}(x)` of a metric `g` in coordinates on `ℝ^n`. -/
noncomputable def christoffel {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (k i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin n, (g x)⁻¹ k l *
    (pderiv (fun y => g y l i) j x + pderiv (fun y => g y l j) i x -
      pderiv (fun y => g y i j) l x)

/-- The Ricci curvature tensor `Ric_{ij}(x)` of a metric `g` in coordinates on `ℝ^n`. -/
noncomputable def ricciTensor {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    (∑ k : Fin n,
      (pderiv (fun y => christoffel g y k i j) k x -
       pderiv (fun y => christoffel g y k i k) j x)) +
    (∑ k : Fin n, ∑ l : Fin n,
      (christoffel g x k k l * christoffel g x l i j -
       christoffel g x k j l * christoffel g x l i k))

/-- The Riemannian Hessian `Hess_g(f)_{ij}(x)` of a smooth function `f : ℝ^n → ℝ`. -/
noncomputable def hessian {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    pderiv (pderiv f i) j x - ∑ k : Fin n, christoffel g x k i j * pderiv f k x

/-- A smooth Riemannian metric `g` on an open set `W ⊆ ℝ^d` is Einstein if `Ric(g) = c • g`
on `W` for some constant `c : ℝ`. -/
def IsEinstein {d : ℕ} (W : Set (Fin d → ℝ))
    (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  IsSmoothRiemannianMetric W g ∧ ∃ c : ℝ, ∀ x ∈ W, ricciTensor g x = c • g x

/-- Jacobian matrix `(J φ x)_{a, i} = ∂_i φ^a(x)` of a map `φ : ℝ^n → ℝ^n`. -/
noncomputable def jacobian {n : ℕ} (φ : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a i => pderiv (fun y => φ y a) i x

/-- Base coordinate `s ∈ ℝ` extracted via a block coordinate equivalence `e`. -/
def baseCoord {n k : ℕ} {d : Fin k → ℕ}
    (e : Fin n ≃ Unit ⊕ (Σ r : Fin k, Fin (d r))) (y : Fin n → ℝ) : ℝ :=
  y (e.symm (Sum.inl ()))

/-- `r`-th fiber coordinate extracted via a block coordinate equivalence `e`. -/
def fiberCoord {n k : ℕ} {d : Fin k → ℕ}
    (e : Fin n ≃ Unit ⊕ (Σ r : Fin k, Fin (d r))) (r : Fin k) (y : Fin n → ℝ) :
    Fin (d r) → ℝ :=
  fun a => y (e.symm (Sum.inr ⟨r, a⟩))

/-- The open product domain `I × W₁ × ⋯ × W_k ⊆ ℝ^n` under coordinate equivalence `e`. -/
def warpedDomain {n k : ℕ} {d : Fin k → ℕ}
    (e : Fin n ≃ Unit ⊕ (Σ r : Fin k, Fin (d r)))
    (I : Set ℝ) (W : ∀ r : Fin k, Set (Fin (d r) → ℝ)) : Set (Fin n → ℝ) :=
  {y | baseCoord e y ∈ I ∧ ∀ r : Fin k, fiberCoord e r y ∈ W r}

/-- Multiply warped product metric `ds² + ∑_{r=1}^k h_r(s)² g_r` on `ℝ^n`. -/
def warpedMetric {n k : ℕ} {d : Fin k → ℕ}
    (e : Fin n ≃ Unit ⊕ (Σ r : Fin k, Fin (d r)))
    (h : Fin k → ℝ → ℝ)
    (gF : ∀ r : Fin k, (Fin (d r) → ℝ) → Matrix (Fin (d r)) (Fin (d r)) ℝ)
    (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    match e i, e j with
    | Sum.inl _, Sum.inl _ => 1
    | Sum.inr ⟨r₁, a₁⟩, Sum.inr ⟨r₂, a₂⟩ =>
      if hr : r₁ = r₂ then
        (h r₁ (baseCoord e y)) ^ 2 * gF r₁ (fiberCoord e r₁ y) a₁ (hr ▸ a₂)
      else 0
    | _, _ => 0

/-- `(ℝ^n, g)` is locally a multiply warped product with Einstein fibers around `p`. -/
def IsLocallyMultiplyWarpedProduct {n : ℕ}
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) : Prop :=
  ∃ (U : Set (Fin n → ℝ)) (k : ℕ) (d : Fin k → ℕ)
    (e : Fin n ≃ Unit ⊕ (Σ r : Fin k, Fin (d r)))
    (I : Set ℝ) (W : ∀ r : Fin k, Set (Fin (d r) → ℝ))
    (h : Fin k → ℝ → ℝ)
    (gF : ∀ r : Fin k, (Fin (d r) → ℝ) → Matrix (Fin (d r)) (Fin (d r)) ℝ)
    (φ : (Fin n → ℝ) → (Fin n → ℝ)),
    IsOpen U ∧ p ∈ U ∧ 1 ≤ k ∧
    IsOpen I ∧
    (∀ r : Fin k, ContDiffOn ℝ (⊤ : ℕ∞) (h r) I ∧ ∀ s ∈ I, 0 < h r s) ∧
    (∀ r : Fin k, IsEinstein (W r) (gF r)) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) φ U ∧
    Set.MapsTo φ U (warpedDomain e I W) ∧
    ∀ x ∈ U, (jacobian φ x).transpose * warpedMetric e h gF (φ x) * jacobian φ x = g x

/-- Conjecture of MO 492460: every non-trivial gradient almost Ricci soliton (here stated
for global smooth metrics on `ℝ^n`, `n ≥ 3`) is locally a multiply warped product over a
one-dimensional base with Einstein fibers. -/
theorem main :
    ∀ (n : ℕ) (_ : 3 ≤ n)
      (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
      (f lam : (Fin n → ℝ) → ℝ),
      IsSmoothRiemannianMetric Set.univ g →
      ContDiff ℝ (⊤ : ℕ∞) f →
      ContDiff ℝ (⊤ : ℕ∞) lam →
      (∃ x y, f x ≠ f y) →
      (∃ x y, lam x ≠ lam y) →
      (∀ x, ricciTensor g x + hessian g f x = lam x • g x) →
      ∀ p : Fin n → ℝ, IsLocallyMultiplyWarpedProduct g p := by
  sorry

end OMA.S_mo_492460
