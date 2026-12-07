import Mathlib

/-!
# MathOverflow 203472: Canonical metric of toric Kahler manifolds

Let `X_P` be the non-compact toric Kahler manifold associated to an unbounded Delzant polygon
`P ⊆ ℝ²` (Delzant 1988; Abreu and Sena-Dias 2012, Definition 2.2) and let `g` be the canonical
toric Kahler metric constructed by Guillemin (1994, Theorems 3.3 and 5.1) via Kahler reduction of
standard flat `ℂ^d` at the moment-map level set `Z_P` by the subtorus `N_P = exp(2π i ker π)`.

By horizontal lifting for the Riemannian submersion `Z_P → Z_P / N_P = X_P`, the Riemannian
distance `d_g` of the real part of `g` on `X_P` equals the infimum of Euclidean lengths of `C¹`
curves in `Z_P` joining the corresponding `N_P`-fibers, and by Hopf-Rinow `(X_P, Re g)` is a
complete Riemannian manifold if and only if `(X_P, d_g)` is a complete metric space.

We formalize the first (yes/no) question asking whether `Re g` is always complete; the open-ended
second question asking for an effective way to compute the distance function is omitted.
-/

namespace OMA.S_mo_203472

/-- The `i`-th facet-defining affine function `ℓ_i(x) = ⟨ν_i, x⟩ - λ_i` on `ℝ²`. -/
def edgeAffine {d : ℕ} (ν : Fin d → Fin 2 → ℤ) (lam : Fin d → ℝ)
    (i : Fin d) (x : Fin 2 → ℝ) : ℝ :=
  (ν i 0 : ℝ) * x 0 + (ν i 1 : ℝ) * x 1 - lam i

/-- The convex polygonal region `P = {x ∈ ℝ² | ∀ i, 0 ≤ ℓ_i(x)}`. -/
def momentPolygon {d : ℕ} (ν : Fin d → Fin 2 → ℤ) (lam : Fin d → ℝ) :
    Set (Fin 2 → ℝ) :=
  {x | ∀ i : Fin d, 0 ≤ edgeAffine ν lam i x}

/-- A non-compact (unbounded) Delzant polygon `P ⊆ ℝ²` with `d` irredundant facets `ℓ_i(x) ≥ 0`,
primitive inward lattice normals `ν_i ∈ ℤ²`, nonempty interior, at least one vertex (following
Abreu and Sena-Dias 2012, Definition 2.2), simplicity (at most two edges meet at any point of
`P`), and unimodularity (`|det(ν_i, ν_j)| = 1` at every vertex where two edges meet). -/
def IsUnboundedDelzantPolygon (d : ℕ) (ν : Fin d → Fin 2 → ℤ) (lam : Fin d → ℝ) : Prop :=
  ¬ Bornology.IsBounded (momentPolygon ν lam) ∧
  (∃ x : Fin 2 → ℝ, ∀ i : Fin d, 0 < edgeAffine ν lam i x) ∧
  (∀ i : Fin d, IsCoprime (ν i 0) (ν i 1)) ∧
  (∀ i : Fin d, ∃ x ∈ momentPolygon ν lam,
    edgeAffine ν lam i x = 0 ∧ ∀ j : Fin d, j ≠ i → 0 < edgeAffine ν lam j x) ∧
  (∃ (x : Fin 2 → ℝ) (i j : Fin d), x ∈ momentPolygon ν lam ∧ i ≠ j ∧
    edgeAffine ν lam i x = 0 ∧ edgeAffine ν lam j x = 0) ∧
  (∀ x ∈ momentPolygon ν lam, ∀ i j k : Fin d,
    edgeAffine ν lam i x = 0 → edgeAffine ν lam j x = 0 → edgeAffine ν lam k x = 0 →
    i = j ∨ i = k ∨ j = k) ∧
  (∀ x ∈ momentPolygon ν lam, ∀ i j : Fin d, i ≠ j →
    edgeAffine ν lam i x = 0 → edgeAffine ν lam j x = 0 →
    |ν i 0 * ν j 1 - ν i 1 * ν j 0| = 1)

/-- The Delzant moment-map level set `Z_P ⊆ ℂ^d`, equipped with the standard flat Kahler
(`L²` Hermitian) metric on `ℂ^d = EuclideanSpace ℂ (Fin d)`. -/
def delzantLevelSet {d : ℕ} (ν : Fin d → Fin 2 → ℤ) (lam : Fin d → ℝ) :
    Set (EuclideanSpace ℂ (Fin d)) :=
  {z | ∃ x : Fin 2 → ℝ, ∀ i : Fin d, ‖z.ofLp i‖ ^ 2 / 2 = edgeAffine ν lam i x}

/-- The Delzant subtorus `N_P = exp(2π i ker(π : ℝ^d → ℝ²)) ⊆ (S¹)^d`, where `π(e_i) = ν_i`. -/
def delzantSubtorus {d : ℕ} (ν : Fin d → Fin 2 → ℤ) : Set (Fin d → ℂ) :=
  {u | ∃ α : Fin d → ℝ,
    (∑ i : Fin d, α i * (ν i 0 : ℝ)) = 0 ∧
    (∑ i : Fin d, α i * (ν i 1 : ℝ)) = 0 ∧
    ∀ i : Fin d, u i = Complex.exp (((2 * Real.pi * α i : ℝ) : ℂ) * Complex.I)}

/-- Coordinatewise unitary torus action on `ℂ^d = EuclideanSpace ℂ (Fin d)`. -/
noncomputable def torusAction {d : ℕ} (u : Fin d → ℂ)
    (z : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (fun i => u i * z.ofLp i)

/-- The `N_P`-orbit equivalence relation on the Delzant level set `Z_P`. -/
def delzantOrbitRel {d : ℕ} (ν : Fin d → Fin 2 → ℤ) (lam : Fin d → ℝ)
    (z w : delzantLevelSet ν lam) : Prop :=
  ∃ u ∈ delzantSubtorus ν, torusAction u z.1 = w.1

/-- The non-compact toric Kahler manifold `X_P = Z_P / N_P` associated to `P` by the
Delzant-Guillemin Kahler reduction of flat `ℂ^d`. -/
def ToricKahlerManifold {d : ℕ} (ν : Fin d → Fin 2 → ℤ) (lam : Fin d → ℝ) : Type :=
  Quot (delzantOrbitRel ν lam)

/-- Euclidean lengths of `C¹` curves in `Z_P` joining the `N_P`-fiber over `p` to the `N_P`-fiber
over `q`; by horizontal lifting for the Riemannian submersion `Z_P → Z_P / N_P = X_P`, their
infimum equals the Riemannian distance of the real part of Guillemin's canonical Kahler metric on
`X_P`. -/
def guilleminCurveLengths {d : ℕ} (ν : Fin d → Fin 2 → ℤ) (lam : Fin d → ℝ)
    (p q : ToricKahlerManifold ν lam) : Set ℝ :=
  {L : ℝ | ∃ (γ : ℝ → EuclideanSpace ℂ (Fin d))
      (h0 : γ 0 ∈ delzantLevelSet ν lam) (h1 : γ 1 ∈ delzantLevelSet ν lam),
    ContDiff ℝ 1 γ ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ delzantLevelSet ν lam) ∧
    Quot.mk (delzantOrbitRel ν lam) ⟨γ 0, h0⟩ = p ∧
    Quot.mk (delzantOrbitRel ν lam) ⟨γ 1, h1⟩ = q ∧
    L = ∫ t in (0 : ℝ)..1, ‖deriv γ t‖}

/-- The Riemannian distance function `d_g : X_P × X_P → ℝ` induced by the real part of
Guillemin's canonical Kahler metric `g` on `X_P`. -/
noncomputable def guilleminDist {d : ℕ} (ν : Fin d → Fin 2 → ℤ) (lam : Fin d → ℝ)
    (p q : ToricKahlerManifold ν lam) : ℝ :=
  sInf (guilleminCurveLengths ν lam p q)

/-- A distance function `dist` on `X` is a complete metric. -/
def IsCompleteMetric {X : Type*} (dist : X → X → ℝ) : Prop :=
  (∀ p q : X, 0 ≤ dist p q) ∧
  (∀ p : X, dist p p = 0) ∧
  (∀ p q : X, dist p q = 0 → p = q) ∧
  (∀ p q : X, dist p q = dist q p) ∧
  (∀ p q r : X, dist p r ≤ dist p q + dist q r) ∧
  (∀ seq : ℕ → X,
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → dist (seq m) (seq n) < ε) →
    ∃ p : X, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → dist (seq n) p < ε)

/-- For every non-compact toric Kahler manifold `X_P` associated to an unbounded Delzant polygon
`P`, the real part of Guillemin's canonical Kahler metric is a complete Riemannian metric: every
pair of points is joined by an admissible `C¹` curve and the induced Riemannian distance is a
complete metric on `X_P`. -/
theorem main :
    ∀ (d : ℕ) (ν : Fin d → Fin 2 → ℤ) (lam : Fin d → ℝ),
      IsUnboundedDelzantPolygon d ν lam →
      (∀ p q : ToricKahlerManifold ν lam, (guilleminCurveLengths ν lam p q).Nonempty) ∧
      IsCompleteMetric (guilleminDist ν lam) := by
  sorry

end OMA.S_mo_203472
