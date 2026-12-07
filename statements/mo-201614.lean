import Mathlib

/-!
# Find U in H^1(Omega x (0, infty)) such that grad E(u - bar u) . grad U >= 0?

Source: https://mathoverflow.net/questions/201614

Let Omega subset R^d (d >= 1) be a bounded smooth connected open domain. For
u in H^{1/2}(Omega) with mean value bar u, let E(u - bar u) = v in H^1(Omega x (0, infty))
be the weak solution of the harmonic extension problem
  int_0^infty int_Omega grad v . grad phi = 0,
  v(x, 0) = u(x) - bar u,
  partial_nu v = 0 on partial Omega x [0, infty).
The question asks whether there is C > 0 such that for every u in H^{1/2}(Omega)
with bar u != 0, there exists U in H^1(Omega x (0, infty)) with trace U(x, 0) = u(x),
grad E(u - bar u) . grad U >= 0 pointwise a.e. on Omega x (0, infty), and
||U||_{L^2(Omega x (0, infty))} <= C ||u||_{L^2(Omega)}.
-/

namespace OMA.S_mo_201614

/-- A subset Omega of R^d (d >= 1) has smooth (C^infty) boundary if around every boundary
point there is a local C^infty diffeomorphism flattening Omega onto the open upper half-ball
and its boundary onto the hyperplane x_0 = 0. -/
def HasSmoothBoundary {d : ℕ} (hd : 0 < d) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ p ∈ frontier Ω,
    ∃ (W : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ)
      (Φ Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      IsOpen W ∧ p ∈ W ∧ 0 < r ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Φ W ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Ψ (Metric.ball 0 r) ∧
      (∀ x ∈ W, Φ x ∈ Metric.ball 0 r ∧ Ψ (Φ x) = x) ∧
      (∀ z ∈ Metric.ball 0 r, Ψ z ∈ W ∧ Φ (Ψ z) = z) ∧
      (∀ x ∈ W, x ∈ Ω ↔ 0 < Φ x ⟨0, hd⟩) ∧
      (∀ x ∈ W, x ∈ frontier Ω ↔ Φ x ⟨0, hd⟩ = 0)

/-- The Sobolev-Slobodeckij space H^{1/2}(Omega) on a domain Omega subset R^d:
functions u in L^2(Omega) with finite Gagliardo seminorm
int_Omega int_Omega |u(x) - u(x')|^2 / ||x - x'||^{d + 1} dx dx' < infty. -/
def MemHSpaceHalf {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  MeasureTheory.MemLp u 2 (MeasureTheory.volume.restrict Ω) ∧
    MeasureTheory.IntegrableOn
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        (u p.1 - u p.2) ^ 2 / ‖p.1 - p.2‖ ^ (d + 1))
      (Ω ×ˢ Ω) MeasureTheory.volume

/-- The mean value bar u = |Omega|^{-1} int_Omega u(x) dx. -/
noncomputable def meanValue {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (MeasureTheory.volume.real Ω)⁻¹ * ∫ x in Ω, u x

/-- The upper half-cylinder Omega x (0, infty). -/
def halfCylinder {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  Ω ×ˢ Set.Ioi (0 : ℝ)

/-- Euclidean inner product of full (x, y)-gradients on R^d x R. -/
noncomputable def gradDot {d : ℕ}
    (A B : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  inner ℝ A.1 B.1 + A.2 * B.2

/-- Smooth test functions on R^d x R with compact support contained in S. -/
def IsSmoothTestOn {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d) × ℝ))
    (φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ S

/-- Membership U in H^1(Omega x (0, infty)) with weak (x, y)-gradient
G = (grad_x U, partial_y U). -/
def IsWeakGradOn {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (U : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) × ℝ) : Prop :=
  MeasureTheory.MemLp U 2 (MeasureTheory.volume.restrict (halfCylinder Ω)) ∧
  (∀ i : Fin d,
    MeasureTheory.MemLp (fun p => (G p).1 i) 2
      (MeasureTheory.volume.restrict (halfCylinder Ω))) ∧
  MeasureTheory.MemLp (fun p => (G p).2) 2
    (MeasureTheory.volume.restrict (halfCylinder Ω)) ∧
  (∀ φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ,
    IsSmoothTestOn (halfCylinder Ω) φ →
    (∀ i : Fin d,
      ∫ p in halfCylinder Ω,
        U p * fderiv ℝ (fun x => φ (x, p.2)) p.1 (EuclideanSpace.single i (1 : ℝ)) =
        - ∫ p in halfCylinder Ω, (G p).1 i * φ p) ∧
    (∫ p in halfCylinder Ω, U p * deriv (fun y => φ (p.1, y)) p.2 =
      - ∫ p in halfCylinder Ω, (G p).2 * φ p))

/-- Boundary trace condition U(x, 0) = u(x) on Omega x {0} for U in H^1(Omega x (0, infty))
with weak gradient G: integration by parts in y against every test function in
C_c^infty(Omega x R) yields the boundary integral against u. -/
def HasBoundaryTrace {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (U : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) × ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ,
    IsSmoothTestOn (Ω ×ˢ Set.univ) φ →
    ∫ p in halfCylinder Ω,
      (U p * deriv (fun y => φ (p.1, y)) p.2 + (G p).2 * φ p) =
      - ∫ x in Ω, u x * φ (x, 0)

/-- Weak harmonic extension v = E(u_0) in H^1(Omega x (0, infty)) with trace
v(x, 0) = u_0(x) on Omega x {0} and homogeneous Neumann condition on
partial Omega x (0, infty). -/
def IsHarmonicExtension {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (Gv : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) × ℝ) : Prop :=
  IsWeakGradOn Ω v Gv ∧
  HasBoundaryTrace Ω v Gv u₀ ∧
  ∀ (φ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
    (Gφ : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) × ℝ),
    IsWeakGradOn Ω φ Gφ →
    HasBoundaryTrace Ω φ Gφ 0 →
    ∫ p in halfCylinder Ω, gradDot (Gv p) (Gφ p) = 0

/-- The L^2 norm on Omega x (0, infty). -/
noncomputable def l2NormCylinder {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (U : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ p in halfCylinder Ω, (U p) ^ 2)

/-- The L^2 norm on Omega. -/
noncomputable def l2NormDomain {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  Real.sqrt (∫ x in Ω, (u x) ^ 2)

theorem main :
    ∀ (d : ℕ) (hd : 0 < d) (Ω : Set (EuclideanSpace ℝ (Fin d))),
      IsOpen Ω → Ω.Nonempty → IsConnected Ω → Bornology.IsBounded Ω →
      HasSmoothBoundary hd Ω →
      ∃ C : ℝ, 0 < C ∧
        ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ),
          MemHSpaceHalf Ω u →
          meanValue Ω u ≠ 0 →
          ∀ (v : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
            (Gv : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) × ℝ),
            IsHarmonicExtension Ω (fun x => u x - meanValue Ω u) v Gv →
            ∃ (U : EuclideanSpace ℝ (Fin d) × ℝ → ℝ)
              (GU : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) × ℝ),
              IsWeakGradOn Ω U GU ∧
              HasBoundaryTrace Ω U GU u ∧
              (∀ᵐ p ∂(MeasureTheory.volume.restrict (halfCylinder Ω)),
                0 ≤ gradDot (Gv p) (GU p)) ∧
              l2NormCylinder Ω U ≤ C * l2NormDomain Ω u := by
  sorry

end OMA.S_mo_201614
