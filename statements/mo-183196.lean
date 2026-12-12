import Mathlib

/-!
# Uniform upper bound for dim of kernel and codimension of range of a family of PDE on S^2

Source: https://mathoverflow.net/questions/183196

A polynomial vector field of degree n on S^2 is the Poincare compactification of a degree-n
polynomial vector field (P, Q) on R^2, yielding a global real-analytic tangent vector field X
on the unit sphere S^2 subset R^3. The question asks whether there exists a uniform upper bound
IH(n), depending only on n, for the dimension of the kernel and the cokernel (codimension of
the range) of the elliptic differential operator D_X + Delta acting on smooth functions on S^2.
-/

namespace OMA.S_mo_183196

/-- The unit 2-sphere S^2 in R^3. -/
def unitSphere : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.sphere 0 1

/-- A planar polynomial vector field (P, Q) on R^2 of degree n. -/
def IsPlanarPolyFieldOfDegree (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) : Prop :=
  max P.totalDegree Q.totalDegree = n

/-- Degree-n homogenization of a bivariate real polynomial P(x_0, x_1) to R^3,
satisfying homogPoly n P (y_0, y_1, y_2) = y_2^n P(y_0 / y_2, y_1 / y_2) for y_2 != 0
when P.totalDegree <= n. -/
noncomputable def homogPoly (n : ℕ) (P : MvPolynomial (Fin 2) ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ m ∈ P.support,
    MvPolynomial.coeff m P *
      (y 0) ^ (m 0) * (y 1) ^ (m 1) * (y 2) ^ (n - (m 0 + m 1))

/-- The Poincare compactification on S^2 subset R^3 of a degree-n polynomial vector field
(P, Q) on R^2, obtained by central projection of R^2 x {1} onto the northern and southern
hemispheres of S^2 weighted by y_2^{n - 1}:
  X(y) = (P_hom(y), Q_hom(y), 0) - (y_0 P_hom(y) + y_1 Q_hom(y)) y,
which extends as a global real-analytic tangent vector field across the equator y_2 = 0. -/
noncomputable def poincareField (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let p := homogPoly n P y
  let q := homogPoly n Q y
  let r := y 0 * p + y 1 * q
  (p - r * y 0) • EuclideanSpace.single 0 (1 : ℝ) +
    (q - r * y 1) • EuclideanSpace.single 1 (1 : ℝ) +
    (-r * y 2) • EuclideanSpace.single 2 (1 : ℝ)

/-- Infinitesimal rotation vector field y_a e_b - y_b e_a tangent to S^2 in R^3. -/
noncomputable def rotField (a b : Fin 3)
    (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (y a) • EuclideanSpace.single b (1 : ℝ) - (y b) • EuclideanSpace.single a (1 : ℝ)

/-- First-order angular derivative (y_a partial_b - y_b partial_a) F on R^3. -/
noncomputable def rotDeriv (a b : Fin 3)
    (F : EuclideanSpace ℝ (Fin 3) → ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  fderiv ℝ F y (rotField a b y)

/-- The round Laplace-Beltrami operator Delta_{S^2} applied to an ambient function F : R^3 -> R,
expressed via the Casimir sum of squares of the three Killing rotation fields on S^2; its value
on S^2 depends only on the restriction F|_{S^2} and coincides with the Euclidean Laplacian of
the degree-0 homogeneous extension y |-> F(y / ||y||). -/
noncomputable def sphereLaplacian (F : EuclideanSpace ℝ (Fin 3) → ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  rotDeriv 1 2 (rotDeriv 1 2 F) y +
    rotDeriv 2 0 (rotDeriv 2 0 F) y +
    rotDeriv 0 1 (rotDeriv 0 1 F) y

/-- The elliptic differential operator (D_X + Delta_{S^2}) F(y) = dF_y(X(y)) + (Delta_{S^2} F)(y)
associated with a vector field X on S^2. -/
noncomputable def driftLaplacian (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (F : EuclideanSpace ℝ (Fin 3) → ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  fderiv ℝ F y (X y) + sphereLaplacian F y

/-- A real-valued function on S^2 is C^infty-smooth if it extends to a C^infty function on R^3. -/
def IsSmoothOnS2 (f : unitSphere → ℝ) : Prop :=
  ∃ F : EuclideanSpace ℝ (Fin 3) → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ y : unitSphere, F y.1 = f y

/-- The real vector space C^infty(S^2) of smooth functions on S^2. -/
noncomputable def smoothFunS2 : Submodule ℝ (unitSphere → ℝ) :=
  Submodule.span ℝ {f : unitSphere → ℝ | IsSmoothOnS2 f}

/-- The kernel of D_X + Delta_{S^2} : C^infty(S^2) -> C^infty(S^2). -/
noncomputable def opKernel (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) :
    Submodule ℝ (unitSphere → ℝ) :=
  Submodule.span ℝ
    {f : unitSphere → ℝ | ∃ F : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) F ∧
      (∀ y : unitSphere, F y.1 = f y) ∧
      (∀ y : unitSphere, driftLaplacian (poincareField n P Q) F y.1 = 0)}

/-- The range (image) of D_X + Delta_{S^2} : C^infty(S^2) -> C^infty(S^2). -/
noncomputable def opRange (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) :
    Submodule ℝ (unitSphere → ℝ) :=
  Submodule.span ℝ
    {g : unitSphere → ℝ | ∃ F : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) F ∧
      ∀ y : unitSphere, g y = driftLaplacian (poincareField n P Q) F y.1}

/-- The cokernel C^infty(S^2) / im(D_X + Delta_{S^2}) of D_X + Delta_{S^2} on C^infty(S^2). -/
abbrev opCokernel (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) : Type :=
  ↥smoothFunS2 ⧸ (opRange n P Q).comap smoothFunS2.subtype

theorem main :
    ∀ n : ℕ, ∃ IH : ℕ,
      ∀ P Q : MvPolynomial (Fin 2) ℝ,
        IsPlanarPolyFieldOfDegree n P Q →
        Module.Finite ℝ ↥(opKernel n P Q) ∧
        Module.finrank ℝ ↥(opKernel n P Q) ≤ IH ∧
        Module.Finite ℝ (opCokernel n P Q) ∧
        Module.finrank ℝ (opCokernel n P Q) ≤ IH := by
  sorry

end OMA.S_mo_183196
