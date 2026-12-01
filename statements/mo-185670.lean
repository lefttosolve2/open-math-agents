import Mathlib

/-! # MathOverflow 185670: difference of two Hermitian connections
Question: for connections nabla_1, nabla_2 preserving g and J, with potentials
A^nabla(X,Y) = nabla_X Y - D_X Y (D the Levi-Civita connection), is it true that
A^1(JX,JY) - A^2(JX,JY) = A^1(X,Y) - A^2(X,Y) ?

Reading taken: the displayed identity, with the asker's own explicit definition of A^nabla(X,Y),
so J is applied to the direction X and to the differentiated field Y. It is asserted for every
almost-Hermitian structure, all such connections and all smooth vector fields.
Note: Gauduchon identifies trilinear forms with vector-valued 2-forms by lowering indices, which
permutes the slots in which J-invariance is imposed. The question defines A^nabla(X,Y) directly and
asks about that formula, so that formula is what is stated here.

The manifold is taken in local form: an open subset U of R^n (every manifold is locally of this
form, and such a U is itself a manifold). A connection is given by its smooth Christoffel map G,
with nabla_X Y = dY(X) + G(X, Y). Levi-Civita means metric and torsion free (symmetric G).
-/

namespace OMA.S_mo_185670

open scoped ContDiff

abbrev E (n : ℕ) := Fin n → ℝ

/-- Covariant derivative of the vector field Y along X, for Christoffel map Γ. -/
noncomputable def nabla {n : ℕ} (Γ : E n → E n →L[ℝ] E n →L[ℝ] E n) (X Y : E n → E n)
    (x : E n) : E n :=
  fderiv ℝ Y x (X x) + Γ x (X x) (Y x)

/-- (g, J) is an almost-Hermitian structure on U. -/
structure IsAlmostHermitian {n : ℕ} (U : Set (E n)) (g : E n → E n →L[ℝ] E n →L[ℝ] ℝ)
    (J : E n → E n →L[ℝ] E n) : Prop where
  smooth_g : ContDiffOn ℝ ∞ g U
  smooth_J : ContDiffOn ℝ ∞ J U
  symm : ∀ x ∈ U, ∀ v w, g x v w = g x w v
  pos : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < g x v v
  J_sq : ∀ x ∈ U, ∀ v, J x (J x v) = -v
  compat : ∀ x ∈ U, ∀ v w, g x (J x v) (J x w) = g x v w

/-- Γ is a smooth connection on U with ∇g = 0. -/
def IsMetricConnection {n : ℕ} (U : Set (E n)) (g : E n → E n →L[ℝ] E n →L[ℝ] ℝ)
    (Γ : E n → E n →L[ℝ] E n →L[ℝ] E n) : Prop :=
  ContDiffOn ℝ ∞ Γ U ∧
    ∀ X Y Z : E n → E n, ContDiffOn ℝ ∞ X U → ContDiffOn ℝ ∞ Y U → ContDiffOn ℝ ∞ Z U →
      ∀ x ∈ U, fderiv ℝ (fun y => g y (Y y) (Z y)) x (X x) =
        g x (nabla Γ X Y x) (Z x) + g x (Y x) (nabla Γ X Z x)

/-- D is the Levi-Civita connection of g on U. -/
def IsLeviCivita {n : ℕ} (U : Set (E n)) (g : E n → E n →L[ℝ] E n →L[ℝ] ℝ)
    (D : E n → E n →L[ℝ] E n →L[ℝ] E n) : Prop :=
  IsMetricConnection U g D ∧ ∀ x ∈ U, ∀ v w, D x v w = D x w v

/-- Γ satisfies ∇g = 0 and ∇J = 0 on U. -/
def IsHermitianConnection {n : ℕ} (U : Set (E n)) (g : E n → E n →L[ℝ] E n →L[ℝ] ℝ)
    (J : E n → E n →L[ℝ] E n) (Γ : E n → E n →L[ℝ] E n →L[ℝ] E n) : Prop :=
  IsMetricConnection U g Γ ∧
    ∀ X Y : E n → E n, ContDiffOn ℝ ∞ X U → ContDiffOn ℝ ∞ Y U →
      ∀ x ∈ U, nabla Γ X (fun y => J y (Y y)) x = J x (nabla Γ X Y x)

/-- The potential A(X, Y) = ∇_X Y - D_X Y. -/
noncomputable def potential {n : ℕ} (D Γ : E n → E n →L[ℝ] E n →L[ℝ] E n)
    (X Y : E n → E n) (x : E n) : E n :=
  nabla Γ X Y x - nabla D X Y x

theorem main : ∀ (n : ℕ) (U : Set (E n)), IsOpen U →
    ∀ (g : E n → E n →L[ℝ] E n →L[ℝ] ℝ) (J : E n → E n →L[ℝ] E n), IsAlmostHermitian U g J →
    ∀ D Γ₁ Γ₂ : E n → E n →L[ℝ] E n →L[ℝ] E n, IsLeviCivita U g D →
    IsHermitianConnection U g J Γ₁ → IsHermitianConnection U g J Γ₂ →
    ∀ X Y : E n → E n, ContDiffOn ℝ ∞ X U → ContDiffOn ℝ ∞ Y U → ∀ x ∈ U,
      potential D Γ₁ (fun y => J y (X y)) (fun y => J y (Y y)) x
          - potential D Γ₂ (fun y => J y (X y)) (fun y => J y (Y y)) x
        = potential D Γ₁ X Y x - potential D Γ₂ X Y x := by
  sorry

end OMA.S_mo_185670
