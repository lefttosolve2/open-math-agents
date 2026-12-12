import Mathlib

/-!
# Boundary Schauder estimates for scalar elliptic operators of order 2m

Source: https://mathoverflow.net/questions/199569
Credit: @treybeathard-jpg

The positive estimate uses real uniformly elliptic coefficients smooth up to
the boundary. Dirichlet traces are normal derivatives of orders 0 to m−1.
Navier traces are Euclidean Laplacian iterates of orders 0 to m−1. The second
assertion addresses the reading where ellipticity is only in the interior.
-/

namespace OMA.S_mo_199569

open Set
open scoped ENat ENNReal BigOperators

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev smooth : WithTop ℕ∞ := ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- A bounded smooth domain described by a global regular defining function. -/
structure SmoothDomain (n : ℕ) where
  defining : E n → ℝ
  smoothDefining : ContDiff ℝ smooth defining
  connectedInterior : IsConnected {x | defining x < 0}
  compactClosure : IsCompact {x | defining x ≤ 0}
  regularBoundary : ∀ x, defining x = 0 → fderiv ℝ defining x ≠ 0

def SmoothDomain.closedRegion {n : ℕ} (D : SmoothDomain n) : Set (E n) := {x | D.defining x ≤ 0}
def SmoothDomain.openRegion {n : ℕ} (D : SmoothDomain n) : Set (E n) := {x | D.defining x < 0}
def SmoothDomain.boundary {n : ℕ} (D : SmoothDomain n) : Set (E n) := {x | D.defining x = 0}

/-- Ordered coordinate lists describe the same derivatives as multiindices. -/
structure Operator (n m : ℕ) where
  principal : (Fin (2*m) → Fin n) → E n → ℝ
  lower : (k : Fin (2*m)) → (Fin k.1 → Fin n) → E n → ℝ

def SmoothCoefficients {n m : ℕ} (D : SmoothDomain n) (L : Operator n m) : Prop :=
  (∀ i, ContDiffOn ℝ smooth (L.principal i) D.closedRegion) ∧
    ∀ k i, ContDiffOn ℝ smooth (L.lower k i) D.closedRegion

noncomputable def symbol {n m : ℕ} (L : Operator n m) (x ξ : E n) : ℝ :=
  ∑ i : Fin (2*m) → Fin n, L.principal i x * ∏ j, ξ (i j)

def UniformlyElliptic {n m : ℕ} (D : SmoothDomain n) (L : Operator n m) : Prop :=
  ∃ ellipticity : ℝ, 0 < ellipticity ∧ ∀ x ∈ D.closedRegion, ∀ ξ, ellipticity * ‖ξ‖^(2*m) ≤ |symbol L x ξ|

def EllipticInInterior {n m : ℕ} (D : SmoothDomain n) (L : Operator n m) : Prop :=
  ∀ x ∈ D.openRegion, ∀ ξ : E n, ξ ≠ 0 → symbol L x ξ ≠ 0

noncomputable def coordinateDerivative {n k : ℕ} (D : SmoothDomain n) (u : E n → ℝ)
    (i : Fin k → Fin n) (x : E n) : ℝ :=
  iteratedFDerivWithin ℝ k u D.closedRegion x (fun j => EuclideanSpace.single (i j) 1)

noncomputable def applyOperator {n m : ℕ} (D : SmoothDomain n) (L : Operator n m)
    (u : E n → ℝ) (x : E n) : ℝ :=
  (-1 : ℝ)^m * (∑ i, L.principal i x * coordinateDerivative D u i x) +
    ∑ k : Fin (2*m), ∑ i, L.lower k i x * coordinateDerivative D u i x

/-- The full homogeneous Dirichlet conditions for order 2m. -/
def Dirichlet {n : ℕ} (m : ℕ) (D : SmoothDomain n) (u : E n → ℝ) : Prop :=
  ∀ x ∈ D.boundary, ∀ j < m,
    let ν := ‖gradient D.defining x‖⁻¹ • gradient D.defining x
    iteratedFDerivWithin ℝ j u D.closedRegion x (fun _ => ν) = 0

/-- The j-fold Euclidean Laplacian is the j-fold trace of the symmetric derivative. -/
noncomputable def iteratedLaplacian {n : ℕ} (j : ℕ) (D : SmoothDomain n)
    (u : E n → ℝ) (x : E n) : ℝ :=
  ∑ i : Fin j → Fin n,
    let v : Fin j → E n := fun k => EuclideanSpace.single (i k) 1
    iteratedFDerivWithin ℝ (j+j) u D.closedRegion x (Fin.addCases v v)

/-- The homogeneous Navier conditions for order 2m. -/
def Navier {n : ℕ} (m : ℕ) (D : SmoothDomain n) (u : E n → ℝ) : Prop :=
  ∀ x ∈ D.boundary, ∀ j < m, iteratedLaplacian j D u x = 0

noncomputable def uniformNorm {n : ℕ} (D : SmoothDomain n) (u : E n → ℝ) : ℝ≥0∞ :=
  ⨆ x : D.closedRegion, ENNReal.ofReal ‖u x.1‖

noncomputable def holderNorm {n : ℕ} (k : ℕ) (α : ℝ) (D : SmoothDomain n)
    (u : E n → ℝ) : ℝ≥0∞ :=
  (∑ j ∈ Finset.range (k+1), ⨆ x : D.closedRegion,
    ENNReal.ofReal ‖iteratedFDerivWithin ℝ j u D.closedRegion x.1‖) +
  ⨆ x : D.closedRegion, ⨆ y : D.closedRegion,
    edist (iteratedFDerivWithin ℝ k u D.closedRegion x.1)
      (iteratedFDerivWithin ℝ k u D.closedRegion y.1) / (edist x y)^α

def HasEstimate {n m : ℕ} (α : ℝ) (D : SmoothDomain n) (L : Operator n m) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ u : E n → ℝ,
    ContDiffOn ℝ (2*m : ℕ) u D.closedRegion → holderNorm (2*m) α D u < ⊤ →
    Dirichlet m D u ∨ Navier m D u →
    holderNorm (2*m) α D u ≤ ENNReal.ofReal C *
      (holderNorm 0 α D (applyOperator D L u) + uniformNorm D u)

theorem main :
    (∀ (n m : ℕ) (_ : 0 < m) (_ : 2*m ≤ n) (D : SmoothDomain n) (L : Operator n m),
      SmoothCoefficients D L → UniformlyElliptic D L →
      ∀ α : ℝ, 0 < α → α < 1 → HasEstimate α D L) ∧
    (∀ (n m : ℕ) (_ : 0 < m) (_ : 2*m ≤ n),
      ∃ (D : SmoothDomain n) (L : Operator n m),
        SmoothCoefficients D L ∧ EllipticInInterior D L ∧
        ∀ α : ℝ, 0 < α → α < 1 → ¬ HasEstimate α D L) := by
  sorry

end OMA.S_mo_199569
