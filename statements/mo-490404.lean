import Mathlib

/-!
# The missing Christoffel terms in the codifferential

MathOverflow 490404, On the adjoint of the exterior derivative.
https://mathoverflow.net/questions/490404

The question asks if the formula correcting only the contracted covariant index
agrees with the full negative covariant trace. Work pointwise in an arbitrary chart.
The metric and its first derivatives are represented by a positive definite matrix
and symmetric derivative matrices. A degree k + 1 form and its partial derivatives
are represented by alternating tensors.
-/

namespace OMA.S_mo_490404

noncomputable def christoffel {n : ℕ} (inv : Matrix (Fin n) (Fin n) ℝ)
    (dg : Fin n → Matrix (Fin n) (Fin n) ℝ) (l a b : Fin n) : ℝ :=
  (∑ m, inv l m * (dg a b m + dg b a m - dg m a b)) / 2

noncomputable def coord {n k : ℕ} (ω : (Fin n → ℝ) [⋀^Fin (k + 1)]→ₗ[ℝ] ℝ)
    (b : Fin n) (indices : Fin k → Fin n) : ℝ :=
  ω (Fin.cons (Pi.single b 1) (fun i => Pi.single (indices i) 1))

theorem main :
    ∀ (n k : ℕ) (g inv : Matrix (Fin n) (Fin n) ℝ),
    g.PosDef → g * inv = 1 →
    ∀ (dg : Fin n → Matrix (Fin n) (Fin n) ℝ), (∀ a, (dg a).IsSymm) →
    ∀ (ω : (Fin n → ℝ) [⋀^Fin (k + 1)]→ₗ[ℝ] ℝ)
      (dω : Fin n → (Fin n → ℝ) [⋀^Fin (k + 1)]→ₗ[ℝ] ℝ)
      (indices : Fin k → Fin n),
    let Γ := christoffel inv dg
    let firstIndexCorrection (a b : Fin n) := coord (dω a) b indices -
      ∑ l, Γ l a b * coord ω l indices;
    -(∑ a, ∑ b, inv a b * (firstIndexCorrection a b -
      ∑ j, ∑ l, Γ l a (indices j) * coord ω b (Function.update indices j l))) =
    -(∑ a, ∑ b, inv a b * firstIndexCorrection a b) := by
  sorry

end OMA.S_mo_490404
