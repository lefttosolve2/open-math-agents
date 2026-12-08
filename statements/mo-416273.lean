import Mathlib

/-!
# Bezout theorem and real solutions

Source: https://mathoverflow.net/questions/416273

Consider the real polynomial system in two variables `(w, v) ∈ ℝ²`:
  `w^4 v^4 + F₁(w, v) = 0`,  `w^4 v^4 + F₂(w, v) = 0`,
where `F₁, F₂ ∈ ℝ[w, v]` are polynomials of total degree at most `6` (including exact degree `6`,
as specified in the author's clarifying comment on the source post). Subtracting the two equations
yields the equivalent degree-`(8, 6)` system `w^4 v^4 + F₁(w, v) = 0`, `F₁(w, v) - F₂(w, v) = 0`,
whose sharp Bezout upper bound on the number of isolated solutions is `N = 8 * 6 = 48` (which is
strictly smaller than, and therefore also covers, the unreduced degree bound `8 * 8 = 64`).
The problem asks whether having at least `N + 1` distinct real solutions forces the real solution
set to contain a real interval (nondegenerate continuous curve) of solutions.
-/

namespace OMA.S_mo_416273

/-- Evaluate a real polynomial `P ∈ ℝ[w, v]` at a point `p = (w, v) ∈ ℝ²`. -/
noncomputable def evalAt (P : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) : ℝ :=
  MvPolynomial.eval (Fin.cases p.1 (fun _ => p.2)) P

/-- The polynomial `w^4 v^4 + F(w, v)` appearing in each equation of the system. -/
noncomputable def systemPoly (F : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 4 + F

/-- The set of real solutions `(w, v) ∈ ℝ²` to the system
`w^4 v^4 + F₁(w, v) = 0` and `w^4 v^4 + F₂(w, v) = 0`. -/
def systemZeroSet (F₁ F₂ : MvPolynomial (Fin 2) ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | evalAt (systemPoly F₁) p = 0 ∧ evalAt (systemPoly F₂) p = 0}

/-- A subset of `ℝ²` contains a real interval of solutions if it contains the image of a
continuous injective curve from the closed unit interval `[0, 1]` into `ℝ²`. -/
def ContainsRealInterval (Z : Set (ℝ × ℝ)) : Prop :=
  ∃ γ : Set.Icc (0 : ℝ) 1 → ℝ × ℝ, Continuous γ ∧ Function.Injective γ ∧ ∀ t, γ t ∈ Z

/-- If `F₁, F₂ ∈ ℝ[w, v]` have total degree at most `6` and the system
`w^4 v^4 + F₁(w, v) = 0`, `w^4 v^4 + F₂(w, v) = 0` has at least `48 + 1` distinct real solutions
(exceeding the sharp Bezout bound `N = 48`, and in particular whenever it has at least `64 + 1`
distinct real solutions), then its real solution set contains a real interval of solutions. -/
theorem main :
    ∀ (F₁ F₂ : MvPolynomial (Fin 2) ℝ),
      F₁.totalDegree ≤ 6 →
      F₂.totalDegree ≤ 6 →
      ∀ (S : Finset (ℝ × ℝ)),
        (↑S : Set (ℝ × ℝ)) ⊆ systemZeroSet F₁ F₂ →
        48 + 1 ≤ S.card →
        ContainsRealInterval (systemZeroSet F₁ F₂) := by
  sorry

end OMA.S_mo_416273
