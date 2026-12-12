import Mathlib

/-!
# The polynomial algebra completed in the continuous Sobolev norm

Source: https://mathoverflow.net/questions/385231
Credit: @treybeathard-jpg

The question asks for the identity of the Banach algebra described there.
For both of its domains, the description is the algebra of continuous functions on the
compact domain whose restrictions to its interior belong to (W^{1,1}). The graph of the
weak gradient is the closure of the polynomial graph in the exact sum norm from the question.
Weak derivatives are taken up to almost-everywhere equality. The Leibniz rule identifies the
algebra multiplication with pointwise multiplication of the continuous functions.
-/

namespace OMA.S_mo_385231

open Set MeasureTheory
open scoped ContDiff

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def unitCube (n : ℕ) : Set (Space n) := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}

noncomputable def eval {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (x : Space n) : ℂ :=
  p.eval (fun i => (x i : ℂ))

noncomputable def coordDeriv {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Space n → F) (i : Fin n) (x : Space n) : F :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- The distributional-coordinate derivative condition with test functions compactly
supported in the open domain U. -/
def WeakJet {n : ℕ} (U : Set (Space n)) (f : Space n → ℂ)
    (g : Fin n → Space n → ℂ) : Prop :=
  ∀ i (φ : Space n → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    (∫ x in U, coordDeriv φ i x • f x) = -(∫ x in U, φ x • g i x)

/-- Distance from a polynomial and its gradient to a function and an integrable jet
in the exact norm in the question. -/
noncomputable def sumError {n : ℕ} (K : Set (Space n)) (f : Space n → ℂ)
    (g : Fin n → Space n → ℂ) (p : MvPolynomial (Fin n) ℂ) : ℝ :=
  sSup ((fun x => ‖eval p x - f x‖) '' K) +
    ∑ i : Fin n, ∫ x in K, ‖coordDeriv (eval p) i x - g i x‖

/-- The completion is the continuous Sobolev algebra, with its norm and product.
The three clauses state the graph identification, uniqueness of the derivatives, and
the pointwise product rule. For a continuous function on a compact domain its integrability
is automatic. -/
def DescribesCompletion {n : ℕ} (K : Set (Space n)) : Prop :=
  (∀ (f : Space n → ℂ) (g : Fin n → Space n → ℂ),
    ContinuousOn f K → (∀ i, IntegrableOn (g i) (interior K)) →
    ((∀ ε : ℝ, 0 < ε → ∃ p : MvPolynomial (Fin n) ℂ, sumError K f g p < ε) ↔
      WeakJet (interior K) f g)) ∧
  (∀ (f : Space n → ℂ) (g k : Fin n → Space n → ℂ),
    (∀ i, IntegrableOn (g i) (interior K)) → (∀ i, IntegrableOn (k i) (interior K)) →
    WeakJet (interior K) f g → WeakJet (interior K) f k →
    ∀ i, g i =ᵐ[volume.restrict (interior K)] k i) ∧
  (∀ (f h : Space n → ℂ) (g k : Fin n → Space n → ℂ),
    ContinuousOn f K → ContinuousOn h K →
    (∀ i, IntegrableOn (g i) (interior K)) → (∀ i, IntegrableOn (k i) (interior K)) →
    WeakJet (interior K) f g → WeakJet (interior K) h k →
    (∀ i, IntegrableOn (fun x => f x * k i x + h x * g i x) (interior K)) ∧
    WeakJet (interior K) (fun x => f x * h x) (fun i x => f x * k i x + h x * g i x))

theorem main : ∀ n : ℕ, DescribesCompletion (unitCube n) ∧
    DescribesCompletion (Metric.closedBall (0 : Space n) 1) := by
  sorry

end OMA.S_mo_385231
