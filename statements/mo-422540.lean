import Mathlib

/-!
# Continuity with respect to angle of the Euclidean Radon transform

Source: dohmatob, https://mathoverflow.net/questions/422540 (CC BY-SA 4.0).
The compact-support sufficient condition was given by Alex M. in answer
422648. The smooth obstruction addresses the conjecture made by terceira
in answer 422573. Formalization: @thomasharvey94.

In dimension n+1 use coordinates (x,y), x in R^n. A unit normal with positive
last component is (-a,1)/J, J = sqrt(1 + sum(a_i^2)). On its hyperplane at
signed distance b we have y = b*J + a.x. The Euclidean surface element is
J dx. Every normal is in such a chart after permuting coordinates and,
if necessary, reversing the normal and signed offset. The proof verifies
the chart equation for every unit normal in this hemisphere and computes the
Gram determinant. The norm on chart coordinates used for compact exhaustion
can be any equivalent norm, here the coordinate maximum.

For continuous nonnegative densities with finite slices the no-escaping-mass
condition below is necessary and sufficient. Taking g(a) = (a,b) gives the
original fixed-offset angular question; g = id gives joint continuity.
For signed functions an integrable envelope suffices. Compact support
also suffices. Smooth probability densities alone can fail at offset zero,
even with every line integral finite, including all vertical lines.

In the plane, a nonnegative globally Lipschitz density with a finite radial
moment of order p > 1 has jointly continuous line integrals in the unit
tangent and signed offset. Its mass outside a central segment of half-length
R admits one quantitative bound for every line. The segment is an along-ray
integration window used to evaluate forward projections.
-/

open Filter MeasureTheory Set Metric
open scoped Topology ContDiff

noncomputable section
namespace OMA.S_mo_422540
abbrev Base (n : ℕ) := Fin n → ℝ

def jacobian {n : ℕ} (a : Base n) : ℝ := Real.sqrt (1 + ∑ i, a i ^ 2)

def graphPoint {n : ℕ} (p : Base n × ℝ) (x : Base n) : Base n × ℝ :=
  (x, p.2 * jacobian p.1 + ∑ i, p.1 i * x i)

def radon {n : ℕ} (f : Base n × ℝ → ℝ) (p : Base n × ℝ) : ℝ :=
  jacobian p.1 * ∫ x, f (graphPoint p x)

def line (f : ℝ × ℝ → ℝ) (s c : ℝ) : ℝ :=
  Real.sqrt (1 + s^2) * ∫ x : ℝ, f (x, s*x+c)

def traceOn {n : ℕ} (f : Base n × ℝ → ℝ) (q : Base n × ℝ) (x : Base n) : ℝ :=
  jacobian q.1 * f (graphPoint q x)

/-- Local uniform tightness of the family of Euclidean surface integrals. -/
def tightAt {n : ℕ} {X : Type*} [TopologicalSpace X]
    (f : Base n × ℝ → ℝ) (g : X → Base n × ℝ) (p : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ᶠ q in 𝓝 p,
    (∫ x in (closedBall (0 : Base n) R)ᶜ, traceOn f (g q) x) < ε


/-- A point at signed tangential coordinate t on the line of offset q.2
and unit tangent q.1. The unit normal is i times the unit tangent. -/
def planePoint (q : Circle × ℝ) (t : ℝ) : ℂ :=
  (q.1:ℂ) * Complex.equivRealProdCLM.symm (t,q.2)

def planeRadon (f : ℂ → ℝ) (q : Circle × ℝ) := ∫ t : ℝ, f (planePoint q t)

/-- The central line segment parametrized by -R ≤ t ≤ R. -/
def crop (f : ℂ → ℝ) (q : Circle × ℝ) (R : ℝ) := ∫ t in Set.Icc (-R) R, f (planePoint q t)

theorem main :
    (
    (∀ (n : ℕ) (f : Base n × ℝ → ℝ), Continuous f → (∀ z, 0 ≤ f z) →
      ∀ (X : Type) [TopologicalSpace X] (g : X → Base n × ℝ), Continuous g →
      (∀ q, Integrable (traceOn f (g q))) → ∀ p : X,
      ContinuousAt (fun q => radon f (g q)) p ↔ tightAt f g p) ∧
    (∀ (n : ℕ) (f : Base n × ℝ → ℝ), Continuous f → (∀ z, 0 ≤ f z) →
      (∀ q, Integrable (traceOn f q)) → ∀ p : Base n × ℝ,
      ContinuousAt (radon f) p ↔
        Tendsto (fun q => ∫ x, |traceOn f q x - traceOn f p x|) (𝓝 p) (𝓝 0)) ∧
    (∀ (n : ℕ) (f : Base n × ℝ → ℝ), Continuous f →
      ∀ (p : Base n × ℝ) (g : Base n → ℝ), Integrable g →
      (∀ᶠ q in 𝓝 p, ∀ᵐ x, ‖f (graphPoint q x)‖ ≤ g x) → ContinuousAt (radon f) p) ∧
    (∀ (n : ℕ) (f : Base n × ℝ → ℝ), Continuous f → HasCompactSupport f →
      Continuous (radon f)) ∧
    ∃ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ z, 0 ≤ f z) ∧ Integrable f ∧ (∫ z, f z) = 1 ∧
      (∀ s c : ℝ, Integrable (fun x : ℝ => f (x,s*x+c))) ∧
      (∀ a : ℝ, Integrable (fun y : ℝ => f (a,y))) ∧
      ¬ ContinuousAt (fun s => line f s 0) 0
    ) ∧
    ∀ (f : ℂ → ℝ) (p L : ℝ), 1 < p → 0 < L → Continuous f → (∀ z, 0 ≤ f z) →
      (∀ z w : ℂ, |f z - f w| ≤ L * ‖z-w‖) →
      Integrable (fun z : ℂ => (1+‖z‖)^p*f z) →
      Continuous (planeRadon f) ∧ ∀ q : Circle × ℝ, Integrable (fun t => f (planePoint q t)) ∧
        ∀ R : ℝ, 0 ≤ R → 0 ≤ planeRadon f q - crop f q R ∧
          planeRadon f q - crop f q R ≤ Real.sqrt (L*(∫ z : ℂ, (1+‖z‖)^p*f z) *
            (2*(1+R)^(1-p)/(p-1))) := by
  sorry

end OMA.S_mo_422540
