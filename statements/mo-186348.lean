import Mathlib

/-!
# Expected earth-mover distance from an empirical distribution

Source: https://mathoverflow.net/questions/186348

Let P be a probability law on a compact metric space and let N ≥ 1
observations be independent with law P. This includes each continuous
distribution on a compact subset of Euclidean three-space in the question.
For N = 1 the expected distance equals the expected distance between two
independent draws from P. For every N we give an exact limit of finite
expressions with a deterministic error bound.

Choose finitely many centers and a measurable assignment q moving each
point by at most ε. Write p_j = P(q⁻¹{j}). For each tuple z of N center
indices maximize the empirical average of u(z_i) minus the sum of p_j u_j
over real vectors with |u_i - u_j| ≤ d(i,j). Multiply that value by the
product of the probabilities of the entries of z and sum over the tuples.
This finite expression differs from the desired expectation by at most 2ε.
Partitions with arbitrarily small ε exist. For any sequence whose radii
tend to zero, the resulting finite expressions converge to the expectation.

Here wOne uses the standard Kantorovich–Rubinstein dual expression for
earth-mover distance on a compact metric space. For a finite set of centers
the dual is a finite linear program, invariant under adding a constant to
all its variables. The sample size is indexed as n+1. The proof uses
McShane extension of real Lipschitz functions and the product sampling law.

Reference for the dual formula: C. Villani, Topics in Optimal
Transportation, Chapter 1, Theorem 1.14.
https://www.math.ucla.edu/~wgangbo/Cedric-Villani.pdf
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology
namespace OMA.S_mo_186348

section
abbrev Probe (X : Type*) [MetricSpace X] := {f : X → ℝ // LipschitzWith 1 f}

def avg {n : ℕ} (z : Fin (n+1) → ℝ) : ℝ := (∑ i, z i) / (n+1)

def score {X : Type*} [MetricSpace X] [MeasurableSpace X] {n : ℕ}
    (μ : Measure X) (x : Fin (n+1) → X) (f : Probe X) : ℝ :=
  avg (fun i => f.1 (x i)) - ∫ y, f.1 y ∂μ

def wOne {X : Type*} [MetricSpace X] [MeasurableSpace X] {n : ℕ}
    (μ : Measure X) (x : Fin (n+1) → X) : ℝ := ⨆ f : Probe X, score μ x f
end

section
variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

def finiteLP {Y : Type*} [Fintype Y] [MetricSpace Y] (p : Y → ℝ) {n : ℕ}
    (z : Fin (n+1) → Y) : ℝ :=
  ⨆ f : Probe Y, avg (fun i => f.val (z i)) - ∑ j, p j * f.val j

def estimate (n : ℕ) (s : Finset X) (p : s → ℝ) : ℝ :=
  ∑ z : Fin (n+1) → s, (∏ i, p (z i)) * finiteLP p z

def cellProb (μ : Measure X) {s : Finset X} (q : X → s) (j : s) : ℝ :=
  μ.real (q ⁻¹' {j})

def expectation (n : ℕ) (μ : Measure X) : ℝ :=
  ∫ x : Fin (n+1) → X, wOne μ x ∂Measure.pi (fun _ => μ)
end

theorem main : ∀ (X : Type*) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ),
    expectation 0 μ = (∫ x, ∫ y, dist x y ∂μ ∂μ) ∧
    (∀ e : ℝ, 0 < e → ∃ (s : Finset X) (q : X → s), Measurable q ∧ ∀ x, dist x (q x : X) ≤ e) ∧
    (∀ (s : Finset X) (q : X → s), Measurable q → ∀ e : ℝ, (∀ x, dist x (q x : X) ≤ e) →
      |expectation n μ - estimate n s (cellProb μ q)| ≤ 2*e) ∧
    ∀ (s : ℕ → Finset X) (q : ∀ k, X → s k) (e : ℕ → ℝ),
      (∀ k, Measurable (q k)) → (∀ k x, dist x (q k x : X) ≤ e k) → Tendsto e atTop (𝓝 0) →
      Tendsto (fun k => estimate n (s k) (cellProb μ (q k))) atTop (𝓝 (expectation n μ)) := by
  sorry

end OMA.S_mo_186348
