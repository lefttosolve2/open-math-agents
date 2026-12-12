import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Progressive demollification in Monte Carlo integration
Source: Anton, https://mathoverflow.net/questions/102369
Counterexample and rate criterion by @siddsg7.

Does the bandwidth schedule alone ensure consistency under frozen-kernel
ergodicity? No, even for smooth constant g = h = 1. Use the domain [-3,1],
with a point mass at 0 (the choice of origin just fixes coordinates). The
true integral is 1 + 4 = 5. A normalized smooth bump with bandwidth t ≤ 1
is supported in (-1/2,1/2). Thus the reference region A = [-3,-1/2] has
known unnormalized mass 5/2 and stationary probability 1/2 for every t.

Consider the independence sampler which holds with probability 1-r(t) and
refreshes from the normalized tempered density with probability r(t)>0.
A refresh can be implemented by uniform rejection using an upper bound
on the smooth density, with no direct simulation of a point mass or
knowledge of the normalizing constant. Each frozen chain is
reversible and Harris recurrent by independent refreshment. Its stationary
flow from B to D is (1-r)π(B∩D) + rπ(B)π(D). Each step independently
offers probability rπ(B) of refreshing into B, giving a geometric bound
on avoidance of every set of positive stationary mass.

The normalizing constant estimate is the reference mass divided by the
empirical frequency in A, clipping the denominator below at 1/4. Start in
A. The exact projected chain records +1 on A and -1 off A, with a fair
coin at each refresh. Thus no discretization of the dynamics is required.
The mean squared error is comparable to a deterministic recurrence divided
by N², giving a necessary and sufficient rate test in this family. A lower
bound δ on the first N refresh probabilities gives risk ≤ 200/(δN).
For any fixed refresh function R, a consistent schedule starts at 1 and
advances from 1/k to 1/(k+1) at observation j whenever
R(1/(k+1)) √j ≥ R(1). Conversely, for every prescribed schedule there
exists a refresh function keeping risk at least 1/2 for all N. Since the
estimates are bounded, this also precludes convergence in probability.
The question specifies neither an estimator nor uniform mixing across
bandwidths. Thus there is no general bandwidth-only guarantee.
-/

namespace OMA.S_mo_102369
noncomputable section
open MeasureTheory Filter Topology

def domain : Set ℝ := Set.Icc (-3) 1
def reference : Set ℝ := Set.Icc (-3) (-(1/2))
def shape : ContDiffBump (0:ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
def spike (t x : ℝ) := t⁻¹ * shape.normed volume (x/t)
def density (t x : ℝ) := spike t x + 1
def mass (t : ℝ) (B : Set ℝ) := ∫ x in B, density t x

def prob (t : ℝ) (B : Set ℝ) := mass t (domain ∩ B) / mass t domain

/-- The sampler's transition probability from x into B. -/
def transition (t r x : ℝ) (B : Set ℝ) :=
  (1-r) * B.indicator (fun _ => (1:ℝ)) x + r * prob t B

def flow (t r : ℝ) (A B : Set ℝ) :=
  (∫ x in domain ∩ A, density t x * transition t r x B) / mass t domain

def Frozen (t r : ℝ) : Prop :=
  (∀ x ∈ domain, transition t r x domain = 1) ∧
  (∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B → flow t r A B = flow t r B A) ∧
  (∀ B : Set ℝ, 0 ≤ prob t B ∧ prob t B ≤ 1 ∧
    (∀ x, r * prob t B ≤ transition t r x B) ∧
    (0 < prob t B → Tendsto (fun n : ℕ => (1-r*prob t B)^n) atTop (𝓝 0))) ∧
  (∀ x u v : ℝ, transition t r x reference * u + (1-transition t r x reference) * v =
    (1-r) * (if -3 ≤ x ∧ x ≤ -(1/2) then u else v) + r * ((u+v)/2))

def spin (b : Bool) : ℝ := if b then 1 else -1

/-- Expectation of a test function of the running signed count and current
membership bit, after n transitions. -/
def expect (r : ℕ → ℝ) : ℕ → (ℝ → Bool → ℝ) → ℝ
  | 0, F => F 0 true
  | n+1, F => expect r n fun s b =>
      (1-r n) * F (s+spin b) b + r n * ((F (s+1) true + F (s-1) false) / 2)

def estimate (n : ℕ) (s : ℝ) := 5 / max (1/2) (1 + s / n)

def risk (r : ℕ → ℝ) (n : ℕ) :=
  expect r n fun s _ => (estimate n s - 5)^2

def cross (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (1-r n) * cross r n + 1

def varianceTerm (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => varianceTerm r n + 2 * (1-r n) * cross r n + 1

def Valid (r : ℕ → ℝ) := ∀ i, 0 < r i ∧ r i ≤ 1

def Claim : Prop :=
  (∀ t : ℝ, 0 < t → t ≤ 1 → (∀ x, 1 ≤ density t x) ∧
    mass t domain = 5 ∧ mass t reference / mass t domain = 1/2) ∧
  (∀ t r : ℝ, 0 < t → t ≤ 1 → 0 < r → r ≤ 1 → Frozen t r) ∧
  (∀ r : ℕ → ℝ, Valid r → ∀ n : ℕ, 0 < n →
    varianceTerm r n / (n:ℝ)^2 ≤ risk r n ∧
    risk r n ≤ 100 * (varianceTerm r n / (n:ℝ)^2)) ∧
  (∀ r : ℕ → ℝ, Valid r → ∀ δ : ℝ, 0 < δ → ∀ n : ℕ, 0 < n →
    (∀ i < n, δ ≤ r i) → risk r n ≤ 200 / (δ*n)) ∧
  (∀ R : ℝ → ℝ, (∀ t, 0 < t → t ≤ 1 → 0 < R t ∧ R t ≤ 1) →
    ∃ ε : ℕ → ℝ, Antitone ε ∧ (∀ i, 0 < ε i ∧ ε i ≤ 1) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto (risk (fun i => R (ε i))) atTop (𝓝 0)) ∧
  ∀ ε : ℕ → ℝ, Antitone ε → (∀ i, 0 < ε i ∧ ε i ≤ 1) → Tendsto ε atTop (𝓝 0) →
    ∃ R : ℝ → ℝ, (∀ t, 0 < t → 0 < R t ∧ R t ≤ 1) ∧
      ∀ n : ℕ, 0 < n → 1/2 ≤ risk (fun i => R (ε i)) n

theorem main : Claim := by
  sorry

end
end OMA.S_mo_102369
