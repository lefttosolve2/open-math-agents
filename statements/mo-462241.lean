import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Sharp coefficient in the distance inequality for two synchronous diffusions

Source https://mathoverflow.net/questions/462241
Also https://math.stackexchange.com/questions/4841609
Question by epsilon, argument and proof by @siddsg7.

The original (1) contains a factor K and (2) does not. Keeping the
same ρ in both formulas, the optimal universal coefficient of ρ in
(2) is K/2. Hence (2) as written holds universally exactly for K ≤ 2.
The counterexamples have σ = 1. Their solutions are explicit causal
functionals of an arbitrary continuous driving path starting at zero,
and in particular they work for every Brownian path outside a null set.

For the positive result we isolate the pathwise content of the proof.
Use E = ℝᵈ. The σᵢ are the columns of the diffusion matrix and the
matrix norm in (1) is Hilbert-Schmidt, as in the question's Itô formula.
Write Z = X − Y and r = ‖Z‖. M denotes the continuous version of
  ∑ᵢ ∫ (⟪Z,σᵢ(X)−σᵢ(Y)⟫ / r) dWᵢ
with zero integrand at collisions. This stochastic integral exists
locally since the coefficients are bounded by ‖σᵢ(X)−σᵢ(Y)‖.

The inputs from stochastic calculus below are the local Itô identity
strictly off zero and absorption after meeting. For the first, apply
ordinary Itô to the square root of r² on regions r > 1/j. The drift
of r² is A and the quadratic variation rate is 4Q. One obtains the
identity simultaneously on all intervals avoiding zero by taking a
countable family of smooth cutoffs, then using continuity. For the
second, splice Y onto X at the first meeting time. This is another
solution with X's initial value, so pathwise uniqueness forces the
two to coincide thereafter. M is then stopped because its integrand
vanishes. The proof below never applies Itô at a zero. It establishes
the integrated inequality for every pair of times, including intervals
containing a collision. As usual assume ρ(r) locally integrable in time
so the right hand side makes sense. Paths extend constantly before 0.
-/

namespace OMA.S_mo_462241

open MeasureTheory Set
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}

def A (b : E → E) (σ : E → Fin d → E) (x y : E) : ℝ :=
  2 * inner ℝ (x-y) (b x-b y) + ∑ i, ‖σ x i - σ y i‖ ^ 2

def Q (σ : E → Fin d → E) (x y : E) : ℝ :=
  ∑ i, (inner ℝ (x-y) (σ x i - σ y i)) ^ 2

def Condition (K : ℝ) (ρ : ℝ → ℝ) (b : E → E) (σ : E → Fin d → E) : Prop :=
  (∀ r, 0 ≤ r → 0 ≤ ρ r) ∧
  ∀ x y, A b σ x y ≤ K * ‖x-y‖ * ρ ‖x-y‖

def radialDrift (b : E → E) (σ : E → Fin d → E) (x y : E) : ℝ :=
  A b σ x y / (2 * ‖x-y‖) - Q σ x y / (2 * ‖x-y‖ ^ 3)

structure Coupled (ρ : ℝ → ℝ) (b : E → E) (σ : E → Fin d → E)
    (X Y : ℝ → E) (M : ℝ → ℝ) : Prop where
  cX : Continuous X
  cY : Continuous Y
  cM : Continuous M
  integrable : ∀ s t, IntervalIntegrable (fun u => ρ ‖X u-Y u‖) volume s t
  meet : ∀ s t : ℝ, 0 ≤ s → s ≤ t → X s = Y s → X t = Y t ∧ M t = M s
  offZero : ∀ s t : ℝ, 0 ≤ s → s ≤ t → (∀ u ∈ Icc s t, X u ≠ Y u) →
    IntervalIntegrable (fun u => radialDrift b σ (X u) (Y u)) volume s t ∧
    ‖X t-Y t‖ - ‖X s-Y s‖ =
      (∫ u in s..t, radialDrift b σ (X u) (Y u)) + (M t-M s)

def Estimate (C : ℝ) (ρ : ℝ → ℝ) (X Y : ℝ → E) (M : ℝ → ℝ) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    ‖X t-Y t‖ - ‖X s-Y s‖ ≤ C * (∫ u in s..t, ρ ‖X u-Y u‖) + (M t-M s)

/-- Additive unit diffusion. For dX = b(X) dt + dW the stochastic
integral of 1 is W_t − W_0. Thus the integral equation is pathwise. -/
def Solves (b : ℝ → ℝ) (w : ℝ → ℝ) (x : ℝ) (X : ℝ → ℝ) : Prop :=
  Continuous X ∧ ∀ t : ℝ, 0 ≤ t → X t = (x + ∫ u in (0 : ℝ)..t, b (X u)) + w t

def WellPosed (b : ℝ → ℝ) : Prop :=
  ∀ (w : ℝ → ℝ), Continuous w → w 0 = 0 → ∀ x, ∃ X,
    Solves b w x X ∧ ∀ Y, Solves b w x Y → EqOn Y X (Ici 0)

/-- The solution at t is a Lipschitz functional of the driving path on
[0,t] with the sup norm. At δ=0 this also gives non-anticipation, so
the resulting process on Brownian path space is adapted. -/
def Causal (b : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∃ L : ℝ, 0 ≤ L ∧
    ∀ (x δ : ℝ) (w z X Y : ℝ → ℝ), 0 ≤ δ → Continuous w → Continuous z →
    Solves b w x X → Solves b z x Y →
    (∀ u ∈ Icc (0 : ℝ) t, |w u-z u| ≤ δ) → |X t-Y t| ≤ L * δ

/-- A single pair of coefficients, independent of the sample path.
The common unit diffusion cancels in the projected noise term. -/
def Fails (K C : ℝ) : Prop :=
  ∃ (b ρ : ℝ → ℝ), Continuous b ∧ Continuous ρ ∧
    Condition K ρ b (fun _ (_ : Fin 1) => 1) ∧ WellPosed b ∧ Causal b ∧
    ∀ (w : ℝ → ℝ), Continuous w → w 0 = 0 → ∃ X Y,
      Solves b w 1 X ∧ Solves b w 0 Y ∧ ¬ Estimate C ρ X Y (fun _ => 0)

def Claim : Prop := ∀ K C : ℝ, 0 ≤ K →
  (K / 2 ≤ C →
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ)
      (b : E → E) (σ : E → Fin d → E) (ρ : ℝ → ℝ)
      (X Y : ℝ → E) (M : ℝ → ℝ),
      Condition K ρ b σ → Coupled ρ b σ X Y M → Estimate C ρ X Y M) ∧
  (C < K / 2 → Fails K C)

end

theorem main : Claim := by
  sorry

end OMA.S_mo_462241
