import Mathlib

/-!
# Poissonizing a discrete-time Markov chain in the diffusion scaling

Source: https://mathoverflow.net/questions/316189 (0xbadf00d)
Roberts, Gelman & Gilks (1997), §2, https://doi.org/10.1214/aoap/1034625254
Credit: @SimonkingCat

The source asks for the justification of a step in a proof. We read it as two
claims about that step. The independent rate-n clock mixes the powers of the
full transition operator with Poisson weights. Its generator and integrated
backward equation act on tests lifted along the projection. In particular the
generator of a lifted test may still depend on the entire starting state.

Once the projected Poissonized processes have a continuous limit in law,
sampling the same skeleton at floor(n t) has that limit too. This is the
de-Poissonization step, conditional on the diffusion limit obtained by the
generator argument. No Markov property of the projected sequence is assumed.
The question does not ask to redo the paper's Metropolis-specific estimates.
-/

namespace OMA.S_mo_316189

open Filter Set MeasureTheory ProbabilityTheory NormedSpace
open scoped Topology BoundedContinuousFunction

/-- A common modulus on each finite time window, as for compact families of continuous paths. -/
def CommonModulus (K : Set (ℝ → ℝ)) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ a : ℝ, 0 < a → ∃ d : ℝ, 0 < d ∧
    ∀ f ∈ K, ∀ u ∈ Icc (0 : ℝ) T, ∀ v ∈ Icc (0 : ℝ) T, |u-v| < d → |f u-f v| < a

def InTube (x : ℝ → ℝ) (K : Set (ℝ → ℝ)) (T a : ℝ) : Prop :=
  ∃ f ∈ K, ∀ t ∈ Icc (0 : ℝ) T, |x t - f t| ≤ a

/-- Portmanteau formulation of J1 convergence in law to a continuous process.
For cadlag processes, the J1 closure of the outside of a tube misses every
center, since J1 convergence to a continuous path is uniform on compact time
intervals. Conversely, every J1-open neighborhood of a compact family of
continuous paths contains such a tube. Compact families have a common modulus,
and the continuous limit law is tight. Outer probabilities avoid imposing
measurability on arbitrary test families. Times below zero are unused. -/
def WeakToContinuous {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    (μ : Measure Ω) (ν : Measure W) (X : ℕ → Ω → ℝ → ℝ) (U : W → ℝ → ℝ) : Prop :=
  ∀ K : Set (ℝ → ℝ), CommonModulus K →
    ∀ T : ℝ, 0 < T → ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      μ.real {ω | ¬ InTube (X n ω) K T a} ≤ ν.real {w | U w ∉ K} + ε

/-- The clock uses independent unit exponential waiting times. We spell out
their mean and the a.s. arrival convention, including the value at a jump. -/
def UnitClock {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : ℕ → Ω → ℝ) (N : Ω → ℝ → ℕ) : Prop :=
  (∀ i, Measurable (H i)) ∧ iIndepFun H μ ∧
  (∀ i, HasLaw (H i) (expMeasure 1) μ) ∧ (∫ ω, H 0 ω ∂μ) = 1 ∧
  ∀ᵐ ω ∂μ, let s := fun k : ℕ => ∑ i ∈ Finset.range k, H i ω
           StrictMono s ∧ ∀ t ≥ 0, ∀ k : ℕ, N ω t = k ↔ s k ≤ t ∧ t < s (k+1)

/-- The operator exponential, with its analytic extension to negative arguments.
Only nonnegative times are used for the transition probabilities. -/
noncomputable def transition {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (G : A) (t : ℝ) : A := exp (t • G)

theorem main :
    (∀ {E : Type*} [TopologicalSpace E] (n : ℕ), 0 < n →
      ∀ P : (E →ᵇ ℝ) →L[ℝ] (E →ᵇ ℝ), P 1 = 1 → (∀ f, 0 ≤ f → 0 ≤ P f) →
        let G := (n : ℝ) • (P - 1)
        let Q := transition G
        (∀ t : ℝ, 0 ≤ t → HasSum
          (fun k : ℕ => (Real.exp (-(n*t)) * ((n*t)^k / (k.factorial : ℝ))) • P^k) (Q t)) ∧
        Q 0 = 1 ∧ (∀ u v : ℝ, 0 ≤ u → 0 ≤ v → Q (u+v) = Q u * Q v) ∧
        HasDerivAt Q G 0 ∧
        ∀ (π : C(E, ℝ)) (f : ℝ →ᵇ ℝ) (x : E),
          let F := f.compContinuous π
          G F x = (n : ℝ) * (P F x - f (π x)) ∧
          ∀ t : ℝ, 0 ≤ t →
            (∫ s in (0 : ℝ)..t, Q s * G) F x = Q t F x - f (π x)) ∧
    (∀ {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
      (μ : Measure Ω) (ν : Measure W) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (H : ℕ → Ω → ℝ) (N : Ω → ℝ → ℕ), UnitClock μ H N →
      ∀ (X : ℕ → Ω → ℕ → ℝ) (U : W → ℝ → ℝ),
        (∀ n k, Measurable fun ω => X n ω k) →
        (∀ n, IndepFun (fun ω i => H i ω) (fun ω => X n ω) μ) →
        (∀ t ≥ 0, Measurable fun w => U w t) →
        (∀ᵐ w ∂ν, ContinuousOn (U w) (Ici 0)) →
        WeakToContinuous μ ν (fun n ω t => X n ω (N ω (n*t))) U →
        WeakToContinuous μ ν (fun n ω t => X n ω ⌊(n : ℝ)*t⌋₊) U) := by
  sorry

end OMA.S_mo_316189
