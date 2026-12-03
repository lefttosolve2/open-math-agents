import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# How are these two multi-armed bandit problems similar?

Source: https://mathoverflow.net/questions/250807

The two instances in §2.3 of Bubeck and Cesa-Bianchi have means
`(μ₁, μ₂)` and `(μ₁, μ₂')`, with `0 ≤ μ₂ < μ₁ < μ₂' < 1`.
A history records the arm and observed reward at each round. A policy assigns a
conditional probability of choosing arm 2 to each history. The same policy is
used in both instances, and each reward is a fresh Bernoulli trial for its arm.

For every policy and finite horizon, the likelihood of an original history
relative to its likelihood in the survey's alternative is the product of
the reward likelihood ratios from arm 2. This gives equality on histories
with no arm-2 pulls, the change-of-measure bound for every event on which the
ratio is bounded, and a transcript KL divergence equal to the original expected
number of arm-2 pulls times the Bernoulli KL divergence. The theorem includes
the choice of an alternative satisfying the survey's bound for every
positive ε. It also compares the suggested alternative `(μ₂, μ₂')` by the
observable event of a success after a single pull of arm 1, and shows that a
single pull of arm 2 can give different success probabilities in the survey's
two instances.
-/

namespace OMA.S_mo_250807

open scoped BigOperators

/-- A Boolean arm label is false for arm 1 and true for arm 2.
The second Boolean in each observation is the reward. -/
def History : ℕ → Type
  | 0 => Unit
  | n + 1 => History n × (Bool × Bool)

instance historyFintype : (n : ℕ) → Fintype (History n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 =>
    letI := historyFintype n
    inferInstanceAs (Fintype (History n × (Bool × Bool)))

/-- A randomized policy depending on all previous arm choices and rewards. -/
structure Policy where
  pullTwo : (n : ℕ) → History n → ℝ
  pullTwo_nonneg : ∀ n h, 0 ≤ pullTwo n h
  pullTwo_le_one : ∀ n h, pullTwo n h ≤ 1

/-- The probability mass of one outcome of a Bernoulli trial. -/
noncomputable def bernoulliMass (p : ℝ) (reward : Bool) : ℝ :=
  if reward then p else 1 - p

/-- The joint mass of the observed arms and rewards in a bandit instance. -/
noncomputable def historyMass (π : Policy) (μ₁ μ₂ : ℝ) :
    (n : ℕ) → History n → ℝ
  | 0, _ => 1
  | n + 1, (h, (arm, reward)) =>
    historyMass π μ₁ μ₂ n h *
      (bernoulliMass (π.pullTwo n h) arm *
        bernoulliMass (if arm then μ₂ else μ₁) reward)

/-- The product of the reward likelihood ratios on pulls of arm 2. -/
noncomputable def armTwoLikelihood (μ₂ μ₂' : ℝ) :
    (n : ℕ) → History n → ℝ
  | 0, _ => 1
  | n + 1, (h, (arm, reward)) =>
    armTwoLikelihood μ₂ μ₂' n h *
      (if arm then bernoulliMass μ₂ reward / bernoulliMass μ₂' reward else 1)

/-- The number of arm-2 pulls recorded in a history. -/
def pullsTwo : (n : ℕ) → History n → ℕ
  | 0, _ => 0
  | n + 1, (h, (arm, _)) => pullsTwo n h + if arm then 1 else 0

/-- The expected number of arm-2 pulls under the indicated instance. -/
noncomputable def expectedPullsTwo (π : Policy) (μ₁ μ₂ : ℝ) (n : ℕ) : ℝ :=
  ∑ h : History n, historyMass π μ₁ μ₂ n h * (pullsTwo n h : ℝ)

/-- Bernoulli KL divergence for an interior second parameter, with zero-mass
terms contributing zero, including when the first parameter is zero. -/
noncomputable def bernoulliKL (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

/-- The finite transcript KL divergence when the first law is absolutely
continuous with respect to the second. Histories with zero first mass contribute zero. -/
noncomputable def transcriptKL (π : Policy) (μ₁ μ₂ μ₂' : ℝ) (n : ℕ) : ℝ :=
  ∑ h : History n, historyMass π μ₁ μ₂ n h *
    Real.log (historyMass π μ₁ μ₂ n h / historyMass π μ₁ μ₂' n h)

/-- The probability of an event of observable histories. -/
noncomputable def eventMass (π : Policy) (μ₁ μ₂ : ℝ) (n : ℕ)
    (event : Finset (History n)) : ℝ :=
  ∑ h ∈ event, historyMass π μ₁ μ₂ n h

/-- The deterministic policy that always pulls the specified arm. -/
def alwaysPull (arm : Bool) : Policy where
  pullTwo := fun _ _ => if arm then 1 else 0
  pullTwo_nonneg := by cases arm <;> simp
  pullTwo_le_one := by cases arm <;> simp

/-- The probability of observing a success on the specified arm in one round
of the deterministic policy that pulls it. -/
noncomputable def successOn (arm : Bool) (μ₁ μ₂ : ℝ) : ℝ :=
  historyMass (alwaysPull arm) μ₁ μ₂ 1 ((), (arm, true))

theorem main :
    ∀ μ₁ μ₂ : ℝ, 0 ≤ μ₂ → μ₂ < μ₁ → μ₁ < 1 →
    (∀ ε : ℝ, 0 < ε → ∃ μ₂' : ℝ, μ₁ < μ₂' ∧ μ₂' < 1 ∧
      bernoulliKL μ₂ μ₂' ≤ (1 + ε) * bernoulliKL μ₂ μ₁) ∧
    (∀ μ₂' : ℝ, μ₁ < μ₂' → μ₂' < 1 →
      (∀ (π : Policy) (n : ℕ),
        (∀ h : History n, historyMass π μ₁ μ₂ n h =
          historyMass π μ₁ μ₂' n h * armTwoLikelihood μ₂ μ₂' n h) ∧
        (∀ h : History n, pullsTwo n h = 0 →
          historyMass π μ₁ μ₂ n h = historyMass π μ₁ μ₂' n h) ∧
        transcriptKL π μ₁ μ₂ μ₂' n =
          expectedPullsTwo π μ₁ μ₂ n * bernoulliKL μ₂ μ₂' ∧
        (∀ (event : Finset (History n)) (c : ℝ),
          (∀ h ∈ event, armTwoLikelihood μ₂ μ₂' n h ≤ c) →
          eventMass π μ₁ μ₂ n event ≤ c * eventMass π μ₁ μ₂' n event)) ∧
      successOn false μ₁ μ₂ = successOn false μ₁ μ₂' ∧
      successOn false μ₂ μ₂' < successOn false μ₁ μ₂ ∧
      successOn true μ₁ μ₂ < successOn true μ₁ μ₂') := by sorry

end OMA.S_mo_250807
