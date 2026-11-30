import Mathlib

/-!
# MathOverflow 492423: weak law of large numbers for finitely additive probabilities

Source: https://mathoverflow.net/questions/492423
-- Credit: @max-otc

Claim (the asker's question, stated as a universal claim): let `P` be a finitely additive
probability on a Boolean algebra `𝒜` of subsets of `Ω` (not necessarily a σ-algebra). Let
`X₀, X₁, …` be i.i.d. measurable real random variables with `E|X₀| < ∞` and `E X₀ = μ`.
Then for every `ε > 0`,
`lim_{n → ∞} P(|(1/n) ∑_{i<n} X_i - μ| ≥ ε) = 0`.

Conventions:
* Measurable: the preimage of every interval (`Set.OrdConnected` subset of `ℝ`) lies in `𝒜`.
* Integral: a simple function is a finitely-valued function whose level sets lie in `𝒜`. For a
  bounded measurable `g` the integral is the supremum of the integrals of simple functions
  below `g` (for such `g` this equals the infimum over simple functions above `g`). For a
  nonnegative measurable `X` the integral is the supremum of the integrals of bounded
  measurable `g` with `0 ≤ g ≤ X`, valued in `ℝ≥0∞`. A general `X` is split as
  `max X 0 - max (-X) 0`.
* Independence and identical distribution are tested on Borel sets `B` whose preimages lie in
  `𝒜`, because `P` is only defined on `𝒜`.
* So that the probability in the conclusion makes sense, the averages
  `(1/n) ∑_{i<n} X_i` are assumed measurable, which puts the event in `𝒜`.
-/

open Filter Topology
open scoped ENNReal

namespace OMA.S_mo_492423

/-- `𝒜` is a Boolean algebra of subsets of `Ω`. -/
structure IsAlgebra {Ω : Type} (𝒜 : Set (Set Ω)) : Prop where
  empty_mem : ∅ ∈ 𝒜
  compl_mem : ∀ A ∈ 𝒜, Aᶜ ∈ 𝒜
  union_mem : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ∪ B ∈ 𝒜

/-- `P` is a finitely additive probability on the algebra `𝒜`. -/
structure IsFinAddProb {Ω : Type} (𝒜 : Set (Set Ω)) (P : Set Ω → ℝ) : Prop where
  nonneg : ∀ A ∈ 𝒜, 0 ≤ P A
  total : P Set.univ = 1
  add : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, Disjoint A B → P (A ∪ B) = P A + P B

/-- A function is measurable if the preimage of every interval lies in `𝒜`. -/
def IsMeas {Ω : Type} (𝒜 : Set (Set Ω)) (X : Ω → ℝ) : Prop :=
  ∀ I : Set ℝ, I.OrdConnected → X ⁻¹' I ∈ 𝒜

/-- A simple function: finitely many values, each level set in `𝒜`. -/
def IsSimple {Ω : Type} (𝒜 : Set (Set Ω)) (s : Ω → ℝ) : Prop :=
  (Set.range s).Finite ∧ ∀ v : ℝ, s ⁻¹' {v} ∈ 𝒜

/-- The integral of a simple function. -/
noncomputable def simpleInt {Ω : Type} (P : Set Ω → ℝ) (s : Ω → ℝ) : ℝ :=
  ∑ᶠ v ∈ Set.range s, v * P (s ⁻¹' {v})

/-- A bounded function. -/
def IsBdd {Ω : Type} (g : Ω → ℝ) : Prop := ∃ C : ℝ, ∀ ω, |g ω| ≤ C

/-- The integral of a bounded measurable function, via lower approximation by simple functions. -/
noncomputable def boundedInt {Ω : Type} (𝒜 : Set (Set Ω)) (P : Set Ω → ℝ) (g : Ω → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ s : Ω → ℝ, IsSimple 𝒜 s ∧ (∀ ω, s ω ≤ g ω) ∧ r = simpleInt P s}

/-- The integral of a nonnegative measurable function, valued in `[0, ∞]`. -/
noncomputable def nnInt {Ω : Type} (𝒜 : Set (Set Ω)) (P : Set Ω → ℝ) (X : Ω → ℝ) : ℝ≥0∞ :=
  ⨆ (g : Ω → ℝ) (_ : IsMeas 𝒜 g ∧ IsBdd g ∧ ∀ ω, 0 ≤ g ω ∧ g ω ≤ X ω),
    ENNReal.ofReal (boundedInt 𝒜 P g)

/-- The expectation `E X = E X⁺ - E X⁻`. -/
noncomputable def expect {Ω : Type} (𝒜 : Set (Set Ω)) (P : Set Ω → ℝ) (X : Ω → ℝ) : ℝ :=
  (nnInt 𝒜 P (fun ω => max (X ω) 0)).toReal - (nnInt 𝒜 P (fun ω => max (-X ω) 0)).toReal

theorem main :
    ∀ (Ω : Type) (𝒜 : Set (Set Ω)) (P : Set Ω → ℝ) (X : ℕ → Ω → ℝ) (μ : ℝ),
      IsAlgebra 𝒜 → IsFinAddProb 𝒜 P →
      (∀ i, IsMeas 𝒜 (X i)) →
      (∀ n : ℕ, IsMeas 𝒜 (fun ω => (∑ i ∈ Finset.range n, X i ω) / (n : ℝ))) →
      (∀ (F : Finset ℕ) (B : ℕ → Set ℝ),
        (∀ i ∈ F, MeasurableSet (B i)) → (∀ i ∈ F, X i ⁻¹' B i ∈ 𝒜) →
          P (⋂ i ∈ F, X i ⁻¹' B i) = ∏ i ∈ F, P (X i ⁻¹' B i)) →
      (∀ (i : ℕ) (B : Set ℝ), MeasurableSet B →
        ((X i ⁻¹' B ∈ 𝒜 ↔ X 0 ⁻¹' B ∈ 𝒜) ∧
          (X 0 ⁻¹' B ∈ 𝒜 → P (X i ⁻¹' B) = P (X 0 ⁻¹' B)))) →
      nnInt 𝒜 P (fun ω => |X 0 ω|) < ⊤ →
      expect 𝒜 P (X 0) = μ →
      ∀ ε : ℝ, 0 < ε →
        Tendsto
          (fun n : ℕ => P {ω | ε ≤ |(∑ i ∈ Finset.range n, X i ω) / (n : ℝ) - μ|})
          atTop (𝓝 0) := by
  sorry

end OMA.S_mo_492423
