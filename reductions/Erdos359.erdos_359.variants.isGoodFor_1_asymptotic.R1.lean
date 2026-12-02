import FormalConjectures.ErdosProblems.«359»

/-! Reduction of Erdős Problem 359's conjectured precise asymptotic.  H1 is the upper enumeration
core for every admissible sequence, H2 the matching lower exclusion core, and H3 the real-analytic
squeeze on the `k log k / log log k` scale. -/

namespace OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R1

open Filter Asymptotics

/-- Upper-bound core: every admissible sequence is eventually at most `1 + ε` times the
conjectured scale. -/
def H1 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      (A k : ℝ) ≤ (1 + ε) * (k * (k : ℝ).log / (k : ℝ).log.log)

/-- Lower-bound core: every admissible sequence is eventually at least `1 - ε` times the
conjectured scale. -/
def H2 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      (1 - ε) * (k * (k : ℝ).log / (k : ℝ).log.log) ≤ (A k : ℝ)

/-- Real-analytic squeeze: matching one-sided bounds on the conjectured scale imply the precise
asymptotic for every admissible sequence. -/
def H3 : Prop :=
  (∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      (A k : ℝ) ≤ (1 + ε) * (k * (k : ℝ).log / (k : ℝ).log.log)) →
  (∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      (1 - ε) * (k * (k : ℝ).log / (k : ℝ).log.log) ≤ (A k : ℝ)) →
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 →
    (fun k ↦ (A k : ℝ)) ~[atTop] (fun k ↦ k * (k : ℝ).log / (k : ℝ).log.log)

theorem main : H1 → H2 → H3 → type_of% @Erdos359.erdos_359.variants.isGoodFor_1_asymptotic := by
  intro h1 h2 h3 A hA
  exact h3 h1 h2 A hA

end OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R1
