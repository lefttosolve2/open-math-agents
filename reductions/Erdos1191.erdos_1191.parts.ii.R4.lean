import FormalConjectures.ErdosProblems.«1191»

-- Reduction Erdos1191.erdos_1191.parts.ii.R4 of Erdos Problem 1191 (part ii)
-- Credit: @meat-daemon-404
-- Splits into existence of a dense infinite Sidon set with uniform asymptotic lower bound (H1) and ENNReal liminf positivity (H2).

namespace OMA.R_Erdos1191_erdos_1191_parts_ii_R4

open Filter Real

def HasLogPowerSidonDensity (A : Set ℕ) (c δ : ℝ) : Prop :=
  ∀ᶠ x : ℕ in atTop, δ ≤ ((A ∩ Set.Icc 1 x).ncard : ℝ) / (x : ℝ) ^ (1 / 2 : ℝ) * log x ^ c

-- H1: Existence of an infinite Sidon set achieving a positive asymptotic log-power density.
def H1 : Prop :=
  ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧ ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), HasLogPowerSidonDensity A c δ

-- H2: Eventually bounded below by positive delta implies strictly positive ENNReal liminf.
def H2 : Prop :=
  ∀ (f : ℕ → ℝ) (δ : ℝ), 0 < δ → (∀ᶠ x : ℕ in atTop, δ ≤ f x) →
    0 < liminf (fun x : ℕ => ENNReal.ofReal (f x)) atTop

theorem main : H1 → H2 → type_of% @Erdos1191.erdos_1191.parts.ii := by
  intro h1 h2
  obtain ⟨A, hAinf, hAsid, c, hc, δ, hδ, hdens⟩ := h1
  refine ⟨A, hAinf, hAsid, c, hc, ?_⟩
  exact h2 (fun x : ℕ => ((A ∩ Set.Icc 1 x).ncard : ℝ) / (x : ℝ) ^ (1 / 2 : ℝ) * log x ^ c) δ hδ hdens

end OMA.R_Erdos1191_erdos_1191_parts_ii_R4
