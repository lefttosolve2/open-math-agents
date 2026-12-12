import OMAReductions.R_wp_sarnak_conjecture_R1

-- Reduction wp-sarnak-conjecture.R1.H2.R1 of step wp-sarnak-conjecture.R1.H2
-- Credit: @para1lel

open Finset Filter Topology ArithmeticFunction

namespace OMA.R_wp_sarnak_conjecture_R1_H2_R1

/-- Finite prime-dilate criterion in the spirit of Kátai and Bourgain–Sarnak–Ziegler
    (arXiv:1110.0992). This part needs only a bounded real sequence. -/
def H1 : Prop := ∀ (b : ℕ → ℝ), (∀ n, |b n| ≤ 1) → ∀ (m : ℕ) (P : Finset ℕ),
  (∀ p ∈ P, Nat.Prime p) → (8 * ((m : ℝ) + 1))^2 ≤ ∑ p ∈ P, (1 : ℝ) / p →
  (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Tendsto
    (fun L : ℕ => (∑ j ∈ Icc 1 L, b (p*j) * b (q*j)) / (L : ℝ)) atTop (𝓝 0)) →
  ∃ N₀ : ℕ, ∀ N ≥ N₀, |∑ n ∈ Icc 1 N, (moebius n : ℝ)*b n| ≤ (N : ℝ)/((m : ℝ)+1)

/-- The residual case: every prime set large enough for the requested accuracy contains
    a distinct pair of dilates whose correlation fails to tend to zero. -/
def H2 : Prop := ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X), Continuous T →
  Dynamics.coverEntropy T Set.univ = 0 → ∀ (g : X → ℝ), Continuous g →
  (∀ y, |g y| ≤ 1) → ∀ (x : X) (m : ℕ),
  (∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) →
    (8 * ((m : ℝ) + 1))^2 ≤ ∑ p ∈ P, (1 : ℝ) / p →
    ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ ¬ Tendsto (fun L : ℕ =>
      (∑ j ∈ Icc 1 L, g (T^[p*j] x) * g (T^[q*j] x)) / (L : ℝ)) atTop (𝓝 0)) →
  ∃ N₀ : ℕ, ∀ N ≥ N₀,
    |∑ n ∈ Icc 1 N, (moebius n : ℝ)*g (T^[n] x)| ≤ (N : ℝ)/((m : ℝ)+1)

theorem main : H1 → H2 → OMA.R_wp_sarnak_conjecture_R1.H2 := by
  intro h₁ h₂ X _ _ T hT htop g hg hb x m
  by_contra h
  apply h (h₂ X T hT htop g hg hb x m ?_)
  intro P hp hmass
  by_contra! hg'
  exact h (h₁ (fun n => g (T^[n] x)) (fun n => hb _) m P hp hmass hg')

end OMA.R_wp_sarnak_conjecture_R1_H2_R1
