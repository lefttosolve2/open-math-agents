import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H2_R1

/-! Reduce local pushforward domination to a regular-value gap and a global
slab identity. The latter includes all off-ball contributions. -/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H2_R1_H1_R1

open Arxiv.«2607.27197» MeasureTheory Set
open scoped BigOperators

/-- Every equilibrium has a pole-free ball and a right-hand interval containing
neither zero nor any critical value. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) → (∑ j, q j) ≠ 0 →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    Set.InjOn (potential q a) (equilibria q a) →
    ∀ x ∈ equilibria q a, ∃ ρ b : ℝ, 0 < ρ ∧
      Disjoint (Metric.ball x ρ) (Set.range a) ∧ potential q a x < b ∧
      (0 : ℝ) ∉ Set.Ioo (potential q a x) b ∧
      ∀ y ∈ equilibria q a, potential q a y ∉ Set.Ioo (potential q a x) b

/-- Across any compact interval of nonzero regular values, the difference of
second derivatives of the oriented volume primitive equals the full-space
nonnegative curvature mass of the corresponding slab. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) → (∑ j, q j) ≠ 0 →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    Set.InjOn (potential q a) (equilibria q a) →
    let I (t : ℝ) := ∫ x : EuclideanSpace ℝ (Fin 3),
      let u := potential q a x
      let w := ‖fderiv ℝ (potential q a) x‖ ^ 3
      if 0 < u ∧ u ≤ t then w else if t < u ∧ u ≤ 0 then -w else 0
    let F := deriv (deriv I)
    let D (y : EuclideanSpace ℝ (Fin 3)) :=
      ENNReal.ofReal (∑ j : Fin 3, deriv (deriv (fun t : ℝ =>
        ‖fderiv ℝ (potential q a) (y + t • EuclideanSpace.single j (1 : ℝ))‖)) 0)
    ∀ u v : ℝ, u < v → (0 : ℝ) ∉ Set.Icc u v →
      (∀ y ∈ equilibria q a, potential q a y ∉ Set.Icc u v) →
      (∫⁻ y in {y | u < potential q a y ∧ potential q a y ≤ v}, D y) =
        ENNReal.ofReal (F v - F u)

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H2_R1.H1 := by
  intro hGap hFlux n hn q a ha hq htotal hmorse hdistinct
  dsimp only
  intro x hx
  obtain ⟨ρ, b, hρ, hpole, hb, hzero, hregular⟩ :=
    hGap n hn q a ha hq htotal hmorse hdistinct x hx
  refine ⟨ρ, b, hρ, hpole, hb, ?_⟩
  intro u v hu huv hv
  have hsub : Set.Icc u v ⊆ Set.Ioo (potential q a x) b := by
    intro t ht
    exact ⟨lt_of_lt_of_le hu ht.1, lt_of_le_of_lt ht.2 hv⟩
  have hz : (0 : ℝ) ∉ Set.Icc u v := fun h => hzero (hsub h)
  have hr : ∀ y ∈ equilibria q a, potential q a y ∉ Set.Icc u v :=
    fun y hy hy' => hregular y hy (hsub hy')
  rw [← hFlux n hn q a ha hq htotal hmorse hdistinct u v huv hz hr]
  exact lintegral_mono_set Set.inter_subset_right

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H2_R1_H2_R1_H1_R1
