import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R2_H2_R1
import Mathlib

-- Reduction Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2.R2.H2.R1.H1.R1 of step Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2.R2.H2.R1.H1
-- Credit: @psmcbat-debug

/-!
# Tri-Minimum-Degree Core, Collinear Order-Type Dichotomy, and Additive Log-Coboundary Reduction

We reduce positive-coefficient multiplicative potential extraction (`R2.H2.R2.H2.R1.H1`) into
three components:
1. `H1`: Combinatorial order-type dichotomy (`0 < a < 1, 0 < b < 1` vs `1 < a, b < 0`, since
   `b e : ℝˣ` forces `a e ≠ 1`) combined with simultaneous three-coordinate (`e.1`, `e.2.1`, `e.2.2`)
   low-degree peeling, retaining at least `(ρ₀ / 4) * |S|^2` triples with degree at least
   `(ρ₀ / 12) * |S|` in every coordinate.
2. `H2`: Additive logarithmic coboundary extraction `Real.log (a e) = ψ (e.1) - ψ (e.2.2)` on
   tri-minimum-degree interior segment cores (`0 < a < 1`, `0 < b < 1`).
3. `H3`: Additive logarithmic coboundary extraction `Real.log (a e) = ψ (e.1) - ψ (e.2.2)` on
   tri-minimum-degree exterior ray cores (`1 < a`, `b < 0`).
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R2_H2_R1_H1_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Order-type dichotomy (interior segment `0 < a < 1, 0 < b < 1` vs exterior ray `1 < a, b < 0`)
and simultaneous three-coordinate minimum-degree core extraction. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (T₀ : Finset (S × S × S)) (a b : (S × S × S) → ℝˣ) (ρ₀ : ℝ),
    0 < ρ₀ → ρ₀ * (S.card : ℝ) ^ 2 ≤ T₀.card →
    (∀ e ∈ T₀, 0 < (a e : ℝ) ∧ (a e : ℝ) + (b e : ℝ) = 1) →
    ∃ T₁ ⊆ T₀, (ρ₀ / 4) * (S.card : ℝ) ^ 2 ≤ T₁.card ∧
      ((∀ e ∈ T₁, 0 < (a e : ℝ) ∧ (a e : ℝ) < 1 ∧ 0 < (b e : ℝ) ∧ (b e : ℝ) < 1) ∨
        (∀ e ∈ T₁, 1 < (a e : ℝ) ∧ (b e : ℝ) < 0)) ∧
      (∀ e ∈ T₁,
        (ρ₀ / 12) * (S.card : ℝ) ≤ ((T₁.filter (fun e' => e'.1 = e.1)).card : ℝ) ∧
        (ρ₀ / 12) * (S.card : ℝ) ≤ ((T₁.filter (fun e' => e'.2.1 = e.2.1)).card : ℝ) ∧
        (ρ₀ / 12) * (S.card : ℝ) ≤ ((T₁.filter (fun e' => e'.2.2 = e.2.2)).card : ℝ))

/-- Additive logarithmic coboundary extraction on tri-minimum-degree interior convex-combination
(`0 < a < 1`, `0 < b < 1`) 3-colored collinear triple cores. -/
def H2 : Prop :=
  ∀ μ : ℝ, 0 < μ → μ ≤ 1 / 48 → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
    ∀ (T₁ : Finset (S × S × S)) (a b : (S × S × S) → ℝˣ),
      (ExplicitDisjoint T₁ ∧
        (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
        (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
        (∃ c : ℝ² → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
        (∀ e ∈ T₁, 0 < (a e : ℝ) ∧ (a e : ℝ) < 1 ∧ 0 < (b e : ℝ) ∧ (b e : ℝ) < 1 ∧
          (a e : ℝ) + (b e : ℝ) = 1 ∧
          (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²))) →
      μ * (S.card : ℝ) ^ 2 ≤ T₁.card →
      (∀ e ∈ T₁,
        (μ / 3) * (S.card : ℝ) ≤ ((T₁.filter (fun e' => e'.1 = e.1)).card : ℝ) ∧
        (μ / 3) * (S.card : ℝ) ≤ ((T₁.filter (fun e' => e'.2.1 = e.2.1)).card : ℝ) ∧
        (μ / 3) * (S.card : ℝ) ≤ ((T₁.filter (fun e' => e'.2.2 = e.2.2)).card : ℝ)) →
      ∃ T ⊆ T₁, ρ * (S.card : ℝ) ^ 2 ≤ T.card ∧
        ∃ ψ : ℝ² → ℝ, ∀ e ∈ T, Real.log (a e : ℝ) = ψ (e.1 : ℝ²) - ψ (e.2.2 : ℝ²)

/-- Additive logarithmic coboundary extraction on tri-minimum-degree exterior ray
(`1 < a`, `b < 0`) 3-colored collinear triple cores. -/
def H3 : Prop :=
  ∀ μ : ℝ, 0 < μ → μ ≤ 1 / 48 → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
    ∀ (T₁ : Finset (S × S × S)) (a b : (S × S × S) → ℝˣ),
      (ExplicitDisjoint T₁ ∧
        (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
        (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
        (∃ c : ℝ² → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
        (∀ e ∈ T₁, 1 < (a e : ℝ) ∧ (b e : ℝ) < 0 ∧
          (a e : ℝ) + (b e : ℝ) = 1 ∧
          (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²))) →
      μ * (S.card : ℝ) ^ 2 ≤ T₁.card →
      (∀ e ∈ T₁,
        (μ / 3) * (S.card : ℝ) ≤ ((T₁.filter (fun e' => e'.1 = e.1)).card : ℝ) ∧
        (μ / 3) * (S.card : ℝ) ≤ ((T₁.filter (fun e' => e'.2.1 = e.2.1)).card : ℝ) ∧
        (μ / 3) * (S.card : ℝ) ≤ ((T₁.filter (fun e' => e'.2.2 = e.2.2)).card : ℝ)) →
      ∃ T ⊆ T₁, ρ * (S.card : ℝ) ^ 2 ≤ T.card ∧
        ∃ ψ : ℝ² → ℝ, ∀ e ∈ T, Real.log (a e : ℝ) = ψ (e.1 : ℝ²) - ψ (e.2.2 : ℝ²)

lemma potential_of_log_coboundary {S : Finset ℝ²} {T : Finset (S × S × S)}
    {a : (S × S × S) → ℝˣ} {ψ : ℝ² → ℝ}
    (hpos : ∀ e ∈ T, 0 < (a e : ℝ))
    (hψ : ∀ e ∈ T, Real.log (a e : ℝ) = ψ (e.1 : ℝ²) - ψ (e.2.2 : ℝ²)) :
    ∃ φ : ℝ² → ℝˣ, ∀ e ∈ T, φ (e.1 : ℝ²) = φ (e.2.2 : ℝ²) * a e := by
  refine ⟨fun x => Units.mk0 (Real.exp (ψ x)) (Real.exp_ne_zero _), ?_⟩
  intro e he
  apply Units.ext
  simp only [Units.val_mul, Units.val_mk0]
  have ha : (a e : ℝ) = Real.exp (ψ (e.1 : ℝ²) - ψ (e.2.2 : ℝ²)) := by
    rw [← hψ e he, Real.exp_log (hpos e he)]
  rw [ha, ← Real.exp_add, add_sub_cancel]

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R2_H2_R1.H1 := by
  intro hcore hint hext ρ₀ hρ₀ hρ₀_le
  have hμ_pos : 0 < ρ₀ / 4 := by linarith
  have hμ_le : ρ₀ / 4 ≤ 1 / 48 := by linarith
  obtain ⟨ρ₁, hρ₁, N₁, hN₁⟩ := hint (ρ₀ / 4) hμ_pos hμ_le
  obtain ⟨ρ₂, hρ₂, N₂, hN₂⟩ := hext (ρ₀ / 4) hμ_pos hμ_le
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, max N₁ N₂, ?_⟩
  intro S hS hNC hMel T₀ a b hmark hcard
  obtain ⟨hED, hInj, hPts, ⟨c, hc⟩, hBary⟩ := hmark
  obtain ⟨T₁, hT₁sub, hT₁card, hord, hdeg⟩ := hcore S T₀ a b ρ₀ hρ₀ hcard
    (fun e he => ⟨(hBary e he).1, (hBary e he).2.1⟩)
  have hED₁ : ExplicitDisjoint T₁ :=
    ⟨fun _ _ _ _ h₁ h₂ => hED.inj₀ (hT₁sub h₁) (hT₁sub h₂),
     fun _ _ _ _ h₁ h₂ => hED.inj₁ (hT₁sub h₁) (hT₁sub h₂),
     fun _ _ _ _ h₁ h₂ => hED.inj₂ (hT₁sub h₁) (hT₁sub h₂)⟩
  have hdeg₁ : ∀ e ∈ T₁,
      ((ρ₀ / 4) / 3) * (S.card : ℝ) ≤ ((T₁.filter (fun e' => e'.1 = e.1)).card : ℝ) ∧
      ((ρ₀ / 4) / 3) * (S.card : ℝ) ≤ ((T₁.filter (fun e' => e'.2.1 = e.2.1)).card : ℝ) ∧
      ((ρ₀ / 4) / 3) * (S.card : ℝ) ≤ ((T₁.filter (fun e' => e'.2.2 = e.2.2)).card : ℝ) := by
    intro e he
    obtain ⟨d1, d2, d3⟩ := hdeg e he
    exact ⟨by linarith, by linarith, by linarith⟩
  rcases hord with hInt | hExt
  · have hS₁ : N₁ ≤ S.card := (le_max_left N₁ N₂).trans hS
    obtain ⟨T, hTsub, hTcard, ψ, hψ⟩ := hN₁ S hS₁ hNC hMel T₁ a b
      ⟨hED₁, hInj.mono (Finset.coe_subset.mpr hT₁sub),
       fun e he => hPts e (hT₁sub he),
       ⟨c, fun e he => hc e (hT₁sub he)⟩,
       fun e he => ⟨(hInt e he).1, (hInt e he).2.1, (hInt e he).2.2.1, (hInt e he).2.2.2,
         (hBary e (hT₁sub he)).2.1, (hBary e (hT₁sub he)).2.2⟩⟩
      hT₁card hdeg₁
    have hmin : min ρ₁ ρ₂ * (S.card : ℝ) ^ 2 ≤ T.card := by
      have hle : min ρ₁ ρ₂ * (S.card : ℝ) ^ 2 ≤ ρ₁ * (S.card : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      exact hle.trans hTcard
    exact ⟨T, hTsub.trans hT₁sub, hmin,
      potential_of_log_coboundary (fun e he => (hInt e (hTsub he)).1) hψ⟩
  · have hS₂ : N₂ ≤ S.card := (le_max_right N₁ N₂).trans hS
    obtain ⟨T, hTsub, hTcard, ψ, hψ⟩ := hN₂ S hS₂ hNC hMel T₁ a b
      ⟨hED₁, hInj.mono (Finset.coe_subset.mpr hT₁sub),
       fun e he => hPts e (hT₁sub he),
       ⟨c, fun e he => hc e (hT₁sub he)⟩,
       fun e he => ⟨(hExt e he).1, (hExt e he).2,
         (hBary e (hT₁sub he)).2.1, (hBary e (hT₁sub he)).2.2⟩⟩
      hT₁card hdeg₁
    have hmin : min ρ₁ ρ₂ * (S.card : ℝ) ^ 2 ≤ T.card := by
      have hle : min ρ₁ ρ₂ * (S.card : ℝ) ^ 2 ≤ ρ₂ * (S.card : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      exact hle.trans hTcard
    exact ⟨T, hTsub.trans hT₁sub, hmin,
      potential_of_log_coboundary
        (fun e he => lt_trans zero_lt_one (hExt e (hTsub he)).1) hψ⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R2_H2_R1_H1_R1
