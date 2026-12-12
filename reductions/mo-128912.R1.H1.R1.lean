import OMAReductions.R_mo_128912_R1

/-! The measurable sparse bound and the common crossing theorem are
independent inputs to the three intensity regimes. -/
open OMA.S_mo_128912 MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace OMA.R_mo_128912_R1_H1_R1

def H1 : Prop :=
  (∀ y : Sample → Plane, Measurable y → Measurable (fun ω => hops (sites ω) (y ω))) ∧
  (1/9 : ℝ≥0∞) ≤ criticalIntensity ∧
  ∀ (lam : ℝ≥0) (Y : Sample → Plane) (n : ℕ),
    processLaw lam {ω | n ≤ (hops (sites ω) (Y ω)).toNat} ≤ (9 * (lam : ℝ≥0∞)) ^ n

def H2 : Prop :=
  let p := fun (l : ℝ≥0) (b : Bool) (w h : ℝ) => (processLaw l).real {ω |
    ∃ a d : Plane, a 0 = 0 ∧ d 0 = w ∧ ∃ γ : Path a d, Set.range γ ⊆
      (if b then ⋃ z : sites ω, Metric.ball (z:Plane) (1/2)
       else (⋃ z : sites ω, Metric.closedBall (z:Plane) (1/2))ᶜ) ∩
      {z | ∀ j : Fin 2, 0 ≤ z j ∧ z j ≤ (!₂[w,h] : Plane) j}}
  let weak := ∀ l : ℝ≥0, 0 < l → ∀ b : Bool, (∀ r : ℝ, 32 ≤ r → 1/100 ≤ p l b r (4*r)) →
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 2 ≤ r → c ≤ p l b (2*r) r
  weak

theorem main : H1 → H2 → OMA.R_mo_128912_R1.H1 := by
  intro sparse rectangles
  exact ⟨sparse,rectangles⟩

end OMA.R_mo_128912_R1_H1_R1
