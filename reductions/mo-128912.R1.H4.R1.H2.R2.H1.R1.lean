import OMAReductions.R_mo_128912_R1_H4_R1_H2_R2

/-! At the actual transition, the finite-size criteria give a one-percent
short-way crossing probability for each phase. Weak RSW then supplies
uniform crossing estimates in both directions at bounded aspect ratio. -/

open OMA.S_mo_128912 MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal
namespace OMA.R_mo_128912_R1_H4_R1_H2_R2_H1_R1

def H1 : Prop :=
  let cross := fun (O : Set Plane) (w h : ℝ) =>
    ∃ a b : Plane, a 0 = 0 ∧ b 0 = w ∧ ∃ γ : Path a b,
      range γ ⊆ O ∩ {z | ∀ j : Fin 2, 0 ≤ z j ∧ z j ≤ (!₂[w,h] : Plane) j}
  let easy := fun (l : ℝ≥0) => ∀ r : ℝ, 32 ≤ r →
    1/100 ≤ (processLaw l).real {ω | cross (⋃ z : sites ω, ball (z:Plane) (1/2)) r (4*r)} ∧
    1/100 ≤ (processLaw l).real {ω | cross (⋃ z : sites ω, closedBall (z:Plane) (1/2))ᶜ r (4*r)}
  ∀ l : ℝ≥0, 0 < l → (l:ℝ≥0∞) = criticalIntensity → easy l

def H2 : Prop :=
  let p := fun (l : ℝ≥0) (b : Bool) (w h : ℝ) => (processLaw l).real {ω |
    ∃ a d : Plane, a 0 = 0 ∧ d 0 = w ∧ ∃ γ : Path a d, Set.range γ ⊆
      (if b then ⋃ z : sites ω, Metric.ball (z:Plane) (1/2)
       else (⋃ z : sites ω, Metric.closedBall (z:Plane) (1/2))ᶜ) ∩
      {z | ∀ j : Fin 2, 0 ≤ z j ∧ z j ≤ (!₂[w,h] : Plane) j}}
  let weak := ∀ l : ℝ≥0, 0 < l → ∀ b : Bool, (∀ r : ℝ, 32 ≤ r → 1/100 ≤ p l b r (4*r)) →
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 2 ≤ r → c ≤ p l b (2*r) r
  weak →
  let cross := fun (O : Set Plane) (w h : ℝ) =>
    ∃ a b : Plane, a 0 = 0 ∧ b 0 = w ∧ ∃ γ : Path a b,
      range γ ⊆ O ∩ {z | ∀ j : Fin 2, 0 ≤ z j ∧ z j ≤ (!₂[w,h] : Plane) j}
  let easy := fun (l : ℝ≥0) => ∀ r : ℝ, 32 ≤ r →
    1/100 ≤ (processLaw l).real {ω | cross (⋃ z : sites ω, ball (z:Plane) (1/2)) r (4*r)} ∧
    1/100 ≤ (processLaw l).real {ω | cross (⋃ z : sites ω, closedBall (z:Plane) (1/2))ᶜ r (4*r)}
  let crossBox := fun (O : Set Plane) (lo hi : Plane) (i : Fin 2) =>
    ∃ a b : Plane, a i = lo i ∧ b i = hi i ∧
      ∃ γ : Path a b, range γ ⊆ O ∩ {x | ∀ j, lo j ≤ x j ∧ x j ≤ hi j}
  ∀ l : ℝ≥0, 0 < l → easy l → ∃ c : ℝ, 0 < c ∧ ∃ L : ℕ, ∀ r : ℝ, (L:ℝ) ≤ r →
    ∀ (lo hi : Plane) (i : Fin 2), (∀ j, r ≤ hi j-lo j ∧ hi j-lo j ≤ 5*r) →
      c ≤ (processLaw l).real {ω | crossBox (⋃ z : sites ω, ball (z:Plane) (1/2)) lo hi i} ∧
      c ≤ (processLaw l).real {ω | crossBox (⋃ z : sites ω, closedBall (z:Plane) (1/2))ᶜ lo hi i}

theorem main : H1 → H2 → OMA.R_mo_128912_R1_H4_R1_H2_R2.H1 := by
  intro finiteSize boxCross hrsw
  dsimp only
  intro l hl ht
  exact boxCross hrsw l hl (finiteSize l hl ht)

end OMA.R_mo_128912_R1_H4_R1_H2_R2_H1_R1
