import OMAReductions.R_mo_128912_R1_H3_R2

/-! The remaining supercritical finite-size criterion follows from a
one-color Russo–Seymour–Welsh implication for the vacant phase. -/
open OMA.S_mo_128912 MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace OMA.R_mo_128912_R1_H3_R2_H2_R1

/-- At every supercritical intensity, duality converts an occupied failure
to a vacant easy crossing, and larger vacant hard crossings can be arbitrarily rare. -/
def H1 : Prop :=
  let cross (O : Set Plane) (w h : ℝ) := ∃ a b : Plane, a 0 = 0 ∧ b 0 = w ∧
    ∃ γ : Path a b, range γ ⊆ O ∩ {z | ∀ j : Fin 2, 0 ≤ z j ∧ z j ≤ (!₂[w,h] : Plane) j}
  let grains := fun ω : Sample => ⋃ y : ↥(sites ω), closedBall (y:Plane) (1/2)
  ∀ lam : ℝ≥0, criticalIntensity < (lam:ℝ≥0∞) → ∀ r : ℝ, 32 ≤ r →
    processLaw lam {ω | ¬cross (grains ω) (3*r) r} =
      processLaw lam {ω | cross (grains ω)ᶜ r (3*r)} ∧
    ∀ c : ℝ≥0∞, 0 < c → ∃ s : ℝ, r ≤ s ∧ processLaw lam {ω | cross (grains ω)ᶜ (4*s) s} < c

/-- Vacant RSW, transferring a uniform easy crossing lower bound on
rectangles of aspect ratio three to a uniform hard crossing lower bound
on large rectangles of aspect ratio four at the same intensity. -/
def H2 : Prop :=
  let p := fun (l : ℝ≥0) (b : Bool) (w h : ℝ) => (processLaw l).real {ω |
    ∃ a d : Plane, a 0 = 0 ∧ d 0 = w ∧ ∃ γ : Path a d, Set.range γ ⊆
      (if b then ⋃ z : sites ω, Metric.ball (z:Plane) (1/2)
       else (⋃ z : sites ω, Metric.closedBall (z:Plane) (1/2))ᶜ) ∩
      {z | ∀ j : Fin 2, 0 ≤ z j ∧ z j ≤ (!₂[w,h] : Plane) j}}
  let weak := ∀ l : ℝ≥0, 0 < l → ∀ b : Bool, (∀ r : ℝ, 32 ≤ r → 1/100 ≤ p l b r (4*r)) →
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 2 ≤ r → c ≤ p l b (2*r) r
  weak →
  let cross (O : Set Plane) (w h : ℝ) := ∃ a b : Plane, a 0 = 0 ∧ b 0 = w ∧
    ∃ γ : Path a b, range γ ⊆ O ∩ {z | ∀ j : Fin 2, 0 ≤ z j ∧ z j ≤ (!₂[w,h] : Plane) j}
  let vacant := fun ω : Sample => (⋃ y : ↥(sites ω), closedBall (y:Plane) (1/2))ᶜ
  ∀ lam : ℝ≥0, 0 < lam → (∀ r : ℝ, 32 ≤ r →
    ENNReal.ofReal (1/100) ≤ processLaw lam {ω | cross (vacant ω) r (3*r)}) →
    ∃ c : ℝ≥0∞, 0 < c ∧ ∃ R : ℝ, ∀ s : ℝ, R ≤ s →
      c ≤ processLaw lam {ω | cross (vacant ω) (4*s) s}

theorem main : H1 → H2 → OMA.R_mo_128912_R1_H3_R2.H2 := by
  intro hmodel transfer hrsw
  dsimp only
  intro lam _ hsuper
  by_contra hfail
  have heasy (r : ℝ) (hr : 32 ≤ r) :=
    (lt_of_not_ge (fun hm => hfail ⟨r,hr,hm⟩)).le.trans_eq (hmodel lam hsuper r hr).1
  obtain ⟨c,hc,R,hbound⟩ := transfer hrsw lam (ENNReal.coe_pos.mp (lt_of_le_of_lt bot_le hsuper)) heasy
  obtain ⟨s,hs,hsmall⟩ := (hmodel lam hsuper (max 32 R) (le_max_left _ _)).2 c hc
  exact hsmall.not_ge (hbound s ((le_max_right _ _).trans hs))

end OMA.R_mo_128912_R1_H3_R2_H2_R1
