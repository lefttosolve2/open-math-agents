import OMAReductions.R_mo_128912_R1_H1_R1

/-! Short rectangle crossings yield narrow vertical arms. The
quasi-crossing argument converts uniform arm estimates into bridges on
fourfold scales. Bridges in turn yield long rectangle crossings. -/
open OMA.S_mo_128912 MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace OMA.R_mo_128912_R1_H1_R1_H2_R1

def H1 : Prop :=
  let col := fun (b : Bool) (S : Set Plane) =>
    if b then ⋃ z : S, Metric.ball (z:Plane) (1/2) else (⋃ z : S, Metric.closedBall (z:Plane) (1/2))ᶜ
  let pr := fun (l : ℝ≥0) (b : Bool) (E : Set Plane → Prop) => (processLaw l).real {ω | E (col b (sites ω))}
  let pt := fun (x y : ℝ) => WithLp.toLp 2 (fun k : Fin 2 => if k=0 then x else y)
  let box := fun (w h : ℝ) => {z : Plane | ∀ j : Fin 2, pt (-w) (-h) j ≤ z j ∧ z j ≤ pt w h j}
  let target := fun (s h : ℝ) => {z : Plane | |z 0| ≤ s ∧ z 1=h}
  let arm := fun (u m : ℝ) (O : Set Plane) => ∃ K : Set Plane,
    (∃ x ∈ target (u*m) (-m), ∃ y ∈ target (u*m) m, ∃ γ : Path x y,
      Set.range γ=K ∧ K⊆box ((1+u)*m) m) ∧ K⊆O
  let bridge := fun (u m : ℝ) (O : Set Plane) =>
    ∃ x ∈ {z : Plane | z 0=-((1+u)*m) ∨ (|z 1|=m ∧ z 0 ≤ -(u*m))},
    ∃ y ∈ {z : Plane | z 0=(1+u)*m ∨ (|z 1|=m ∧ u*m ≤ z 0)},
      JoinedIn (O ∩ box ((1+u)*m) m) x y
  ∀ l : ℝ≥0, 0 < l → ∀ b : Bool, (∃ a : ℝ, 0<a ∧ ∀ r : ℝ, 1 ≤ r → a ≤ pr l b (arm (1/64) r)) →
    ∃ c : ℝ, 0<c ∧ ∀ n : ℕ, c ≤ pr l b (bridge (1/12) ((4:ℝ)^n))

def H2 : Prop :=
  let p := fun (l : ℝ≥0) (b : Bool) (w h : ℝ) => (processLaw l).real {ω |
    ∃ a d : Plane, a 0 = 0 ∧ d 0 = w ∧ ∃ γ : Path a d, Set.range γ ⊆
      (if b then ⋃ z : sites ω, Metric.ball (z:Plane) (1/2)
       else (⋃ z : sites ω, Metric.closedBall (z:Plane) (1/2))ᶜ) ∩
      {z | ∀ j : Fin 2, 0 ≤ z j ∧ z j ≤ (!₂[w,h] : Plane) j}}
  let col := fun (b : Bool) (S : Set Plane) =>
    if b then ⋃ z : S, Metric.ball (z:Plane) (1/2) else (⋃ z : S, Metric.closedBall (z:Plane) (1/2))ᶜ
  let pr := fun (l : ℝ≥0) (b : Bool) (E : Set Plane → Prop) => (processLaw l).real {ω | E (col b (sites ω))}
  let pt := fun (x y : ℝ) => WithLp.toLp 2 (fun k : Fin 2 => if k=0 then x else y)
  let box := fun (w h : ℝ) => {z : Plane | ∀ j : Fin 2, pt (-w) (-h) j ≤ z j ∧ z j ≤ pt w h j}
  let target := fun (s h : ℝ) => {z : Plane | |z 0| ≤ s ∧ z 1=h}
  let arm := fun (u m : ℝ) (O : Set Plane) => ∃ K : Set Plane,
    (∃ x ∈ target (u*m) (-m), ∃ y ∈ target (u*m) m, ∃ γ : Path x y,
      Set.range γ=K ∧ K⊆box ((1+u)*m) m) ∧ K⊆O
  ∀ l : ℝ≥0, 0 < l → ∀ b : Bool, (∀ r : ℝ, 32 ≤ r → 1/100 ≤ p l b r (4*r)) →
    ∃ a : ℝ, 0<a ∧ ∀ r : ℝ, 1 ≤ r → a ≤ pr l b (arm (1/64) r)

def H3 : Prop :=
  let p := fun (l : ℝ≥0) (b : Bool) (w h : ℝ) => (processLaw l).real {ω |
    ∃ a d : Plane, a 0 = 0 ∧ d 0 = w ∧ ∃ γ : Path a d, Set.range γ ⊆
      (if b then ⋃ z : sites ω, Metric.ball (z:Plane) (1/2)
       else (⋃ z : sites ω, Metric.closedBall (z:Plane) (1/2))ᶜ) ∩
      {z | ∀ j : Fin 2, 0 ≤ z j ∧ z j ≤ (!₂[w,h] : Plane) j}}
  let col := fun (b : Bool) (S : Set Plane) =>
    if b then ⋃ z : S, Metric.ball (z:Plane) (1/2) else (⋃ z : S, Metric.closedBall (z:Plane) (1/2))ᶜ
  let pr := fun (l : ℝ≥0) (b : Bool) (E : Set Plane → Prop) => (processLaw l).real {ω | E (col b (sites ω))}
  let pt := fun (x y : ℝ) => WithLp.toLp 2 (fun k : Fin 2 => if k=0 then x else y)
  let box := fun (w h : ℝ) => {z : Plane | ∀ j : Fin 2, pt (-w) (-h) j ≤ z j ∧ z j ≤ pt w h j}
  let bridge := fun (u m : ℝ) (O : Set Plane) =>
    ∃ x ∈ {z : Plane | z 0=-((1+u)*m) ∨ (|z 1|=m ∧ z 0 ≤ -(u*m))},
    ∃ y ∈ {z : Plane | z 0=(1+u)*m ∨ (|z 1|=m ∧ u*m ≤ z 0)},
      JoinedIn (O ∩ box ((1+u)*m) m) x y
  ∀ l : ℝ≥0, 0 < l → ∀ b : Bool,
    (∃ c : ℝ, 0<c ∧ ∀ n : ℕ, c ≤ pr l b (bridge (1/12) ((4:ℝ)^n))) →
    ∃ c : ℝ, 0<c ∧ ∀ r : ℝ, 2 ≤ r → c ≤ p l b (2*r) r

theorem main : H1 → H2 → H3 → OMA.R_mo_128912_R1_H1_R1.H2 := by
  intro cascade narrow elongate l hl b easy
  exact elongate l hl b (cascade l hl b (narrow l hl b easy))

end OMA.R_mo_128912_R1_H1_R1_H2_R1

