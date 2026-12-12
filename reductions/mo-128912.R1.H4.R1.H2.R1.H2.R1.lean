import OMAReductions.R_mo_128912_R1_H4_R1_H2_R1

/-!
Four long rectangles surround the central square. This reduction isolates
the critical long-rectangle estimate from the all-intensity inequality
bounding the probability of a genuine closed occupied circuit.
-/

open OMA.S_mo_128912 MeasureTheory ProbabilityTheory Filter Set Metric
open scoped ENNReal NNReal

namespace OMA.R_mo_128912_R1_H4_R1_H2_R1_H2_R1

/-- Critical 4:1 rectangle crossings on the four sides of the square annulus. -/
def H1 : Prop :=
  let E := fun (S : Set Plane) (r : ℝ) (i : Fin 2) (b : Bool) =>
    let O := ⋃ w : S, closedBall (w:Plane) (1/2)
    let lo : Plane := WithLp.toLp 2 fun j => if j=i then -2*r else if b then -2*r else r
    let hi : Plane := WithLp.toLp 2 fun j => if j=i then 2*r else if b then -r else 2*r
    ∃ a d : Plane, a i = lo i ∧ d i = hi i ∧ ∃ f : Path a d,
      range f ⊆ O ∩ {z | ∀ j, lo j ≤ z j ∧ z j ≤ hi j}
  ∀ lam : ℝ≥0, 0 < lam → (lam:ℝ≥0∞) = criticalIntensity →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ i b,
      c ≤ (processLaw lam).real {ω | E (sites ω) (5*(2*n)/4) i b}

/-- Four simultaneous closed-grain crossings of the long strips are enough
to give a scale-independent occupied square-circuit bound. -/
def H2 : Prop :=
  let E := fun (S : Set Plane) (r : ℝ) (i : Fin 2) (b : Bool) =>
    let O := ⋃ w : S, closedBall (w:Plane) (1/2)
    let lo : Plane := WithLp.toLp 2 fun j => if j=i then -2*r else if b then -2*r else r
    let hi : Plane := WithLp.toLp 2 fun j => if j=i then 2*r else if b then -r else 2*r
    ∃ a d : Plane, a i = lo i ∧ d i = hi i ∧ ∃ f : Path a d,
      range f ⊆ O ∩ {z | ∀ j, lo j ≤ z j ∧ z j ≤ hi j}
  let C := fun (S : Set Plane) (r : ℝ) =>
    let O := ⋃ z : S, closedBall (z:Plane) (1/2)
    let b := fun x : Plane => max |x 0| |x 1|
    ∃ (a : Plane) (f : Path a a), range f ⊆ O ∧ (∀ x ∈ range f, r ≤ b x ∧ b x ≤ 2*r) ∧
      0 ∉ range f ∧ Bornology.IsBounded (connectedComponentIn (range f)ᶜ 0)
  ∀ (lam : ℝ≥0) (r c : ℝ), 0 < r → 0 ≤ c →
    (∀ i b, c ≤ (processLaw lam).real {ω | E (sites ω) r i b}) →
    c^4 ≤ (processLaw lam).real {ω | C (sites ω) r}

theorem main : H1 → H2 → OMA.R_mo_128912_R1_H4_R1_H2_R1.H2 := by
  intro crossing gluing lam hp hcrit
  obtain ⟨c,hc,hh⟩ := crossing lam hp hcrit
  refine ⟨c^4,pow_pos hc _,?_⟩
  filter_upwards [hh,eventually_ge_atTop (1:ℕ)] with n hn hpos
  apply gluing lam _ c _ hc.le hn
  have hp' : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hpos
  positivity

end OMA.R_mo_128912_R1_H4_R1_H2_R1_H2_R1
