import OMAStatements.S_mo_289930
import Mathlib

/-!
Disproof of the claim of MathOverflow question 289930
(https://mathoverflow.net/questions/289930), as formalised in the statement: if `Y`
stochastically dominates `X` on a probability space `Ω`, the monotone coupling `Y' = X' + Z`,
`Z ≥ 0`, need not exist on `Ω` itself minus a null set.

Counterexample (the one named in the statement's docstring): `Ω = Bool` with
`P = (1/3)·δ_false + (2/3)·δ_true`, `X false = 2`, `X true = 1`, `Y false = 1`, `Y true = 2`.
Then `P(X > x) ≤ P(Y > x)` for every `x`. The only subset of `Bool` of mass `1/3` contains
`false`, so any `X'` with the law of `X` has `X' false = 2` and any `Y'` with the law of `Y` has
`Y' false = 1`. A null set cannot contain `false`, so `1 = 2 + Z false` with `Z false ≥ 0`,
which is absurd.

AI-assisted (Claude). Credit @timlantin.
-/

namespace OMA.P289930

open MeasureTheory
open scoped ENNReal

/-- The two-atom measure `(1/3)·δ_false + (2/3)·δ_true`. -/
noncomputable def P : Measure Bool :=
  (1 / 3 : ℝ≥0∞) • Measure.dirac false + (2 / 3 : ℝ≥0∞) • Measure.dirac true

/-- `X false = 2`, `X true = 1`. -/
noncomputable def X : Bool → ℝ := fun b => cond b 1 2

/-- `Y false = 1`, `Y true = 2`. -/
noncomputable def Y : Bool → ℝ := fun b => cond b 2 1

open Classical in
theorem P_apply (s : Set Bool) :
    P s = (if false ∈ s then (1 / 3 : ℝ≥0∞) else 0) + (if true ∈ s then (2 / 3 : ℝ≥0∞) else 0) := by
  by_cases h1 : false ∈ s <;> by_cases h2 : true ∈ s <;>
    simp [P, h1, h2, Measure.dirac_apply' _ (MeasurableSet.of_discrete (s := s))]

theorem third_ne_zero : (1 / 3 : ℝ≥0∞) ≠ 0 := by simp

theorem two_thirds_ne : (2 / 3 : ℝ≥0∞) ≠ 1 / 3 := by
  intro h
  have h' := congrArg ENNReal.toReal h
  norm_num [ENNReal.toReal_div] at h'

theorem third_le : (1 / 3 : ℝ≥0∞) ≤ 2 / 3 :=
  ENNReal.div_le_div_right (by norm_num) 3

theorem third_add : (1 / 3 : ℝ≥0∞) + 2 / 3 = 1 := by
  rw [ENNReal.div_add_div_same, show (1 + 2 : ℝ≥0∞) = 3 by norm_num]
  exact ENNReal.div_self (by simp) (by simp)

instance : IsProbabilityMeasure P :=
  ⟨by rw [P_apply, if_pos (Set.mem_univ _), if_pos (Set.mem_univ _)]; exact third_add⟩

/-- The only subsets of `Bool` of mass `1/3` contain `false`. -/
theorem atom (s : Set Bool) (hs : P s = 1 / 3) : false ∈ s := by
  by_contra hf
  rw [P_apply, if_neg hf, zero_add] at hs
  by_cases ht : true ∈ s
  · rw [if_pos ht] at hs
    exact two_thirds_ne hs
  · rw [if_neg ht] at hs
    exact third_ne_zero hs.symm

theorem dominance (x : ℝ) : P {ω | x < X ω} ≤ P {ω | x < Y ω} := by
  rw [P_apply, P_apply]
  simp only [Set.mem_setOf_eq, X, Y, Bool.cond_true, Bool.cond_false]
  by_cases h1 : x < 1
  · have h2 : x < 2 := by linarith
    simp only [if_pos h1, if_pos h2]
    exact le_refl _
  · by_cases h2 : x < 2
    · simp only [if_neg h1, if_pos h2, add_zero, zero_add]
      exact third_le
    · simp only [if_neg h1, if_neg h2]
      exact le_refl _

theorem X_two : P (X ⁻¹' {2}) = 1 / 3 := by
  rw [P_apply]
  have h1 : false ∈ X ⁻¹' {(2 : ℝ)} := by simp [X]
  have h2 : true ∉ X ⁻¹' {(2 : ℝ)} := by simp [X]
  rw [if_pos h1, if_neg h2, add_zero]

theorem Y_one : P (Y ⁻¹' {1}) = 1 / 3 := by
  rw [P_apply]
  have h1 : false ∈ Y ⁻¹' {(1 : ℝ)} := by simp [Y]
  have h2 : true ∉ Y ⁻¹' {(1 : ℝ)} := by simp [Y]
  rw [if_pos h1, if_neg h2, add_zero]

end OMA.P289930

open MeasureTheory OMA.P289930 in
theorem OMA.disproof : ¬(type_of% @OMA.S_mo_289930.main) := by
  intro h
  obtain ⟨N, hN, X', Y', Z, hX', hY', -, hmX, hmY, hall⟩ :=
    h Bool P X Y Measurable.of_discrete Measurable.of_discrete
      (fun ω => by cases ω <;> simp [X]) (fun ω => by cases ω <;> simp [Y]) dominance
  have hf : false ∉ N := by
    intro hf
    rw [P_apply, if_pos hf] at hN
    exact third_ne_zero (add_eq_zero.mp hN).1
  have hX2 : X' false = 2 := by
    have h1 := congrArg (fun μ : Measure ℝ => μ {(2 : ℝ)}) hmX
    simp only [Measure.map_apply hX' (measurableSet_singleton _),
      Measure.map_apply (Measurable.of_discrete (f := X)) (measurableSet_singleton _)] at h1
    exact atom _ (h1.trans X_two)
  have hY1 : Y' false = 1 := by
    have h1 := congrArg (fun μ : Measure ℝ => μ {(1 : ℝ)}) hmY
    simp only [Measure.map_apply hY' (measurableSet_singleton _),
      Measure.map_apply (Measurable.of_discrete (f := Y)) (measurableSet_singleton _)] at h1
    exact atom _ (h1.trans Y_one)
  obtain ⟨hz, he⟩ := hall false hf
  rw [hX2, hY1] at he
  linarith
