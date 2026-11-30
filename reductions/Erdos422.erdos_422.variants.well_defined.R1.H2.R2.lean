import OMAReductions.R_Erdos422_erdos_422_variants_well_defined_R1
import Mathlib

/-! Let D(t) = 2q(t) − t and let S(n) be the sum of D at the two parent indices
sampled by the recurrence. The two steps bound this sum from above and below.
Their sufficiency is a two-step cancellation, not an assumption on q(n)/n:
4D(n) = 4S(n) − 2S(n−1) + 3 − D(n−2) + D(n−3).
Only the three-steps-back term needs an inductive upper bound; the two-steps-back
term has the opposite sign and uses only nonnegativity of q. No assertion is
made that the sampled bounds hold at arbitrarily large indices.
-/

namespace OMA.R_Erdos422_erdos_422_variants_well_defined_R1_H2_R2

def H1 : Prop := ∀ values : ℕ → ℕ, values 1 = 1 → values 2 = 1 →
  (∀ index : ℕ, 2 < index → values index =
    if 0 < values (index - 1) ∧ values (index - 1) < index ∧
        0 < values (index - 2) ∧ values (index - 2) < index then
      values (index - values (index - 1)) + values (index - values (index - 2)) else 0) →
  ∀ index : ℕ, 2 < index → 0 < values index →
    let deviation := fun place : ℕ => 2 * (values place : ℤ) - (place : ℤ)
    8 * (deviation (index - values (index - 1)) + deviation (index - values (index - 2))) ≤
      3 * (index : ℤ) + 5

def H2 : Prop := ∀ values : ℕ → ℕ, values 1 = 1 → values 2 = 1 →
  (∀ index : ℕ, 2 < index → values index =
    if 0 < values (index - 1) ∧ values (index - 1) < index ∧
        0 < values (index - 2) ∧ values (index - 2) < index then
      values (index - values (index - 1)) + values (index - values (index - 2)) else 0) →
  ∀ index : ℕ, 2 < index → 0 < values index →
    let deviation := fun place : ℕ => 2 * (values place : ℤ) - (place : ℤ);
    -(index : ℤ) ≤
      4 * (deviation (index - values (index - 1)) + deviation (index - values (index - 2)))

theorem centered_step (values : ℕ → ℕ) (index : ℕ) (large : 2 < index)
    (first : values (index - 1) < index) (second : values (index - 2) < index)
    (step : values index = values (index - values (index - 1)) + values (index - values (index - 2))) :
    let deviation := fun place : ℕ => 2 * (values place : ℤ) - (place : ℤ)
    2 * deviation index =
      2 * (deviation (index - values (index - 1)) + deviation (index - values (index - 2))) + 3 -
        deviation (index - 1) - deviation (index - 2) := by
  dsimp only
  omega

theorem cancel_previous {current previous twoBack threeBack sampled oldSampled : ℤ}
    (now : 2 * current = 2 * sampled + 3 - previous - twoBack)
    (before : 2 * previous = 2 * oldSampled + 3 - twoBack - threeBack) :
    4 * current = 4 * sampled - 2 * oldSampled + 3 - twoBack + threeBack := by omega

theorem upper_offset_attained (values : ℕ → ℕ) (startOne : values 1 = 1) (startTwo : values 2 = 1)
    (rule : ∀ index : ℕ, 2 < index → values index =
      if 0 < values (index - 1) ∧ values (index - 1) < index ∧
          0 < values (index - 2) ∧ values (index - 2) < index then
        values (index - values (index - 1)) + values (index - values (index - 2)) else 0) :
    let deviation := fun place : ℕ => 2 * (values place : ℤ) - (place : ℤ)
    8 * (deviation (9 - values 8) + deviation (9 - values 7)) = 3 * 9 + 5 := by
  have third := rule 3 (by decide)
  norm_num [startOne, startTwo] at third
  have fourth := rule 4 (by decide)
  norm_num [startTwo, third] at fourth
  have fifth := rule 5 (by decide)
  norm_num [startTwo, third, fourth] at fifth
  have sixth := rule 6 (by decide)
  norm_num [third, fourth, fifth] at sixth
  have seventh := rule 7 (by decide)
  norm_num [third, fourth, fifth, sixth] at seventh
  have eighth := rule 8 (by decide)
  norm_num [third, fourth, sixth, seventh] at eighth
  norm_num [seventh, eighth, fourth]

theorem main : H1 → H2 → OMA.R_Erdos422_erdos_422_variants_well_defined_R1.H2 := by
  intro high low values startOne startTwo rule
  let deviation := fun place : ℕ => 2 * (values place : ℤ) - (place : ℤ)
  let sampled := fun index : ℕ => deviation (index - values (index - 1)) + deviation (index - values (index - 2))
  have active (index : ℕ) (large : 2 < index) (positive : 0 < values index) :
      0 < values (index - 1) ∧ values (index - 1) < index ∧
        0 < values (index - 2) ∧ values (index - 2) < index := by
    by_contra invalid
    have step := rule index large
    rw [if_neg invalid] at step
    omega
  have balance (index : ℕ) (large : 2 < index) (positive : 0 < values index) :
      2 * deviation index = 2 * sampled index + 3 - deviation (index - 1) - deviation (index - 2) := by
    have valid := active index large positive
    have step := rule index large
    rw [if_pos valid] at step
    exact centered_step values index large valid.2.1 valid.2.2.2 step
  have third := rule 3 (by decide)
  norm_num [startOne, startTwo] at third
  have bound (index : ℕ) : 0 < index → values index ≤ index := by
    induction index using Nat.strong_induction_on with
    | h index smaller =>
      intro indexPos
      by_cases tiny : index ≤ 3
      · have cases : index = 1 ∨ index = 2 ∨ index = 3 := by omega
        rcases cases with rfl | rfl | rfl <;> omega
      by_cases positive : 0 < values index
      · have previousPos := (active index (by omega) positive).1
        have before := balance (index - 1) (by omega) previousPos
        rw [show index - 1 - 1 = index - 2 by omega, show index - 1 - 2 = index - 3 by omega] at before
        have twice := cancel_previous (balance index (by omega) positive) before
        have upper : 8 * sampled index ≤ 3 * (index : ℤ) + 5 := high values startOne startTwo rule index (by omega) positive
        have lower : -((index - 1 : ℕ) : ℤ) ≤ 4 * sampled (index - 1) := low values startOne startTwo rule _ (by omega) previousPos
        have threeBack := smaller (index - 3) (by omega) (by omega)
        have upperBack : deviation (index - 3) ≤ ((index - 3 : ℕ) : ℤ) := by dsimp [deviation]; omega
        have lowerBack : -((index - 2 : ℕ) : ℤ) ≤ deviation (index - 2) := by dsimp [deviation]; omega
        have conclusion : deviation index ≤ (index : ℤ) := by omega
        dsimp [deviation] at conclusion
        omega
      · omega
  exact fun index tail => bound index (by omega)

end OMA.R_Erdos422_erdos_422_variants_well_defined_R1_H2_R2
