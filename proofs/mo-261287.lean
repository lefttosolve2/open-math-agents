import OMAStatements.S_mo_261287
import Mathlib

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_261287.main := by
  intro m d _ c r w _ hw hr hm hinit
  have hc (k : ℕ) : m k = ∑ i : Fin d, w i * r i ^ k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < d
      · exact hinit ⟨k, hk⟩
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hk)
        rw [Nat.add_comm d k, hm]
        calc
          _ = ∑ j : Fin d, ∑ i : Fin d, c j * (w i * r i ^ (k + (j : ℕ))) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [ih _ (by omega), Finset.mul_sum]
          _ = _ := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro i _
            rw [pow_add, hr, ← mul_assoc, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            rw [pow_add]
            ring
  let μi (i : Fin d) : Measure ℝ := ENNReal.ofReal (w i) • Measure.dirac (r i)
  let μ : Measure ℝ := ∑ i, μi i
  have hi (k : ℕ) (i : Fin d) : Integrable (fun x : ℝ => x ^ k) (μi i) := by
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨μ, ?_, fun k => ⟨?_, ?_⟩⟩
  · constructor
    rw [show μ = ∑ i, μi i from rfl, Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr (fun i _ => by simp [μi])
  · exact integrable_finsetSum_measure.mpr (fun i _ => hi k i)
  · rw [hc, show μ = ∑ i, μi i from rfl, integral_finsetSum_measure (fun i _ => hi k i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [show μi i = ENNReal.ofReal (w i) • Measure.dirac (r i) from rfl,
      integral_smul_measure, integral_dirac]
    simp [ENNReal.toReal_ofReal (hw i), smul_eq_mul]
