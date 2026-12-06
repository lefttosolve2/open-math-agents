import OMAStatements.S_mo_84604
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_84604.main := by
  intro X _ a b ha hb
  have aux : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v →
      u * v / (u + v) ≤ u ∧ u ≤ 2 * (u * v / (u + v)) := by
    intro u v hu huv
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hupos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      have hsumpos : 0 < u + v := by linarith
      constructor
      · apply (div_le_iff₀ hsumpos).2
        nlinarith [sq_nonneg u]
      · have hprod : 0 ≤ u * (v - u) := mul_nonneg hu (sub_nonneg.mpr huv)
        calc
          u ≤ (2 * (u * v)) / (u + v) := by
            apply (le_div_iff₀ hsumpos).2
            nlinarith
          _ = 2 * (u * v / (u + v)) := by ring
  have hpoint (x : X) :
      a x * b x / (a x + b x) ≤ min (a x) (b x) ∧
        min (a x) (b x) ≤ 2 * (a x * b x / (a x + b x)) := by
    rcases le_total (a x) (b x) with hab | hba
    · simpa only [min_eq_left hab] using aux (ha x) hab
    · simpa only [min_eq_right hba, mul_comm (a x) (b x),
        add_comm (a x) (b x)] using aux (hb x) hba
  constructor
  · constructor
    · exact Finset.sum_le_sum fun x _ => (hpoint x).1
    · calc
        (∑ x, min (a x) (b x)) ≤
            ∑ x, 2 * (a x * b x / (a x + b x)) :=
          Finset.sum_le_sum fun x _ => (hpoint x).2
        _ = 2 * (∑ x, a x * b x / (a x + b x)) := by
          rw [Finset.mul_sum]
  · intro c hc
    norm_num
    nlinarith
