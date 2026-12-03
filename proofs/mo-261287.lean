import OMAStatements.S_mo_261287
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_261287.main := by
  intro m d hd c roots weights hinj hw hroot hrec hinit
  have hM : ∀ k : ℕ, m k = ∑ i : Fin d, weights i * roots i ^ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases Nat.lt_or_ge k d with hk | hk
      · exact hinit ⟨k, hk⟩
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + d := ⟨k - d, by omega⟩
        rw [hrec k']
        have h1 : ∀ j : Fin d, c j * m (k' + (j : ℕ))
            = c j * ∑ i : Fin d, weights i * roots i ^ (k' + (j : ℕ)) := fun j => by
          rw [ih (k' + j) (by have := j.isLt; omega)]
        rw [Finset.sum_congr rfl (fun j _ => h1 j)]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_add, hroot i, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_add]
        ring
  refine ⟨∑ i : Fin d, ENNReal.ofReal (weights i) • Measure.dirac (roots i), ?_, ?_⟩
  · constructor
    rw [Measure.coe_finsetSum, Finset.sum_apply]
    apply ENNReal.sum_lt_top.2
    intro i _
    simp
  · intro k
    have hint : ∀ i ∈ (Finset.univ : Finset (Fin d)), Integrable (fun x : ℝ => x ^ k)
        (ENNReal.ofReal (weights i) • Measure.dirac (roots i)) := by
      intro i _
      exact (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    refine ⟨(integrable_finsetSum_measure).2 hint, ?_⟩
    rw [integral_finsetSum_measure hint, hM k]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i), smul_eq_mul]
