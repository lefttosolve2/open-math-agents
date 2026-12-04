import OMAStatements.S_mo_261287
import Mathlib

open MeasureTheory

theorem OMA.aux_moment (m : ℕ → ℝ) (d : ℕ) (c roots weights : Fin d → ℝ)
    (hroot : ∀ i, roots i ^ d = ∑ j : Fin d, c j * roots i ^ (j : ℕ))
    (hrec : ∀ k : ℕ, m (k + d) = ∑ j : Fin d, c j * m (k + (j : ℕ)))
    (hinit : ∀ j : Fin d, m (j : ℕ) = ∑ i : Fin d, weights i * roots i ^ (j : ℕ)) :
    ∀ k : ℕ, m k = ∑ i : Fin d, weights i * roots i ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < d
    · exact hinit ⟨k, hk⟩
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + d := ⟨k - d, by omega⟩
      rw [hrec k']
      have h1 : ∀ j : Fin d, c j * m (k' + (j : ℕ))
          = ∑ i : Fin d, weights i * roots i ^ k' * (c j * roots i ^ (j : ℕ)) := by
        intro j
        rw [ih (k' + (j : ℕ)) (by have := j.isLt; omega), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_add]
        ring
      rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, ← hroot i, pow_add]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_261287.main := by
  intro m d _ c roots weights _ hw hroot hrec hinit
  have hA := OMA.aux_moment m d c roots weights hroot hrec hinit
  refine ⟨∑ i : Fin d, (Real.toNNReal (weights i)) • Measure.dirac (roots i), inferInstance, ?_⟩
  intro k
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun x : ℝ => x ^ k) ((Real.toNNReal (weights i)) • Measure.dirac (roots i)) := by
    intro i _
    exact (integrable_dirac (by simp)).smul_measure_nnreal
  refine ⟨integrable_finsetSum_measure.2 hint, ?_⟩
  rw [integral_finsetSum_measure hint, hA k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (hw i)]
