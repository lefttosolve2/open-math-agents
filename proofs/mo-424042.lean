import OMAStatements.S_mo_424042
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_424042.main := by
  intro n u v w hu hv hw hs
  have hid : (∑ i, (u i + v i + w i)^2) +
      (∑ i, (u i - v i)^2) + (∑ i, (v i - w i)^2) +
      (∑ i, (w i - u i)^2) =
      3 * ((∑ i, (u i)^2) + (∑ i, (v i)^2) + (∑ i, (w i)^2)) := by
    calc
      (∑ i, (u i + v i + w i)^2) +
          (∑ i, (u i - v i)^2) + (∑ i, (v i - w i)^2) +
          (∑ i, (w i - u i)^2) =
          ∑ i, ((u i + v i + w i)^2 + (u i - v i)^2 +
            (v i - w i)^2 + (w i - u i)^2) := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
                Finset.sum_add_distrib]
      _ = ∑ i, 3 * ((u i)^2 + (v i)^2 + (w i)^2) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = 3 * ((∑ i, (u i)^2) + (∑ i, (v i)^2) + (∑ i, (w i)^2)) := by
            rw [← Finset.mul_sum]
            simp only [Finset.sum_add_distrib]
  have hzero : (∑ i, (u i - v i)^2) + (∑ i, (v i - w i)^2) +
      (∑ i, (w i - u i)^2) = 0 := by
    nlinarith [hid]
  have huv : ∀ i, u i = v i := by
    intro i
    have hnon1 : 0 ≤ (∑ j, (u j - v j)^2) := by positivity
    have hnon2 : 0 ≤ (∑ j, (v j - w j)^2) := by positivity
    have hnon3 : 0 ≤ (∑ j, (w j - u j)^2) := by positivity
    have hterm : 0 ≤ (u i - v i)^2 := sq_nonneg _
    have hi' : (u i - v i)^2 ≤ ∑ j, (u j - v j)^2 := by
      exact Finset.single_le_sum (fun j hj => sq_nonneg (u j - v j)) (Finset.mem_univ i)
    have hsq : (u i - v i)^2 = 0 := by nlinarith [hzero]
    nlinarith
  have hvw : ∀ i, v i = w i := by
    intro i
    have hnon1 : 0 ≤ (∑ j, (u j - v j)^2) := by positivity
    have hnon2 : 0 ≤ (∑ j, (v j - w j)^2) := by positivity
    have hnon3 : 0 ≤ (∑ j, (w j - u j)^2) := by positivity
    have hterm : 0 ≤ (v i - w i)^2 := sq_nonneg _
    have hi' : (v i - w i)^2 ≤ ∑ j, (v j - w j)^2 := by
      exact Finset.single_le_sum (fun j hj => sq_nonneg (v j - w j)) (Finset.mem_univ i)
    have hsq : (v i - w i)^2 = 0 := by nlinarith [hzero]
    nlinarith
  exact ⟨funext huv, funext hvw⟩
