import OMAStatements.S_mo_424042
import Mathlib

open scoped BigOperators

/-!
# Proof for MO 424042

Establishes equality of three unit vectors in `ℝⁿ` whose sum has squared
norm `9` via the sum-of-pairwise-differences-squared identity.
-/

/-- Proof of `OMA.S_mo_424042.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_424042.main := by
  intro n u v w hu hv hw hsum
  have hid :
      (∑ i : Fin n, (u i - v i) ^ 2) +
        (∑ i : Fin n, (v i - w i) ^ 2) +
        (∑ i : Fin n, (w i - u i) ^ 2) = 0 := by
    have hpt :
        ∀ i : Fin n,
          (u i - v i) ^ 2 + (v i - w i) ^ 2 + (w i - u i) ^ 2 =
            3 * ((u i) ^ 2 + (v i) ^ 2 + (w i) ^ 2) - (u i + v i + w i) ^ 2 := by
      intro i
      ring
    calc
      (∑ i : Fin n, (u i - v i) ^ 2) +
          (∑ i : Fin n, (v i - w i) ^ 2) +
          (∑ i : Fin n, (w i - u i) ^ 2)
          = ∑ i : Fin n, ((u i - v i) ^ 2 + (v i - w i) ^ 2 + (w i - u i) ^ 2) := by
            simp only [Finset.sum_add_distrib]
      _ = ∑ i : Fin n,
            (3 * ((u i) ^ 2 + (v i) ^ 2 + (w i) ^ 2) - (u i + v i + w i) ^ 2) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            exact hpt i
      _ = 3 * ((∑ i : Fin n, (u i) ^ 2) + (∑ i : Fin n, (v i) ^ 2) + (∑ i : Fin n, (w i) ^ 2)) -
            ∑ i : Fin n, (u i + v i + w i) ^ 2 := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 0 := by
            rw [hu, hv, hw, hsum]
            norm_num
  have h1_nonneg : 0 ≤ ∑ i : Fin n, (u i - v i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have h2_nonneg : 0 ≤ ∑ i : Fin n, (v i - w i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have h3_nonneg : 0 ≤ ∑ i : Fin n, (w i - u i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have h12 : (∑ i : Fin n, (u i - v i) ^ 2) + (∑ i : Fin n, (v i - w i) ^ 2) = 0 := by
    linarith
  have h1 : ∑ i : Fin n, (u i - v i) ^ 2 = 0 := by linarith
  have h2 : ∑ i : Fin n, (v i - w i) ^ 2 = 0 := by linarith
  have huv : ∀ i : Fin n, u i = v i := by
    intro i
    have hsq : (u i - v i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (u j - v j)).mp h1 i
        (Finset.mem_univ i)
    linarith [sq_eq_zero_iff.mp hsq]
  have hvw : ∀ i : Fin n, v i = w i := by
    intro i
    have hsq : (v i - w i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (v j - w j)).mp h2 i
        (Finset.mem_univ i)
    linarith [sq_eq_zero_iff.mp hsq]
  exact ⟨funext huv, funext hvw⟩
