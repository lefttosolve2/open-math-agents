import OMAStatements.S_arxiv_2610_33786
import Mathlib

/-!
arxiv-2610.33786: decomposition principle for Jensen gaps over a finite partition
(arXiv 2610.33786, Section 2.3 and Section 4).

For each cell `k` with mass `P_k`: `P_k * condMean k` is the cell sum of `p i * x i` and
`P_k * condGap k` is the cell sum of `p i * f (x i)` minus `P_k * f (condMean k)`. When
`P_k ≠ 0` this is cancellation; when `P_k = 0` every weight in the cell vanishes (the weights
are nonnegative), so both cell sums are zero. Summing over the cells and regrouping the
fibrewise sums gives the identity.

AI-assisted (Claude). Credit @timlantin.
-/

open OMA.S_arxiv_2610_33786 Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_33786.main := by
  intro ι κ _ _ _ p hp _ g f x
  have hz : ∀ k, cellMass p g k = 0 →
      ∀ i ∈ univ.filter (fun i => g i = k), p i = 0 := by
    intro k hk
    unfold cellMass at hk
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hp i)).mp hk
  have hcancel : ∀ (M B : ℝ), M ≠ 0 → M * (B / M) = B := by
    intro M B hM
    field_simp
  have h1 : ∀ k, cellMass p g k * condMean p g x k
      = ∑ i ∈ univ.filter (fun i => g i = k), p i * x i := by
    intro k
    unfold condMean
    by_cases hk : cellMass p g k = 0
    · rw [Finset.sum_eq_zero (fun i hi => by rw [hz k hk i hi, zero_mul]), hk]
      simp
    · exact hcancel _ _ hk
  have h2 : ∀ k, cellMass p g k * condGap p g f x k
      = ∑ i ∈ univ.filter (fun i => g i = k), p i * f (x i)
        - cellMass p g k * f (condMean p g x k) := by
    intro k
    unfold condGap
    by_cases hk : cellMass p g k = 0
    · rw [Finset.sum_eq_zero (fun i hi => by rw [hz k hk i hi, zero_mul]), hk]
      simp
    · rw [mul_sub, hcancel _ _ hk]
  unfold jensenGap
  simp only [h2, h1, Finset.sum_sub_distrib, Finset.sum_fiberwise]
  ring
