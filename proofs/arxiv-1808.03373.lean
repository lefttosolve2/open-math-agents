import OMAStatements.S_arxiv_1808_03373
import Mathlib

/-!
Pointwise, xNext^2 - x^2 = (xNext - x)^2 + 2 x (xNext - x). Summing, it remains to expand
the cross term with the queue update: the arrival part only lives on source lanes, and after
swapping the double sum the routing part only sees internal lanes since turn vanishes elsewhere.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_03373.main := by
  intro ι active source internal x xNext service arrivals turn hs hi ha ht hx
  have s1 : ∑ j ∈ active, (xNext j) ^ 2 - ∑ j ∈ active, (x j) ^ 2 =
      ∑ j ∈ active, (xNext j - x j) ^ 2 + 2 * ∑ j ∈ active, x j * (xNext j - x j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have s2 : ∑ j ∈ active, x j * (xNext j - x j) =
      -∑ j ∈ active, x j * service j + ∑ j ∈ active, ∑ i ∈ active, x j * turn i j * service i
        + ∑ j ∈ active, x j * arrivals j := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have e : ∑ i ∈ active, x j * turn i j * service i =
        x j * ∑ i ∈ active, turn i j * service i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [e, hx j hj]
    ring
  have s3 : ∑ j ∈ active, x j * arrivals j = ∑ j ∈ source, x j * arrivals j :=
    (Finset.sum_subset hs (fun j _ hj => by rw [ha j hj, mul_zero])).symm
  have s4 : ∀ i, ∑ j ∈ active, x j * turn i j = ∑ j ∈ internal, x j * turn i j := fun i =>
    (Finset.sum_subset hi (fun j hj hj' => by rw [ht i j hj hj', mul_zero])).symm
  have s5 : ∑ j ∈ active, ∑ i ∈ active, x j * turn i j * service i =
      ∑ i ∈ active, service i * ∑ j ∈ internal, x j * turn i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← s4 i, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have s6 : ∑ i ∈ active, service i * (-(x i) + ∑ j ∈ internal, x j * turn i j) =
      -∑ i ∈ active, x i * service i + ∑ i ∈ active, service i * ∑ j ∈ internal, x j * turn i j := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [s1, s2, s3, s5, s6]
