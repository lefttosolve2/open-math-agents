import OMAStatements.S_arxiv_1808_03373
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_03373.main := by
  intro ι active source internal x xNext service arrivals turn hs hi harr hturn hupd
  have h1 : (∑ j ∈ active, (xNext j)^2) - (∑ j ∈ active, (x j)^2)
      = ∑ j ∈ active, ((xNext j - x j)^2 + 2 * (x j * (xNext j - x j))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 2
  have h2 : ∑ j ∈ active, x j * (xNext j - x j)
      = ∑ j ∈ active, (-(x j * service j) + ∑ i ∈ active, service i * (x j * turn i j) + x j * arrivals j) := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [hupd j hj]
    rw [show x j * (x j - service j + ∑ i ∈ active, turn i j * service i + arrivals j - x j)
        = -(x j * service j) + x j * ∑ i ∈ active, turn i j * service i + x j * arrivals j by ring]
    rw [Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [h2, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm (s := active) (t := active)]
  have h3 : ∑ j ∈ source, x j * arrivals j = ∑ j ∈ active, x j * arrivals j := by
    apply Finset.sum_subset hs
    intro j _ hj
    simp [harr j hj]
  have h4 : ∀ i, ∑ j ∈ internal, x j * turn i j = ∑ j ∈ active, x j * turn i j := by
    intro i
    apply Finset.sum_subset hi
    intro j hj hj'
    simp [hturn i j hj hj']
  rw [h3]
  simp_rw [h4, mul_add, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have h5 : ∑ i ∈ active, service i * -x i = -∑ j ∈ active, x j * service j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [h5]
