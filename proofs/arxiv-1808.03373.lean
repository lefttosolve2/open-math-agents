import OMAStatements.S_arxiv_1808_03373
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_03373.main := by
  intro ι active source internal x xNext service arrivals turn hsrc hint harr hturn hupd
  -- pointwise: a^2 - b^2 = (a - b)^2 + 2 * b * (a - b)
  have h1 : (∑ j ∈ active, (xNext j)^2) - (∑ j ∈ active, (x j)^2)
      = (∑ j ∈ active, (xNext j - x j)^2) + 2 * ∑ j ∈ active, x j * (xNext j - x j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  -- insert the update rule
  have h2 : ∑ j ∈ active, x j * (xNext j - x j)
      = ∑ j ∈ active, (service j * (-(x j))
          + x j * (∑ i ∈ active, turn i j * service i) + x j * arrivals j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hupd j hj]
    ring
  -- arrivals live on the source lanes
  have ha : ∑ j ∈ active, x j * arrivals j = ∑ j ∈ source, x j * arrivals j := by
    symm
    refine Finset.sum_subset hsrc fun j _ hj => ?_
    rw [harr j hj, mul_zero]
  -- routed flow: swap the sums and restrict to internal lanes
  have hb : ∑ j ∈ active, x j * (∑ i ∈ active, turn i j * service i)
      = ∑ i ∈ active, service i * ∑ j ∈ internal, x j * turn i j := by
    calc ∑ j ∈ active, x j * (∑ i ∈ active, turn i j * service i)
        = ∑ j ∈ active, ∑ i ∈ active, service i * (x j * turn i j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = ∑ i ∈ active, ∑ j ∈ active, service i * (x j * turn i j) := Finset.sum_comm
      _ = ∑ i ∈ active, service i * ∑ j ∈ internal, x j * turn i j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          symm
          refine Finset.sum_subset hint fun j hj hnj => ?_
          rw [hturn i j hj hnj, mul_zero, mul_zero]
  -- split the pressure sum on the right-hand side
  have hc : ∑ i ∈ active, service i * (-(x i) + ∑ j ∈ internal, x j * turn i j)
      = (∑ j ∈ active, service j * (-(x j)))
        + ∑ i ∈ active, service i * ∑ j ∈ internal, x j * turn i j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have h3 : ∑ j ∈ active, x j * (xNext j - x j)
      = (∑ i ∈ active, service i * (-(x i) + ∑ j ∈ internal, x j * turn i j))
        + ∑ j ∈ source, x j * arrivals j := by
    rw [h2, Finset.sum_add_distrib, Finset.sum_add_distrib, ha, hb, hc]
  rw [h1, h3]
