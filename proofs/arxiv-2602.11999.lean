import OMAStatements.S_arxiv_2602_11999
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2602_11999.main := by
  intro I _ X _ μ μ' _ _ k hk _
  have hsw : ∀ (i j : I) (a : Measure (X i)) (b : Measure (X j)) [SFinite a] [SFinite b],
      ∫ z, k i j z ∂(a.prod b) = -∫ z, k j i z ∂(b.prod a) := by
    intro i j a b _ _
    rw [← MeasureTheory.integral_prod_swap (k j i), ← integral_neg]
    congr 1
    ext z
    exact hk i j z
  have anti : ∀ i j : I,
      OMA.S_arxiv_2602_11999.differencePairing (μ i) (μ' i) (μ j) (μ' j) (k i j) =
        -OMA.S_arxiv_2602_11999.differencePairing (μ j) (μ' j) (μ i) (μ' i) (k j i) := by
    intro i j
    unfold OMA.S_arxiv_2602_11999.differencePairing
    rw [hsw i j (μ i) (μ j), hsw i j (μ i) (μ' j), hsw i j (μ' i) (μ j), hsw i j (μ' i) (μ' j)]
    ring
  set D := fun i j => OMA.S_arxiv_2602_11999.differencePairing (μ i) (μ' i) (μ j) (μ' j) (k i j)
    with hD
  have h : ∑ i, ∑ j, D i j = -∑ i, ∑ j, D i j := by
    calc ∑ i, ∑ j, D i j = ∑ j, ∑ i, D i j := Finset.sum_comm
      _ = ∑ j, ∑ i, -D j i := by
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
          exact anti i j
      _ = -∑ i, ∑ j, D i j := by simp [Finset.sum_neg_distrib]
  change ∑ i, ∑ j, D i j = 0
  linarith
