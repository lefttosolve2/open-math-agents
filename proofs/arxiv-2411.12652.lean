import OMAStatements.S_arxiv_2411_12652
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_12652.main := by
  intro ι s C g n hg hn hw
  have hnonneg : ∀ i : ι, 0 ≤ (C i).excess := by
    intro i
    unfold OMA.S_arxiv_2411_12652.Component.excess OMA.S_arxiv_2411_12652.Component.genus
    by_cases hl : (C i).loops = 0
    · have ht := (C i).treeLegs hl
      by_cases he : (C i).epsilon = 0
      · have ha := (C i).attached
        have hne := (C i).noOmegaEdge hl he
        omega
      · omega
    · have hlpos : 1 ≤ (C i).loops := by omega
      omega
  constructor
  · have hsum : (∑ i ∈ s, (C i).excess) =
        3 * (∑ i ∈ s, (C i).genus) +
          2 * (∑ i ∈ s, ((C i).numbered : ℤ)) -
          2 * (∑ i ∈ s, ((C i).omega : ℤ)) := by
      calc
        (∑ i ∈ s, (C i).excess) =
            ∑ i ∈ s, (3 * (C i).genus + 2 * ((C i).numbered : ℤ) - 2 * (C i).omega) := by
              apply Finset.sum_congr rfl
              intro i hi
              rfl
        _ = 3 * (∑ i ∈ s, (C i).genus) +
              2 * (∑ i ∈ s, ((C i).numbered : ℤ)) -
              2 * (∑ i ∈ s, ((C i).omega : ℤ)) := by
              simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    symm
    calc
      (∑ i ∈ s, (C i).excess) =
          3 * (∑ i ∈ s, (C i).genus) +
            2 * (∑ i ∈ s, ((C i).numbered : ℤ)) -
            2 * (∑ i ∈ s, ((C i).omega : ℤ)) := hsum
      _ = 3 * (g : ℤ) + 2 * n - 25 := by omega
  · intro i hi
    exact hnonneg i
