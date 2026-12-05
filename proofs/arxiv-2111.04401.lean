import OMAStatements.S_arxiv_2111_04401
import Mathlib

open Finset Set Function

 theorem OMA.solution : type_of% @OMA.S_arxiv_2111_04401.main := by
  intro n m cells B smooth hcells hpoly hdiff hsum
  let wB := OMA.S_arxiv_2111_04401.partitionWeight B smooth
  let wQ := fun x => 1 - wB x
  have hwb : ContDiffOn ℝ 1 wB (Set.Icc 0 1) := by
    unfold wB OMA.S_arxiv_2111_04401.partitionWeight
    fun_prop
  have hwq : ContDiffOn ℝ 1 wQ (Set.Icc 0 1) := by
    dsimp [wQ]
    fun_prop
  have hpwb : OMA.S_arxiv_2111_04401.PolynomialOnCells cells wB := by
    intro j
    classical
    let p : Polynomial ℝ := ∑ i ∈ smooth, Classical.choose (hpoly i j)
    refine ⟨p, ?_⟩
    intro x hx
    simp only [wB, OMA.S_arxiv_2111_04401.partitionWeight]
    rw [Polynomial.eval_finset_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact (Classical.choose_spec (hpoly i j)) hx
  have hpwq : OMA.S_arxiv_2111_04401.PolynomialOnCells cells wQ := by
    intro j
    obtain ⟨p, hp⟩ := hpwb j
    refine ⟨1 - p, ?_⟩
    intro x hx
    simp [wQ, hp hx]
  have hclosed (s : Finset (Fin n)) (F : Fin n → ℝ → ℝ) :
      IsClosed (⋃ i ∈ (↑s : Set (Fin n)), tsupport ((Set.Icc 0 1).indicator (F i))) := by
    convert (isClosed_biUnion_finset (s := s)
      (fun i hi => isClosed_tsupport ((Set.Icc 0 1).indicator (F i)))) using 1
    ext x
    simp
  have hsubB : support ((Set.Icc 0 1).indicator wB) ⊆
      ⋃ i ∈ (↑smooth : Set (Fin n)), tsupport ((Set.Icc 0 1).indicator (B i)) := by
    intro x hx
    by_contra hn
    have hbzero : ∀ i ∈ smooth, B i x = 0 := by
      intro i hi
      by_contra hbi
      apply hn
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, (subset_tsupport ((Set.Icc 0 1).indicator (B i))) (by
        change (Set.Icc 0 1).indicator (B i) x ≠ 0
        by_cases hxi : x ∈ Set.Icc (0 : ℝ) 1
        · simp [Set.indicator_of_mem hxi, hbi]
        · exfalso
          apply hx
          simp [Set.indicator, hxi])⟩⟩
    change (Set.Icc 0 1).indicator wB x ≠ 0 at hx
    apply hx
    by_cases hxi : x ∈ Set.Icc (0 : ℝ) 1
    · simp [Set.indicator_of_mem hxi, wB, OMA.S_arxiv_2111_04401.partitionWeight,
        Finset.sum_eq_zero hbzero]
    · simp [Set.indicator, hxi]
  have hsubQ : support ((Set.Icc 0 1).indicator wQ) ⊆
      ⋃ i ∈ (↑smoothᶜ : Set (Fin n)), tsupport ((Set.Icc 0 1).indicator (B i)) := by
    intro x hx
    by_contra hn
    have hbzero : ∀ i ∈ smoothᶜ, B i x = 0 := by
      intro i hi
      by_contra hbi
      apply hn
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, (subset_tsupport ((Set.Icc 0 1).indicator (B i))) (by
        change (Set.Icc 0 1).indicator (B i) x ≠ 0
        by_cases hxi : x ∈ Set.Icc (0 : ℝ) 1
        · simp [Set.indicator_of_mem hxi, hbi]
        · exfalso
          apply hx
          simp [Set.indicator, hxi])⟩⟩
    change (Set.Icc 0 1).indicator wQ x ≠ 0 at hx
    apply hx
    by_cases hxi : x ∈ Set.Icc (0 : ℝ) 1
    · have htot := hsum x hxi
      have hsplit : (∑ i, B i x) = (∑ i ∈ smooth, B i x) + (∑ i ∈ smoothᶜ, B i x) := by
        rw [← sum_union (disjoint_compl_right)]
        simp
      have hw : wB x = 1 := by
        simp [wB, OMA.S_arxiv_2111_04401.partitionWeight,
          Finset.sum_eq_zero hbzero, hsplit] at htot ⊢
        exact htot
      simp [Set.indicator_of_mem hxi, wQ, hw]
    · simp [Set.indicator, hxi]
  refine ⟨hwb, hwq, hpwb, hpwq, ?_, ?_, ?_⟩
  · exact closure_minimal hsubB (hclosed smooth B)
  · exact closure_minimal hsubQ (hclosed smoothᶜ B)
  · intro x hx
    simp [wB, wQ]
