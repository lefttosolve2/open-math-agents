import OMAStatements.S_arxiv_2111_04401

open Finset Set

namespace OMA.S_arxiv_2111_04401

theorem partitionWeight_polynomialOnCells {n m : ℕ}
    {cells : Fin m → Set ℝ} {B : Fin n → ℝ → ℝ}
    (hB : ∀ i, PolynomialOnCells cells (B i)) (s : Finset (Fin n)) :
    PolynomialOnCells cells (partitionWeight B s) := by
  classical
  intro j
  choose p hp using fun i => hB i j
  refine ⟨∑ i ∈ s, p i, ?_⟩
  intro x hx
  change (∑ i ∈ s, B i x) = (∑ i ∈ s, p i).eval x
  rw [Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl (fun i _ => hp i hx)

theorem indicator_tsupport_subset_of_eqOn_weight {n : ℕ}
    {D : Set ℝ} {f : ℝ → ℝ} {B : Fin n → ℝ → ℝ} {s : Finset (Fin n)}
    (hf : EqOn f (partitionWeight B s) D) :
    tsupport (D.indicator f) ⊆ ⋃ i ∈ (↑s : Set (Fin n)), tsupport (D.indicator (B i)) := by
  classical
  apply closure_minimal
  · intro x hx
    change D.indicator f x ≠ 0 at hx
    by_contra hOutside
    apply hx
    by_cases hDomain : x ∈ D
    · rw [indicator_of_mem hDomain, hf hDomain, partitionWeight]
      apply Finset.sum_eq_zero
      intro i hi
      have hiOutside : x ∉ tsupport (D.indicator (B i)) :=
        fun h => hOutside (mem_iUnion₂_of_mem hi h)
      simpa only [indicator_of_mem hDomain] using image_eq_zero_of_notMem_tsupport hiOutside
    · exact indicator_of_notMem hDomain f
  · exact isClosed_biUnion_finset (fun i _ => isClosed_tsupport (D.indicator (B i)))

end OMA.S_arxiv_2111_04401

open OMA.S_arxiv_2111_04401

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_04401.main := by
  classical
  intro n m cells B smooth hCells hPolynomial hSmooth hPartition
  dsimp only
  have hWeight : ContDiffOn ℝ 1 (partitionWeight B smooth) (Icc 0 1) :=
    ContDiffOn.sum hSmooth
  have hOne : ContDiffOn ℝ 1 (fun _ : ℝ => (1 : ℝ)) (Icc 0 1) := contDiffOn_const
  have hComplement :
      EqOn (fun x => 1 - partitionWeight B smooth x) (partitionWeight B smoothᶜ) (Icc 0 1) := by
    intro x hx
    have h := (smooth.sum_add_sum_compl (fun i => B i x)).trans (hPartition x hx)
    exact (eq_sub_of_add_eq' h).symm
  refine ⟨hWeight, hOne.sub hWeight, partitionWeight_polynomialOnCells hPolynomial smooth,
    ?_, indicator_tsupport_subset_of_eqOn_weight (eqOn_refl _ _),
    indicator_tsupport_subset_of_eqOn_weight hComplement, ?_⟩
  · intro j
    obtain ⟨p, hp⟩ := partitionWeight_polynomialOnCells hPolynomial smoothᶜ j
    exact ⟨p, (hComplement.mono (hCells j)).trans hp⟩
  · intro x _
    rw [add_comm, sub_add_cancel]
