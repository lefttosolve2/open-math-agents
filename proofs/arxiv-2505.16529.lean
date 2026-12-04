import OMAStatements.S_arxiv_2505_16529
import Mathlib
def hq2aux_2505_T : Finset OMA.S_arxiv_2505_16529.Mat :=
  {!![0, 1; 2, 0], !![0, 1; 3, 0], !![0, 2; 1, 0], !![0, 2; 4, 0], !![0, 3; 1, 0], !![0, 3; 4, 0], !![0, 4; 2, 0], !![0, 4; 3, 0], !![1, 0; 0, 1], !![1, 0; 0, 4], !![2, 0; 0, 2], !![2, 0; 0, 3], !![3, 0; 0, 2], !![3, 0; 0, 3], !![4, 0; 0, 1], !![4, 0; 0, 4]}

theorem hq2aux_2505_closed : ∀ x ∈ hq2aux_2505_T, ∀ y ∈ hq2aux_2505_T, x * y ∈ hq2aux_2505_T := by
  decide +kernel

theorem hq2aux_2505_words : ∀ x ∈ hq2aux_2505_T, ∃ i ∈ Finset.range 8, ∃ j ∈ Finset.range 2,
    x = OMA.S_arxiv_2505_16529.a ^ i * OMA.S_arxiv_2505_16529.b ^ j := by
  decide +kernel

theorem hq2aux_2505_count :
    4 * (hq2aux_2505_T.filter (fun m => Matrix.trace m = 0)).card = 3 * hq2aux_2505_T.card := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_16529.main := by
  let M : Submonoid OMA.S_arxiv_2505_16529.Mat :=
    { carrier := (hq2aux_2505_T : Set OMA.S_arxiv_2505_16529.Mat)
      mul_mem' := fun hx hy => hq2aux_2505_closed _ hx _ hy
      one_mem' := by decide +kernel }
  have h1 : OMA.S_arxiv_2505_16529.G ≤ M := by
    unfold OMA.S_arxiv_2505_16529.G
    rw [Submonoid.closure_le]
    intro x hx
    rcases hx with rfl | rfl
    · show OMA.S_arxiv_2505_16529.a ∈ hq2aux_2505_T
      decide +kernel
    · show OMA.S_arxiv_2505_16529.b ∈ hq2aux_2505_T
      decide +kernel
  have h2 : (hq2aux_2505_T : Set OMA.S_arxiv_2505_16529.Mat) ⊆ OMA.S_arxiv_2505_16529.G := by
    intro x hx
    obtain ⟨i, _, j, _, rfl⟩ := hq2aux_2505_words x hx
    exact Submonoid.mul_mem _
      (Submonoid.pow_mem _ (Submonoid.subset_closure (by simp)) i)
      (Submonoid.pow_mem _ (Submonoid.subset_closure (by simp)) j)
  have hG : (OMA.S_arxiv_2505_16529.G : Set OMA.S_arxiv_2505_16529.Mat) = hq2aux_2505_T :=
    Set.Subset.antisymm (fun x hx => h1 hx) h2
  rw [hG]
  have hf : {m ∈ (hq2aux_2505_T : Set OMA.S_arxiv_2505_16529.Mat) | Matrix.trace m = 0} =
      ((hq2aux_2505_T.filter (fun m => Matrix.trace m = 0) : Finset _) : Set _) := by
    ext m; simp
  rw [hf, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact hq2aux_2505_count
