import OMAStatements.S_arxiv_2208_14597
import Mathlib

open Dynamics Set Uniformity ENNReal OMA.S_arxiv_2208_14597 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_14597.main := by
  intro X _ T K hKc hKne hfix hK
  refine (coverEntropy_restrict hK).trans ?_
  unfold compactSubsetEntropy
  apply le_antisymm
  · exact le_iSup (fun K' : {K : Set X // IsCompact K} => coverEntropy T K'.1) ⟨K, hKc⟩
  · apply iSup_le
    rintro ⟨K', hK'⟩
    have h1 : K' ⊆ K ∪ (K' \ K) := by
      intro x hx
      by_cases h : x ∈ K
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
    refine (coverEntropy_monotone T h1).trans ?_
    show coverEntropy T (K ∪ K' \ K) ≤ coverEntropy T K
    rw [coverEntropy_union]
    apply max_le le_rfl
    refine le_trans ?_ (coverEntropy_nonneg T hKne)
    unfold coverEntropy
    apply iSup₂_le
    intro U hU
    have htb : TotallyBounded (K' \ K) := hK'.totallyBounded.subset diff_subset
    obtain ⟨t, htsub, htfin, htcov⟩ := totallyBounded_iff_subset.mp htb U hU
    have hcov : ∀ n, IsDynCoverOf T (K' \ K) U n (htfin.toFinset : Set X) := by
      intro n x hx
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (htcov hx)
      refine ⟨y, by simpa using hy, ?_⟩
      apply mem_dynEntourage.mpr
      intro k _
      rw [Function.iterate_fixed (hfix x hx.2), Function.iterate_fixed (hfix y (htsub hy).2)]
      exact hxy
    have hle : ∀ n, ((coverMincard T (K' \ K) U n : ℕ∞) : ℝ≥0∞) ≤
        ((htfin.toFinset.card : ℕ∞) : ℝ≥0∞) + 1 := fun n =>
      (ENat.toENNReal_mono ((hcov n).coverMincard_le_card)).trans le_self_add
    calc coverEntropyEntourage T (K' \ K) U
        ≤ ExpGrowth.expGrowthSup (fun _ : ℕ => ((htfin.toFinset.card : ℕ∞) : ℝ≥0∞) + 1) :=
          ExpGrowth.expGrowthSup_monotone (fun n => hle n)
      _ = 0 := ExpGrowth.expGrowthSup_const (by simp) (by simp)
