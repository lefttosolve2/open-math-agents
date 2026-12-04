import OMAStatements.S_arxiv_2208_14597
import Mathlib

namespace OMA.X_arxiv_2208_14597
open Dynamics Set
open scoped Uniformity

theorem fixed_le {X : Type*} [UniformSpace X] (T : X → X) (F : Set X)
    (hF : TotallyBounded F) (hfix : ∀ x ∈ F, T x = x) : coverEntropy T F ≤ 0 := by
  unfold coverEntropy
  apply iSup₂_le
  intro U hU
  obtain ⟨t, htF, htfin, hcov⟩ := (totallyBounded_iff_subset.mp hF) U hU
  set s := htfin.toFinset
  have hcover : ∀ n, IsDynCoverOf T F U n s := by
    intro n x hx
    have := hcov hx
    simp only [mem_iUnion, mem_ofPred_eq] at this
    obtain ⟨y, hy, hxy⟩ := this
    refine ⟨y, by simpa [s] using hy, ?_⟩
    show (x, y) ∈ dynEntourage T U n
    rw [mem_dynEntourage]
    intro k _
    rw [Function.iterate_fixed (hfix x hx), Function.iterate_fixed (hfix y (htF hy))]
    exact hxy
  unfold coverEntropyEntourage
  calc ExpGrowth.expGrowthSup (fun n : ℕ => (coverMincard T F U n : ENNReal))
      ≤ ExpGrowth.expGrowthSup (fun _ : ℕ => ((s.card + 1 : ℕ) : ENNReal)) := by
        apply ExpGrowth.expGrowthSup_monotone
        intro n
        have := (hcover n).coverMincard_le_card
        simp only
        calc (coverMincard T F U n : ENNReal) ≤ ((s.card : ℕ∞) : ENNReal) := ENat.toENNReal_mono this
          _ ≤ ((s.card + 1 : ℕ) : ENNReal) := by norm_cast; omega
    _ = 0 := ExpGrowth.expGrowthSup_const (by simp) (by simp)

end OMA.X_arxiv_2208_14597

open Dynamics Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_14597.main := by
  intro X _ T K hK hne hfix hKmaps
  rw [coverEntropy_restrict hKmaps]
  unfold OMA.S_arxiv_2208_14597.compactSubsetEntropy
  apply le_antisymm
  · exact le_iSup (fun L : {K : Set X // IsCompact K} => coverEntropy T L.1) ⟨K, hK⟩
  · apply iSup_le
    rintro ⟨L, hL⟩
    calc coverEntropy T L ≤ coverEntropy T (K ∪ (L \ K)) := by
          apply coverEntropy_monotone
          intro x hx
          by_cases h : x ∈ K
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩
      _ = max (coverEntropy T K) (coverEntropy T (L \ K)) := coverEntropy_union
      _ ≤ coverEntropy T K := by
          apply max_le le_rfl
          refine (OMA.X_arxiv_2208_14597.fixed_le T (L \ K) (hL.totallyBounded.subset sdiff_subset)
            (fun x hx => hfix x hx.2)).trans (coverEntropy_nonneg T hne)
