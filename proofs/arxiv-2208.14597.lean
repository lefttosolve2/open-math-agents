import OMAStatements.S_arxiv_2208_14597
import Mathlib

namespace OMA.S_arxiv_2208_14597

open Dynamics Set
open scoped ENNReal
open ExpGrowth

theorem fixedZero {X : Type*} [MetricSpace X] (T : X → X) (F : Set X)
    (hF : TotallyBounded F) (hfix : ∀ x ∈ F, T x = x) : coverEntropy T F ≤ 0 := by
  unfold coverEntropy
  refine iSup₂_le fun U hU => ?_
  obtain ⟨t, htF, htfin, hcov⟩ := totallyBounded_iff_subset.1 hF U hU
  set s := htfin.toFinset
  have hdyn : ∀ n, IsDynCoverOf T F U n (s : Set X) := by
    intro n x hx
    have := hcov hx
    simp only [Set.mem_iUnion, exists_prop] at this
    obtain ⟨y, hy, hxy⟩ := this
    refine ⟨y, by simpa [s] using hy, ?_⟩
    show (x, y) ∈ dynEntourage T U n
    rw [mem_dynEntourage]
    intro k _
    rw [Function.iterate_fixed (hfix x hx), Function.iterate_fixed (hfix y (htF hy))]
    exact hxy
  unfold coverEntropyEntourage
  have hb : ((s.card : ℝ≥0∞) + 1) ≠ 0 := by positivity
  have hb' : ((s.card : ℝ≥0∞) + 1) ≠ ⊤ := by simp
  rw [← expGrowthSup_const hb hb']
  apply expGrowthSup_monotone
  intro n
  have h1 := (hdyn n).coverMincard_le_card
  calc ((coverMincard T F U n : ℕ∞) : ℝ≥0∞) ≤ (((s.card : ℕ) : ℕ∞) : ℝ≥0∞) := ENat.toENNReal_mono h1
    _ = (s.card : ℝ≥0∞) := by simp
    _ ≤ (s.card : ℝ≥0∞) + 1 := le_self_add

theorem mainP : ∀ {X : Type*} [MetricSpace X] (T : X → X) (K : Set X),
    IsCompact K → K.Nonempty → (∀ x ∉ K, T x = x) →
    ∀ hK : MapsTo T K K,
      coverEntropy (hK.restrict T K K) univ = compactSubsetEntropy T := by
  intro X _ T K hKc hne hfix hK
  rw [coverEntropy_restrict hK]
  unfold compactSubsetEntropy
  apply le_antisymm
  · exact le_iSup (fun K' : {K : Set X // IsCompact K} => coverEntropy T K'.1) ⟨K, hKc⟩
  · apply iSup_le
    rintro ⟨K', hK'⟩
    have hsub : K' ⊆ K ∪ (K' \ K) := by
      intro x hx
      by_cases h : x ∈ K
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
    calc coverEntropy T K' ≤ coverEntropy T (K ∪ (K' \ K)) := coverEntropy_monotone T hsub
      _ = max (coverEntropy T K) (coverEntropy T (K' \ K)) := coverEntropy_union
      _ ≤ coverEntropy T K := by
          apply max_le le_rfl
          refine (fixedZero T _ (hK'.totallyBounded.subset Set.diff_subset) ?_).trans
            (coverEntropy_nonneg T hne)
          intro x hx
          exact hfix x hx.2

end OMA.S_arxiv_2208_14597

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_14597.main :=
  OMA.S_arxiv_2208_14597.mainP
