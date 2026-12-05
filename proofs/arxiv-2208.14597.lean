import OMAStatements.S_arxiv_2208_14597

open Dynamics Set
open scoped ENNReal Uniformity

namespace OMA.S_arxiv_2208_14597

lemma entropy_le_zero_of_totallyBounded_fixed {X : Type*} [UniformSpace X]
    {T : X → X} {F : Set X} (hF : TotallyBounded F) (hfix : ∀ x ∈ F, T x = x) :
    coverEntropy T F ≤ 0 := by
  classical
  unfold coverEntropy
  refine iSup₂_le fun U hU ↦ ?_
  obtain ⟨s, hsF, hsfin, hscover⟩ := hF.exists_subset hU
  have hcover (n : ℕ) : IsDynCoverOf T F U n (↑hsfin.toFinset : Set X) := by
    rw [hsfin.coe_toFinset]
    intro x hx
    obtain ⟨y, hys, hxy⟩ := mem_iUnion₂.mp (hscover hx)
    refine ⟨y, hys, mem_dynEntourage.mpr fun k _ ↦ ?_⟩
    rw [Function.iterate_fixed (hfix x hx), Function.iterate_fixed (hfix y (hsF hys))]
    exact hxy
  let c : ℕ := hsfin.toFinset.card + 1
  have hc : ExpGrowth.expGrowthSup (fun _ ↦ (c : ℝ≥0∞)) = 0 :=
    ExpGrowth.expGrowthSup_const (by simp [c]) (by simp)
  rw [← hc, coverEntropyEntourage]
  apply ExpGrowth.expGrowthSup_monotone
  intro n
  rw [← ENat.toENNReal_coe c]
  exact ENat.toENNReal_mono
    ((hcover n).coverMincard_le_card.trans (Nat.cast_le.mpr (Nat.le_succ _)))

end OMA.S_arxiv_2208_14597

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_14597.main := by
  intro X _ T K hcompact hnonempty hfixed hK
  rw [coverEntropy_restrict hK]
  unfold OMA.S_arxiv_2208_14597.compactSubsetEntropy
  refine le_antisymm (le_iSup_of_le ⟨K, hcompact⟩ le_rfl) (iSup_le fun L ↦ ?_)
  have hsub : L.1 ⊆ K ∪ (L.1 \ K) := by
    intro x hx
    by_cases hxK : x ∈ K
    · exact Or.inl hxK
    · exact Or.inr ⟨hx, hxK⟩
  have hzero : coverEntropy T (L.1 \ K) ≤ 0 :=
    OMA.S_arxiv_2208_14597.entropy_le_zero_of_totallyBounded_fixed
      (L.2.totallyBounded.subset sdiff_subset) (fun x hx ↦ hfixed x hx.2)
  calc
    coverEntropy T L.1 ≤ coverEntropy T (K ∪ (L.1 \ K)) := coverEntropy_monotone T hsub
    _ = max (coverEntropy T K) (coverEntropy T (L.1 \ K)) := coverEntropy_union
    _ ≤ coverEntropy T K := max_le le_rfl (hzero.trans (coverEntropy_nonneg T hnonempty))
