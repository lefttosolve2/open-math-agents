import OMAStatements.S_arxiv_2103_06930
import Mathlib

/-!
One inclusion is monotonicity of the span. For the other, given `g ∈ K`, some power `g ^ n`
with `n > 0` lies in the finite index subgroup `U`, and also in `K`. The class of `g ^ n` is
`n` times the class of `g`, so the class of `g` is `(1 / n)` times a generator of the
smaller span.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_06930.main := by
  intro G _ K U _ _
  apply le_antisymm
  · exact Submodule.span_mono (Set.image_mono (inf_le_left : K ⊓ U ≤ K))
  · rw [Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    have hU : U.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    obtain ⟨n, hn, -, hgn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hU g
    have hmem : g ^ n ∈ K ⊓ U := ⟨K.pow_mem hg n, hgn⟩
    have hcl : OMA.S_arxiv_2103_06930.classOf (g ^ n) =
        (n : ℚ) • OMA.S_arxiv_2103_06930.classOf g := by
      rw [Nat.cast_smul_eq_nsmul ℚ]
      simp only [OMA.S_arxiv_2103_06930.classOf, map_pow, ofMul_pow]
      exact map_nsmul (TensorProduct.mk ℤ ℚ (Additive (Abelianization G)) 1) n _
    have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hg' : OMA.S_arxiv_2103_06930.classOf g =
        (n : ℚ)⁻¹ • OMA.S_arxiv_2103_06930.classOf (g ^ n) := by
      rw [hcl, inv_smul_smul₀ hn']
    rw [hg']
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _ hmem))
