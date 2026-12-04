import OMAStatements.S_arxiv_2103_06930
import Mathlib

open OMA.S_arxiv_2103_06930

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_06930.main := by
  intro G _ K U _ _
  apply le_antisymm
  · exact Submodule.span_mono (Set.image_mono inf_le_left)
  · rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    set m := U.normalCore.index with hm
    have hm0 : m ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    have hkm : k ^ m ∈ K ⊓ U :=
      ⟨Subgroup.pow_mem _ hk _, U.normalCore_le (U.normalCore.pow_index_mem k)⟩
    have hcl : classOf (k ^ m) = (m : ℚ) • classOf k := by
      unfold classOf
      rw [map_pow, ofMul_pow, TensorProduct.tmul_smul, Nat.cast_smul_eq_nsmul]
    have hmem : classOf (k ^ m) ∈ Submodule.span ℚ (classOf '' (↑(K ⊓ U) : Set G)) :=
      Submodule.subset_span ⟨k ^ m, hkm, rfl⟩
    rw [hcl] at hmem
    have := Submodule.smul_mem _ ((m : ℚ)⁻¹) hmem
    rwa [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hm0), one_smul] at this
