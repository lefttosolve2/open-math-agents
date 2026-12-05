import OMAStatements.S_arxiv_2103_06930
import Mathlib

open scoped TensorProduct

namespace OMA.S_arxiv_2103_06930

lemma classOf_pow_aux {G : Type*} [Group G] (g : G) (m : ℕ) :
    classOf (g ^ m) = (m : ℚ) • classOf g := by
  unfold classOf
  rw [map_pow, ofMul_pow, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    ← natCast_zsmul, ← TensorProduct.smul_tmul]
  simp

end OMA.S_arxiv_2103_06930

open OMA.S_arxiv_2103_06930 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_06930.main := by
  intro G _ K U _ _
  apply le_antisymm
  · apply Submodule.span_mono
    apply Set.image_mono
    intro g hg
    exact hg.1
  · rw [Submodule.span_le]
    rintro _ ⟨g, hgK, rfl⟩
    obtain ⟨m, hm0, -, hmU⟩ :=
      Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := U)) g
    have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm0.ne'
    have hkey : classOf g = (m : ℚ)⁻¹ • classOf (g ^ m) := by
      rw [classOf_pow_aux, inv_smul_smul₀ hmQ]
    rw [hkey]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨g ^ m, ⟨pow_mem hgK m, hmU⟩, rfl⟩
