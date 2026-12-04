import OMAStatements.S_arxiv_2103_06930
import Mathlib

open scoped TensorProduct

open OMA.S_arxiv_2103_06930 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_06930.main := by
  intro G _ K U _ _
  have hpow : ∀ (g : G) (n : ℕ), classOf (g ^ n) = (n : ℚ) • classOf g := by
    intro g n
    simp only [classOf, map_pow, ofMul_pow, TensorProduct.tmul_smul]
    rw [Nat.cast_smul_eq_nsmul]
  apply le_antisymm
  · exact Submodule.span_mono (Set.image_mono (by intro x hx; exact hx.1))
  · rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨n, hn, -, hkn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
      (Subgroup.FiniteIndex.index_ne_zero (H := U)) k
    have hmem : classOf (k ^ n) ∈ Submodule.span ℚ (classOf '' (↑(K ⊓ U) : Set G)) :=
      Submodule.subset_span ⟨k ^ n, ⟨K.pow_mem hk n, hkn⟩, rfl⟩
    rw [hpow] at hmem
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have := Submodule.smul_mem _ (n : ℚ)⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hn', one_smul] at this
