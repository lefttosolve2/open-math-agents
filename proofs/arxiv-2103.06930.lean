import OMAStatements.S_arxiv_2103_06930

namespace OMA.P_arxiv_2103_06930

open OMA.S_arxiv_2103_06930
open scoped TensorProduct

theorem solution : type_of% @OMA.S_arxiv_2103_06930.main := by
  intro G _ K U _ _
  refine le_antisymm (Submodule.span_mono (Set.image_mono inf_le_left)) ?_
  rw [Submodule.span_le]
  rintro _ ⟨k, hk, rfl⟩
  have hfin : Finite (G ⧸ U) := Subgroup.finite_quotient_of_finiteIndex
  have hnotinj : ¬ Function.Injective (fun n : ℕ => ((k ^ n : G) : G ⧸ U)) := by
    intro hinj
    let _ : Finite ℕ := Finite.of_injective _ hinj
    exact not_finite ℕ
  rw [Function.not_injective_iff] at hnotinj
  obtain ⟨i, j, hq, hij⟩ := hnotinj
  have hex : ∃ m : ℕ, 0 < m ∧ k ^ m ∈ U := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩
      have hmem : (k ^ i)⁻¹ * k ^ j ∈ U := QuotientGroup.eq.mp hq
      have hpow : (k ^ i)⁻¹ * k ^ j = k ^ (j - i) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_natCast]
        congr 1
        omega
      rwa [← hpow]
    · refine ⟨i - j, Nat.sub_pos_of_lt hgt, ?_⟩
      have hmem : (k ^ j)⁻¹ * k ^ i ∈ U := QuotientGroup.eq.mp hq.symm
      have hpow : (k ^ j)⁻¹ * k ^ i = k ^ (i - j) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_natCast]
        congr 1
        omega
      rwa [← hpow]
  obtain ⟨m, hm_pos, hmU⟩ := hex
  have hmKU : k ^ m ∈ K ⊓ U := ⟨K.pow_mem hk m, hmU⟩
  have hmem_span : classOf (k ^ m) ∈ Submodule.span ℚ (classOf '' (↑(K ⊓ U) : Set G)) :=
    Submodule.subset_span ⟨k ^ m, hmKU, rfl⟩
  have hclass_pow : classOf (k ^ m) = (m : ℚ) • classOf k := by
    unfold classOf
    rw [map_pow, ofMul_pow, Nat.cast_smul_eq_nsmul]
    exact map_nsmul (TensorProduct.mk ℤ ℚ (Additive (Abelianization G)) 1) m _
  have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast hm_pos.ne'
  have hscaled := Submodule.smul_mem _ (m : ℚ)⁻¹ hmem_span
  rw [hclass_pow, smul_smul, inv_mul_cancel₀ hm_ne, one_smul] at hscaled
  exact hscaled

end OMA.P_arxiv_2103_06930

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_06930.main :=
  OMA.P_arxiv_2103_06930.solution
