import OMAStatements.S_arxiv_2103_06930
import Mathlib

open scoped TensorProduct

namespace OMA.Proof_arxiv_2103_06930

open OMA.S_arxiv_2103_06930

private lemma exists_pow_mem_of_finiteIndex {G : Type*} [Group G] (U : Subgroup G)
    [U.FiniteIndex] (g : G) : ∃ m : ℕ, 0 < m ∧ g ^ m ∈ U := by
  have hfin : Finite (G ⧸ U) := Subgroup.finite_quotient_of_finiteIndex
  let f : ℕ → G ⧸ U := fun i => (g ^ i : G)
  have hnot : ¬ Function.Injective f := not_injective_infinite_finite f
  simp only [Function.Injective, not_forall] at hnot
  obtain ⟨i, j, heq, hne⟩ := hnot
  wlog hlt : i < j generalizing i j
  · exact this j i heq.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  refine ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩
  have hq : ((g ^ i : G) : G ⧸ U) = ((g ^ j : G) : G ⧸ U) := heq
  rw [QuotientGroup.eq] at hq
  have hpow : (g ^ i)⁻¹ * g ^ j = g ^ (j - i) := by
    have hj : j = i + (j - i) := (Nat.add_sub_cancel' hlt.le).symm
    conv_lhs => rw [hj, pow_add, ← mul_assoc, inv_mul_cancel, one_mul]
  rwa [hpow] at hq

private lemma classOf_pow {G : Type*} [Group G] (g : G) (m : ℕ) :
    classOf (g ^ m) = (m : ℚ) • classOf g := by
  unfold classOf
  rw [map_pow, ofMul_pow, ← natCast_zsmul, ← TensorProduct.smul_tmul, zsmul_eq_mul, mul_one,
    Int.cast_natCast, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private theorem solution_aux : type_of% @OMA.S_arxiv_2103_06930.main := by
  intro G _ K U _ _
  apply le_antisymm
  · refine Submodule.span_mono ?_
    exact Set.image_mono (Set.inter_subset_left)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨m, hm_pos, hmU⟩ := exists_pow_mem_of_finiteIndex U k
    have hmKU : k ^ m ∈ (K ⊓ U : Subgroup G) := ⟨K.pow_mem hk m, hmU⟩
    have hmem : classOf (k ^ m) ∈ Submodule.span ℚ (classOf '' (↑(K ⊓ U) : Set G)) :=
      Submodule.subset_span ⟨k ^ m, hmKU, rfl⟩
    have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hsmul : ((m : ℚ)⁻¹) • classOf (k ^ m) ∈ Submodule.span ℚ (classOf '' (↑(K ⊓ U) : Set G)) :=
      Submodule.smul_mem _ (m : ℚ)⁻¹ hmem
    rwa [classOf_pow, smul_smul, inv_mul_cancel₀ hm_ne, one_smul] at hsmul

end OMA.Proof_arxiv_2103_06930

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_06930.main :=
  OMA.Proof_arxiv_2103_06930.solution_aux