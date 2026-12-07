import OMAStatements.S_arxiv_2103_06930
import Mathlib

namespace OMA.P_arxiv_2103_06930
open OMA.S_arxiv_2103_06930
open scoped TensorProduct

theorem aux {G : Type*} [Group G] (U : Subgroup G) (k : G) (i j : ℕ) (hlt : i < j)
    (h : (QuotientGroup.mk (k ^ i) : G ⧸ U) = QuotientGroup.mk (k ^ j)) :
    ∃ m : ℕ, 0 < m ∧ k ^ m ∈ U := by
  refine ⟨j - i, by omega, ?_⟩
  have h2 := QuotientGroup.eq.mp h
  have e : k ^ (j - i) = (k ^ i)⁻¹ * k ^ j := by
    rw [eq_inv_mul_iff_mul_eq, ← pow_add, Nat.add_sub_cancel' hlt.le]
  rw [e]; exact h2

theorem exists_pow_mem {G : Type*} [Group G] (U : Subgroup G) [U.FiniteIndex] (k : G) :
    ∃ m : ℕ, 0 < m ∧ k ^ m ∈ U := by
  haveI : Finite (G ⧸ U) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (QuotientGroup.mk (k ^ n) : G ⧸ U))
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact aux U k i j hlt h
  · exact aux U k j i hlt h.symm

theorem classOf_pow {G : Type*} [Group G] (k : G) (m : ℕ) :
    classOf (k ^ m) = (m : ℚ) • classOf k := by
  unfold classOf
  rw [map_pow, ofMul_pow, TensorProduct.tmul_smul, Nat.cast_smul_eq_nsmul]

end OMA.P_arxiv_2103_06930

open OMA.S_arxiv_2103_06930 OMA.P_arxiv_2103_06930 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_06930.main := by
  intro G _ K U _ _
  apply le_antisymm
  · apply Submodule.span_mono
    exact Set.image_mono (fun x hx => hx.1)
  · rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨m, hm, hmU⟩ := exists_pow_mem U k
    have hmK : k ^ m ∈ K := K.pow_mem hk m
    have hmem : classOf (k ^ m) ∈ Submodule.span ℚ (classOf '' (↑(K ⊓ U) : Set G)) :=
      Submodule.subset_span ⟨k ^ m, ⟨hmK, hmU⟩, rfl⟩
    rw [classOf_pow] at hmem
    have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    have := Submodule.smul_mem _ (m : ℚ)⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hm', one_smul] at this
