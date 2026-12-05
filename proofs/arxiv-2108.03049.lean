import OMAStatements.S_arxiv_2108_03049
import Mathlib

open Module in
theorem OMA.solution : type_of% @OMA.S_arxiv_2108_03049.main := by
  intro F _ m G _ b
  obtain ⟨k, snf⟩ := Submodule.smithNormalForm b G
  obtain ⟨bM, bN, f, a, hsnf⟩ := snf
  have hkm : k ≤ m := by
    have h := Fintype.card_le_of_embedding f
    simpa using h
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hkm) f
    (Fin.castLE_injective hkm) f.injective
  have ha : ∀ i, a i ≠ 0 := by
    intro i h0
    have h1 := hsnf i
    rw [h0, zero_smul] at h1
    exact bN.ne_zero i (Submodule.coe_eq_zero.1 h1)
  obtain ⟨w, hw⟩ : ∃ w : Fin k → ℤˣ, ∀ i, ((w i : ℤˣ) : ℤ) * a i = ((a i).natAbs : ℤ) := by
    refine ⟨fun i => if 0 ≤ a i then 1 else -1, fun i => ?_⟩
    by_cases h : 0 ≤ a i
    · have e : (((if 0 ≤ a i then 1 else -1 : ℤˣ)) : ℤ) = 1 := by simp [h]
      rw [e]; omega
    · have e : (((if 0 ≤ a i then 1 else -1 : ℤˣ)) : ℤ) = -1 := by simp [h]
      rw [e]; omega
  refine ⟨k, hkm, bM.reindex σ.symm, bN.unitsSMul w, fun i => (a i).natAbs,
    fun i => Int.natAbs_pos.2 (ha i), fun i => ?_⟩
  show ((bN.unitsSMul w i : G) : F) =
    ((a i).natAbs : ℤ) • (bM.reindex σ.symm) (Fin.castLE hkm i)
  rw [Basis.unitsSMul_apply, Units.smul_def, Submodule.coe_smul, hsnf, smul_smul, hw i,
    Basis.reindex_apply, Equiv.symm_symm, hσ]
