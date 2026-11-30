import OMAStatements.S_arxiv_1810_00022
import Mathlib

open OMA.S_arxiv_1810_00022

namespace OMA.P_arxiv_1810_00022

open ModularGroup

theorem T_zpow_mem (ℓ : ℕ) (t : ℤ) : T ^ t ∈ CongruenceSubgroup.Gamma0 ℓ := by
  rw [CongruenceSubgroup.Gamma0_mem, coe_T_zpow]
  simp

theorem entry (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (t : ℤ) :
    ((g * T ^ t * S : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = g 1 0 * t + g 1 1 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, coe_T_zpow, coe_S]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem key (ℓ : ℕ) (hp : ℓ.Prime) (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hg : ((g 1 0 : ℤ) : ZMod ℓ) ≠ 0) :
    ∃ t : ℤ, g * T ^ t * S ∈ CongruenceSubgroup.Gamma0 ℓ := by
  have := Fact.mk hp
  refine ⟨((-((g 1 1 : ℤ) : ZMod ℓ) * ((g 1 0 : ℤ) : ZMod ℓ)⁻¹).val : ℤ), ?_⟩
  rw [CongruenceSubgroup.Gamma0_mem, entry]
  push_cast
  rw [ZMod.natCast_zmod_val]
  field_simp
  ring

end OMA.P_arxiv_1810_00022

open ModularGroup OMA.P_arxiv_1810_00022 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_00022.main := by
  intro ℓ hp H hle
  by_cases hH : H ≤ CongruenceSubgroup.Gamma0 ℓ
  · exact Or.inl (le_antisymm hH hle)
  · right
    obtain ⟨h, hhH, hh0⟩ := Set.not_subset.mp hH
    rw [SetLike.mem_coe, CongruenceSubgroup.Gamma0_mem] at hh0
    obtain ⟨t, ht⟩ := key ℓ hp h hh0
    have hS : S ∈ H := by
      have h1 : h * T ^ t ∈ H := H.mul_mem hhH (hle (T_zpow_mem ℓ t))
      have h2 : h * T ^ t * S ∈ H := hle ht
      have := H.mul_mem (H.inv_mem h1) h2
      simpa [mul_assoc] using this
    rw [eq_top_iff]
    intro g _
    by_cases hg : g ∈ CongruenceSubgroup.Gamma0 ℓ
    · exact hle hg
    · rw [CongruenceSubgroup.Gamma0_mem] at hg
      obtain ⟨s, hs⟩ := key ℓ hp g hg
      have h1 : g * T ^ s * S ∈ H := hle hs
      have h2 : (T ^ s * S)⁻¹ ∈ H := H.inv_mem (H.mul_mem (hle (T_zpow_mem ℓ s)) hS)
      have := H.mul_mem h1 h2
      simpa [mul_assoc] using this
