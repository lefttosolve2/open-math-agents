import OMAStatements.S_mo_364787
import Mathlib

open MatrixGroups UpperHalfPlane ModularForm CongruenceSubgroup

private theorem levelOneZero (Γ : Subgroup (GL (Fin 2) ℝ)) (hΓ : Γ = 𝒮ℒ)
    (g : ModularForm Γ (-2)) : g = 0 := by
  subst hΓ
  apply DFunLike.coe_injective
  rw [ModularFormClass.levelOne_neg_weight_eq_zero (by norm_num) g]
  rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364787.main) := by
  intro h
  obtain ⟨f, χ, hf, -⟩ := h (-2) ⟨-1, by norm_num⟩ 1 one_pos
  have htop : Gamma1 1 = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro A
    rw [Gamma1_mem]
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hΓ : ((Gamma1 1 : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) = 𝒮ℒ := by
    rw [htop]
    exact (MonoidHom.range_eq_map _).symm
  exact hf (levelOneZero _ hΓ f)
