import OMAStatements.S_mo_420295

namespace OMA.P_mo_420295

open OMA.S_mo_420295 CategoryTheory CategoryTheory.Abelian

theorem solution : type_of% @OMA.S_mo_420295.main := by
  intro R _ s hs k φ
  constructor
  · -- hs.extClass.comp (Ext.mk₀ φ) _ = 0 ↔ ∃ ψ, s.f ≫ ψ = φ
    constructor
    · intro h0
      obtain ⟨e, he⟩ := Ext.contravariant_sequence_exact₁ hs k (Ext.mk₀ φ)
        (show 1 + 0 = 1 by decide) h0
      obtain ⟨ψ, rfl⟩ := (Ext.mk₀_bijective _ _).2 e
      refine ⟨ψ, ?_⟩
      apply (Ext.mk₀_bijective _ _).1
      rw [← Ext.mk₀_comp_mk₀]
      exact he
    · rintro ⟨ψ, rfl⟩
      rw [← Ext.mk₀_comp_mk₀]
      exact hs.extClass_comp_assoc (Ext.mk₀ ψ)
  · -- Uniqueness of extension up to s.g ≫ θ!
    intro ψ₀ hψ₀ ψ hψ
    have hdiff : s.f ≫ (ψ - ψ₀) = 0 := by
      rw [Preadditive.comp_sub, hψ, hψ₀, sub_self]
    -- Since s.g is the cokernel of s.f (from hs : s.ShortExact!), ψ - ψ₀ factors uniquely through s.g!
    let hcok := hs.gIsCokernel
    obtain ⟨θ, hθ⟩ := Limits.CokernelCofork.IsColimit.desc' hcok (ψ - ψ₀) hdiff
    refine ⟨θ, ?_, ?_⟩
    · dsimp only
      have h1 : s.g ≫ θ = ψ - ψ₀ := hθ
      rw [h1, add_sub_cancel]
    · intro θ' hθ'
      have heq : s.g ≫ θ' = s.g ≫ θ := by
        have h1 : s.g ≫ θ' = ψ - ψ₀ := eq_sub_of_add_eq' hθ'.symm
        exact h1.trans hθ.symm
      let _ : Epi s.g := hs.epi_g
      exact cancel_epi s.g |>.mp heq

end OMA.P_mo_420295

theorem OMA.solution : type_of% @OMA.S_mo_420295.main :=
  OMA.P_mo_420295.solution
