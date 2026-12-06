import OMAStatements.S_mo_420295

/-!
# Proof of Homological Obstruction to Module Map Extension (`mo-420295`)

For any short exact sequence `0 → X₁ → X₂ → X₃ → 0` of `R`-modules and any `R`-module
map `φ : X₁ ⟶ k`:
- `hs.extClass.comp (Ext.mk₀ φ) _ = 0 ↔ ∃ ψ : X₂ ⟶ k, s.f ≫ ψ = φ`, proved from the
  contravariant `Ext` exact sequence `Ext.contravariant_sequence_exact₁` and
  `Ext.contravariant_sequence_exact₁'`, together with `Ext.mk₀_comp_mk₀` and
  `Ext.mk₀_bijective`.
- Given two extensions `ψ₀, ψ : X₂ ⟶ k` of `φ`, `ψ - ψ₀` vanishes on `s.f`, so by the
  cokernel universal property `hs.gIsCokernel` (`Limits.CokernelCofork.IsColimit.desc'`)
  and epimorphicity `hs.epi_g`, there is a unique `θ : X₃ ⟶ k` with `ψ = ψ₀ + s.g ≫ θ`.
-/

namespace OMA.Proof_mo_420295

end OMA.Proof_mo_420295

open CategoryTheory CategoryTheory.Abelian in
/-- Every short exact sequence of `R`-modules gives an `Ext¹` obstruction for extending
`φ : s.X₁ ⟶ k` to `s.X₂ ⟶ k`, and the space of extensions is an affine torsor under
`Hom(s.X₃, k)`. -/
theorem OMA.solution : type_of% @OMA.S_mo_420295.main := by
  intro R _ s hs k φ
  refine ⟨?_, ?_⟩
  · constructor
    · intro h
      obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hs k (Ext.mk₀ φ)
        (show 1 + 0 = 1 by decide) h
      obtain ⟨ψ, rfl⟩ := (Ext.mk₀_bijective s.X₂ k).2 x₂
      rw [Ext.mk₀_comp_mk₀] at hx₂
      exact ⟨ψ, (Ext.mk₀_bijective s.X₁ k).1 hx₂⟩
    · rintro ⟨ψ, hψ⟩
      have hzero :
          AddCommGrpCat.ofHom ((Ext.mk₀ s.f).precomp k (zero_add 0)) ≫
            AddCommGrpCat.ofHom (hs.extClass.precomp k (show 1 + 0 = 1 by decide)) = 0 :=
        (fun {S : ShortComplex AddCommGrpCat} (_ : S.Exact) => S.zero)
          (Ext.contravariant_sequence_exact₁' hs k 0 1 (show 1 + 0 = 1 by decide))
      have h1 := congr_arg (fun F => F (Ext.mk₀ ψ)) hzero
      have h2 : hs.extClass.comp ((Ext.mk₀ s.f).comp (Ext.mk₀ ψ) (zero_add 0))
          (show 1 + 0 = 1 by decide) = 0 := by
        simpa using h1
      rwa [Ext.mk₀_comp_mk₀, hψ] at h2
  · intro ψ₀ hψ₀ ψ hψ
    have hdiff : s.f ≫ (ψ - ψ₀) = 0 := by
      rw [Preadditive.comp_sub, hψ, hψ₀, sub_self]
    obtain ⟨θ, hθ⟩ := Limits.CokernelCofork.IsColimit.desc' hs.gIsCokernel (ψ - ψ₀) hdiff
    rw [Limits.CokernelCofork.π_ofπ] at hθ
    refine ⟨θ, ?_, ?_⟩
    · dsimp only
      rw [hθ, add_sub_cancel]
    · intro θ' hθ'
      have hg : s.g ≫ θ' = s.g ≫ θ := by
        have hadd : ψ₀ + s.g ≫ θ' = ψ₀ + s.g ≫ θ := by
          rw [← hθ', hθ, add_sub_cancel]
        exact add_left_cancel hadd
      have : Epi s.g := hs.epi_g
      exact (cancel_epi s.g).mp hg
