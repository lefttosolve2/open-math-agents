import OMAStatements.S_mo_475173
import Mathlib

-- Proof of mo-475173
-- Credit: @shingokmg
-- Method: (→) a surjection ψ onto a free group splits (lift a choice of preimages of the
-- generators), so G ≅ ker ψ ⋊ F via Mathlib's `GroupExtension.Splitting.semidirectProductMulEquiv`,
-- and ker ψ ≤ ker φ since φ = f ∘ ψ. (←) ψ := right ∘ e is onto, f := φ ∘ e⁻¹ ∘ inr, and
-- g = e⁻¹(inl n) · e⁻¹(inr r) with e⁻¹(inl n) ∈ N ≤ ker φ.

namespace OMA.P_mo_475173

theorem main_aux {G H : Type*} [Group G] [Group H] (k : ℕ) (φ : G →* H) :
      (∃ (ψ : G →* FreeGroup (Fin k)) (f : FreeGroup (Fin k) →* H),
        Function.Surjective ψ ∧ φ = f.comp ψ) ↔
      (∃ (N : Subgroup G) (_ : N.Normal) (act : FreeGroup (Fin k) →* MulAut N)
        (e : G ≃* N ⋊[act] FreeGroup (Fin k)),
        N ≤ φ.ker ∧ ∀ g : G, g ∈ N ↔ (e g).right = 1) := by
  constructor
  · rintro ⟨ψ, f, hψ, rfl⟩
    let S : GroupExtension ψ.ker G (FreeGroup (Fin k)) :=
      { inl := ψ.ker.subtype
        rightHom := ψ
        inl_injective := Subtype.val_injective
        range_inl_eq_ker_rightHom := by simp
        rightHom_surjective := hψ }
    let σ : FreeGroup (Fin k) →* G := FreeGroup.lift (fun i => Classical.choose (hψ (FreeGroup.of i)))
    have hσ : ψ.comp σ = MonoidHom.id _ := by
      ext i
      simp [σ, Classical.choose_spec (hψ (FreeGroup.of i))]
    let s : S.Splitting :=
      { toMonoidHom := σ
        rightInverse_rightHom := fun x => by
          change ψ (σ x) = x
          exact congrArg (fun h : FreeGroup (Fin k) →* FreeGroup (Fin k) => h x) hσ }
    refine ⟨ψ.ker, inferInstance, s.conjAct, s.semidirectProductMulEquiv.symm, ?_, ?_⟩
    · intro g hg
      simp only [MonoidHom.mem_ker, MonoidHom.coe_comp, Function.comp_apply] at hg ⊢
      rw [hg, map_one]
    · intro g
      have key : ψ (s.semidirectProductMulEquiv (s.semidirectProductMulEquiv.symm g)) =
          (s.semidirectProductMulEquiv.symm g).right := by
        set x := s.semidirectProductMulEquiv.symm g
        change ψ (s.semidirectProductToGroupExtensionEquiv.toMulEquiv x) = x.right
        exact congrFun s.semidirectProductToGroupExtensionEquiv.rightHom_comm x
      rw [MulEquiv.apply_symm_apply] at key
      rw [← key, MonoidHom.mem_ker]
  · rintro ⟨N, hN, act, e, hNle, hmem⟩
    refine ⟨(SemidirectProduct.rightHom).comp e.toMonoidHom,
      φ.comp (e.symm.toMonoidHom.comp SemidirectProduct.inr), ?_, ?_⟩
    · intro r
      exact ⟨e.symm (SemidirectProduct.inr r), by simp⟩
    · ext g
      simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
        SemidirectProduct.rightHom_eq_right]
      have hx : e g = SemidirectProduct.inl (e g).left * SemidirectProduct.inr (e g).right :=
        (SemidirectProduct.inl_left_mul_inr_right (e g)).symm
      have hg : g = e.symm (SemidirectProduct.inl (e g).left) *
          e.symm (SemidirectProduct.inr (e g).right) := by
        rw [← map_mul, ← hx, MulEquiv.symm_apply_apply]
      have ha : e.symm (SemidirectProduct.inl (e g).left) ∈ N := by
        rw [hmem]; simp
      conv_lhs => rw [hg]
      rw [map_mul, hNle ha, one_mul]

end OMA.P_mo_475173

theorem OMA.solution : type_of% @OMA.S_mo_475173.main :=
  fun {_G _H} _ _ k φ => OMA.P_mo_475173.main_aux k φ
