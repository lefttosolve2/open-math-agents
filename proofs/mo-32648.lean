import OMAStatements.S_mo_32648

namespace OMA.P_mo_32648

open OMA.S_mo_32648

theorem solution :
    ∀ (G : Type) [Group G] (p : ℕ) (_ : p.Prime)
      (χ : G →* Multiplicative (ZMod p)) (_ : Function.Surjective χ)
      (f : G ≃* G) (F : H₁ G p ≃* H₁ G p)
      (_ : ∀ g, q G p (f g) = F (q G p g))
      (_ : ((χ.ker.map (q G p)).map F.toMonoidHom) = χ.ker.map (q G p)),
      ∀ g, f g ∈ χ.ker ↔ g ∈ χ.ker := by
  intro G _ p _ χ _ f F hcomm hpres g
  let χ_ab : Abelianization G →* Multiplicative (ZMod p) := Abelianization.lift χ
  have hpow_ker : Powers G p ≤ χ_ab.ker := by
    rintro _ ⟨x, rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow]
    change (χ_ab x) ^ p = 1
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  let ψ : H₁ G p →* Multiplicative (ZMod p) := QuotientGroup.lift (Powers G p) χ_ab hpow_ker
  have hfac : ∀ x : G, ψ (q G p x) = χ x := by
    intro x
    change (Abelianization.lift.symm (Abelianization.lift χ)) x = χ x
    rw [Abelianization.lift.symm_apply_apply]
  have hmem_iff : ∀ x : G, x ∈ χ.ker ↔ q G p x ∈ χ.ker.map (q G p) := by
    intro x
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker] at hy
      rw [MonoidHom.mem_ker]
      rw [← hfac x, ← hyx, hfac y, hy]
  rw [hmem_iff (f g), hmem_iff g, hcomm g]
  constructor
  · intro hFg
    have hFg' : F (q G p g) ∈ (χ.ker.map (q G p)).map F.toMonoidHom := by
      rwa [hpres]
    rcases hFg' with ⟨u, hu, huF⟩
    have hEq : u = q G p g := F.injective huF
    rwa [← hEq]
  · intro hg
    rw [← hpres]
    exact ⟨q G p g, hg, rfl⟩

end OMA.P_mo_32648

theorem OMA.solution : type_of% @OMA.S_mo_32648.main := OMA.P_mo_32648.solution
