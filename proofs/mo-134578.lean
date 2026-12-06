import OMAStatements.S_mo_134578

/-!
# Proof of MathOverflow 134578 (Tate cohomology in degree -1)

Constructs the norm endomorphism `N = ∑ g : G, ρ g`, proves that the coinvariant
relator submodule `R = span {ρ g m - m}` lies in `N.ker` and that `N` takes values
in `ρ.invariants`, descends `N` to `D : (M ⧸ R) →ₗ[k] ρ.invariants`, and identifies
`N.ker ⧸ R.comap N.ker.subtype ≃ₗ[k] D.ker` via the canonical quotient map `R.mkQ`.
-/

namespace OMA.P_mo_134578

open OMA.S_mo_134578

end OMA.P_mo_134578

open OMA.S_mo_134578

theorem OMA.solution : type_of% @OMA.S_mo_134578.main := by
  intro k _ G _ _ M _ _ ρ R
  let N : M →ₗ[k] M := ∑ g : G, ρ g
  have hN : ∀ m, N m = ∑ g : G, ρ g m := fun m => by simp [N, LinearMap.sum_apply]
  have hRN : R ≤ N.ker := by
    rw [Submodule.span_le]
    rintro _ ⟨g, m, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hN]
    simp_rw [map_sub, Finset.sum_sub_distrib]
    have hshift : (∑ h : G, ρ h (ρ g m)) = ∑ h : G, ρ h m := by
      have hmul : (fun h : G => ρ h (ρ g m)) = fun h : G => ρ (h * g) m := by
        ext h
        rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul]
      rw [hmul]
      exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => rfl
    rw [hshift, sub_self]
  have hN_inv : ∀ m, N m ∈ ρ.invariants := by
    intro m h
    rw [hN, map_sum]
    have hmul : (fun g : G => ρ h (ρ g m)) = fun g : G => ρ (h * g) m := by
      ext g
      rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul]
    rw [hmul]
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => rfl
  let N' : M →ₗ[k] ρ.invariants := N.codRestrict ρ.invariants hN_inv
  have hRN' : R ≤ N'.ker := fun x hx => by
    simp only [LinearMap.mem_ker, LinearMap.codRestrict_apply, Subtype.ext_iff,
      ZeroMemClass.coe_zero, N']
    exact hRN hx
  let D : (M ⧸ R) →ₗ[k] ρ.invariants := R.liftQ N' hRN'
  have hD : ∀ m, (D (R.mkQ m) : M) = N m := fun m => by
    simp [D, N']
  refine ⟨N, D, hN, hRN, hD, ⟨?_⟩⟩
  let φ : N.ker →ₗ[k] D.ker :=
    { toFun := fun x => ⟨R.mkQ x.1, by
        simp only [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero, hD]
        exact x.2⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨q, hq⟩
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective R q
    have hm : m ∈ N.ker := by
      rw [LinearMap.mem_ker, ← hD m]
      exact congrArg Subtype.val (LinearMap.mem_ker.mp hq)
    exact ⟨⟨m, hm⟩, rfl⟩
  have hker : R.comap N.ker.subtype = φ.ker := by
    ext x
    simp [φ, Submodule.Quotient.mk_eq_zero]
  exact (Submodule.quotEquivOfEq _ _ hker).trans (φ.quotKerEquivOfSurjective hφ_surj)
